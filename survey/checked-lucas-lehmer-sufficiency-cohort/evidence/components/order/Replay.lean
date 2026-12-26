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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n7
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n5
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
* 5 3
= 103 13
imp 104 9
all 105
imp 106 9
+ 5 3
= 108 39
imp 109 9
all 110
imp 111 9
= 24 74
imp 113 9
all 114
imp 115 9
imp 116 68
all 117
all 118
s 32
* 120 5
s 121
= 73 122
imp 123 9
all 124
imp 125 9
* 3 122
+ 127 39
= 13 128
imp 129 9
all 130
imp 131 9
imp 132 9
imp 126 133
imp 134 9
imp 135 9
imp 119 136
imp 137 9
imp 138 9
imp 22 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
imp 112 148
imp 149 9
imp 150 9
all 151
imp 152 9
imp 107 153
imp 102 154
all 155
all 156
all 157
+ 1 3
= 159 5
imp 160 9
all 161
imp 162 9
* 1 32
s 164
= 4 165
imp 166 9
all 167
imp 168 9
* 3 165
+ 170 1
= 39 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 169 176
imp 177 9
= 159 7
imp 179 9
all 180
imp 181 9
+ 14 0
= 13 183
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 189 9
+ 75 3
v n10
= 191 192
imp 193 9
all 194
imp 195 9
v n8
* 75 197
s 198
= 73 199
imp 200 9
all 201
imp 202 9
v n9
* 3 199
+ 205 39
= 204 206
imp 207 9
all 208
imp 209 9
imp 210 9
imp 203 211
imp 212 9
+ 120 3
v n6
* 75 215
s 216
= 214 217
imp 218 9
all 219
imp 220 9
* 3 217
+ 222 32
= 25 223
imp 224 9
all 225
imp 226 9
imp 227 9
imp 221 228
imp 229 9
s 75
* 231 197
s 232
= 24 233
imp 234 9
all 235
imp 236 9
* 3 233
+ 238 13
= 204 239
imp 240 9
all 241
imp 242 9
imp 243 9
imp 237 244
imp 245 9
* 231 215
s 247
= 31 248
imp 249 9
all 250
imp 251 9
* 3 248
+ 253 5
= 25 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 252 259
imp 260 9
v n11
= 24 262
imp 263 9
all 264
imp 265 9
= 31 262
imp 267 9
all 268
imp 269 9
imp 270 9
imp 266 271
imp 272 9
* 2 74
s 2
* 275 39
+ 274 276
v n12
* 278 5
+ 277 279
* 278 3
+ 32 281
= 280 282
imp 283 9
all 284
imp 285 9
imp 286 9
all 287
imp 288 9
* 2 39
+ 74 290
+ 291 279
+ 13 281
= 292 293
imp 294 9
all 295
imp 296 9
imp 297 9
all 298
imp 299 9
imp 300 9
imp 289 301
imp 302 9
imp 303 9
imp 273 304
imp 305 9
imp 261 306
imp 246 307
imp 230 308
imp 213 309
imp 196 310
all 311
all 312
all 313
all 314
all 315
* 75 32
s 317
= 4 318
imp 319 9
all 320
imp 321 9
* 3 318
+ 323 1
= 39 324
imp 325 9
all 326
imp 327 9
imp 328 9
imp 322 329
imp 330 9
= 159 77
imp 332 9
all 333
imp 334 9
+ 82 0
= 13 336
imp 337 9
all 338
imp 339 9
imp 340 9
imp 335 341
imp 342 9
imp 343 9
imp 331 344
imp 345 9
imp 346 9
imp 316 347
imp 348 9
imp 349 9
imp 190 350
imp 351 9
imp 352 9
imp 178 353
imp 354 9
imp 355 9
all 356
imp 357 9
imp 358 9
all 359
imp 360 9
imp 361 9
all 362
imp 363 9
imp 364 9
all 365
imp 366 9
imp 367 9
imp 163 368
imp 369 9
= 24 278
imp 371 9
all 372
imp 373 9
= 31 278
imp 375 9
all 376
imp 377 9
imp 378 9
imp 374 379
imp 380 9
v n13
* 382 5
+ 277 383
* 382 3
+ 32 385
= 384 386
imp 387 9
all 388
imp 389 9
imp 390 9
all 391
imp 392 9
+ 291 383
+ 13 385
= 394 395
imp 396 9
all 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
imp 393 403
imp 404 9
imp 405 9
imp 381 406
imp 407 9
imp 261 408
imp 246 409
imp 230 410
imp 213 411
imp 196 412
all 413
all 414
all 415
all 416
all 417
imp 418 347
imp 419 9
imp 420 9
imp 190 421
imp 422 9
imp 423 9
imp 178 424
imp 425 9
imp 426 9
all 427
imp 428 9
imp 429 9
all 430
imp 431 9
imp 432 9
all 433
imp 434 9
imp 435 9
all 436
imp 437 9
imp 438 9
imp 163 439
imp 440 9
= 24 382
imp 442 9
all 443
imp 444 9
= 31 382
imp 446 9
all 447
imp 448 9
imp 449 9
imp 445 450
imp 451 9
v n14
* 453 5
+ 277 454
* 453 3
+ 32 456
= 455 457
imp 458 9
all 459
imp 460 9
imp 461 9
all 462
imp 463 9
+ 291 454
+ 13 456
= 465 466
imp 467 9
all 468
imp 469 9
imp 470 9
all 471
imp 472 9
imp 473 9
imp 464 474
imp 475 9
imp 476 9
imp 452 477
imp 478 9
imp 261 479
imp 246 480
imp 230 481
imp 213 482
imp 196 483
all 484
all 485
all 486
all 487
all 488
imp 489 347
imp 490 9
imp 491 9
imp 190 492
imp 493 9
imp 494 9
imp 178 495
imp 496 9
imp 497 9
all 498
imp 499 9
imp 500 9
all 501
imp 502 9
imp 503 9
all 504
imp 505 9
imp 506 9
all 507
imp 508 9
imp 509 9
imp 163 510
imp 511 9
+ 13 3
= 513 5
imp 514 9
all 515
imp 516 9
imp 512 517
all 518
imp 519 9
imp 441 520
imp 521 9
imp 522 9
all 523
imp 524 9
imp 370 525
all 526
all 527
= 4 13
imp 529 9
all 530
imp 531 9
* 262 192
= 191 533
imp 534 9
all 535
imp 536 9
imp 537 412
all 538
all 539
all 540
all 541
all 542
* 215 74
s 544
* 545 32
s 546
= 4 547
imp 548 9
all 549
imp 550 9
* 3 547
+ 552 1
= 39 553
imp 554 9
all 555
imp 556 9
imp 557 9
imp 551 558
imp 559 9
* 545 5
s 561
= 159 562
imp 563 9
all 564
imp 565 9
* 3 562
+ 567 0
= 13 568
imp 569 9
all 570
imp 571 9
imp 572 9
imp 566 573
imp 574 9
imp 575 9
imp 560 576
imp 577 9
imp 578 9
imp 543 579
imp 580 9
imp 581 9
imp 190 582
imp 583 9
imp 584 9
imp 178 585
imp 586 9
imp 587 9
all 588
imp 589 9
imp 590 9
all 591
imp 592 9
imp 593 9
all 594
imp 595 9
imp 596 9
all 597
imp 598 9
all 599
imp 367 600
imp 532 601
all 602
all 603
= 4 32
imp 605 9
all 606
imp 607 9
= 159 13
imp 609 9
all 610
imp 611 9
= 191 262
imp 613 9
all 614
imp 615 9
imp 616 412
all 617
all 618
all 619
all 620
all 621
s 215
* 623 32
s 624
= 4 625
imp 626 9
all 627
imp 628 9
* 3 625
+ 630 1
= 39 631
imp 632 9
all 633
imp 634 9
imp 635 9
imp 629 636
imp 637 9
* 623 5
s 639
= 159 640
imp 641 9
all 642
imp 643 9
* 3 640
+ 645 0
= 13 646
imp 647 9
all 648
imp 649 9
imp 650 9
imp 644 651
imp 652 9
imp 653 9
imp 638 654
imp 655 9
imp 656 9
imp 622 657
imp 658 9
imp 659 9
imp 190 660
imp 661 9
imp 662 9
imp 178 663
imp 664 9
imp 665 9
all 666
imp 667 9
imp 668 9
all 669
imp 670 9
imp 671 9
all 672
imp 673 9
imp 674 9
all 675
imp 676 9
imp 677 9
imp 612 678
imp 679 9
+ 32 3
= 681 5
imp 682 9
all 683
imp 684 9
imp 512 685
all 686
imp 687 9
imp 680 688
imp 689 9
* 13 3
= 691 5
imp 692 9
all 693
imp 694 9
imp 438 695
imp 690 696
imp 608 697
all 698
all 699
all 700
= 4 39
imp 702 9
all 703
imp 704 9
s 25
= 24 706
imp 707 9
all 708
imp 709 9
imp 710 68
all 711
all 712
* 231 5
s 714
= 214 715
imp 716 9
all 717
imp 718 9
* 3 715
+ 720 32
= 13 721
imp 722 9
all 723
imp 724 9
imp 725 9
imp 719 726
imp 727 9
imp 728 9
imp 713 729
imp 730 9
imp 731 9
imp 22 732
imp 733 9
imp 734 9
all 735
imp 736 9
imp 737 9
all 738
imp 739 9
imp 616 483
all 741
all 742
all 743
all 744
all 745
imp 746 657
imp 747 9
imp 748 9
imp 190 749
imp 750 9
imp 751 9
imp 178 752
imp 753 9
imp 754 9
all 755
imp 756 9
imp 757 9
all 758
imp 759 9
imp 760 9
all 761
imp 762 9
imp 763 9
all 764
imp 765 9
imp 766 9
= 31 13
imp 768 9
all 769
imp 770 9
= 24 453
imp 772 9
all 773
imp 774 9
= 31 453
imp 776 9
all 777
imp 778 9
imp 779 9
imp 775 780
imp 781 9
v n15
* 783 5
+ 277 784
* 783 3
+ 32 786
= 785 787
imp 788 9
all 789
imp 790 9
imp 791 9
all 792
imp 793 9
+ 291 784
+ 13 786
= 795 796
imp 797 9
all 798
imp 799 9
imp 800 9
all 801
imp 802 9
imp 803 9
imp 794 804
imp 805 9
imp 806 9
imp 782 807
imp 808 9
imp 261 809
imp 246 810
imp 230 811
imp 213 812
imp 196 813
all 814
all 815
all 816
all 817
all 818
imp 819 347
imp 820 9
imp 821 9
imp 190 822
imp 823 9
imp 824 9
imp 178 825
imp 826 9
imp 827 9
all 828
imp 829 9
imp 830 9
all 831
imp 832 9
imp 833 9
all 834
imp 835 9
imp 836 9
all 837
imp 838 9
imp 839 9
imp 771 840
imp 163 841
all 842
imp 767 843
imp 509 844
imp 740 845
imp 102 846
imp 705 847
all 848
all 849
all 850
all 851
imp 852 9
imp 701 853
imp 854 9
imp 855 9
imp 604 856
imp 857 9
imp 858 9
imp 528 859
imp 860 9
imp 861 9
imp 158 862
imp 863 9"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
+ 51 1
= 445 5
imp 446 89
all 447
imp 448 89
= 25 69
imp 450 89
all 451
imp 452 89
imp 449 453
all 454
all 455
= 70 5
imp 457 89
all 458
imp 459 89
imp 207 123
imp 460 461
all 462
all 463
= 48 5
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
= 59 17
imp 471 89
all 472
imp 473 89
imp 474 119
imp 460 475
all 476
all 477
= 59 51
imp 479 89
all 480
imp 481 89
imp 482 441
all 483
* 5 255
s 485
+ 486 1
= 487 398
imp 488 89
all 489
imp 490 89
+ 403 485
= 142 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 491 497
imp 498 89
imp 322 499
imp 391 500
all 501
all 502
imp 387 89
imp 503 504
imp 505 89
imp 506 89
imp 387 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
all 515
= 445 6
imp 517 89
all 518
imp 519 89
all 520
= 294 17
imp 522 89
all 523
imp 524 89
imp 525 89
imp 293 526
imp 527 89
imp 528 89
all 529
imp 530 89
all 531
all 532
imp 331 322
all 534
all 535
all 536
all 537
imp 322 89
all 539
imp 540 89
all 541
all 542
all 543
s 392
= 184 545
imp 546 89
all 547
imp 548 89
v n7
* 5 550
s 551
+ 552 1
= 553 398
imp 554 89
all 555
imp 556 89
+ 403 551
= 142 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 557 563
imp 564 89
imp 322 565
imp 549 566
all 567
all 568
s 253
* 570 5
s 571
= 416 572
imp 573 89
all 574
imp 575 89
* 1 572
+ 577 127
= 17 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 585 89
imp 569 586
imp 587 89
imp 588 89
imp 387 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
= 184 550
imp 598 89
all 599
imp 600 89
v n8
* 5 602
s 603
+ 604 1
= 605 398
imp 606 89
all 607
imp 608 89
+ 403 603
= 142 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 609 615
imp 616 89
imp 322 617
imp 601 618
all 619
all 620
* 256 5
s 622
= 416 623
imp 624 89
all 625
imp 626 89
* 1 623
+ 628 127
= 17 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
imp 636 89
imp 621 637
imp 638 89
imp 639 89
imp 387 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 645 89
all 646
imp 647 89
* 1 127
= 5 649
imp 650 89
imp 648 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 597 656
all 657
all 658
all 659
imp 231 89
all 661
imp 662 89
imp 663 206
all 664
imp 474 474
imp 102 666
all 667
imp 668 89
imp 92 669
imp 670 89
imp 671 89
imp 102 672
imp 673 89
all 674
imp 449 212
all 676
= 7 127
imp 678 89
all 679
imp 680 89
+ 69 1
= 682 127
imp 683 89
imp 681 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 449 692
all 693
all 694
= 17 0
= 1 127
imp 696 697
= 445 127
imp 699 89
all 700
imp 701 89
* 127 1
+ 703 5
= 704 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 681 709
imp 710 89
imp 702 711
imp 712 89
imp 698 713
imp 714 89
imp 686 715
all 716
all 717
all 718
all 719
= 5 0
= 1 17
imp 721 722
= 445 17
imp 724 89
all 725
imp 726 89
+ 70 5
= 728 127
imp 729 89
all 730
imp 731 89
imp 732 89
imp 249 733
imp 734 89
imp 727 735
imp 736 89
imp 723 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
imp 188 123
all 745
all 746
= 59 127
imp 748 89
all 749
imp 750 89
= 59 142
imp 752 89
all 753
imp 754 89
imp 751 474
imp 755 756
all 757
imp 758 89
imp 474 759
imp 760 89
imp 761 89
imp 751 762
imp 763 89
imp 755 474
imp 751 765
all 766
imp 767 89
imp 751 768
imp 769 89
imp 770 89
imp 474 771
imp 772 89
imp 764 773
all 774
all 775
all 776
= 703 17
imp 778 89
all 779
imp 780 89
= 703 18
imp 782 89
all 783
imp 784 89
= 703 5
imp 786 89
all 787
imp 788 89
imp 785 789
imp 781 790
all 791
all 792
all 793
imp 785 781
imp 789 795
all 796
all 797
all 798
+ 17 163
+ 0 703
= 800 801
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 460
all 809
all 810
* 255 5
+ 142 812
* 255 1
+ 127 814
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
+ 127 812
+ 17 814
= 823 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
= 813 824
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 831 838
imp 822 839
all 840
all 841
all 842
all 843
* 142 5
+ 127 845
* 142 1
+ 17 847
= 846 848
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
+ 17 845
+ 127 847
= 856 857
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 855 864
all 865
all 866
all 867
= 847 127
imp 869 89
all 870
imp 871 89
imp 855 831
imp 872 873
all 874
all 875
all 876
all 877
imp 460 808
all 879
all 880
= 59 255
imp 882 89
all 883
imp 884 89
imp 885 474
imp 755 886
all 887
imp 888 89
imp 755 889
imp 890 89
imp 891 89
imp 751 892
imp 893 89
imp 751 886
all 895
imp 896 89
imp 755 897
imp 898 89
imp 899 89
imp 474 900
imp 901 89
imp 894 902
imp 822 903
all 904
all 905
all 906
all 907
imp 696 721
= 7 142
imp 910 89
all 911
imp 912 89
* 127 17
+ 914 1
= 915 142
imp 916 89
imp 913 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 702 922
imp 923 89
imp 909 924
imp 925 89
imp 686 926
all 927
all 928
all 929
all 930
imp 721 206
imp 727 689
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 416 255
imp 942 89
all 943
imp 944 89
* 142 127
+ 946 17
= 947 255
imp 948 89
imp 945 949
imp 950 89
= 7 255
imp 952 89
all 953
imp 954 89
+ 845 1
= 956 255
imp 957 89
imp 955 958
imp 959 89
= 127 5
= 17 1
imp 962 89
imp 961 963
imp 964 89
imp 960 965
imp 951 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 715 686
imp 926 974
imp 702 975
all 976
all 977
all 978
all 979
imp 715 683
imp 926 981
all 982
all 983
all 984
all 985
+ 142 703
= 800 987
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 739 994
all 995
all 996
all 997
= 127 0
= 5 17
imp 999 1000
= 445 142
imp 1002 89
all 1003
imp 1004 89
= 184 142
imp 1006 89
all 1007
imp 1008 89
+ 847 17
= 1010 127
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1009 1015
imp 1016 89
imp 1005 1017
imp 1018 89
imp 1001 1019
imp 1020 89
imp 885 765
all 1022
imp 1023 89
imp 751 1024
imp 1025 89
imp 1026 89
imp 755 1027
imp 1028 89
imp 902 1029
imp 1021 1030
all 1031
all 1032
all 1033
all 1034
= 25 127
imp 1036 89
all 1037
imp 1038 89
imp 764 89
all 1040
imp 1041 89
imp 1039 1042
all 1043
all 1044
all 1045
all 1042
all 1047
imp 460 789
imp 781 1049
all 1050
all 1051
all 1052
* 914 1
= 1054 163
imp 1055 89
all 1056
imp 1057 89
imp 460 1058
all 1059
all 1060
all 1061
imp 696 89
imp 1058 460
imp 1063 1064
all 1065
all 1066
all 1067
= 703 255
imp 1069 89
all 1070
imp 1071 89
= 703 142
imp 1073 89
all 1074
imp 1075 89
= 59 392
imp 1077 89
all 1078
imp 1079 89
imp 885 755
imp 1080 1081
all 1082
imp 1083 89
imp 1076 1084
imp 1085 89
imp 1086 89
imp 1072 1087
imp 1088 89
* 17 255
= 59 1090
imp 1091 89
all 1092
imp 1093 89
* 17 142
= 59 1095
imp 1096 89
all 1097
imp 1098 89
* 17 127
= 59 1100
imp 1101 89
all 1102
imp 1103 89
imp 1099 1104
imp 1094 1105
imp 1089 1106
all 1107
all 1108
all 1109
all 1110
all 1111
imp 119 460
all 1113
all 1114
imp 474 441
imp 751 1116
all 1117
= 55 17
imp 1119 89
all 1120
imp 1121 89
imp 474 482
imp 751 1123
all 1124
imp 1125 89
imp 97 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1118 1131
all 1132
all 1133
= 703 69
imp 1135 89
all 1136
imp 1137 89
imp 781 1138
all 1139
all 1140
all 1141
imp 751 441
imp 474 1143
all 1144
= 59 914
imp 1146 89
all 1147
imp 1148 89
imp 1149 751
imp 751 1149
imp 1151 89
imp 1150 1152
imp 1153 89
imp 1145 1154
all 1155
all 1156
all 1157
= 371 0
= 1 5
imp 1159 1160
= 445 371
imp 1162 89
all 1163
imp 1164 89
= 7 371
imp 1166 89
all 1167
imp 1168 89
* 371 1
+ 1170 5
= 1171 17
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1165 1178
imp 1179 89
imp 1161 1180
imp 1181 89
imp 207 441
imp 1182 1183
all 1184
all 1185
+ 1 1
= 5 1187
imp 1188 89
all 1189
imp 1190 89
= 1170 5
imp 1192 89
all 1193
imp 1194 89
imp 1191 1195
imp 1195 1191
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
+ 17 142
+ 1202 812
+ 17 127
+ 1204 814
= 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 822
all 1213
all 1214
all 1215
all 1216
imp 822 1212
all 1218
all 1219
all 1220
all 1221
+ 127 17
+ 1223 847
= 846 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 789
imp 789 1231
imp 1233 89
imp 1232 1234
imp 1235 89
all 1236
all 1237
all 1238
+ 1204 1
= 1240 5
imp 1241 89
all 1242
imp 1243 89
imp 201 1244
imp 855 1245
all 1246
all 1247
all 1248
+ 5 127
= 184 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 123
imp 855 1255
all 1256
all 1257
all 1258
= 184 127
imp 1260 89
all 1261
imp 1262 89
imp 681 119
imp 1263 1264
imp 855 1265
all 1266
all 1267
all 1268
+ 17 703
= 800 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
all 1277
all 1278
* 0 5
+ 127 1280
+ 17 48
= 1281 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 119
imp 119 1289
imp 1291 89
imp 1290 1292
imp 1293 89
all 1294
all 1295
= 142 0
= 5 127
imp 1297 1298
= 445 255
imp 1300 89
all 1301
imp 1302 89
= 184 255
imp 1304 89
all 1305
imp 1306 89
+ 814 17
= 1308 142
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 1303 1315
imp 1316 89
imp 1299 1317
imp 1318 89
imp 1297 722
+ 814 5
= 1321 127
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 955 1326
imp 1327 89
imp 1303 1328
imp 1329 89
imp 1320 1330
imp 1331 89
* 392 5
+ 255 1333
* 392 1
+ 142 1335
= 1334 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 119
imp 119 1343
imp 1345 89
imp 1344 1346
imp 1347 89
imp 1332 1348
imp 1319 1349
all 1350
all 1351
all 1352
all 1353
all 1354
imp 696 1298
+ 703 17
= 1357 142
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1263 1362
imp 1363 89
imp 702 1364
imp 1365 89
imp 1356 1366
imp 1367 89
imp 715 119
imp 1368 1369
all 1370
all 1371
all 1372
all 1373
= 728 0
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 249 1379
imp 1380 89
imp 727 1381
imp 1382 89
imp 932 1383
imp 1384 89
imp 1385 206
all 1386
all 1387
= 70 127
imp 1389 89
all 1390
imp 1391 89
imp 206 1392
imp 1392 206
imp 1394 89
imp 1393 1395
imp 1396 89
imp 739 1397
all 1398
all 1399
all 1400
+ 142 69
+ 127 70
= 1402 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 721 697
= 728 142
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 249 1416
imp 1417 89
imp 727 1418
imp 1419 89
imp 1411 1420
imp 1421 89
imp 1422 722
all 1423
imp 201 1424
imp 1410 1425
all 1426
all 1427
all 1428
imp 1182 206
all 1430
imp 1191 1431
imp 1431 1191
imp 1433 89
imp 1432 1434
imp 1435 89
all 1436
imp 1191 89
imp 1182 441
all 1439
imp 1438 1440
imp 1440 1438
imp 1442 89
imp 1441 1443
imp 1444 89
all 1445
* 371 5
+ 1447 51
= 1170 1448
imp 1449 89
all 1450
all 1451
imp 1451 89
imp 1453 89
all 1454
= 1448 1187
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
+ 1170 51
= 5 1462
imp 1463 89
all 1464
imp 1465 89
imp 1438 1466
imp 1466 1438
imp 1468 89
imp 1467 1469
imp 1470 89
all 1471
imp 1118 1145
all 1473
all 1474
+ 914 51
= 59 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 1116
all 1481
all 1482
all 1483
= 59 371
imp 1485 89
all 1486
imp 1487 89
imp 1488 1116
all 1489
imp 1490 1466
imp 1466 1490
imp 1492 89
imp 1491 1493
imp 1494 89
all 1495
imp 1488 441
imp 474 1497
all 1498
imp 1499 1466
imp 1466 1499
imp 1501 89
imp 1500 1502
imp 1503 89
all 1504
= 445 69
imp 1506 89
all 1507
imp 1508 89
imp 449 1509
imp 727 1510
all 1511
all 1512
= 8 127
imp 1514 89
all 1515
imp 1516 89
imp 1517 474
imp 449 1518
all 1519
imp 136 89
imp 1520 1521
imp 1522 89
imp 1523 89
imp 449 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
all 1529
all 1530
* 5 5
* 5 1532
s 1533
= 58 1534
imp 1535 89
all 1536
imp 1537 89
imp 449 1538
all 1539
* 914 59
* 163 70
= 1541 1542
all 1543
all 1544
all 1545
all 1546
= 8 142
imp 1548 89
all 1549
imp 1550 89
imp 1551 885
imp 449 1552
all 1553
* 183 255
s 1555
* 1556 5
* 276 255
s 1558
* 1559 1
s 1560
= 1557 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 249 1568
imp 1039 1569
imp 1554 1570
imp 1005 1571
all 1572
all 1573
all 1574
all 1575
s 70
* 5 1577
+ 1578 1
* 17 1579
s 1580
s 69
* 1582 1577
= 1581 1583
all 1584
all 1585
all 1586
imp 219 751
imp 449 1588
all 1589
* 6 142
s 1591
* 1592 1
* 338 17
s 1594
= 1593 1595
imp 1596 89
all 1597
imp 1598 89
imp 681 1599
all 1600
imp 1601 89
all 1602
imp 1603 89
imp 1590 1604
imp 727 1605
all 1606
all 1607
s 281
+ 914 5
* 1609 1610
+ 17 1611
* 1 1610
+ 1613 17
* 1614 276
+ 1615 5
= 1612 1616
all 1617
all 1618
all 1619
all 1620
* 338 1
= 1622 5
imp 1623 89
all 1624
imp 1625 89
+ 255 5
= 1627 344
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 342 1632
imp 1633 89
imp 1626 1634
imp 351 1635
all 1636
all 1637
all 1638
all 1639
all 1640
imp 1517 755
imp 449 1642
all 1643
= 5 344
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 342 1649
imp 1650 89
* 183 392
s 1652
= 7 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 5
= 550 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
= 127 1659
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1657 1671
imp 1672 89
imp 1666 1673
imp 1307 1674
all 1675
all 1676
imp 1677 89
imp 1651 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1517 1683
imp 1644 1684
imp 702 1685
all 1686
all 1687
all 1688
all 1689
imp 322 1551
all 1691
all 1692
all 1693
all 1694
= 143 5
imp 1696 89
all 1697
imp 1698 89
* 183 142
s 1700
= 7 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 5
= 127 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1666 1714
imp 1307 1715
all 1716
all 1717
imp 1718 89
all 1719
imp 1720 89
imp 1699 1721
imp 1520 1722
imp 449 1723
all 1724
all 1725
all 1726
all 1727
s 261
= 416 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 127
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
= 184 392
imp 1743 89
all 1744
imp 1745 89
* 183 550
s 1747
= 7 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 5
= 602 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 322
imp 1746 1762
all 1763
all 1764
imp 1765 89
imp 1742 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
all 1774
all 1775
all 1776
all 1777
* 183 602
s 1779
= 7 1780
imp 1781 89
all 1782
imp 1783 89
v n9
* 1 1780
+ 1786 5
= 1785 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1784 1792
imp 1793 89
imp 1794 1666
imp 1307 1795
all 1796
all 1797
= 255 1707
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1705 1803
imp 1804 89
imp 1805 1666
imp 1263 1806
imp 1798 1807
all 1808
all 1809
all 1810
all 1811
all 1812
all 1813
all 1814
imp 1746 566
all 1816
all 1817
imp 1742 89
imp 1818 1819
imp 1820 89
imp 1821 89
imp 387 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 127 255
s 1831
+ 1832 1
= 1833 572
imp 1834 89
all 1835
imp 1836 89
+ 577 1831
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 569 1846
imp 1847 89
imp 1848 89
imp 387 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1830 1857
all 1858
all 1859
all 1860
* 5 371
s 1862
+ 1863 1
= 1864 398
imp 1865 89
all 1866
imp 1867 89
+ 403 1862
= 142 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 322 1876
imp 601 1877
all 1878
all 1879
= 254 623
imp 1881 89
all 1882
imp 1883 89
+ 628 142
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
imp 1880 1893
imp 1894 89
imp 1895 89
imp 387 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1307 1877
all 1905
all 1906
* 276 5
s 1908
= 254 1909
imp 1910 89
all 1911
imp 1912 89
* 1 1909
+ 1914 142
= 17 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1913 1920
imp 1921 89
imp 1922 89
imp 1907 1923
imp 1924 89
imp 1925 89
imp 387 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1551 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 474 1940
imp 1904 1941
all 1942
all 1943
all 1944
* 51 127
s 1946
= 372 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 51
= 142 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
= 445 374
imp 1961 89
all 1962
imp 1963 89
+ 379 0
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
+ 256 1
v n10
= 1973 1974
imp 1975 89
all 1976
imp 1977 89
* 256 602
s 1979
= 254 1980
imp 1981 89
all 1982
imp 1983 89
* 1 1980
+ 1985 142
= 1785 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1984 1991
imp 1992 89
* 256 392
s 1994
= 416 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 127
= 550 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
s 256
* 2009 602
s 2010
= 184 2011
imp 2012 89
all 2013
imp 2014 89
* 1 2011
+ 2016 17
= 1785 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2015 2022
imp 2023 89
* 2009 392
s 2025
= 7 2026
imp 2027 89
all 2028
imp 2029 89
* 1 2026
+ 2031 5
= 550 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
v n12
= 184 2040
imp 2041 89
all 2042
imp 2043 89
= 7 2040
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2044 2049
imp 2050 89
* 371 255
s 371
* 2053 142
+ 2052 2054
v n13
* 2056 5
+ 2055 2057
* 2056 1
+ 127 2059
= 2058 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
* 371 142
+ 255 2068
+ 2069 2057
+ 17 2059
= 2070 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2067 2079
imp 2080 89
imp 2081 89
imp 2051 2082
imp 2083 89
imp 2039 2084
imp 2024 2085
imp 2008 2086
imp 1993 2087
imp 1978 2088
all 2089
all 2090
all 2091
all 2092
all 2093
* 256 127
s 2095
= 372 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 51
= 142 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
= 445 623
imp 2110 89
all 2111
imp 2112 89
+ 628 0
= 17 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 2113 2119
imp 2120 89
imp 2121 89
imp 2109 2122
imp 2123 89
imp 2124 89
imp 2094 2125
imp 2126 89
imp 2127 89
imp 1972 2128
imp 2129 89
imp 2130 89
imp 1960 2131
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
imp 2145 89
imp 449 2146
imp 2147 89
= 184 2056
imp 2149 89
all 2150
imp 2151 89
= 7 2056
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2152 2157
imp 2158 89
v n14
* 2160 5
+ 2055 2161
* 2160 1
+ 127 2163
= 2162 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
+ 2069 2161
+ 17 2163
= 2172 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2171 2181
imp 2182 89
imp 2183 89
imp 2159 2184
imp 2185 89
imp 2039 2186
imp 2024 2187
imp 2008 2188
imp 1993 2189
imp 1978 2190
all 2191
all 2192
all 2193
all 2194
all 2195
imp 2196 2125
imp 2197 89
imp 2198 89
imp 1972 2199
imp 2200 89
imp 2201 89
imp 1960 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 449 2217
imp 2218 89
imp 2219 123
all 2220
imp 2221 89
imp 2148 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2148 89
imp 219 2229
all 2230
imp 2228 2231
all 2232
all 2233
v n11
= 184 2235
imp 2236 89
all 2237
imp 2238 89
= 7 2235
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2239 2244
imp 2245 89
* 2040 5
+ 2055 2247
* 2040 1
+ 127 2249
= 2248 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
+ 2069 2247
+ 17 2249
= 2258 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2257 2267
imp 2268 89
imp 2269 89
imp 2246 2270
imp 2271 89
imp 2039 2272
imp 2024 2273
imp 2008 2274
imp 1993 2275
imp 1978 2276
all 2277
all 2278
all 2279
all 2280
all 2281
imp 2282 2125
imp 2283 89
imp 2284 89
imp 1972 2285
imp 2286 89
imp 2287 89
imp 1960 2288
imp 2289 89
imp 2290 89
all 2291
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
imp 2302 89
imp 449 2303
imp 2304 89
imp 2305 2227
all 2306
all 2307
= 1973 0
imp 2309 89
all 2310
imp 2311 89
= 184 1974
imp 2313 89
all 2314
imp 2315 89
= 7 1974
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2316 2321
imp 2322 89
* 2235 5
+ 2055 2324
* 2235 1
+ 127 2326
= 2325 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
+ 2069 2324
+ 17 2326
= 2335 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2334 2344
imp 2345 89
imp 2346 89
imp 2323 2347
imp 2348 89
imp 2039 2349
imp 2024 2350
imp 2008 2351
imp 1993 2352
imp 2312 2353
all 2354
all 2355
all 2356
all 2357
all 2358
imp 1972 89
imp 1960 2360
imp 2361 89
imp 2362 89
imp 2359 2363
imp 2364 89
imp 2365 89
imp 1972 2366
imp 2367 89
imp 2368 89
imp 1960 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
all 2383
imp 955 89
imp 1307 2385
imp 2386 89
+ 2055 1333
+ 127 1335
= 2388 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
+ 2069 1333
+ 17 1335
= 2397 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2396 2406
imp 2407 89
imp 2408 89
imp 2387 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 702 2417
all 2418
all 2419
all 2420
= 1973 2160
imp 2422 89
all 2423
imp 2424 89
v n15
= 184 2426
imp 2427 89
all 2428
imp 2429 89
= 7 2426
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2430 2435
imp 2436 89
v n16
* 2438 5
+ 2055 2439
* 2438 1
+ 127 2441
= 2440 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
+ 2069 2439
+ 17 2441
= 2450 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2449 2459
imp 2460 89
imp 2461 89
imp 2437 2462
imp 2463 89
imp 2039 2464
imp 2024 2465
imp 2008 2466
imp 1993 2467
imp 2425 2468
all 2469
all 2470
all 2471
all 2472
all 2473
s 602
+ 2475 1
s 1785
* 2477 127
s 2478
= 2476 2479
imp 2480 89
all 2481
imp 2482 89
* 1 2479
+ 2484 602
= 142 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2483 2490
imp 2491 89
s 550
+ 2493 1
* 2477 5
s 2495
= 2494 2496
imp 2497 89
all 2498
imp 2499 89
* 1 2496
+ 2501 550
= 17 2502
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 2500 2507
imp 2508 89
imp 2509 89
imp 2492 2510
imp 2511 89
imp 2512 89
imp 2474 2513
imp 2514 89
imp 2515 89
imp 1972 2516
imp 2517 89
imp 2518 89
imp 1960 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
= 7 392
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 1746 2538
imp 2539 89
* 550 5
+ 2055 2541
* 550 1
+ 127 2543
= 2542 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
+ 2069 2541
+ 17 2543
= 2552 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2551 2561
imp 2562 89
s 2160
= 1973 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 2468
all 2569
all 2570
all 2571
all 2572
all 2573
+ 545 1
s 2477
* 2576 127
s 2577
= 2575 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 392
= 142 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
* 2576 5
s 2592
= 1973 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 255
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 89
imp 2591 2607
imp 2608 89
imp 2609 89
imp 2574 2610
imp 2611 89
imp 2612 89
imp 1972 2613
imp 2614 89
imp 2615 89
imp 1960 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2563 2630
imp 2540 2631
imp 2533 2632
all 2633
all 2634
all 2635
all 2636
all 2637
all 2638
= 1973 2040
imp 2640 89
all 2641
imp 2642 89
imp 2643 2190
all 2644
all 2645
all 2646
all 2647
all 2648
* 2493 127
s 2650
= 2575 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 392
= 142 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
* 2493 5
s 2665
= 1973 2666
imp 2667 89
all 2668
imp 2669 89
* 1 2666
+ 2671 255
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2670 2677
imp 2678 89
imp 2679 89
imp 2664 2680
imp 2681 89
imp 2682 89
imp 2649 2683
imp 2684 89
imp 2685 89
imp 1972 2686
imp 2687 89
imp 2688 89
imp 1960 2689
imp 2690 89
imp 2691 89
all 2692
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
imp 2706 89
all 2707
imp 2708 89
all 2709
imp 449 2710
all 2711
imp 2312 2088
all 2713
all 2714
all 2715
all 2716
all 2717
= 2575 1947
imp 2719 89
all 2720
imp 2721 89
+ 1952 392
= 142 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
= 1973 374
imp 2731 89
all 2732
imp 2733 89
+ 379 255
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 2730 2743
imp 2744 89
imp 2745 89
imp 2718 2746
imp 2747 89
imp 2748 89
imp 1972 2749
imp 2750 89
imp 2751 89
imp 1960 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
= 5 51
imp 2767 207
imp 2768 89
imp 2766 2769
all 2770
all 2771
all 2772
s 2040
= 1973 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 2190
all 2779
all 2780
all 2781
all 2782
all 2783
s 2493
* 2785 127
s 2786
= 2575 2787
imp 2788 89
all 2789
imp 2790 89
* 1 2787
+ 2792 392
= 142 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2791 2798
imp 2799 89
* 2785 5
s 2801
= 1973 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 255
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
imp 2815 89
imp 2800 2816
imp 2817 89
imp 2818 89
imp 2784 2819
imp 2820 89
imp 2821 89
imp 1972 2822
imp 2823 89
imp 2824 89
imp 1960 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
= 2575 2479
imp 2840 89
all 2841
imp 2842 89
+ 2484 392
= 142 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2843 2849
imp 2850 89
= 1973 2496
imp 2852 89
all 2853
imp 2854 89
+ 2501 255
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 2863 89
imp 2851 2864
imp 2865 89
imp 2866 89
imp 2474 2867
imp 2868 89
imp 2869 89
imp 1972 2870
imp 2871 89
imp 2872 89
imp 1960 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
= 254 392
imp 2888 89
all 2889
imp 2890 89
= 416 392
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2891 2896
imp 2897 89
* 371 127
* 2053 17
+ 2899 2900
+ 2901 2541
+ 255 2543
= 2902 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
* 371 17
+ 127 2911
+ 2912 2541
+ 142 2543
= 2913 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2910 2922
imp 2923 89
imp 2924 89
imp 2898 2925
imp 2926 89
imp 2927 89
imp 2887 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2839 2936
all 2937
all 2938
all 2939
all 2940
= 254 550
imp 2942 89
all 2943
imp 2944 89
= 416 550
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2945 2950
imp 2951 89
= 7 550
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 601 2957
imp 2958 89
* 371 550
* 2053 392
+ 2960 2961
* 602 5
+ 2962 2963
* 602 1
+ 255 2965
= 2964 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 371 392
+ 550 2974
+ 2975 2963
+ 142 2965
= 2976 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2973 2985
imp 2986 89
+ 127 2965
= 2964 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
+ 17 2965
= 2976 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2995 3004
imp 3005 89
imp 3006 965
imp 2987 3007
imp 2959 3008
imp 2952 3009
all 3010
all 3011
all 3012
all 3013
all 3014
all 3015
all 3016
imp 2887 965
imp 2533 3018
all 3019
all 3020
all 3021
all 3022
all 3023
all 3024
* 127 51
* 17 0
* 2053 3027
+ 3026 3028
+ 3029 845
= 3030 857
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
* 127 0
* 17 51
+ 3038 3039
+ 3040 845
= 3041 848
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3037 3049
imp 3050 89
all 3051
all 3052
all 3053
+ 148 812
+ 1223 814
= 3055 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 822 3063
all 3064
all 3065
all 3066
all 3067
+ 127 1333
= 3069 2398
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
+ 255 127
+ 3077 1333
+ 148 1335
= 3078 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3076 3086
imp 1343 3087
all 3088
all 3089
all 3090
all 3091
all 3092
+ 161 812
+ 914 814
= 3094 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 822 3102
all 3103
all 3104
all 3105
all 3106
+ 1095 812
+ 1100 814
= 3108 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 822 3116
all 3117
all 3118
all 3119
all 3120
* 255 127
+ 3122 1333
+ 161 1335
= 3123 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3076 3131
imp 1343 3132
all 3133
all 3134
all 3135
all 3136
all 3137
* 2235 1785
* 1974 602
* 2053 3140
+ 3139 3141
+ 3142 2247
+ 255 2249
= 3143 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
* 2235 602
* 1974 1785
+ 3152 3153
+ 3154 2247
+ 142 2249
= 3155 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3151 3164
imp 3165 89
* 371 1785
* 2053 602
+ 3167 3168
+ 3169 2247
+ 550 2249
= 3170 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
* 371 602
+ 1785 3179
+ 3180 2247
+ 392 2249
= 3181 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3178 3190
imp 3191 89
* 2235 550
* 1974 392
* 2053 3194
+ 3193 3195
+ 3196 2247
= 3197 2250
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
* 2235 392
* 1974 550
+ 3205 3206
+ 3207 2247
= 3208 2259
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3204 3216
imp 3217 89
imp 2269 3218
imp 3192 3219
imp 3166 3220
all 3221
all 3222
all 3223
all 3224
all 3225
all 3226
all 3227
all 3228
all 3229
all 3230
all 3231
v n18
= 184 3233
imp 3234 89
all 3235
imp 3236 89
= 7 3233
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3237 3242
imp 3243 89
v n19
* 3245 5
+ 2055 3246
* 3245 1
+ 127 3248
= 3247 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
+ 2069 3246
+ 17 3248
= 3257 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3256 3266
imp 3267 89
imp 3268 89
imp 3244 3269
imp 3270 89
imp 2039 3271
imp 2024 3272
imp 2008 3273
imp 1993 3274
imp 2425 3275
all 3276
all 3277
all 3278
all 3279
all 3280
imp 3281 2513
imp 3282 89
imp 3283 89
imp 1972 3284
imp 3285 89
imp 3286 89
imp 1960 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
v n17
+ 3302 2160
= 1973 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 3275
all 3308
all 3309
all 3310
all 3311
all 3312
+ 2040 1785
s 3314
* 3315 127
s 3316
= 2575 3317
imp 3318 89
all 3319
imp 3320 89
* 1 3317
+ 3322 392
= 142 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3321 3328
imp 3329 89
* 3315 5
s 3331
= 1973 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 255
= 17 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3330 3346
imp 3347 89
imp 3348 89
imp 3313 3349
imp 3350 89
imp 3351 89
imp 1972 3352
imp 3353 89
imp 3354 89
imp 1960 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
* 602 255
* 550 142
* 2053 3371
+ 3370 3372
* 1974 5
+ 3373 3374
* 1974 1
+ 127 3376
= 3375 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
* 602 142
* 550 255
+ 3385 3386
+ 3387 3374
+ 17 3376
= 3388 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3384 3397
imp 3398 89
imp 3369 3399
imp 3301 3400
all 3401
all 3402
all 3403
all 3404
all 3405
imp 2703 3406
all 3407
all 3408
all 3409
all 3410
= 372 142
imp 3412 89
all 3413
imp 3414 89
imp 913 89
imp 1009 3416
imp 3417 89
imp 2703 3418
imp 3415 3419
all 3420
all 3421
all 3422
all 3423
= 372 550
imp 3425 89
all 3426
imp 3427 89
= 1973 2426
imp 3429 89
all 3430
imp 3431 89
= 184 2438
imp 3433 89
all 3434
imp 3435 89
= 7 2438
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3436 3441
imp 3442 89
* 3302 5
+ 2055 3444
* 3302 1
+ 127 3446
= 3445 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
+ 2069 3444
+ 17 3446
= 3455 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3454 3464
imp 3465 89
imp 3466 89
imp 3443 3467
imp 3468 89
imp 2039 3469
imp 2024 3470
imp 2008 3471
imp 1993 3472
imp 3432 3473
all 3474
all 3475
all 3476
all 3477
all 3478
s 1974
* 3480 127
s 3481
= 372 3482
imp 3483 89
all 3484
imp 3485 89
* 1 3482
+ 3487 51
= 142 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3486 3493
imp 3494 89
* 3480 5
s 3496
= 445 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 0
= 17 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
imp 3510 89
imp 3495 3511
imp 3512 89
imp 3513 89
imp 3479 3514
imp 3515 89
imp 3516 89
imp 1972 3517
imp 3518 89
imp 3519 89
imp 1960 3520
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
imp 3531 89
all 3532
imp 3533 89
imp 2425 3473
all 3535
all 3536
all 3537
all 3538
all 3539
imp 3540 2513
imp 3541 89
imp 3542 89
imp 1972 3543
imp 3544 89
imp 3545 89
imp 1960 3546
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
imp 3557 89
all 3558
imp 3559 89
+ 2160 2426
= 1973 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 3473
all 3566
all 3567
all 3568
all 3569
all 3570
+ 1785 1974
s 3572
* 3573 127
s 3574
= 2575 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 392
= 142 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
* 3573 5
s 3589
= 1973 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 255
= 17 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
imp 3603 89
imp 3588 3604
imp 3605 89
imp 3606 89
imp 3571 3607
imp 3608 89
imp 3609 89
imp 1972 3610
imp 3611 89
imp 3612 89
imp 1960 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 965
imp 3560 3628
imp 3534 3629
imp 3428 3630
all 3631
all 3632
all 3633
all 3634
all 3635
all 3636
all 3637
= 372 17
imp 3639 89
all 3640
imp 3641 89
* 2235 1974
= 1973 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 2088
all 3648
all 3649
all 3650
all 3651
all 3652
* 392 255
s 3654
* 3655 127
s 3656
= 372 3657
imp 3658 89
all 3659
imp 3660 89
* 1 3657
+ 3662 51
= 142 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3661 3668
imp 3669 89
* 3655 5
s 3671
= 445 3672
imp 3673 89
all 3674
imp 3675 89
* 1 3672
+ 3677 0
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
imp 3685 89
imp 3670 3686
imp 3687 89
imp 3688 89
imp 3653 3689
imp 3690 89
imp 3691 89
imp 1972 3692
imp 3693 89
imp 3694 89
imp 1960 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
all 3709
imp 2302 3710
imp 3642 3711
all 3712
all 3713
= 2575 550
imp 3715 89
all 3716
imp 3717 89
= 1973 550
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 3718 3723
imp 3724 89
+ 2055 2963
= 3726 2988
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
+ 2069 2963
= 3734 2996
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3733 3742
imp 3743 89
= 255 127
= 142 17
imp 3746 89
imp 3745 3747
imp 3748 89
imp 3744 3749
imp 3006 3750
imp 2952 3751
imp 3725 3752
all 3753
all 3754
all 3755
all 3756
all 3757
all 3758
all 3759
= 2476 3575
imp 3761 89
all 3762
imp 3763 89
+ 3580 602
= 142 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3764 3770
imp 3771 89
= 2494 3590
imp 3773 89
all 3774
imp 3775 89
+ 3595 550
= 17 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3776 3782
imp 3783 89
imp 3784 89
imp 3772 3785
imp 3786 89
imp 3787 89
imp 3571 3788
imp 3789 89
imp 3790 89
imp 1972 3791
imp 3792 89
imp 3793 89
imp 1960 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
= 2575 3482
imp 3809 89
all 3810
imp 3811 89
+ 3487 392
= 142 3813
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 3812 3818
imp 3819 89
= 1973 3497
imp 3821 89
all 3822
imp 3823 89
+ 3502 255
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3824 3830
imp 3831 89
imp 3832 89
imp 3820 3833
imp 3834 89
imp 3835 89
imp 3479 3836
imp 3837 89
imp 3838 89
imp 1972 3839
imp 3840 89
imp 3841 89
imp 1960 3842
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
imp 3853 89
all 3854
imp 3855 89
imp 3856 2769
imp 3808 3857
imp 3560 3858
all 3859
all 3860
all 3861
all 3862
all 3863
imp 3642 3864
all 3865
all 3866
= 372 127
imp 3868 89
all 3869
imp 3870 89
= 1973 2235
imp 3872 89
all 3873
imp 3874 89
imp 3875 2088
all 3876
all 3877
all 3878
all 3879
all 3880
* 545 127
s 3882
= 372 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 51
= 142 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
* 545 5
s 3897
= 445 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 0
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3911 89
imp 3896 3912
imp 3913 89
imp 3914 89
imp 3881 3915
imp 3916 89
imp 3917 89
imp 1972 3918
imp 3919 89
imp 3920 89
imp 1960 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 727 3936
imp 3937 89
imp 2219 136
all 3939
imp 3940 89
imp 3938 3941
imp 3942 89
imp 2145 460
imp 3943 3944
imp 3871 3945
all 3946
all 3947
all 3948
imp 1830 449
all 3950
all 3951
imp 449 3952
all 3953
imp 1830 89
all 3955
imp 3956 89
all 3957
all 3958
imp 621 1893
imp 3960 89
imp 3961 89
imp 387 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 648 119
imp 3970 3971
all 3972
all 3973
all 3974
all 3975
* 5 1785
s 3977
+ 3978 1
= 3979 398
imp 3980 89
all 3981
imp 3982 89
+ 403 3977
= 142 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
imp 322 3991
imp 1746 3992
all 3993
all 3994
imp 3995 1819
imp 3996 89
imp 3997 89
imp 387 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
+ 602 392
= 184 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 3992
all 4012
all 4013
s 3122
+ 4015 1
+ 392 142
s 4017
* 4018 5
s 4019
= 4016 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 3122
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
imp 4014 4034
imp 4035 89
imp 4036 89
imp 387 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4006 4045
all 4046
all 4047
imp 1830 4048
all 4049
all 4050
all 4051
= 184 602
imp 4053 89
all 4054
imp 4055 89
imp 4056 3992
all 4057
all 4058
= 254 3898
imp 4060 89
all 4061
imp 4062 89
+ 3903 142
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 4071 89
imp 4059 4072
imp 4073 89
imp 4074 89
imp 387 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 601 3992
all 4084
all 4085
imp 4086 637
imp 4087 89
imp 4088 89
imp 387 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 460
imp 4083 4098
imp 147 4099
all 4100
all 4101
all 4102
all 4103
all 4104
= 184 2493
imp 4106 89
all 4107
imp 4108 89
imp 4109 1877
all 4110
all 4111
* 2009 5
s 4113
= 416 4114
imp 4115 89
all 4116
imp 4117 89
* 1 4114
+ 4119 127
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4118 4125
imp 4126 89
imp 4127 89
imp 4112 4128
imp 4129 89
imp 4130 89
imp 387 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 3875 2190
all 4140
all 4141
all 4142
all 4143
all 4144
imp 4145 3915
imp 4146 89
imp 4147 89
imp 1972 4148
imp 4149 89
imp 4150 89
imp 1960 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
= 184 2160
imp 4167 89
all 4168
imp 4169 89
= 7 2160
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4170 4175
imp 4176 89
* 2426 5
+ 2055 4178
* 2426 1
+ 127 4180
= 4179 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
+ 2069 4178
+ 17 4180
= 4189 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4188 4198
imp 4199 89
imp 4200 89
imp 4177 4201
imp 4202 89
imp 2039 4203
imp 2024 4204
imp 2008 4205
imp 1993 4206
imp 1978 4207
all 4208
all 4209
all 4210
all 4211
all 4212
imp 4213 2125
imp 4214 89
imp 4215 89
imp 1972 4216
imp 4217 89
imp 4218 89
imp 1960 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 249 4234
imp 449 4235
all 4236
imp 4166 4237
imp 2216 4238
imp 4139 4239
imp 1904 4240
imp 3415 4241
all 4242
all 4243
all 4244
all 4245
imp 4246 89
imp 3949 4247
imp 4248 89
imp 4249 89
imp 3714 4250
imp 4251 89
imp 4252 89
imp 2308 4253
imp 4254 89
hyp
mp 1945 4256 4256
mp 2308 4256 4256
mp 3714 4256 4256
mp 3949 4256 4256
mp 4246 4260 4256
intro 4261
mp 4249 4259 4262
intro 4263
mp 4252 4258 4264
intro 4265
mp 4255 4257 4266
intro 4267
intro 4268
imp 449 4234
imp 4270 89
imp 1978 2468
all 4272
all 4273
all 4274
all 4275
all 4276
imp 4277 2125
imp 4278 89
imp 4279 89
imp 1972 4280
imp 4281 89
imp 4282 89
imp 1960 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 449 4298
imp 4299 89
imp 4300 123
all 4301
imp 4302 89
imp 4271 4303
imp 4304 89
imp 4305 89
all 4306
imp 1978 3473
all 4308
all 4309
all 4310
all 4311
all 4312
imp 4313 2125
imp 4314 89
imp 4315 89
imp 1972 4316
imp 4317 89
imp 4318 89
imp 1960 4319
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
imp 449 4334
imp 4335 89
imp 4336 123
all 4337
imp 4338 89
imp 4300 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4271 4344
spec 2307 127 4256
spec 4345 1 4346
= 184 2475
imp 4348 89
all 4349
imp 4350 89
imp 4351 1877
all 4352
all 4353
s 545
* 4355 5
s 4356
= 416 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 127
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4354 4371
imp 4372 89
imp 4373 89
imp 387 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 449
imp 1746 1877
all 4384
all 4385
imp 4386 1819
imp 4387 89
imp 4388 89
imp 387 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 449
all 4398
spec 3953 371 4256
spec 520 51 4256
mp 1165 4400 4401
spec 4399 183 4402
spec 4383 1 4403
mp 4139 4404 4256
mp 449 4256 4405
mp 2216 4406 4256
intro 4407
mp 2219 4347 4408
imp 681 4298
imp 449 4410
all 4411
= 8 256
imp 4413 89
all 4414
imp 4415 89
imp 4416 1935
imp 4417 89
imp 4418 89
all 4419
= 254 4357
imp 4421 89
all 4422
imp 4423 89
+ 4362 142
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 4354 4433
imp 4434 89
imp 4435 89
imp 387 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
= 184 2477
imp 4445 89
all 4446
imp 4447 89
imp 4448 1877
all 4449
all 4450
imp 4451 2816
imp 4452 89
imp 4453 89
imp 387 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
= 8 545
imp 4463 89
all 4464
imp 4465 89
imp 4466 1935
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 751 4471
imp 4462 4472
= 184 3480
imp 4474 89
all 4475
imp 4476 89
imp 4477 1877
all 4478
all 4479
s 2475
* 4481 5
s 4482
= 254 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 142
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 89
imp 4480 4497
imp 4498 89
imp 4499 89
imp 387 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
= 8 2493
imp 4509 89
all 4510
imp 4511 89
imp 4512 1935
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 474 4517
imp 4508 4518
all 4519
spec 1944 276 4256
spec 4520 5 4521
spec 4473 1 4522
mp 4444 4523 4256
imp 3875 4207
all 4525
all 4526
all 4527
all 4528
all 4529
imp 4530 3915
imp 4531 89
imp 4532 89
imp 1972 4533
imp 4534 89
imp 4535 89
imp 1960 4536
imp 4537 89
imp 4538 89
all 4539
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
= 372 255
imp 4551 89
all 4552
imp 4553 89
= 372 392
imp 4555 89
all 4556
imp 4557 89
imp 3875 2468
all 4559
all 4560
all 4561
all 4562
all 4563
imp 4564 3915
imp 4565 89
imp 4566 89
imp 1972 4567
imp 4568 89
imp 4569 89
imp 1960 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 727 4585
imp 4586 89
imp 4336 136
all 4588
imp 4589 89
imp 4587 4590
imp 4591 89
imp 4297 460
imp 4592 4593
imp 4558 4594
imp 3875 3473
all 4596
all 4597
all 4598
all 4599
all 4600
imp 4601 3915
imp 4602 89
imp 4603 89
imp 1972 4604
imp 4605 89
imp 4606 89
imp 1960 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 727 4622
imp 4623 89
= 184 3302
imp 4625 89
all 4626
imp 4627 89
= 7 3302
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4628 4633
imp 4634 89
* 3233 5
+ 2055 4636
* 3233 1
+ 127 4638
= 4637 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
+ 2069 4636
+ 17 4638
= 4647 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4646 4656
imp 4657 89
imp 4658 89
imp 4635 4659
imp 4660 89
imp 2039 4661
imp 2024 4662
imp 2008 4663
imp 1993 4664
imp 1978 4665
all 4666
all 4667
all 4668
all 4669
all 4670
imp 4671 2125
imp 4672 89
imp 4673 89
imp 1972 4674
imp 4675 89
imp 4676 89
imp 1960 4677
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
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 449 4692
imp 4693 89
imp 4694 136
all 4695
imp 4696 89
imp 4624 4697
imp 4698 89
imp 4333 460
imp 4699 4700
imp 3428 4701
all 4702
spec 3948 142 4256
spec 4703 1 4704
spec 4595 5 4705
mp 4554 4706 4256
mp 4305 4707 4256
mp 4550 4708 4256
mp 474 4524 4709
imp 913 4334
imp 449 4711
all 4712
= 1 253
imp 4714 89
= 1973 2056
imp 4716 89
all 4717
imp 4718 89
imp 4719 2468
all 4720
all 4721
all 4722
all 4723
all 4724
* 2475 127
s 4726
= 372 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 51
= 142 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
* 2475 5
s 4741
= 445 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 0
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
imp 4755 89
imp 4740 4756
imp 4757 89
imp 4758 89
imp 4725 4759
imp 4760 89
imp 4761 89
imp 1972 4762
imp 4763 89
imp 4764 89
imp 1960 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
= 70 142
imp 4780 89
all 4781
= 184 1785
imp 4783 89
all 4784
imp 4785 89
imp 4786 1877
all 4787
all 4788
= 2575 2666
imp 4790 89
all 4791
imp 4792 89
+ 2671 392
= 17 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 4801 89
imp 4789 4802
imp 4803 89
imp 4804 89
imp 387 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
= 8 255
imp 4814 89
all 4815
imp 4816 89
= 25 392
imp 4818 89
all 4819
imp 4820 89
= 1973 1729
imp 4822 89
all 4823
imp 4824 89
+ 1734 255
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 4386 4834
imp 4835 89
imp 4836 89
imp 387 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 2316 1877
all 4846
all 4847
= 416 4742
imp 4849 89
all 4850
imp 4851 89
+ 4747 127
= 17 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
imp 4860 89
imp 4848 4861
imp 4862 89
imp 4863 89
imp 387 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 789
imp 4845 4873
imp 4821 4874
= 128 550
imp 4876 89
all 4877
imp 4878 89
imp 2239 1877
all 4880
all 4881
= 416 2496
imp 4883 89
all 4884
imp 4885 89
+ 2501 127
= 17 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 89
imp 4882 4895
imp 4896 89
imp 4897 89
imp 387 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 460
imp 1904 4907
imp 4879 4908
all 4909
imp 4056 1877
all 4911
all 4912
imp 4913 4072
imp 4914 89
imp 4915 89
imp 387 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 1880 637
imp 4925 89
imp 4926 89
imp 387 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 460
imp 4924 4936
imp 147 4937
all 4938
all 4939
all 4940
spec 4104 371 4256
spec 4941 1 4942
spec 4940 142 4943
spec 4910 5 4944
spec 4875 127 4945
= 7 256
imp 4947 89
all 4948
imp 4949 89
spec 746 1 4256
spec 745 142 4951
spec 225 1 4256
spec 224 253 4953
mp 4416 4954 4256
mp 4715 4955 4256
mp 4950 4952 4956
mp 4817 4946 4957
mp 1934 4958 4256
mp 4813 4959 4256
= 372 2479
imp 4961 89
all 4962
imp 4963 89
+ 2484 51
= 142 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
= 445 2496
imp 4973 89
all 4974
imp 4975 89
+ 2501 0
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 4972 4985
imp 4986 89
imp 4987 89
imp 3540 4988
imp 4989 89
imp 4990 89
imp 1972 4991
imp 4992 89
imp 4993 89
imp 1960 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
* 2056 1974
= 1973 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 4665
all 5014
all 5015
all 5016
all 5017
all 5018
s 3370
* 5020 127
s 5021
= 372 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 51
= 142 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
* 5020 5
s 5036
= 445 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 0
= 17 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
imp 5050 89
imp 5035 5051
imp 5052 89
imp 5053 89
imp 5019 5054
imp 5055 89
imp 5056 89
imp 1972 5057
imp 5058 89
imp 5059 89
imp 1960 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 2643 3473
all 5075
all 5076
all 5077
all 5078
all 5079
= 372 2651
imp 5081 89
all 5082
imp 5083 89
+ 2656 51
= 142 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
= 445 2666
imp 5093 89
all 5094
imp 5095 89
+ 2671 0
= 17 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 89
imp 5092 5105
imp 5106 89
imp 5107 89
imp 5080 5108
imp 5109 89
imp 5110 89
imp 1972 5111
imp 5112 89
imp 5113 89
imp 1960 5114
imp 5115 89
imp 5116 89
all 5117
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
= 372 602
imp 5129 89
all 5130
imp 5131 89
imp 3647 3275
all 5133
all 5134
all 5135
all 5136
all 5137
imp 5138 3689
imp 5139 89
imp 5140 89
imp 1972 5141
imp 5142 89
imp 5143 89
imp 1960 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
all 5158
imp 4691 5159
imp 5132 5160
spec 3713 392 4256
spec 5161 17 5162
mp 3428 5163 4256
imp 5128 89
imp 702 5165
imp 5166 89
imp 4694 1699
all 5168
imp 5169 89
imp 5167 5170
mp 5167 4256 4256
intro 5172
intro 5173
mp 5171 4256 5174
intro 5175
dne 5176
mp 5128 4256 4256
intro 5178
intro 5179
mp 5166 5177 5180
intro 5181
dne 5182
mp 5128 5164 5183
spec 5074 1 5184
subst 4691 70 142 4256 5185
mp 5008 4256 5186
intro 5187
gen 5188
mp 4782 4960 5189
intro 5190
dne 5191
mp 4779 4256 5192
intro 5193
dne 5194
mp 4713 4256 5195
intro 5196
spec 196 1 4256
+ 255 1
= 5199 5
imp 5200 89
all 5201
imp 5202 89
imp 5203 201
imp 1307 5204
= 416 17
imp 5206 89
all 5207
imp 5208 89
= 416 5
imp 5210 89
all 5211
imp 5212 89
imp 123 5213
imp 5209 5214
all 5215
spec 140 208 4256
spec 5216 127 5217
spec 5205 1 5218
mp 913 5219 4256
= 2575 4483
imp 5221 89
all 5222
imp 5223 89
+ 4488 392
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 4480 5233
imp 5234 89
imp 5235 89
imp 387 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
= 1973 4483
imp 5245 89
all 5246
imp 5247 89
+ 4488 255
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
imp 5256 89
imp 4480 5257
imp 5258 89
imp 5259 89
imp 387 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
s 2235
= 184 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 1877
all 5274
all 5275
= 2575 2593
imp 5277 89
all 5278
imp 5279 89
+ 2598 392
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
imp 5288 89
imp 5276 5289
imp 5290 89
imp 5291 89
imp 387 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 416 2593
imp 5301 89
all 5302
imp 5303 89
+ 2598 127
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 5276 5313
imp 5314 89
imp 5315 89
imp 387 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
= 127 1
imp 5324 5325
imp 5300 5326
= 184 2774
imp 5328 89
all 5329
imp 5330 89
imp 5331 1877
all 5332
all 5333
s 3480
* 5335 5
s 5336
= 254 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 142
= 17 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
imp 5350 89
imp 5334 5351
imp 5352 89
imp 5353 89
imp 387 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
= 416 5337
imp 5363 89
all 5364
imp 5365 89
+ 5342 127
= 17 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
imp 5374 89
imp 5334 5375
imp 5376 89
imp 5377 89
imp 387 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 119
imp 5362 5387
all 5388
imp 4935 119
imp 1904 5390
all 5391
all 5392
spec 3975 371 4256
spec 5393 256 5394
spec 5389 17 5395
spec 5327 127 5396
= 2575 1909
imp 5398 89
all 5399
imp 5400 89
+ 1914 392
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 89
imp 1907 5410
imp 5411 89
imp 5412 89
imp 387 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
subst 5421 5 256 4256 4256
mp 5268 5397 5422
mp 5244 5423 4256
mp 5169 4256 4256
intro 5425
intro 5426
mp 5171 4256 5427
intro 5428
dne 5429
spec 5168 1 5430
mp 449 4256 4256
mp 4333 5432 4256
intro 5433
mp 4336 5431 5434
subst 219 17 127 5424 5435
mp 1699 5220 5436
mp 195 5198 5437
intro 5438
intro 5439
intro 5440
gen 5441
mp 4713 4256 5442
intro 5443
mp 4715 5197 5444
intro 5445
dne 5446
intro 5447
mp 1934 4256 4256
intro 5449
intro 5450
mp 4417 4256 5451
intro 5452
dne 5453
mp 1934 5448 5454
intro 5455
mp 4416 4256 4256
intro 5457
intro 5458
mp 4417 4256 5459
intro 5460
dne 5461
mp 4416 5456 5462
intro 5463
mp 4418 5464 4256
mp 4713 4256 5465
intro 5466
gen 5467
mp 4420 4710 5468
intro 5469
dne 5470
mp 4412 4256 5471
intro 5472
gen 5473
mp 4307 4409 5474
intro 5475
dne 5476
intro 5477
intro 5478
intro 5479
intro 5480
intro 5481
gen 5482
gen 5483
gen 5484
gen 5485
mp 4246 4269 5486
intro 5487
* 5 2235
s 5489
+ 5490 1
= 5491 398
imp 5492 89
all 5493
imp 5494 89
+ 403 5489
= 142 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 322 5503
imp 1746 5504
all 5505
all 5506
imp 5507 1819
imp 5508 89
imp 5509 89
imp 387 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
* 5 2040
s 5521
+ 5522 1
= 5523 398
imp 5524 89
all 5525
imp 5526 89
+ 403 5521
= 142 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 322 5535
imp 1746 5536
all 5537
all 5538
imp 5539 1819
imp 5540 89
imp 5541 89
imp 387 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
spec 3958 255 4256
spec 5553 1 5554
= 814 5
imp 5556 89
all 5557
imp 5558 89
imp 4786 5504
all 5560
all 5561
imp 5562 2680
imp 5563 89
imp 5564 89
imp 387 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
* 392 127
s 5574
+ 5575 1
= 5576 2666
imp 5577 89
all 5578
imp 5579 89
+ 2671 5574
= 17 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 5588 89
imp 5562 5589
imp 5590 89
imp 5591 89
imp 387 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 2316 5536
all 5601
all 5602
s 3371
+ 5604 1
= 5605 4742
imp 5606 89
all 5607
imp 5608 89
+ 4747 3371
= 17 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 5617 89
imp 5603 5618
imp 5619 89
imp 5620 89
imp 387 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5603 4861
imp 5630 89
imp 5631 89
imp 387 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
= 845 1
imp 5640 5641
imp 5629 5642
* 5 2056
s 5644
+ 5645 1
= 5646 398
imp 5647 89
all 5648
imp 5649 89
+ 403 5644
= 142 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 322 5658
imp 2239 5659
all 5660
all 5661
= 254 2496
imp 5663 89
all 5664
imp 5665 89
+ 2501 142
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
imp 5674 89
imp 5662 5675
imp 5676 89
imp 5677 89
imp 387 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5662 4895
imp 5687 89
imp 5688 89
imp 387 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 119
imp 5686 5698
all 5699
* 5 2160
s 5701
+ 5702 1
= 5703 398
imp 5704 89
all 5705
imp 5706 89
+ 403 5701
= 142 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5707 5713
imp 5714 89
imp 322 5715
imp 601 5716
all 5717
all 5718
imp 5719 1893
imp 5720 89
imp 5721 89
imp 387 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5719 637
imp 5731 89
imp 5732 89
imp 387 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 119
imp 5730 5742
all 5743
all 5744
spec 3975 392 4256
spec 5745 142 5746
spec 5700 703 5747
spec 5643 17 5748
imp 1307 5536
all 5750
all 5751
= 5605 1909
imp 5753 89
all 5754
imp 5755 89
+ 1914 3371
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5752 5765
imp 5766 89
imp 5767 89
imp 387 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 601 5536
all 5777
all 5778
imp 5779 637
imp 5780 89
imp 5781 89
imp 387 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
+ 2235 550
= 184 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 5536
all 5796
all 5797
* 550 127
s 5799
+ 5800 1
+ 1785 255
s 5802
* 5803 5
s 5804
= 5801 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 5799
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
imp 5818 89
imp 5798 5819
imp 5820 89
imp 5821 89
imp 387 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5790 5830
imp 1746 5659
all 5832
all 5833
imp 5834 1819
imp 5835 89
imp 5836 89
imp 387 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
+ 2040 392
= 184 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 5659
all 5851
all 5852
* 602 127
s 5854
+ 5855 1
+ 1974 142
s 5857
* 5858 5
s 5859
= 5856 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 5854
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 89
imp 5853 5874
imp 5875 89
imp 5876 89
imp 387 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5845 5885
all 5886
imp 2316 5504
all 5888
all 5889
= 2575 4742
imp 5891 89
all 5892
imp 5893 89
+ 4747 392
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5902 89
imp 5890 5903
imp 5904 89
imp 5905 89
imp 387 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 2239 5536
all 5915
all 5916
imp 5917 4895
imp 5918 89
imp 5919 89
imp 387 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 1746 5716
all 5929
all 5930
imp 5931 1819
imp 5932 89
imp 5933 89
imp 387 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
+ 2056 392
= 184 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 5716
all 5948
all 5949
+ 2235 142
s 5951
* 5952 5
s 5953
= 4016 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 3122
= 17 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
imp 5967 89
imp 5950 5968
imp 5969 89
imp 5970 89
imp 387 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5942 5979
all 5980
all 5981
imp 5928 5982
* 5 2426
s 5984
+ 5985 1
= 5986 398
imp 5987 89
all 5988
imp 5989 89
+ 403 5984
= 142 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5990 5996
imp 5997 89
imp 322 5998
imp 1746 5999
all 6000
all 6001
imp 6002 1819
imp 6003 89
imp 6004 89
imp 387 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
all 6011
imp 6012 89
imp 4011 5999
all 6014
all 6015
imp 6016 4034
imp 6017 89
imp 6018 89
imp 387 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6013 6027
all 6028
all 6029
imp 5845 6030
all 6031
spec 4051 392 4256
spec 6032 255 6033
spec 5983 127 6034
mp 5914 6035 4256
spec 5887 5 6036
spec 5831 1 6037
mp 5518 6038 4256
subst 5776 1627 142 4256 6039
mp 5600 5749 6040
mp 5573 6041 4256
= 703 703
= 847 845
imp 6044 89
spec 6045 1 4256
refl 703
law 6047
mp 6043 6046 6048
intro 6049
subst 5559 703 17 6042 6050
mp 872 4256 6051
intro 6052
gen 6053
mp 5520 5555 6054
intro 6055
dne 6056
mp 781 4256 6057
intro 6058
gen 6059
mp 146 4256 6060
intro 6061
dne 6062
intro 6063
intro 6064
intro 6065
gen 6066
gen 6067
gen 6068
gen 6069
gen 6070
mp 4105 5488 6071
intro 6072
imp 549 3992
all 6074
all 6075
imp 6076 586
imp 6077 89
imp 6078 89
imp 387 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
+ 602 545
= 184 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 3992
all 6093
all 6094
+ 392 253
s 6096
* 6097 5
s 6098
= 4016 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 3122
= 17 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
imp 6112 89
imp 6095 6113
imp 6114 89
imp 6115 89
imp 387 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6087 6124
all 6125
imp 4047 6126
all 6127
imp 391 618
all 6129
all 6130
imp 6131 429
imp 6132 89
imp 6133 89
imp 387 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
+ 550 0
= 184 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 618
all 6148
all 6149
s 946
+ 6151 1
+ 255 0
s 6153
* 6154 5
s 6155
= 6152 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 946
= 17 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
imp 6169 89
imp 6150 6170
imp 6171 89
imp 6172 89
imp 387 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6142 6181
all 6182
ind 4047
+ 602 0
= 184 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 3992
all 6190
all 6191
+ 392 0
s 6193
* 6194 5
s 6195
= 416 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 127
= 17 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
imp 6209 89
imp 6192 6210
imp 6211 89
imp 6212 89
imp 387 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
= 1 69
= 70 17
imp 391 3992
all 6224
all 6225
imp 6226 429
imp 6227 89
imp 6228 89
imp 387 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 441
spec 443 127 4256
spec 6238 1 6239
mp 6142 6240 4256
refl 1
law 6242
subst 1160 1 51 6241 6243
spec 53 5 4256
subst 6223 51 1 6244 6245
refl 59
law 6247
subst 6222 59 5 6246 6248
imp 1307 3992
all 6250
all 6251
= 1973 1909
imp 6253 89
all 6254
imp 6255 89
+ 1914 255
= 17 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6256 6262
imp 6263 89
imp 6264 89
imp 6252 6265
imp 6266 89
imp 6267 89
imp 387 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
+ 17 0
+ 127 0
= 1 6278
add0 17
law 6280
refl 6277
law 6282
subst 6279 6277 17 6281 6283
subst 6276 17 6277 6284 4256
subst 6221 5 59 6249 6285
intro 6286
gen 6287
mp 6183 6184 6288
* 5 1974
s 6290
+ 6291 1
= 6292 398
imp 6293 89
all 6294
imp 6295 89
+ 403 6290
= 142 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 322 6304
imp 601 6305
all 6306
all 6307
imp 6308 637
imp 6309 89
imp 6310 89
imp 387 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
* 1 255
= 5 6320
imp 6321 89
imp 6319 6322
imp 6323 89
imp 6324 89
all 6325
imp 4109 6305
all 6327
all 6328
imp 6329 4128
imp 6330 89
imp 6331 89
imp 387 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 4056 5504
all 6341
all 6342
= 416 3898
imp 6344 89
all 6345
imp 6346 89
+ 3903 127
= 17 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
imp 6347 6353
imp 6354 89
imp 6355 89
imp 6343 6356
imp 6357 89
imp 6358 89
imp 387 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
* 1 392
= 5 6368
imp 6369 89
imp 6367 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6340 6375
imp 549 5504
all 6377
all 6378
imp 6379 586
imp 6380 89
imp 6381 89
imp 387 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
* 1 550
= 5 6391
imp 6392 89
imp 5790 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6390 6398
all 6399
spec 659 142 4256
spec 6400 5 6401
spec 6376 1 6402
mp 6087 6403 4256
+ 1785 2493
= 184 6405
imp 6406 89
all 6407
imp 6408 89
imp 6409 6305
all 6410
all 6411
* 392 142
s 6413
+ 6414 1
+ 550 256
s 6416
* 6417 5
s 6418
= 6415 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 6413
= 17 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
imp 6432 89
imp 6412 6433
imp 6434 89
imp 6435 89
imp 387 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
+ 1974 2475
= 184 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 5504
all 6450
all 6451
s 6088
* 6453 5
s 6454
= 416 6455
imp 6456 89
all 6457
imp 6458 89
* 1 6455
+ 6460 127
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
imp 6468 89
imp 6452 6469
imp 6470 89
imp 6471 89
imp 387 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
* 703 255
* 845 392
= 6482 1
* 127 6320
* 142 393
= 6485 847
refl 5
law 6487
subst 722 5 6320 4256 6488
refl 6484
law 6490
subst 6486 6320 5 6489 6491
* 1 1831
= 1 6485
= 6485 1
* 649 255
* 5 142
* 6497 1
* 5 847
= 6498 6499
spec 86 1 4256
spec 85 127 6501
spec 6500 255 6502
= 6482 6368
* 1 142
= 847 6505
spec 66 127 4256
spec 6506 1 6507
refl 6481
law 6509
subst 6504 703 649 6508 6510
= 1 6482
* 845 1
* 142 59
= 6513 6514
* 812 1
* 255 59
= 6516 6517
all 6518
spec 86 127 4256
spec 6519 1 6520
spec 6515 255 6521
subst 6512 6481 6484 6522 6510
subst 6495 6481 6496 6511 6523
subst 6495 6496 6493 6503 6524
subst 6494 6484 6493 6525 6491
subst 6483 6496 6493 6503 6511
subst 6483 6493 6484 6526 6527
subst 6483 6484 163 6492 6528
imp 1307 5504
all 6530
all 6531
* 3371 1785
s 6533
+ 6534 1
= 6535 1909
imp 6536 89
all 6537
imp 6538 89
+ 1914 6533
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 6532 6548
imp 6549 89
imp 6550 89
imp 387 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
s 148
+ 142 183
s 3077
= 6562 1
+ 51 1202
+ 255 276
= 1 6565
= 6565 1
+ 51 17
+ 142 6568
+ 51 127
+ 255 6570
= 6571 1
+ 51 148
+ 51 3077
= 6574 445
+ 1 255
= 5199 6576
spec 15 142 4256
spec 6577 17 6578
refl 6573
law 6580
subst 6575 148 1202 6579 6581
+ 255 445
+ 51 5199
= 6583 6584
+ 392 8
+ 392 1
+ 5 6587
= 6586 6588
all 6589
spec 34 142 4256
spec 6590 51 6591
spec 6585 17 6592
subst 6572 6573 6564 6582 6593
= 6565 5199
= 276 1
+ 17 51
+ 1 127
= 128 6598
spec 15 17 4256
spec 6599 51 6600
+ 127 51
= 1 6602
= 6602 1
s 6277
s 6278
= 6606 208
refl 6605
law 6608
subst 6607 6277 17 6281 6609
addS 17 0
law 6611
subst 6604 6605 183 6610 6612
refl 6597
law 6614
subst 6603 6597 183 6613 6615
subst 6596 6597 6568 6601 6616
refl 6561
law 6618
subst 6595 183 6568 6617 6619
subst 6567 6569 6564 6594 6620
subst 6566 6561 6564 6621 6619
+ 1202 51
+ 127 255
+ 6624 51
= 6625 1
+ 51 142
+ 17 6627
+ 127 445
+ 51 128
= 6629 6630
+ 142 8
+ 5 143
= 6632 6633
all 6634
spec 34 17 4256
spec 6635 51 6636
spec 6631 142 6637
+ 142 51
+ 17 6639
+ 255 51
+ 127 6641
= 6642 128
spec 6577 51 6578
refl 6640
law 6645
subst 6643 6639 6627 6644 6646
+ 6624 1
+ 127 5199
= 6648 6649
+ 142 5
+ 6651 1
= 6652 6632
all 6653
spec 23 17 4256
spec 6654 142 6655
spec 6650 51 6656
subst 6626 6640 6628 6647 6657
subst 6626 6628 6564 6638 6658
s 1202
= 1 6625
+ 1202 0
s 6662
+ 6624 0
s 6664
= 6665 208
add0 1202
law 6667
refl 6663
law 6669
subst 6666 6662 1202 6668 6670
addS 1202 0
law 6672
subst 6626 6663 6660 6671 6673
refl 6623
law 6675
subst 6661 6623 6660 6674 6676
= 6562 208
refl 6560
law 6679
subst 6678 148 1202 6579 6680
subst 6563 6660 6623 6677 6681
subst 6563 6623 6564 6659 6682
subst 6563 6564 6561 6622 6683
+ 1785 550
= 184 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 6305
all 6690
all 6691
+ 550 255
s 6693
* 6694 5
s 6695
= 5576 6696
imp 6697 89
all 6698
imp 6699 89
* 1 6696
+ 6701 5574
= 17 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6700 6707
imp 6708 89
imp 6709 89
imp 6692 6710
imp 6711 89
imp 6712 89
imp 387 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
+ 1974 602
= 184 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 5504
all 6727
all 6728
s 4007
* 6730 5
s 6731
= 416 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 127
= 17 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
imp 6745 89
imp 6729 6746
imp 6747 89
imp 6748 89
imp 387 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
s 6722
= 184 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 5504
all 6763
all 6764
* 127 1785
s 6766
+ 6767 1
s 6730
* 6769 5
s 6770
= 6768 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 6766
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
imp 6784 89
imp 6765 6785
imp 6786 89
imp 6787 89
imp 387 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6757 6796
imp 549 5536
all 6798
all 6799
* 127 1974
s 6801
+ 6802 1
= 6803 572
imp 6804 89
all 6805
imp 6806 89
+ 577 6801
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
imp 6800 6816
imp 6817 89
imp 6818 89
imp 387 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 5550 6827
all 6828
spec 1860 255 4256
spec 6829 148 6830
spec 6797 703 6831
= 5801 6732
imp 6833 89
all 6834
imp 6835 89
+ 6737 5799
= 17 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
imp 6844 89
imp 6729 6845
imp 6846 89
imp 6847 89
imp 387 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6367 6856
spec 6857 1 4256
mp 6319 6858 4256
mp 6721 6832 6859
subst 6559 6560 6561 6684 6860
subst 6480 6481 163 6529 6861
intro 6862
mp 6321 4256 4256
intro 6864
intro 6865
mp 6323 4256 6866
intro 6867
dne 6868
mp 6321 6863 6869
intro 6870
mp 6319 4256 4256
intro 6872
intro 6873
mp 6323 4256 6874
intro 6875
dne 6876
mp 6319 6871 6877
intro 6878
mp 6324 6879 4256
mp 6444 4256 6880
intro 6881
gen 6882
mp 6326 6404 6883
intro 6884
dne 6885
intro 6886
gen 6887
intro 6888
gen 6889
mp 6128 6289 6890
intro 6891
gen 6892
gen 6893
gen 6894
mp 4052 6073 6895
intro 6896
imp 4109 618
all 6898
all 6899
= 254 4114
imp 6901 89
all 6902
imp 6903 89
+ 4119 142
= 17 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 6912 89
imp 6900 6913
imp 6914 89
imp 6915 89
imp 387 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6900 4128
imp 6925 89
imp 6926 89
imp 387 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 119
imp 6924 6936
all 6937
all 6938
imp 3974 6939
all 6940
imp 391 566
all 6942
all 6943
= 254 374
imp 6945 89
all 6946
imp 6947 89
+ 379 142
= 17 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 6956 89
imp 6944 6957
imp 6958 89
imp 6959 89
imp 387 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6944 429
imp 6969 89
imp 6970 89
imp 387 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 119
imp 6968 6980
all 6981
all 6982
ind 3974
imp 6142 441
spec 443 17 4256
spec 6985 1 6986
mp 6979 6987 4256
subst 1160 1 51 6988 6243
spec 6985 5 6986
mp 6968 6990 4256
subst 962 51 1 6989 6991
intro 6992
intro 6993
gen 6994
gen 6995
mp 6983 6984 6996
imp 4059 6356
imp 6998 89
imp 6999 89
imp 387 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
= 17 6505
imp 7009 89
imp 7008 7010
imp 7011 89
imp 7012 89
all 7013
imp 4351 3992
all 7015
all 7016
imp 7017 4371
imp 7018 89
imp 7019 89
imp 387 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 4786 6305
all 7029
all 7030
= 416 2666
imp 7032 89
all 7033
imp 7034 89
+ 2671 127
= 17 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7035 7041
imp 7042 89
imp 7043 89
imp 7031 7044
imp 7045 89
imp 7046 89
imp 387 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 6322
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7028 7060
imp 549 6305
all 7062
all 7063
imp 7064 586
imp 7065 89
imp 7066 89
imp 387 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 601 5504
all 7076
all 7077
imp 7078 637
imp 7079 89
imp 7080 89
imp 387 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 6370
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7075 7094
all 7095
spec 659 127 4256
spec 7096 17 7097
spec 7061 5 7098
mp 6924 7099 4256
= 17 6320
imp 7101 89
imp 7055 7102
imp 7103 89
imp 7104 89
all 7105
imp 7017 4433
imp 7107 89
imp 7108 89
imp 387 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 4448 6305
all 7118
all 7119
= 416 2802
imp 7121 89
all 7122
imp 7123 89
+ 2807 127
= 17 7125
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 7124 7130
imp 7131 89
imp 7132 89
imp 7120 7133
imp 7134 89
imp 7135 89
imp 387 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 5890 4861
imp 7145 89
imp 7146 89
imp 387 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 6370
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7144 7160
spec 6400 127 6401
spec 7161 5 7162
mp 7117 7163 4256
= 127 17
= 142 1
* 17 392
= 7167 1
mp 7101 4256 4256
intro 7169
intro 7170
mp 7103 4256 7171
intro 7172
dne 7173
refl 17
law 7175
subst 697 17 6320 7174 7176
= 7167 6368
= 254 2666
imp 7179 89
all 7180
imp 7181 89
+ 2671 142
= 17 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7182 7188
imp 7189 89
imp 7190 89
imp 7031 7191
imp 7192 89
imp 7193 89
imp 387 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
= 1973 4742
imp 7203 89
all 7204
imp 7205 89
+ 4747 255
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 89
imp 5890 7215
imp 7216 89
imp 7217 89
imp 387 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7155 962
imp 7226 7227
imp 5917 5675
imp 7229 89
imp 7230 89
imp 387 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 5928 119
imp 7239 7240
all 7241
spec 7242 5 4256
spec 7228 1 7243
= 127 485
imp 7245 89
imp 7202 7246
mp 7202 4256 4256
intro 7248
intro 7249
mp 7247 4256 7250
intro 7251
dne 7252
mp 7202 7244 7253
mp 7055 4256 4256
intro 7255
intro 7256
mp 7103 4256 7257
intro 7258
dne 7259
mp 7055 7254 7260
refl 485
law 7262
subst 7178 5 1 7261 7263
subst 7168 6320 17 7177 7264
mp 7245 4256 4256
intro 7266
intro 7267
mp 7247 4256 7268
intro 7269
dne 7270
subst 7166 485 17 7265 7271
mp 7165 4256 7272
intro 7273
gen 7274
mp 7106 7164 7275
intro 7276
dne 7277
mp 37 4256 7278
intro 7279
gen 7280
mp 7014 7100 7281
intro 7282
dne 7283
intro 7284
intro 7285
gen 7286
gen 7287
intro 7288
gen 7289
mp 6941 6997 7290
gen 7291
mp 3976 6897 7292
intro 7293
imp 597 89
all 7295
imp 7296 89
imp 3957 7297
all 7298
imp 440 89
all 7300
imp 7301 89
ind 3957
spec 7300 51 4256
spec 515 1 4256
mp 515 7304 7305
intro 7306
mp 7302 7303 7307
imp 6935 89
all 7309
imp 7310 89
* 1 17
spec 7309 7312 4256
* 127 392
s 7314
+ 7315 1
= 7316 4114
imp 7317 89
all 7318
imp 7319 89
+ 4119 7314
= 17 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7320 7326
imp 7327 89
imp 7328 89
imp 6900 7329
imp 7330 89
imp 7331 89
imp 387 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 648 7340
* 127 550
s 7342
+ 7343 1
= 7344 572
imp 7345 89
all 7346
imp 7347 89
+ 577 7342
= 17 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 7356 89
imp 6076 7357
imp 7358 89
imp 7359 89
imp 387 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 4006 7368
all 7369
spec 1860 17 4256
spec 7370 5 7371
spec 7341 1 7372
mp 1830 7373 4256
mp 1857 7313 7374
intro 7375
mp 7311 4256 7376
intro 7377
gen 7378
mp 3956 4256 7379
intro 7380
dne 7381
intro 7382
gen 7383
mp 7299 7308 7384
gen 7385
mp 3959 7294 7386
intro 7387
imp 597 449
all 7389
imp 3951 7390
all 7391
imp 440 449
all 7393
ind 3951
imp 6979 441
spec 443 5 4256
spec 7396 1 7397
mp 440 7398 4256
subst 1160 1 51 7399 6243
spec 107 51 4256
subst 449 51 1 7400 7401
intro 7402
gen 7403
mp 7394 7395 7404
= 5 6505
imp 7406 89
imp 7008 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 6935 7412
imp 6326 89
imp 6087 7414
all 7415
spec 659 17 4256
spec 7416 5 7417
spec 7413 1 7418
mp 597 7419 4256
mp 650 4256 4256
intro 7421
intro 7422
mp 652 4256 7423
intro 7424
dne 7425
subst 722 5 649 7426 6488
spec 1512 1 4256
spec 1511 127 7428
imp 7008 449
spec 7430 1 4256
mp 648 4256 4256
intro 7432
intro 7433
mp 652 4256 7434
intro 7435
dne 7436
mp 648 7431 7437
mp 449 7429 7438
mp 1005 7439 4256
subst 449 649 5 7427 7440
mp 727 4256 7441
intro 7442
gen 7443
mp 655 7420 7444
intro 7445
dne 7446
intro 7447
gen 7448
intro 7449
gen 7450
mp 7392 7405 7451
intro 7452
gen 7453
mp 3954 7388 7454
intro 7455
+ 163 1
= 7457 17
imp 7458 89
imp 913 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
spec 694 1 4256
spec 693 5 7467
mp 3938 4256 4256
intro 7469
intro 7470
mp 3942 4256 7471
intro 7472
dne 7473
mp 727 4256 4256
intro 7475
intro 7476
mp 3937 7474 7477
intro 7478
dne 7479
mp 727 7468 7480
mp 913 4256 4256
intro 7482
intro 7483
mp 7460 4256 7484
intro 7485
dne 7486
mp 913 5219 7487
imp 4300 5203
imp 4719 4207
all 7490
all 7491
all 7492
all 7493
all 7494
imp 7495 4759
imp 7496 89
imp 7497 89
imp 1972 7498
imp 7499 89
imp 7500 89
imp 1960 7501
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
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 1005 7516
imp 7517 89
all 7489
imp 7519 89
imp 7518 7520
mp 7519 4256 4256
intro 7522
intro 7523
mp 7521 4256 7524
intro 7525
dne 7526
spec 7489 1 7527
= 0 1
imp 7529 89
imp 7530 449
imp 112 7531
spec 225 0 4256
spec 7532 1 7533
spec 112 1 4256
mp 112 7534 7535
refl 0
law 7537
subst 206 0 1 4256 7538
mp 206 4256 7539
intro 7540
mp 7530 7536 7541
mp 449 4256 7542
imp 5080 2683
imp 7544 89
imp 7545 89
imp 1972 7546
imp 7547 89
imp 7548 89
imp 1960 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 2643 4665
all 7569
all 7570
all 7571
all 7572
all 7573
imp 7574 2683
imp 7575 89
imp 7576 89
imp 1972 7577
imp 7578 89
imp 7579 89
imp 1960 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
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
spec 2711 142 4256
= 372 5
imp 7602 89
all 7603
imp 7604 89
imp 7605 449
imp 1165 7606
imp 123 449
imp 727 7608
all 7609
spec 140 51 4256
spec 7610 371 7611
spec 7607 142 7612
spec 117 51 4256
mp 1165 7613 7614
mp 4554 7615 4256
mp 1303 7601 7616
spec 7600 1 7617
imp 4719 4665
all 7619
all 7620
all 7621
all 7622
all 7623
imp 4740 7215
imp 7625 89
imp 7626 89
imp 7624 7627
imp 7628 89
imp 7629 89
imp 1972 7630
imp 7631 89
imp 7632 89
imp 1960 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
= 1973 4727
imp 7648 89
all 7649
imp 7650 89
+ 4732 255
= 142 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7651 7657
imp 7658 89
imp 7659 5903
imp 7660 89
imp 7661 89
imp 7624 7662
imp 7663 89
imp 7664 89
imp 1972 7665
imp 7666 89
imp 7667 89
imp 1960 7668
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
imp 7679 89
all 7680
imp 7681 89
subst 7682 5 51 4256 4256
subst 7647 1 0 4256 7683
intro 7684
mp 206 4256 4256
intro 7686
intro 7687
mp 2768 4256 7688
intro 7689
dne 7690
mp 206 7685 7691
intro 7692
mp 2767 4256 4256
intro 7694
intro 7695
mp 2768 4256 7696
intro 7697
dne 7698
mp 2767 7693 7699
intro 7700
* 2426 2056
+ 7702 2040
= 1973 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 3473
all 7708
all 7709
all 7710
all 7711
all 7712
+ 3140 550
s 7714
* 7715 127
s 7716
= 372 7717
imp 7718 89
all 7719
imp 7720 89
* 1 7717
+ 7722 51
= 142 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7721 7728
imp 7729 89
* 7715 5
s 7731
= 445 7732
imp 7733 89
all 7734
imp 7735 89
* 1 7732
+ 7737 0
= 17 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
imp 7745 89
imp 7730 7746
imp 7747 89
imp 7748 89
imp 7713 7749
imp 7750 89
imp 7751 89
imp 1972 7752
imp 7753 89
imp 7754 89
imp 1960 7755
imp 7756 89
imp 7757 89
all 7758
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
= 1973 7702
imp 7770 89
all 7771
imp 7772 89
imp 7773 3473
all 7774
all 7775
all 7776
all 7777
all 7778
s 3140
* 7780 127
s 7781
= 372 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 51
= 142 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
* 7780 5
s 7796
= 445 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 0
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
imp 7810 89
imp 7795 7811
imp 7812 89
imp 7813 89
imp 7779 7814
imp 7815 89
imp 7816 89
imp 1972 7817
imp 7818 89
imp 7819 89
imp 1960 7820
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
imp 7831 89
all 7832
imp 7833 89
* 2438 2160
= 1973 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 4665
all 7840
all 7841
all 7842
all 7843
all 7844
s 3139
* 7846 127
s 7847
= 372 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 51
= 142 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
* 7846 5
s 7862
= 445 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 0
= 17 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
imp 7876 89
imp 7861 7877
imp 7878 89
imp 7879 89
imp 7845 7880
imp 7881 89
imp 7882 89
imp 1972 7883
imp 7884 89
imp 7885 89
imp 1960 7886
imp 7887 89
imp 7888 89
all 7889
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
+ 7835 2056
= 1973 7901
imp 7902 89
all 7903
imp 7904 89
imp 7905 4665
all 7906
all 7907
all 7908
all 7909
all 7910
+ 3139 602
s 7912
* 7913 127
s 7914
= 372 7915
imp 7916 89
all 7917
imp 7918 89
* 1 7915
+ 7920 51
= 142 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7919 7926
imp 7927 89
* 7913 5
s 7929
= 445 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 0
= 17 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
imp 7943 89
imp 7928 7944
imp 7945 89
imp 7946 89
imp 7911 7947
imp 7948 89
imp 7949 89
imp 1972 7950
imp 7951 89
imp 7952 89
imp 1960 7953
imp 7954 89
imp 7955 89
all 7956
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
= 2494 4727
imp 7968 89
all 7969
imp 7970 89
+ 4732 550
= 142 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
imp 7979 7215
imp 7980 89
imp 7981 89
imp 7624 7982
imp 7983 89
imp 7984 89
imp 1972 7985
imp 7986 89
imp 7987 89
imp 1960 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
= 17 51
imp 8003 207
imp 8004 89
imp 8002 8005
imp 7967 8006
imp 7900 8007
* 3302 2426
= 1973 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 3275
all 8014
all 8015
all 8016
all 8017
all 8018
* 2040 1974
s 8020
* 8021 127
s 8022
= 372 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 51
= 142 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
* 8021 5
s 8037
= 445 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 0
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
imp 8051 89
imp 8036 8052
imp 8053 89
imp 8054 89
imp 8019 8055
imp 8056 89
imp 8057 89
imp 1972 8058
imp 8059 89
imp 8060 89
imp 1960 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
+ 8009 2160
= 1973 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 3275
all 8081
all 8082
all 8083
all 8084
all 8085
+ 8020 1785
s 8087
* 8088 127
s 8089
= 372 8090
imp 8091 89
all 8092
imp 8093 89
* 1 8090
+ 8095 51
= 142 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8094 8101
imp 8102 89
* 8088 5
s 8104
= 445 8105
imp 8106 89
all 8107
imp 8108 89
* 1 8105
+ 8110 0
= 17 8111
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 8109 8116
imp 8117 89
imp 8118 89
imp 8103 8119
imp 8120 89
imp 8121 89
imp 8086 8122
imp 8123 89
imp 8124 89
imp 1972 8125
imp 8126 89
imp 8127 89
imp 1960 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 3281 2867
imp 8143 89
imp 8144 89
imp 1972 8145
imp 8146 89
imp 8147 89
imp 1960 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 2769
imp 8142 8163
imp 8075 8164
all 8165
* 3233 2438
= 1973 8167
imp 8168 89
all 8169
imp 8170 89
= 184 3245
imp 8172 89
all 8173
imp 8174 89
= 7 3245
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8175 8180
imp 8181 89
v n20
* 8183 5
+ 2055 8184
* 8183 1
+ 127 8186
= 8185 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
+ 2069 8184
+ 17 8186
= 8195 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8194 8204
imp 8205 89
imp 8206 89
imp 8182 8207
imp 8208 89
imp 2039 8209
imp 2024 8210
imp 2008 8211
imp 1993 8212
imp 8171 8213
all 8214
all 8215
all 8216
all 8217
all 8218
* 2056 2235
s 8220
* 8221 127
s 8222
= 372 8223
imp 8224 89
all 8225
imp 8226 89
* 1 8223
+ 8228 51
= 142 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8227 8234
imp 8235 89
* 8221 5
s 8237
= 2494 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 550
= 17 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 89
imp 8236 8252
imp 8253 89
imp 8254 89
imp 8219 8255
imp 8256 89
imp 8257 89
imp 1972 8258
imp 8259 89
imp 8260 89
imp 1960 8261
imp 8262 89
imp 8263 89
all 8264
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
+ 8167 2426
= 1973 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 8213
all 8281
all 8282
all 8283
all 8284
all 8285
+ 8220 1974
s 8287
* 8288 127
s 8289
= 372 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 51
= 142 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
* 8288 5
s 8304
= 2494 8305
imp 8306 89
all 8307
imp 8308 89
* 1 8305
+ 8310 550
= 17 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
imp 8318 89
imp 8303 8319
imp 8320 89
imp 8321 89
imp 8286 8322
imp 8323 89
imp 8324 89
imp 1972 8325
imp 8326 89
imp 8327 89
imp 1960 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 3432 8213
all 8343
all 8344
all 8345
all 8346
all 8347
imp 8348 3836
imp 8349 89
imp 8350 89
imp 1972 8351
imp 8352 89
imp 8353 89
imp 1960 8354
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
imp 8368 2769
imp 8342 8369
imp 8275 8370
all 8371
all 8372
* 3245 3302
= 1973 8374
imp 8375 89
all 8376
imp 8377 89
= 184 8183
imp 8379 89
all 8380
imp 8381 89
= 7 8183
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8382 8387
imp 8388 89
v n21
* 8390 5
+ 2055 8391
* 8390 1
+ 127 8393
= 8392 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
+ 2069 8391
+ 17 8393
= 8402 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8401 8411
imp 8412 89
imp 8413 89
imp 8389 8414
imp 8415 89
imp 2039 8416
imp 2024 8417
imp 2008 8418
imp 1993 8419
imp 8378 8420
all 8421
all 8422
all 8423
all 8424
all 8425
* 2160 2040
s 8427
* 8428 127
s 8429
= 2476 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 602
= 142 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
* 8428 5
s 8444
= 2494 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 550
= 17 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
imp 8458 89
imp 8443 8459
imp 8460 89
imp 8461 89
imp 8426 8462
imp 8463 89
imp 8464 89
imp 1972 8465
imp 8466 89
imp 8467 89
imp 1960 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
+ 8374 2438
= 1973 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 8420
all 8488
all 8489
all 8490
all 8491
all 8492
+ 8427 2235
s 8494
* 8495 127
s 8496
= 2476 8497
imp 8498 89
all 8499
imp 8500 89
* 1 8497
+ 8502 602
= 142 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8501 8508
imp 8509 89
* 8495 5
s 8511
= 2494 8512
imp 8513 89
all 8514
imp 8515 89
* 1 8512
+ 8517 550
= 17 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8516 8523
imp 8524 89
imp 8525 89
imp 8510 8526
imp 8527 89
imp 8528 89
imp 8493 8529
imp 8530 89
imp 8531 89
imp 1972 8532
imp 8533 89
imp 8534 89
imp 1960 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
= 1973 2438
imp 8550 89
all 8551
imp 8552 89
imp 8553 8420
all 8554
all 8555
all 8556
all 8557
all 8558
* 5269 127
s 8560
= 2575 8561
imp 8562 89
all 8563
imp 8564 89
* 1 8561
+ 8566 392
= 142 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8565 8572
imp 8573 89
* 5269 5
s 8575
= 1973 8576
imp 8577 89
all 8578
imp 8579 89
* 1 8576
+ 8581 255
= 17 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
imp 8589 89
imp 8574 8590
imp 8591 89
imp 8592 89
imp 8559 8593
imp 8594 89
imp 8595 89
imp 1972 8596
imp 8597 89
imp 8598 89
imp 1960 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 2769
imp 8549 8614
imp 8482 8615
all 8616
all 8617
all 8618
= 184 8390
imp 8620 89
all 8621
imp 8622 89
= 7 8390
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
imp 8623 8628
imp 8629 89
v n22
* 8631 5
+ 2055 8632
* 8631 1
+ 127 8634
= 8633 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
+ 2069 8632
+ 17 8634
= 8643 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8642 8652
imp 8653 89
imp 8654 89
imp 8630 8655
imp 8656 89
imp 2039 8657
imp 2024 8658
imp 2008 8659
imp 1993 8660
imp 2425 8661
all 8662
all 8663
all 8664
all 8665
all 8666
imp 8667 2513
imp 8668 89
imp 8669 89
imp 1972 8670
imp 8671 89
imp 8672 89
imp 1960 8673
imp 8674 89
imp 8675 89
all 8676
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
+ 2160 3302
= 1973 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 8661
all 8693
all 8694
all 8695
all 8696
all 8697
+ 1785 2040
s 8699
* 8700 127
s 8701
= 2476 8702
imp 8703 89
all 8704
imp 8705 89
* 1 8702
+ 8707 602
= 142 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8706 8713
imp 8714 89
* 8700 5
s 8716
= 2494 8717
imp 8718 89
all 8719
imp 8720 89
* 1 8717
+ 8722 550
= 17 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8721 8728
imp 8729 89
imp 8730 89
imp 8715 8731
imp 8732 89
imp 8733 89
imp 8698 8734
imp 8735 89
imp 8736 89
imp 1972 8737
imp 8738 89
imp 8739 89
imp 1960 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
= 1973 3302
imp 8755 89
all 8756
imp 8757 89
imp 8758 8661
all 8759
all 8760
all 8761
all 8762
all 8763
* 2774 127
s 8765
= 2575 8766
imp 8767 89
all 8768
imp 8769 89
* 1 8766
+ 8771 392
= 142 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8770 8777
imp 8778 89
* 2774 5
s 8780
= 1973 8781
imp 8782 89
all 8783
imp 8784 89
* 1 8781
+ 8786 255
= 17 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8785 8792
imp 8793 89
imp 8794 89
imp 8779 8795
imp 8796 89
imp 8797 89
imp 8764 8798
imp 8799 89
imp 8800 89
imp 1972 8801
imp 8802 89
imp 8803 89
imp 1960 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 2769
imp 8754 8819
imp 8687 8820
all 8821
all 8822
all 8823
all 8824
= 184 8631
imp 8826 89
all 8827
imp 8828 89
= 7 8631
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8829 8834
imp 8835 89
v n23
* 8837 5
+ 2055 8838
* 8837 1
+ 127 8840
= 8839 8841
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
+ 2069 8838
+ 17 8840
= 8849 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8848 8858
imp 8859 89
imp 8860 89
imp 8836 8861
imp 8862 89
imp 2039 8863
imp 2024 8864
imp 2008 8865
imp 1993 8866
imp 2425 8867
all 8868
all 8869
all 8870
all 8871
all 8872
imp 8873 2513
imp 8874 89
imp 8875 89
imp 1972 8876
imp 8877 89
imp 8878 89
imp 1960 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 3565 8867
all 8894
all 8895
all 8896
all 8897
all 8898
imp 8899 3788
imp 8900 89
imp 8901 89
imp 1972 8902
imp 8903 89
imp 8904 89
imp 1960 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 3432 8867
all 8920
all 8921
all 8922
all 8923
all 8924
imp 8925 3836
imp 8926 89
imp 8927 89
imp 1972 8928
imp 8929 89
imp 8930 89
imp 1960 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 2769
imp 8919 8946
imp 8893 8947
all 8948
all 8949
all 8950
all 8951
all 8952
imp 5132 8953
spec 3866 392 4256
spec 8954 17 8955
mp 3428 8956 4256
spec 8825 3122 8957
spec 8619 51 8958
spec 8373 0 8959
spec 8166 5 8960
spec 8008 1 8961
* 2438 1974
= 1973 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 4665
all 8968
all 8969
all 8970
all 8971
all 8972
* 2235 255
s 8974
* 8975 127
s 8976
= 372 8977
imp 8978 89
all 8979
imp 8980 89
* 1 8977
+ 8982 51
= 142 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8981 8988
imp 8989 89
* 8975 5
s 8991
= 445 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 0
= 17 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
imp 9005 89
imp 8990 9006
imp 9007 89
imp 9008 89
imp 8973 9009
imp 9010 89
imp 9011 89
imp 1972 9012
imp 9013 89
imp 9014 89
imp 1960 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
spec 5161 255 5162
mp 3428 9030 4256
= 445 392
imp 9032 89
all 9033
imp 9034 89
imp 3534 89
imp 9035 9036
imp 9037 89
+ 550 1
= 9039 5
imp 9040 89
all 9041
imp 9042 89
imp 4694 9043
all 9044
imp 9045 89
imp 9038 9046
mp 9038 4256 4256
intro 9048
intro 9049
mp 9047 4256 9050
intro 9051
dne 9052
mp 3534 4256 4256
intro 9054
intro 9055
mp 9037 9053 9056
intro 9057
dne 9058
mp 3534 9031 9059
spec 9029 127 9060
mp 7834 8962 9061
+ 3122 17
+ 6413 127
= 1 9064
= 9063 142
imp 9066 89
imp 2895 9067
mp 9066 4256 4256
intro 9069
intro 9070
mp 9068 4256 9071
intro 9072
dne 9073
refl 9063
law 9075
subst 9065 9063 142 9074 9076
subst 4691 142 9063 9077 4256
mp 7769 9062 9078
mp 7563 9079 4256
mp 2769 7701 9080
mp 5128 4256 9081
intro 9082
gen 9083
mp 7565 4256 9084
intro 9085
dne 9086
mp 4584 4256 9087
intro 9088
gen 9089
mp 7568 7618 9090
intro 9091
dne 9092
mp 4233 7543 9093
intro 9094
mp 4271 7528 9095
mp 1699 7488 9096
mp 195 5198 9097
intro 9098
dne 9099
mp 872 4256 9100
intro 9101
= 163 17
spec 870 5 4256
= 161 1
mp 7458 4256 4256
intro 9106
intro 9107
mp 7460 4256 9108
intro 9109
dne 9110
= 161 162
subst 1160 1 0 4256 6243
* 5 127
+ 163 0
+ 161 0
= 1 9116
= 9116 1
+ 9114 0
add0 9114
law 9120
+ 1 0
= 9116 9122
spec 6506 5 6507
refl 9115
law 9125
subst 9123 163 9114 9124 9126
subst 9118 9119 9114 9121 9127
subst 9117 9115 9114 9128 9126
subst 9105 9114 9115 9129 9124
subst 9112 0 1 9113 9130
subst 9105 7457 17 9111 9131
mp 9103 9104 9132
intro 9133
mp 872 4256 9134
intro 9135
mp 207 9102 9136
intro 9137
dne 9138
mp 872 4256 9139
intro 9140
gen 9141
mp 7463 4256 9142
intro 9143
dne 9144
mp 781 4256 9145
intro 9146
gen 9147
mp 7466 7481 9148
intro 9149
dne 9150
intro 9151
intro 9152
intro 9153
gen 9154
gen 9155
gen 9156
mp 3949 7456 9157
intro 9158
imp 2568 3473
all 9160
all 9161
all 9162
all 9163
all 9164
= 2476 2578
imp 9166 89
all 9167
imp 9168 89
+ 2583 602
= 142 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
imp 9169 9175
imp 9176 89
= 2494 2593
imp 9178 89
all 9179
imp 9180 89
+ 2598 550
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9189 89
imp 9177 9190
imp 9191 89
imp 9192 89
imp 9165 9193
imp 9194 89
imp 9195 89
imp 1972 9196
imp 9197 89
imp 9198 89
imp 1960 9199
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
+ 2564 2426
= 1973 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 3473
all 9219
all 9220
all 9221
all 9222
all 9223
+ 2477 1974
s 9225
* 9226 127
s 9227
= 2476 9228
imp 9229 89
all 9230
imp 9231 89
* 1 9228
+ 9233 602
= 142 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9232 9239
imp 9240 89
* 9226 5
s 9242
= 2494 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 550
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
imp 1972 9263
imp 9264 89
imp 9265 89
imp 1960 9266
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
imp 9280 3857
imp 9213 9281
all 9282
all 9283
all 9284
all 9285
imp 3863 9286
all 9287
imp 2312 2468
all 9289
all 9290
all 9291
all 9292
all 9293
= 2476 1947
imp 9295 89
all 9296
imp 9297 89
+ 1952 602
= 142 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9298 9304
imp 9305 89
= 2494 374
imp 9307 89
all 9308
imp 9309 89
+ 379 550
= 17 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9310 9316
imp 9317 89
imp 9318 89
imp 9306 9319
imp 9320 89
imp 9321 89
imp 9294 9322
imp 9323 89
imp 9324 89
imp 1972 9325
imp 9326 89
imp 9327 89
imp 1960 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
+ 0 2160
= 1973 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 2468
all 9348
all 9349
all 9350
all 9351
all 9352
+ 0 1785
s 9354
* 9355 127
s 9356
= 2476 9357
imp 9358 89
all 9359
imp 9360 89
* 1 9357
+ 9362 602
= 142 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
* 9355 5
s 9371
= 2494 9372
imp 9373 89
all 9374
imp 9375 89
* 1 9372
+ 9377 550
= 17 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 9376 9383
imp 9384 89
imp 9385 89
imp 9370 9386
imp 9387 89
imp 9388 89
imp 9353 9389
imp 9390 89
imp 9391 89
imp 1972 9392
imp 9393 89
imp 9394 89
imp 1960 9395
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
imp 9406 89
all 9407
imp 9408 89
imp 2887 2769
imp 9409 9410
imp 9342 9411
all 9412
all 9413
all 9414
all 9415
ind 3863
= 127 51
imp 9418 1063
imp 2312 3473
all 9420
all 9421
all 9422
all 9423
all 9424
+ 2477 1
= 9426 1947
imp 9427 89
all 9428
imp 9429 89
+ 1952 1785
= 142 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9430 9436
imp 9437 89
imp 9438 2743
imp 9439 89
imp 9440 89
imp 9425 9441
imp 9442 89
imp 9443 89
imp 1972 9444
imp 9445 89
imp 9446 89
imp 1960 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
= 142 51
imp 9462 207
imp 9463 89
imp 9461 9464
imp 2312 4665
all 9466
all 9467
all 9468
all 9469
all 9470
imp 9471 2746
imp 9472 89
imp 9473 89
imp 1972 9474
imp 9475 89
imp 9476 89
imp 1960 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 9491 2769
all 9492
spec 2772 255 4256
spec 9493 127 9494
spec 9465 17 9495
mp 9342 9496 4256
mp 9418 4256 4256
intro 9498
intro 9499
mp 9419 9497 9500
intro 9501
dne 9502
imp 722 89
imp 1298 9504
= 2494 3482
imp 9506 89
all 9507
imp 9508 89
+ 3487 550
= 142 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
= 2575 3497
imp 9518 89
all 9519
imp 9520 89
+ 3502 392
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9521 9527
imp 9528 89
imp 9529 89
imp 9517 9530
imp 9531 89
imp 9532 89
imp 3479 9533
imp 9534 89
imp 9535 89
imp 1972 9536
imp 9537 89
imp 9538 89
imp 1960 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
= 9426 3482
imp 9554 89
all 9555
imp 9556 89
+ 3487 1785
= 142 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 9557 9563
imp 9564 89
imp 9565 3833
imp 9566 89
imp 9567 89
imp 3479 9568
imp 9569 89
imp 9570 89
imp 1972 9571
imp 9572 89
imp 9573 89
imp 1960 9574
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
= 17 142
imp 9589 202
imp 9590 89
imp 9588 9591
imp 9553 9592
imp 8553 4665
all 9594
all 9595
all 9596
all 9597
all 9598
= 2476 8561
imp 9600 89
all 9601
imp 9602 89
+ 8566 602
= 142 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9603 9609
imp 9610 89
= 2494 8576
imp 9612 89
all 9613
imp 9614 89
+ 8581 550
= 17 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9615 9621
imp 9622 89
imp 9623 89
imp 9611 9624
imp 9625 89
imp 9626 89
imp 9599 9627
imp 9628 89
imp 9629 89
imp 1972 9630
imp 9631 89
imp 9632 89
imp 1960 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9599 8593
imp 9648 89
imp 9649 89
imp 1972 9650
imp 9651 89
imp 9652 89
imp 1960 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 965
imp 9647 9668
all 9669
imp 8758 3275
all 9671
all 9672
all 9673
all 9674
all 9675
= 9426 8766
imp 9677 89
all 9678
imp 9679 89
+ 8771 1785
= 142 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9680 9686
imp 9687 89
= 2494 8781
imp 9689 89
all 9690
imp 9691 89
+ 8786 550
= 17 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 89
imp 9688 9701
imp 9702 89
imp 9703 89
imp 9676 9704
imp 9705 89
imp 9706 89
imp 1972 9707
imp 9708 89
imp 9709 89
imp 1960 9710
imp 9711 89
imp 9712 89
all 9713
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
imp 9676 8798
imp 9725 89
imp 9726 89
imp 1972 9727
imp 9728 89
imp 9729 89
imp 1960 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
= 142 5
imp 9745 963
imp 9746 89
imp 9744 9747
imp 9724 9748
all 9749
all 9750
= 1973 3233
imp 9752 89
all 9753
imp 9754 89
imp 9755 8213
all 9756
all 9757
all 9758
all 9759
all 9760
s 2056
* 9762 127
s 9763
= 2476 9764
imp 9765 89
all 9766
imp 9767 89
* 1 9764
+ 9769 602
= 142 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9768 9775
imp 9776 89
* 9762 5
s 9778
= 2494 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 550
= 17 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
imp 9792 89
imp 9777 9793
imp 9794 89
imp 9795 89
imp 9761 9796
imp 9797 89
imp 9798 89
imp 1972 9799
imp 9800 89
imp 9801 89
imp 1960 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
= 2575 9764
imp 9817 89
all 9818
imp 9819 89
+ 9769 392
= 142 9821
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
imp 9820 9826
imp 9827 89
= 1973 9779
imp 9829 89
all 9830
imp 9831 89
+ 9784 255
= 17 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
imp 9840 89
imp 9828 9841
imp 9842 89
imp 9843 89
imp 9761 9844
imp 9845 89
imp 9846 89
imp 1972 9847
imp 9848 89
imp 9849 89
imp 1960 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 965
imp 9816 9865
all 9866
all 9867
all 9868
imp 2425 8420
all 9870
all 9871
all 9872
all 9873
all 9874
imp 9875 2513
imp 9876 89
imp 9877 89
imp 1972 9878
imp 9879 89
imp 9880 89
imp 1960 9881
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
imp 9892 89
all 9893
imp 9894 89
imp 9875 2867
imp 9896 89
imp 9897 89
imp 1972 9898
imp 9899 89
imp 9900 89
imp 1960 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 965
imp 9895 9916
all 9917
all 9918
all 9919
all 9920
spec 3024 255 4256
spec 9921 142 9922
spec 9869 5 9923
spec 9751 1 9924
spec 9670 127 9925
spec 9593 17 9926
mp 2887 9927 4256
= 9426 2096
imp 9929 89
all 9930
imp 9931 89
+ 2101 1785
= 142 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
= 2476 623
imp 9941 89
all 9942
imp 9943 89
+ 628 602
= 17 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9944 9950
imp 9951 89
imp 9952 89
imp 9940 9953
imp 9954 89
imp 9955 89
imp 4313 9956
imp 9957 89
imp 9958 89
imp 1972 9959
imp 9960 89
imp 9961 89
imp 1960 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
+ 0 142
spec 3 142 4256
subst 9976 9977 142 9978 4256
mp 2533 9928 9979
mp 1298 4256 4256
intro 9981
intro 9982
mp 9505 9980 9983
intro 9984
dne 9985
subst 962 127 51 9503 9986
mp 2767 4256 9987
mp 696 4256 4256
intro 9989
intro 9990
mp 9419 9497 9991
intro 9992
dne 9993
mp 722 4256 4256
intro 9995
intro 9996
mp 9505 9980 9997
intro 9998
dne 9999
subst 119 17 0 9994 10000
mp 206 9988 10001
intro 10002
intro 10003
intro 10004
intro 10005
gen 10006
gen 10007
gen 10008
gen 10009
mp 9416 9417 10010
imp 8553 3275
all 10012
all 10013
all 10014
all 10015
all 10016
imp 10017 8593
imp 10018 89
imp 10019 89
imp 1972 10020
imp 10021 89
imp 10022 89
imp 1960 10023
imp 10024 89
imp 10025 89
all 10026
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
= 2575 1785
imp 10038 89
all 10039
imp 10040 89
= 1973 1785
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10041 10046
imp 10047 89
+ 2901 3374
+ 550 3376
= 10049 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
+ 2912 3374
+ 392 3376
= 10058 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10057 10067
imp 10068 89
imp 10069 89
imp 10048 10070
imp 10071 89
imp 10072 89
imp 10037 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
s 2426
= 1973 10081
imp 10082 89
all 10083
imp 10084 89
imp 10085 4665
all 10086
all 10087
all 10088
all 10089
all 10090
* 5335 127
s 10092
= 9426 10093
imp 10094 89
all 10095
imp 10096 89
* 1 10093
+ 10098 1785
= 142 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10097 10104
imp 10105 89
= 1973 5337
imp 10107 89
all 10108
imp 10109 89
+ 5342 255
= 17 10111
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
imp 10110 10116
imp 10117 89
imp 10118 89
imp 10106 10119
imp 10120 89
imp 10121 89
imp 10091 10122
imp 10123 89
imp 10124 89
imp 1972 10125
imp 10126 89
imp 10127 89
imp 1960 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 8758 8213
all 10143
all 10144
all 10145
all 10146
all 10147
imp 10148 8798
imp 10149 89
imp 10150 89
imp 1972 10151
imp 10152 89
imp 10153 89
imp 1960 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
= 2494 1974
imp 10169 89
all 10170
imp 10171 89
= 416 1974
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 10172 10177
imp 10178 89
+ 2901 2324
+ 602 2326
= 10180 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
+ 2912 2324
+ 142 2326
= 10189 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10188 10198
imp 10199 89
imp 10200 89
imp 10179 10201
imp 10202 89
imp 10203 89
imp 10168 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10142 10212
s 2438
= 1973 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 3275
all 10219
all 10220
all 10221
all 10222
all 10223
s 5269
* 10225 127
s 10226
= 2575 10227
imp 10228 89
all 10229
imp 10230 89
* 1 10227
+ 10232 392
= 142 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10231 10238
imp 10239 89
* 10225 5
s 10241
= 1973 10242
imp 10243 89
all 10244
imp 10245 89
* 1 10242
+ 10247 255
= 17 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10246 10253
imp 10254 89
imp 10255 89
imp 10240 10256
imp 10257 89
imp 10258 89
imp 10224 10259
imp 10260 89
imp 10261 89
imp 1972 10262
imp 10263 89
imp 10264 89
imp 1960 10265
imp 10266 89
imp 10267 89
all 10268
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
imp 9755 8420
all 10280
all 10281
all 10282
all 10283
all 10284
imp 10285 9844
imp 10286 89
imp 10287 89
imp 1972 10288
imp 10289 89
imp 10290 89
imp 1960 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
= 254 2235
imp 10306 89
all 10307
imp 10308 89
= 416 2235
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10309 10314
imp 10315 89
+ 2901 2247
= 10317 3144
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
+ 2912 2247
= 10325 3156
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10324 10333
imp 10334 89
imp 10335 89
imp 10316 10336
imp 10337 89
imp 10338 89
imp 10305 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10279 10347
all 10348
imp 2778 8213
all 10350
all 10351
all 10352
all 10353
all 10354
imp 10355 2819
imp 10356 89
imp 10357 89
imp 1972 10358
imp 10359 89
imp 10360 89
imp 1960 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 8667 2867
imp 10376 89
imp 10377 89
imp 1972 10378
imp 10379 89
imp 10380 89
imp 1960 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
= 254 2040
imp 10396 89
all 10397
imp 10398 89
= 416 2040
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10399 10404
imp 10405 89
+ 2901 2057
+ 255 2059
= 10407 10408
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
+ 2912 2057
+ 142 2059
= 10416 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 10415 10425
imp 10426 89
imp 10427 89
imp 10406 10428
imp 10429 89
imp 10430 89
imp 10395 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10375 10439
all 10440
all 10441
spec 2940 392 4256
spec 10442 142 10443
spec 10349 127 10444
spec 10213 17 10445
mp 9213 10446 4256
imp 721 89
imp 8003 10448
imp 10449 89
imp 9419 89
+ 3233 3245
= 1973 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 8420
all 10457
all 10458
all 10459
all 10460
all 10461
+ 2056 2160
s 10463
* 10464 127
s 10465
= 2575 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 392
= 142 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
* 10464 5
s 10480
= 1973 10481
imp 10482 89
all 10483
imp 10484 89
* 1 10481
+ 10486 255
= 17 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10485 10492
imp 10493 89
imp 10494 89
imp 10479 10495
imp 10496 89
imp 10497 89
imp 10462 10498
imp 10499 89
imp 10500 89
imp 1972 10501
imp 10502 89
imp 10503 89
imp 1960 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
= 2476 2235
imp 10519 89
all 10520
imp 10521 89
= 2494 2235
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10522 10527
imp 10528 89
+ 1785 2249
= 10317 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
+ 602 2249
= 10325 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 10537 10546
imp 10547 89
imp 10548 89
imp 10529 10549
imp 10550 89
imp 10551 89
imp 10518 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
+ 2438 3302
s 10560
= 1973 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 3275
all 10566
all 10567
all 10568
all 10569
all 10570
+ 3480 1
+ 2235 2040
s 10573
s 10574
* 10575 127
s 10576
= 10572 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 1974
= 142 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
* 10575 5
s 10591
= 9426 10592
imp 10593 89
all 10594
imp 10595 89
* 1 10592
+ 10597 1785
= 17 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10596 10603
imp 10604 89
imp 10605 89
imp 10590 10606
imp 10607 89
imp 10608 89
imp 10571 10609
imp 10610 89
imp 10611 89
imp 1972 10612
imp 10613 89
imp 10614 89
imp 1960 10615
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
imp 10626 89
all 10627
imp 10628 89
+ 3302 3233
s 10630
= 1973 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 8213
all 10636
all 10637
all 10638
all 10639
all 10640
+ 5269 1
+ 2040 2056
s 10643
s 10644
* 10645 127
s 10646
= 10642 10647
imp 10648 89
all 10649
imp 10650 89
* 1 10647
+ 10652 2235
= 142 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10651 10658
imp 10659 89
* 10645 5
s 10661
= 1973 10662
imp 10663 89
all 10664
imp 10665 89
* 1 10662
+ 10667 255
= 17 10668
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 10666 10673
imp 10674 89
imp 10675 89
imp 10660 10676
imp 10677 89
imp 10678 89
imp 10641 10679
imp 10680 89
imp 10681 89
imp 1972 10682
imp 10683 89
imp 10684 89
imp 1960 10685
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
imp 10696 89
all 10697
imp 10698 89
+ 3245 8183
= 1973 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 8661
all 10705
all 10706
all 10707
all 10708
all 10709
s 3561
* 10711 127
s 10712
= 2575 10713
imp 10714 89
all 10715
imp 10716 89
* 1 10713
+ 10718 392
= 142 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10717 10724
imp 10725 89
* 10711 5
s 10727
= 1973 10728
imp 10729 89
all 10730
imp 10731 89
* 1 10728
+ 10733 255
= 17 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10732 10739
imp 10740 89
imp 10741 89
imp 10726 10742
imp 10743 89
imp 10744 89
imp 10710 10745
imp 10746 89
imp 10747 89
imp 1972 10748
imp 10749 89
imp 10750 89
imp 1960 10751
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
imp 10762 89
all 10763
imp 10764 89
= 9426 2040
imp 10766 89
all 10767
imp 10768 89
imp 10769 10404
imp 10770 89
+ 1974 2059
= 10407 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 10425
imp 10780 89
imp 10781 89
imp 10771 10782
imp 10783 89
imp 10784 89
imp 10765 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10699 10793
s 10452
= 1973 10795
imp 10796 89
all 10797
imp 10798 89
imp 10799 8420
all 10800
all 10801
all 10802
all 10803
all 10804
s 10464
* 10806 127
s 10807
= 2575 10808
imp 10809 89
all 10810
imp 10811 89
* 1 10808
+ 10813 392
= 142 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10812 10819
imp 10820 89
* 10806 5
s 10822
= 1973 10823
imp 10824 89
all 10825
imp 10826 89
* 1 10823
+ 10828 255
= 17 10829
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 10827 10834
imp 10835 89
imp 10836 89
imp 10821 10837
imp 10838 89
imp 10839 89
imp 10805 10840
imp 10841 89
imp 10842 89
imp 1972 10843
imp 10844 89
imp 10845 89
imp 1960 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
+ 8183 8390
= 1973 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 8867
all 10866
all 10867
all 10868
all 10869
all 10870
+ 2426 2438
s 10872
* 10873 127
s 10874
= 2575 10875
imp 10876 89
all 10877
imp 10878 89
* 1 10875
+ 10880 392
= 142 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10879 10886
imp 10887 89
* 10873 5
s 10889
= 1973 10890
imp 10891 89
all 10892
imp 10893 89
* 1 10890
+ 10895 255
= 17 10896
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 10894 10901
imp 10902 89
imp 10903 89
imp 10888 10904
imp 10905 89
imp 10906 89
imp 10871 10907
imp 10908 89
imp 10909 89
imp 1972 10910
imp 10911 89
imp 10912 89
imp 1960 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
= 254 2056
imp 10928 89
all 10929
imp 10930 89
= 416 2056
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10931 10936
imp 10937 89
+ 2901 2161
+ 255 2163
= 10939 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
+ 2912 2161
+ 142 2163
= 10948 10949
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10947 10957
imp 10958 89
imp 10959 89
imp 10938 10960
imp 10961 89
imp 10962 89
imp 10927 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10860 10971
all 10972
imp 2778 8661
all 10974
all 10975
all 10976
all 10977
all 10978
imp 10979 2819
imp 10980 89
imp 10981 89
imp 1972 10982
imp 10983 89
imp 10984 89
imp 1960 10985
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
imp 10996 89
all 10997
imp 10998 89
= 184 8837
imp 11000 89
all 11001
imp 11002 89
= 7 8837
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11003 11008
imp 11009 89
v n24
* 11011 5
+ 2055 11012
* 11011 1
+ 127 11014
= 11013 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
+ 2069 11012
+ 17 11014
= 11023 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11022 11032
imp 11033 89
imp 11034 89
imp 11010 11035
imp 11036 89
imp 2039 11037
imp 2024 11038
imp 2008 11039
imp 1993 11040
imp 2425 11041
all 11042
all 11043
all 11044
all 11045
all 11046
imp 11047 2867
imp 11048 89
imp 11049 89
imp 1972 11050
imp 11051 89
imp 11052 89
imp 1960 11053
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
= 254 2160
imp 11068 89
all 11069
imp 11070 89
= 416 2160
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 11071 11076
imp 11077 89
+ 2901 4178
+ 255 4180
= 11079 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
+ 2912 4178
+ 142 4180
= 11088 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11087 11097
imp 11098 89
imp 11099 89
imp 11078 11100
imp 11101 89
imp 11102 89
imp 11067 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 10999 11111
all 11112
all 11113
+ 392 550
spec 2940 602 4256
spec 11114 11115 11116
spec 10973 255 11117
spec 10794 142 11118
imp 1978 8213
all 11120
all 11121
all 11122
all 11123
all 11124
= 10642 2096
imp 11126 89
all 11127
imp 11128 89
+ 2101 2235
= 142 11130
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11129 11135
imp 11136 89
= 10572 623
imp 11138 89
all 11139
imp 11140 89
+ 628 1974
= 17 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 11141 11147
imp 11148 89
imp 11149 89
imp 11137 11150
imp 11151 89
imp 11152 89
imp 11125 11153
imp 11154 89
imp 11155 89
imp 1972 11156
imp 11157 89
imp 11158 89
imp 1960 11159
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
+ 545 550
s 11115
+ 2493 602
= 11176 1
+ 51 11115
+ 550 602
s 11179
= 1 11180
= 11180 1
+ 11115 51
+ 11179 51
= 11184 1
+ 51 550
+ 392 11186
+ 550 445
+ 51 9039
= 11188 11189
+ 602 8
+ 602 1
+ 5 11192
= 11191 11193
all 11194
spec 34 392 4256
spec 11195 51 11196
spec 11190 550 11197
+ 550 51
+ 392 11199
+ 602 51
+ 550 11201
= 11202 9039
+ 1 602
= 11192 11204
spec 15 550 4256
spec 11205 51 11206
refl 11200
law 11208
subst 11203 11199 11186 11207 11209
+ 11179 1
+ 550 11192
= 11211 11212
+ 602 5
+ 11214 1
= 11215 11191
all 11216
spec 23 392 4256
spec 11217 550 11218
spec 11213 51 11219
subst 11185 11200 11187 11210 11220
subst 11185 11187 11178 11198 11221
= 1 11184
+ 11115 0
s 11224
+ 11179 0
s 11226
= 11227 208
add0 11115
law 11229
refl 11225
law 11231
subst 11228 11224 11115 11230 11232
addS 11115 0
law 11234
subst 11185 11225 11175 11233 11235
refl 11183
law 11237
subst 11223 11183 11175 11236 11238
subst 11182 11183 11178 11222 11239
refl 11175
law 11241
subst 11181 11175 11178 11240 11242
+ 51 392
+ 11244 550
+ 11186 1
= 11246 11189
+ 51 5
+ 11248 1
+ 51 8
= 11249 11250
all 11251
spec 23 51 4256
spec 11252 392 11253
spec 11247 550 11254
= 11176 11204
= 2493 1
+ 392 51
+ 1 550
= 9039 11259
spec 15 392 4256
spec 11260 51 11261
= 1 11199
= 11199 1
s 6143
= 11265 208
add0 392
law 11267
refl 6194
law 11269
subst 11266 6193 392 11268 11270
addS 392 0
law 11272
subst 11264 6194 545 11271 11273
refl 11258
law 11275
subst 11263 11258 545 11274 11276
subst 11257 11258 11244 11262 11277
refl 11174
law 11279
subst 11256 545 11244 11278 11280
subst 11177 11245 11178 11255 11281
subst 11177 11178 11175 11243 11282
subst 11173 11174 11175 11283 4256
mp 10629 11119 11284
imp 999 89
imp 9462 11286
imp 11287 89
= 255 51
imp 1297 89
imp 11289 11290
imp 11291 89
= 1973 3245
imp 11293 89
all 11294
imp 11295 89
imp 11296 8420
all 11297
all 11298
all 11299
all 11300
all 11301
* 2564 127
s 11303
= 10572 11304
imp 11305 89
all 11306
imp 11307 89
* 1 11304
+ 11309 1974
= 142 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11308 11315
imp 11316 89
* 2564 5
s 11318
= 9426 11319
imp 11320 89
all 11321
imp 11322 89
* 1 11319
+ 11324 1785
= 17 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11323 11330
imp 11331 89
imp 11332 89
imp 11317 11333
imp 11334 89
imp 11335 89
imp 11302 11336
imp 11337 89
imp 11338 89
imp 1972 11339
imp 11340 89
imp 11341 89
imp 1960 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
= 2476 10466
imp 11357 89
all 11358
imp 11359 89
+ 10471 602
= 142 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11360 11366
imp 11367 89
= 2494 10481
imp 11369 89
all 11370
imp 11371 89
+ 10486 550
= 17 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11372 11378
imp 11379 89
imp 11380 89
imp 11368 11381
imp 11382 89
imp 11383 89
imp 10462 11384
imp 11385 89
imp 11386 89
imp 1972 11387
imp 11388 89
imp 11389 89
imp 1960 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 10285 9796
imp 11405 89
imp 11406 89
imp 1972 11407
imp 11408 89
imp 11409 89
imp 1960 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 11296 8661
all 11425
all 11426
all 11427
all 11428
all 11429
= 9426 11304
imp 11431 89
all 11432
imp 11433 89
+ 11309 1785
= 142 11435
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 11434 11440
imp 11441 89
= 2476 11319
imp 11443 89
all 11444
imp 11445 89
+ 11324 602
= 17 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 11446 11452
imp 11453 89
imp 11454 89
imp 11442 11455
imp 11456 89
imp 11457 89
imp 11430 11458
imp 11459 89
imp 11460 89
imp 1972 11461
imp 11462 89
imp 11463 89
imp 1960 11464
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
= 9426 10713
imp 11479 89
all 11480
imp 11481 89
+ 10718 1785
= 142 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11482 11488
imp 11489 89
= 2476 10728
imp 11491 89
all 11492
imp 11493 89
+ 10733 602
= 17 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 11494 11500
imp 11501 89
imp 11502 89
imp 11490 11503
imp 11504 89
imp 11505 89
imp 10710 11506
imp 11507 89
imp 11508 89
imp 1972 11509
imp 11510 89
imp 11511 89
imp 1960 11512
imp 11513 89
imp 11514 89
all 11515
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
= 1973 8183
imp 11527 89
all 11528
imp 11529 89
imp 11530 8661
all 11531
all 11532
all 11533
all 11534
all 11535
* 10081 127
s 11537
= 10642 11538
imp 11539 89
all 11540
imp 11541 89
* 1 11538
+ 11543 2235
= 142 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11542 11549
imp 11550 89
* 10081 5
s 11552
= 1973 11553
imp 11554 89
all 11555
imp 11556 89
* 1 11553
+ 11558 255
= 17 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11557 11564
imp 11565 89
imp 11566 89
imp 11551 11567
imp 11568 89
imp 11569 89
imp 11536 11570
imp 11571 89
imp 11572 89
imp 1972 11573
imp 11574 89
imp 11575 89
imp 1960 11576
imp 11577 89
imp 11578 89
all 11579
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
= 392 51
imp 11591 207
imp 11592 89
imp 11590 11593
imp 11526 11594
imp 11478 11595
imp 11530 8867
all 11597
all 11598
all 11599
all 11600
all 11601
= 10572 11538
imp 11603 89
all 11604
imp 11605 89
+ 11543 1974
= 142 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11606 11612
imp 11613 89
= 9426 11553
imp 11615 89
all 11616
imp 11617 89
+ 11558 1785
= 17 11619
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 11618 11624
imp 11625 89
imp 11626 89
imp 11614 11627
imp 11628 89
imp 11629 89
imp 11602 11630
imp 11631 89
imp 11632 89
imp 1972 11633
imp 11634 89
imp 11635 89
imp 1960 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
= 10572 10875
imp 11651 89
all 11652
imp 11653 89
+ 10880 1974
= 142 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11654 11660
imp 11661 89
= 9426 10890
imp 11663 89
all 11664
imp 11665 89
+ 10895 1785
= 17 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11666 11672
imp 11673 89
imp 11674 89
imp 11662 11675
imp 11676 89
imp 11677 89
imp 10871 11678
imp 11679 89
imp 11680 89
imp 1972 11681
imp 11682 89
imp 11683 89
imp 1960 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
= 1973 8390
imp 11699 89
all 11700
imp 11701 89
imp 11702 8867
all 11703
all 11704
all 11705
all 11706
all 11707
* 10214 127
s 11709
= 2575 11710
imp 11711 89
all 11712
imp 11713 89
* 1 11710
+ 11715 392
= 142 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11714 11721
imp 11722 89
* 10214 5
s 11724
= 1973 11725
imp 11726 89
all 11727
imp 11728 89
* 1 11725
+ 11730 255
= 17 11731
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11729 11736
imp 11737 89
imp 11738 89
imp 11723 11739
imp 11740 89
imp 11741 89
imp 11708 11742
imp 11743 89
imp 11744 89
imp 1972 11745
imp 11746 89
imp 11747 89
imp 1960 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
all 11760
imp 11761 89
imp 11762 2769
imp 11698 11763
imp 11650 11764
all 11765
imp 11702 11041
all 11767
all 11768
all 11769
all 11770
all 11771
= 10642 11710
imp 11773 89
all 11774
imp 11775 89
+ 11715 2235
= 142 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11776 11782
imp 11783 89
= 2494 11725
imp 11785 89
all 11786
imp 11787 89
+ 11730 550
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11788 11794
imp 11795 89
imp 11796 89
imp 11784 11797
imp 11798 89
imp 11799 89
imp 11772 11800
imp 11801 89
imp 11802 89
imp 1972 11803
imp 11804 89
imp 11805 89
imp 1960 11806
imp 11807 89
imp 11808 89
all 11809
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
+ 8390 8631
= 1973 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 11041
all 11826
all 11827
all 11828
all 11829
all 11830
* 10561 127
s 11832
= 10642 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 2235
= 142 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
* 10561 5
s 11847
= 2494 11848
imp 11849 89
all 11850
imp 11851 89
* 1 11848
+ 11853 550
= 17 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11852 11859
imp 11860 89
imp 11861 89
imp 11846 11862
imp 11863 89
imp 11864 89
imp 11831 11865
imp 11866 89
imp 11867 89
imp 1972 11868
imp 11869 89
imp 11870 89
imp 1960 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
= 1973 8631
imp 11886 89
all 11887
imp 11888 89
imp 11889 11041
all 11890
all 11891
all 11892
all 11893
all 11894
s 3302
* 11896 127
s 11897
= 2575 11898
imp 11899 89
all 11900
imp 11901 89
* 1 11898
+ 11903 392
= 142 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11902 11909
imp 11910 89
* 11896 5
s 11912
= 1973 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 255
= 17 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
imp 11926 89
imp 11911 11927
imp 11928 89
imp 11929 89
imp 11895 11930
imp 11931 89
imp 11932 89
imp 1972 11933
imp 11934 89
imp 11935 89
imp 1960 11936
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
imp 11950 2769
imp 11885 11951
imp 11820 11952
all 11953
all 11954
= 184 11011
imp 11956 89
all 11957
imp 11958 89
= 7 11011
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11959 11964
imp 11965 89
v n25
* 11967 5
+ 2055 11968
* 11967 1
+ 127 11970
= 11969 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
+ 2069 11968
+ 17 11970
= 11979 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11978 11988
imp 11989 89
imp 11990 89
imp 11966 11991
imp 11992 89
imp 2039 11993
imp 2024 11994
imp 2008 11995
imp 1993 11996
imp 11889 11997
all 11998
all 11999
all 12000
all 12001
all 12002
= 2476 11898
imp 12004 89
all 12005
imp 12006 89
+ 11903 602
= 142 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12007 12013
imp 12014 89
= 2494 11913
imp 12016 89
all 12017
imp 12018 89
+ 11918 550
= 17 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12019 12025
imp 12026 89
imp 12027 89
imp 12015 12028
imp 12029 89
imp 12030 89
imp 12003 12031
imp 12032 89
imp 12033 89
imp 1972 12034
imp 12035 89
imp 12036 89
imp 1960 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
+ 8631 8837
= 1973 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 11997
all 12057
all 12058
all 12059
all 12060
all 12061
* 10631 127
s 12063
= 2476 12064
imp 12065 89
all 12066
imp 12067 89
* 1 12064
+ 12069 602
= 142 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12068 12075
imp 12076 89
* 10631 5
s 12078
= 2494 12079
imp 12080 89
all 12081
imp 12082 89
* 1 12079
+ 12084 550
= 17 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 12083 12090
imp 12091 89
imp 12092 89
imp 12077 12093
imp 12094 89
imp 12095 89
imp 12062 12096
imp 12097 89
imp 12098 89
imp 1972 12099
imp 12100 89
imp 12101 89
imp 1960 12102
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
imp 12113 89
all 12114
imp 12115 89
= 1973 8837
imp 12117 89
all 12118
imp 12119 89
imp 12120 11997
all 12121
all 12122
all 12123
all 12124
all 12125
s 3233
* 12127 127
s 12128
= 2575 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 392
= 142 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
* 12127 5
s 12143
= 1973 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 255
= 17 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
imp 12157 89
imp 12142 12158
imp 12159 89
imp 12160 89
imp 12126 12161
imp 12162 89
imp 12163 89
imp 1972 12164
imp 12165 89
imp 12166 89
imp 1960 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 2769
imp 12116 12182
imp 12051 12183
all 12184
all 12185
all 12186
spec 12187 127 4256
spec 11955 17 12188
spec 11766 255 12189
spec 11596 142 12190
mp 11424 12191 4256
imp 11490 10742
imp 12193 89
imp 12194 89
imp 10710 12195
imp 12196 89
imp 12197 89
imp 1972 12198
imp 12199 89
imp 12200 89
imp 1960 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
= 2248 10530
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
= 2258 10538
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12222 12230
imp 12231 89
imp 10399 89
imp 2643 12233
imp 12234 89
imp 2044 89
imp 10403 12236
imp 12237 89
* 2053 255
+ 2974 12239
+ 12240 2057
= 12241 10772
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
+ 392 2052
+ 12249 2057
= 12250 2071
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 12248 12258
imp 12259 89
* 2053 127
+ 2068 12261
+ 12262 2057
= 12263 10772
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
+ 142 2899
+ 12271 2057
= 12272 2071
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 12270 12280
imp 12281 89
imp 961 89
imp 3746 12283
imp 12284 89
imp 12282 12285
imp 12260 12286
imp 12238 12287
imp 12235 12288
= 2575 2056
imp 12290 89
all 12291
imp 12292 89
imp 4719 89
imp 12293 12294
imp 12295 89
+ 2962 2161
= 12297 2164
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
+ 2975 2161
= 12305 2173
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12304 12313
imp 12314 89
imp 2183 3749
imp 12315 12316
imp 10938 12317
imp 12296 12318
all 12319
= 2494 2160
imp 12321 89
all 12322
imp 12323 89
= 2575 2160
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12324 12329
imp 12330 89
imp 2425 11076
imp 12332 89
* 2053 550
+ 3179 12334
+ 12335 4178
= 12336 4181
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
+ 602 2960
+ 12344 4178
= 12345 4190
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 12343 12353
imp 12354 89
+ 2974 2054
+ 12356 4178
= 12357 4181
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
+ 392 2068
+ 12365 4178
= 12366 4190
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 12364 12374
imp 12375 89
= 392 142
= 255 17
imp 12378 89
imp 12377 12379
imp 12380 89
imp 12376 12381
imp 12355 12382
imp 12333 12383
imp 12331 12384
all 12385
all 12386
= 2476 2426
imp 12388 89
all 12389
imp 12390 89
= 2494 2426
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12391 12396
imp 12397 89
= 254 2426
imp 12399 89
all 12400
imp 12401 89
= 416 2426
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12402 12407
imp 12408 89
+ 3169 2439
= 12410 2442
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
+ 3180 2439
= 12418 2451
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12417 12426
imp 12427 89
= 550 127
= 392 17
imp 12430 89
imp 12429 12431
imp 12432 89
imp 2461 12433
imp 12428 12434
imp 12409 12435
imp 12398 12436
all 12437
all 12438
all 12439
= 9426 2438
imp 12441 89
all 12442
imp 12443 89
imp 8553 89
imp 12444 12445
imp 12446 89
= 254 2438
imp 12448 89
all 12449
imp 12450 89
= 416 2438
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12451 12456
imp 12457 89
* 371 1974
+ 12459 2961
+ 12460 3444
= 12461 3447
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
+ 1974 2974
+ 12469 3444
= 12470 3456
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12468 12478
imp 12479 89
= 602 127
imp 12481 3747
imp 12482 89
imp 3466 12483
imp 12480 12484
imp 12458 12485
imp 12447 12486
all 12487
all 12488
all 12489
all 12490
= 2575 3302
imp 12492 89
all 12493
imp 12494 89
imp 8758 89
imp 12495 12496
imp 12497 89
= 254 3302
imp 12499 89
all 12500
imp 12501 89
= 416 3302
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12502 12507
imp 12508 89
+ 2962 4636
= 12510 4639
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
+ 2975 4636
= 12518 4648
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12517 12526
imp 12527 89
imp 4658 3749
imp 12528 12529
imp 12509 12530
imp 12498 12531
all 12532
all 12533
all 12534
all 12535
all 12536
spec 3759 1974 4256
spec 12537 127 12538
spec 12491 17 12539
spec 12440 5 12540
spec 12387 1 12541
spec 12320 550 12542
spec 12289 392 12543
= 372 2235
imp 12545 89
all 12546
imp 12547 89
= 372 2040
imp 12549 89
all 12550
imp 12551 89
= 1973 11319
imp 12553 89
all 12554
imp 12555 89
+ 11324 255
= 17 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12556 12562
imp 12563 89
imp 12564 89
imp 11442 12565
imp 12566 89
imp 12567 89
imp 11430 12568
imp 12569 89
imp 12570 89
imp 1972 12571
imp 12572 89
imp 12573 89
imp 1960 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 2643 2049
imp 12589 89
imp 12588 12590
imp 12552 12591
= 372 2056
imp 12593 89
all 12594
imp 12595 89
= 2575 11538
imp 12597 89
all 12598
imp 12599 89
+ 11543 392
= 142 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12600 12606
imp 12607 89
imp 12608 11567
imp 12609 89
imp 12610 89
imp 11602 12611
imp 12612 89
imp 12613 89
imp 1972 12614
imp 12615 89
imp 12616 89
imp 1960 12617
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
imp 12628 89
all 12629
imp 12630 89
imp 12631 2159
imp 12596 12632
all 12633
= 372 2160
imp 12635 89
all 12636
imp 12637 89
imp 2643 11041
all 12639
all 12640
all 12641
all 12642
all 12643
imp 12644 2683
imp 12645 89
imp 12646 89
imp 1972 12647
imp 12648 89
imp 12649 89
imp 1960 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 4177
imp 12638 12665
all 12666
all 12667
spec 3423 1974 4256
spec 12668 602 12669
spec 12634 127 12670
spec 12592 17 12671
mp 12548 12672 4256
mp 11424 12673 4256
mp 10316 12544 12674
= 2494 10713
imp 12676 89
all 12677
imp 12678 89
+ 10718 550
= 142 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12679 12685
imp 12686 89
imp 12687 10742
imp 12688 89
imp 12689 89
imp 10710 12690
imp 12691 89
imp 12692 89
imp 1972 12693
imp 12694 89
imp 12695 89
imp 1960 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 10403 2049
imp 12711 89
imp 12710 12712
imp 12552 12713
imp 10927 2159
imp 12596 12715
all 12716
+ 602 1785
spec 12668 12718 12669
spec 12717 5 12719
spec 12714 1 12720
mp 12548 12721 4256
mp 10518 12722 4256
mp 2246 12675 12723
mp 12232 12724 4256
mp 10548 12725 4256
mp 962 4256 4256
intro 12727
intro 12728
mp 964 12726 12729
intro 12730
dne 12731
subst 697 17 1 12732 7176
= 1973 10713
imp 12734 89
all 12735
imp 12736 89
+ 10718 255
= 142 12738
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 12737 12743
imp 12744 89
= 2575 10728
imp 12746 89
all 12747
imp 12748 89
+ 10733 392
= 17 12750
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 12749 12755
imp 12756 89
imp 12757 89
imp 12745 12758
imp 12759 89
imp 12760 89
imp 10710 12761
imp 12762 89
imp 12763 89
imp 1972 12764
imp 12765 89
imp 12766 89
imp 1960 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
= 1 142
mp 961 4256 4256
intro 12783
intro 12784
mp 964 12726 12785
intro 12786
dne 12787
refl 127
law 12789
subst 12782 127 5 12788 12790
subst 12781 5 127 12791 4256
subst 12215 1 17 12733 12792
mp 11404 12192 12793
mp 11356 12794 4256
intro 12795
mp 10548 4256 4256
intro 12797
intro 12798
mp 10550 4256 12799
intro 12800
dne 12801
mp 10548 12796 12802
intro 12803
mp 10529 4256 4256
intro 12805
intro 12806
mp 10550 4256 12807
intro 12808
dne 12809
mp 10529 12804 12810
intro 12811
mp 10551 4256 4256
intro 12813
intro 12814
mp 10553 4256 12815
intro 12816
dne 12817
mp 10551 12812 12818
intro 12819
mp 10518 4256 4256
intro 12821
intro 12822
mp 10553 4256 12823
intro 12824
dne 12825
mp 10518 12820 12826
intro 12827
mp 10554 12828 4256
mp 11292 4256 12829
intro 12830
gen 12831
mp 10556 4256 12832
intro 12833
dne 12834
mp 11288 4256 12835
intro 12836
gen 12837
mp 10559 11285 12838
intro 12839
dne 12840
intro 12841
mp 10069 4256 4256
intro 12843
intro 12844
mp 10071 4256 12845
intro 12846
dne 12847
mp 10069 12842 12848
intro 12849
mp 10048 4256 4256
intro 12851
intro 12852
mp 10071 4256 12853
intro 12854
dne 12855
mp 10048 12850 12856
intro 12857
mp 10072 4256 4256
intro 12859
intro 12860
mp 10074 4256 12861
intro 12862
dne 12863
mp 10072 12858 12864
intro 12865
mp 10037 4256 4256
intro 12867
intro 12868
mp 10074 4256 12869
intro 12870
dne 12871
mp 10037 12866 12872
intro 12873
mp 10075 12874 4256
mp 10451 4256 12875
intro 12876
gen 12877
mp 10077 4256 12878
intro 12879
dne 12880
mp 10450 4256 12881
intro 12882
gen 12883
mp 10080 10447 12884
intro 12885
dne 12886
intro 12887
intro 12888
intro 12889
gen 12890
gen 12891
gen 12892
gen 12893
intro 12894
gen 12895
mp 9288 10011 12896
intro 12897
gen 12898
gen 12899
mp 3867 9159 12900
intro 12901
+ 550 2963
= 12903 2966
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
* 1785 5
+ 602 12911
* 1785 1
+ 17 12913
= 12912 12914
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
= 2494 602
imp 12922 89
all 12923
imp 12924 89
= 7 602
imp 12926 89
all 12927
imp 12928 89
= 392 1
imp 12929 12930
imp 12925 12931
imp 12921 12932
+ 127 3374
= 12934 3389
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
= 7 1785
imp 12942 89
all 12943
imp 12944 89
imp 12945 119
imp 4786 12946
imp 12941 12947
all 12948
spec 1268 392 4256
spec 12949 255 12950
spec 12933 127 12951
+ 12334 12239
s 2053
s 12954
s 12955
* 12956 392
* 12956 142
+ 12957 12958
+ 12953 12959
+ 12960 550
+ 12961 2963
+ 12960 255
+ 12963 2965
= 12962 12964
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
+ 17 602
+ 12972 12911
+ 17 392
+ 12974 12913
= 12973 12975
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
+ 392 12913
= 12912 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12982 12990
+ 12239 12261
* 12956 17
+ 12958 12993
+ 12992 12994
+ 17 1785
+ 12996 3374
+ 1204 3376
= 12997 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
+ 1785 3374
= 13006 3377
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13005 13013
all 13014
+ 1202 2324
+ 1204 2326
= 13016 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
+ 142 2324
= 13025 2327
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13024 13032
all 13033
all 13034
spec 1216 392 4256
spec 13035 255 13036
spec 13015 127 13037
spec 12991 12995 13038
+ 3168 2961
* 12956 550
* 12956 255
+ 13041 13042
+ 13040 13043
+ 13044 602
+ 13045 12911
= 13046 12914
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
* 371 2901
* 2053 2069
+ 13054 13055
+ 12995 127
* 371 12262
* 2053 12249
+ 13058 13059
= 13060 1
+ 255 255
+ 255 13062
+ 142 13063
+ 142 13064
+ 142 13065
+ 142 13066
+ 142 13067
+ 142 13068
+ 127 13069
+ 127 13070
+ 127 13071
+ 127 13072
+ 17 13073
+ 17 13074
+ 17 13075
+ 17 13076
+ 17 13077
+ 17 13078
+ 2961 2054
* 12956 127
+ 13042 13081
+ 13080 13082
+ 13083 142
= 1 13084
= 13084 1
+ 17 13072
+ 17 13087
+ 17 13088
+ 17 13089
+ 17 13090
+ 17 13091
+ 13092 127
+ 392 392
+ 392 13094
+ 255 13095
+ 255 13096
+ 255 13097
+ 255 13098
+ 255 13099
+ 255 13100
+ 142 13101
+ 142 13102
+ 142 13103
+ 127 13104
+ 127 13105
+ 127 13106
+ 127 13107
+ 127 13108
+ 127 13109
+ 13110 142
= 13111 1
+ 13091 127
+ 17 13113
+ 13109 142
+ 127 13115
= 13116 128
= 13115 1
+ 13090 127
+ 17 13119
+ 13108 142
+ 127 13121
= 13122 128
= 13121 1
+ 13089 127
+ 17 13125
+ 13107 142
+ 127 13127
= 13128 128
= 13127 1
+ 13088 127
+ 17 13131
+ 13106 142
+ 127 13133
= 13134 128
= 13133 1
+ 13087 127
+ 17 13137
+ 13105 142
+ 127 13139
= 13140 128
= 13139 1
+ 13072 127
+ 17 13143
+ 13104 142
+ 127 13145
= 13146 128
= 13145 1
+ 13071 127
+ 127 13149
+ 13103 142
+ 142 13151
= 13152 143
= 13151 1
+ 13070 127
+ 127 13155
+ 13102 142
+ 142 13157
= 13158 143
= 13157 1
+ 13069 127
+ 127 13161
+ 13101 142
+ 142 13163
= 13164 143
= 13163 1
+ 127 13068
+ 142 13167
+ 255 143
+ 142 5199
= 13169 13170
spec 6590 127 6591
spec 13171 13068 13172
+ 13068 127
+ 142 13174
+ 13100 142
+ 255 13176
= 13177 5199
= 13176 1
+ 127 13067
+ 142 13180
spec 13171 13067 13172
+ 13067 127
+ 142 13183
+ 13099 142
+ 255 13185
= 13186 5199
= 13185 1
+ 127 13066
+ 142 13189
spec 13171 13066 13172
+ 13066 127
+ 142 13192
+ 13098 142
+ 255 13194
= 13195 5199
= 13194 1
+ 127 13065
+ 142 13198
spec 13171 13065 13172
+ 13065 127
+ 142 13201
+ 13097 142
+ 255 13203
= 13204 5199
= 13203 1
+ 127 13064
+ 142 13207
spec 13171 13064 13172
+ 13064 127
+ 142 13210
+ 13096 142
+ 255 13212
= 13213 5199
= 13212 1
+ 127 13063
+ 142 13216
spec 13171 13063 13172
+ 13063 127
+ 142 13219
+ 13095 142
+ 255 13221
= 13222 5199
= 13221 1
+ 127 13062
+ 255 13225
+ 392 143
+ 142 6587
= 13227 13228
+ 550 8
+ 5 9039
= 13230 13231
all 13232
spec 34 255 4256
spec 13233 127 13234
spec 13229 13062 13235
+ 13062 127
+ 255 13237
+ 13094 142
+ 392 13239
= 13240 6587
= 13239 1
+ 255 6624
spec 13229 255 13235
+ 255 3077
+ 392 4017
= 13246 6587
+ 1 392
= 6587 13248
spec 15 255 4256
spec 13249 127 13250
refl 13245
law 13252
subst 13247 3077 6624 13251 13253
+ 13094 1
+ 392 6587
= 13255 13256
+ 550 5
+ 13258 1
= 13259 13230
all 13260
spec 23 255 4256
spec 13261 255 13262
spec 13257 127 13263
subst 13242 13245 13243 13254 13264
subst 13242 13243 13225 13244 13265
refl 13238
law 13267
subst 13241 13237 13225 13266 13268
+ 13095 1
+ 392 13255
= 13270 13271
spec 13261 13062 13262
spec 13272 127 13273
subst 13224 13238 13226 13269 13274
subst 13224 13226 13216 13236 13275
refl 13220
law 13277
subst 13223 13219 13216 13276 13278
+ 13096 1
+ 255 13270
= 13280 13281
+ 392 5
+ 13283 1
= 13284 6586
all 13285
spec 23 142 4256
spec 13286 13063 13287
spec 13282 127 13288
subst 13215 13220 13217 13279 13289
subst 13215 13217 13207 13218 13290
refl 13211
law 13292
subst 13214 13210 13207 13291 13293
+ 13097 1
+ 255 13280
= 13295 13296
spec 13286 13064 13287
spec 13297 127 13298
subst 13206 13211 13208 13294 13299
subst 13206 13208 13198 13209 13300
refl 13202
law 13302
subst 13205 13201 13198 13301 13303
+ 13098 1
+ 255 13295
= 13305 13306
spec 13286 13065 13287
spec 13307 127 13308
subst 13197 13202 13199 13304 13309
subst 13197 13199 13189 13200 13310
refl 13193
law 13312
subst 13196 13192 13189 13311 13313
+ 13099 1
+ 255 13305
= 13315 13316
spec 13286 13066 13287
spec 13317 127 13318
subst 13188 13193 13190 13314 13319
subst 13188 13190 13180 13191 13320
refl 13184
law 13322
subst 13187 13183 13180 13321 13323
+ 13100 1
+ 255 13315
= 13325 13326
spec 13286 13067 13287
spec 13327 127 13328
subst 13179 13184 13181 13324 13329
subst 13179 13181 13167 13182 13330
refl 13175
law 13332
subst 13178 13174 13167 13331 13333
+ 13101 1
+ 255 13325
= 13335 13336
spec 13286 13068 13287
spec 13337 127 13338
subst 13166 13175 13168 13334 13339
subst 13166 13168 13070 13173 13340
refl 13162
law 13342
subst 13165 13161 13070 13341 13343
+ 13102 1
+ 142 13335
= 13345 13346
+ 1627 1
+ 255 8
= 13348 13349
all 13350
spec 23 127 4256
spec 13351 13069 13352
spec 13347 127 13353
subst 13160 13162 13071 13344 13354
refl 13156
law 13356
subst 13159 13155 13071 13355 13357
+ 13103 1
+ 142 13345
= 13359 13360
spec 13351 13070 13352
spec 13361 127 13362
subst 13154 13156 13072 13358 13363
refl 13150
law 13365
subst 13153 13149 13072 13364 13366
+ 13104 1
+ 142 13359
= 13368 13369
spec 13351 13071 13352
spec 13370 127 13371
subst 13148 13150 13073 13367 13372
refl 13144
law 13374
subst 13147 13143 13073 13373 13375
+ 13105 1
+ 127 13368
= 13377 13378
spec 6654 13072 6655
spec 13379 127 13380
subst 13142 13144 13074 13376 13381
refl 13138
law 13383
subst 13141 13137 13074 13382 13384
+ 13106 1
+ 127 13377
= 13386 13387
spec 6654 13087 6655
spec 13388 127 13389
subst 13136 13138 13075 13385 13390
refl 13132
law 13392
subst 13135 13131 13075 13391 13393
+ 13107 1
+ 127 13386
= 13395 13396
spec 6654 13088 6655
spec 13397 127 13398
subst 13130 13132 13076 13394 13399
refl 13126
law 13401
subst 13129 13125 13076 13400 13402
+ 13108 1
+ 127 13395
= 13404 13405
spec 6654 13089 6655
spec 13406 127 13407
subst 13124 13126 13077 13403 13408
refl 13120
law 13410
subst 13123 13119 13077 13409 13411
+ 13109 1
+ 127 13404
= 13413 13414
spec 6654 13090 6655
spec 13415 127 13416
subst 13118 13120 13078 13412 13417
refl 13114
law 13419
subst 13117 13113 13078 13418 13420
+ 13110 1
+ 127 13413
= 13422 13423
spec 6654 13091 6655
spec 13424 127 13425
subst 13112 13114 13079 13421 13426
+ 1 142
= 13084 13428
= 13083 1
+ 127 13216
+ 127 13431
+ 142 142
+ 142 13433
+ 142 13434
+ 142 13435
+ 142 13436
+ 17 13437
+ 17 13438
+ 17 13439
+ 17 13440
+ 17 13441
+ 17 13442
+ 13432 13443
+ 142 13095
+ 142 13445
+ 142 13446
+ 255 13063
+ 255 13448
+ 255 13449
+ 127 13450
+ 127 13451
+ 127 13452
+ 127 13453
+ 127 13454
+ 127 13455
+ 13447 13456
= 13457 1
+ 17 13071
+ 17 13459
+ 17 13460
+ 17 13461
+ 17 13462
+ 17 13463
+ 127 13464
+ 127 13103
+ 127 13466
+ 127 13467
+ 127 13468
+ 127 13469
+ 127 13470
+ 142 13471
= 13472 1
+ 127 13463
+ 17 13474
+ 142 13470
+ 127 13476
= 13477 128
= 13476 1
+ 127 13462
+ 17 13480
+ 142 13469
+ 127 13482
= 13483 128
= 13482 1
+ 127 13461
+ 17 13486
+ 142 13468
+ 127 13488
= 13489 128
= 13488 1
+ 127 13460
+ 17 13492
+ 142 13467
+ 127 13494
= 13495 128
= 13494 1
+ 127 13459
+ 17 13498
+ 142 13466
+ 127 13500
= 13501 128
+ 142 128
+ 127 143
= 13503 13504
+ 5 5199
= 13349 13506
all 13507
spec 34 127 4256
spec 13508 17 13509
spec 13505 13071 13510
refl 13499
law 13512
subst 13502 13498 13087 13511 13513
spec 13505 13459 13510
subst 13497 13499 13088 13514 13515
refl 13493
law 13517
subst 13496 13492 13088 13516 13518
spec 13505 13460 13510
subst 13491 13493 13089 13519 13520
refl 13487
law 13522
subst 13490 13486 13089 13521 13523
spec 13505 13461 13510
subst 13485 13487 13090 13524 13525
refl 13481
law 13527
subst 13484 13480 13090 13526 13528
spec 13505 13462 13510
subst 13479 13481 13091 13529 13530
refl 13475
law 13532
subst 13478 13474 13091 13531 13533
spec 13505 13463 13510
subst 13473 13475 13092 13534 13535
+ 13431 13443
+ 127 13537
+ 13446 13456
+ 142 13539
= 13540 143
= 13539 1
+ 17 13070
+ 17 13543
+ 17 13544
+ 17 13545
+ 17 13546
+ 17 13547
+ 127 13548
+ 127 13102
+ 127 13550
+ 127 13551
+ 127 13552
+ 127 13553
+ 127 13554
+ 142 13555
= 13556 1
+ 127 13547
+ 17 13558
+ 142 13554
+ 127 13560
= 13561 128
= 13560 1
+ 127 13546
+ 17 13564
+ 142 13553
+ 127 13566
= 13567 128
= 13566 1
+ 127 13545
+ 17 13570
+ 142 13552
+ 127 13572
= 13573 128
= 13572 1
+ 127 13544
+ 17 13576
+ 142 13551
+ 127 13578
= 13579 128
= 13578 1
+ 127 13543
+ 17 13582
+ 142 13550
+ 127 13584
= 13585 128
spec 13505 13070 13510
refl 13583
law 13588
subst 13586 13582 13459 13587 13589
spec 13505 13543 13510
subst 13581 13583 13460 13590 13591
refl 13577
law 13593
subst 13580 13576 13460 13592 13594
spec 13505 13544 13510
subst 13575 13577 13461 13595 13596
refl 13571
law 13598
subst 13574 13570 13461 13597 13599
spec 13505 13545 13510
subst 13569 13571 13462 13600 13601
refl 13565
law 13603
subst 13568 13564 13462 13602 13604
spec 13505 13546 13510
subst 13563 13565 13463 13605 13606
refl 13559
law 13608
subst 13562 13558 13463 13607 13609
spec 13505 13547 13510
subst 13557 13559 13464 13610 13611
+ 13216 13443
+ 127 13613
+ 13445 13456
+ 142 13615
= 13616 143
= 13615 1
+ 17 13069
+ 17 13619
+ 17 13620
+ 17 13621
+ 17 13622
+ 17 13623
+ 127 13624
+ 127 13101
+ 127 13626
+ 127 13627
+ 127 13628
+ 127 13629
+ 127 13630
+ 142 13631
= 13632 1
+ 127 13623
+ 17 13634
+ 142 13630
+ 127 13636
= 13637 128
= 13636 1
+ 127 13622
+ 17 13640
+ 142 13629
+ 127 13642
= 13643 128
= 13642 1
+ 127 13621
+ 17 13646
+ 142 13628
+ 127 13648
= 13649 128
= 13648 1
+ 127 13620
+ 17 13652
+ 142 13627
+ 127 13654
= 13655 128
= 13654 1
+ 127 13619
+ 17 13658
+ 142 13626
+ 127 13660
= 13661 128
spec 13505 13069 13510
refl 13659
law 13664
subst 13662 13658 13543 13663 13665
spec 13505 13619 13510
subst 13657 13659 13544 13666 13667
refl 13653
law 13669
subst 13656 13652 13544 13668 13670
spec 13505 13620 13510
subst 13651 13653 13545 13671 13672
refl 13647
law 13674
subst 13650 13646 13545 13673 13675
spec 13505 13621 13510
subst 13645 13647 13546 13676 13677
refl 13641
law 13679
subst 13644 13640 13546 13678 13680
spec 13505 13622 13510
subst 13639 13641 13547 13681 13682
refl 13635
law 13684
subst 13638 13634 13547 13683 13685
spec 13505 13623 13510
subst 13633 13635 13548 13686 13687
+ 13063 13443
+ 127 13689
+ 13095 13456
+ 142 13691
= 13692 143
= 13691 1
+ 142 13062
+ 142 13695
+ 142 13696
+ 142 13697
+ 142 13698
+ 142 13699
+ 17 13700
+ 17 13701
+ 17 13702
+ 17 13703
+ 17 13704
+ 17 13705
+ 255 13706
+ 255 13094
+ 255 13708
+ 255 13709
+ 255 13710
+ 255 13711
+ 255 13712
+ 127 13713
+ 127 13714
+ 127 13715
+ 127 13716
+ 127 13717
+ 127 13718
+ 392 13719
= 13720 1
+ 255 13705
+ 17 13722
+ 392 13718
+ 127 13724
= 13725 128
= 13724 1
+ 255 13704
+ 17 13728
+ 392 13717
+ 127 13730
= 13731 128
= 13730 1
+ 255 13703
+ 17 13734
+ 392 13716
+ 127 13736
= 13737 128
= 13736 1
+ 255 13702
+ 17 13740
+ 392 13715
+ 127 13742
= 13743 128
= 13742 1
+ 255 13701
+ 17 13746
+ 392 13714
+ 127 13748
= 13749 128
= 13748 1
+ 255 13700
+ 17 13752
+ 392 13713
+ 127 13754
= 13755 128
= 13754 1
+ 255 13699
+ 142 13758
+ 392 13712
+ 255 13760
= 13761 5199
= 13760 1
+ 255 13698
+ 142 13764
+ 392 13711
+ 255 13766
= 13767 5199
= 13766 1
+ 255 13697
+ 142 13770
+ 392 13710
+ 255 13772
= 13773 5199
= 13772 1
+ 255 13696
+ 142 13776
+ 392 13709
+ 255 13778
= 13779 5199
= 13778 1
+ 255 13695
+ 142 13782
+ 392 13708
+ 255 13784
= 13785 5199
+ 392 5199
+ 255 6587
= 13787 13788
spec 13233 142 13234
spec 13789 13062 13790
refl 13783
law 13792
subst 13786 13782 13064 13791 13793
spec 13789 13695 13790
subst 13781 13783 13065 13794 13795
refl 13777
law 13797
subst 13780 13776 13065 13796 13798
spec 13789 13696 13790
subst 13775 13777 13066 13799 13800
refl 13771
law 13802
subst 13774 13770 13066 13801 13803
spec 13789 13697 13790
subst 13769 13771 13067 13804 13805
refl 13765
law 13807
subst 13768 13764 13067 13806 13808
spec 13789 13698 13790
subst 13763 13765 13068 13809 13810
refl 13759
law 13812
subst 13762 13758 13068 13811 13813
spec 13789 13699 13790
subst 13757 13759 13069 13814 13815
refl 13753
law 13817
subst 13756 13752 13069 13816 13818
+ 392 128
+ 127 6587
= 13820 13821
spec 13233 17 13234
spec 13822 13700 13823
subst 13751 13753 13619 13819 13824
refl 13747
law 13826
subst 13750 13746 13619 13825 13827
spec 13822 13701 13823
subst 13745 13747 13620 13828 13829
refl 13741
law 13831
subst 13744 13740 13620 13830 13832
spec 13822 13702 13823
subst 13739 13741 13621 13833 13834
refl 13735
law 13836
subst 13738 13734 13621 13835 13837
spec 13822 13703 13823
subst 13733 13735 13622 13838 13839
refl 13729
law 13841
subst 13732 13728 13622 13840 13842
spec 13822 13704 13823
subst 13727 13729 13623 13843 13844
refl 13723
law 13846
subst 13726 13722 13623 13845 13847
spec 13822 13705 13823
subst 13721 13723 13624 13848 13849
+ 13062 13443
+ 255 13851
+ 13094 13456
+ 392 13853
= 13854 6587
= 13853 1
+ 142 255
+ 142 13857
+ 142 13858
+ 142 13859
+ 142 13860
+ 142 13861
+ 17 13862
+ 17 13863
+ 17 13864
+ 17 13865
+ 17 13866
+ 17 13867
+ 255 13868
+ 255 392
+ 255 13870
+ 255 13871
+ 255 13872
+ 255 13873
+ 255 13874
+ 127 13875
+ 127 13876
+ 127 13877
+ 127 13878
+ 127 13879
+ 127 13880
+ 392 13881
= 13882 1
+ 255 13867
+ 17 13884
+ 392 13880
+ 127 13886
= 13887 128
= 13886 1
+ 255 13866
+ 17 13890
+ 392 13879
+ 127 13892
= 13893 128
= 13892 1
+ 255 13865
+ 17 13896
+ 392 13878
+ 127 13898
= 13899 128
= 13898 1
+ 255 13864
+ 17 13902
+ 392 13877
+ 127 13904
= 13905 128
= 13904 1
+ 255 13863
+ 17 13908
+ 392 13876
+ 127 13910
= 13911 128
= 13910 1
+ 255 13862
+ 17 13914
+ 392 13875
+ 127 13916
= 13917 128
= 13916 1
+ 255 13861
+ 142 13920
+ 392 13874
+ 255 13922
= 13923 5199
= 13922 1
+ 255 13860
+ 142 13926
+ 392 13873
+ 255 13928
= 13929 5199
= 13928 1
+ 255 13859
+ 142 13932
+ 392 13872
+ 255 13934
= 13935 5199
= 13934 1
+ 255 13858
+ 142 13938
+ 392 13871
+ 255 13940
= 13941 5199
= 13940 1
+ 255 13857
+ 142 13944
+ 392 13870
+ 255 13946
= 13947 5199
spec 13789 255 13790
refl 13945
law 13950
subst 13948 13944 13695 13949 13951
spec 13789 13857 13790
subst 13943 13945 13696 13952 13953
refl 13939
law 13955
subst 13942 13938 13696 13954 13956
spec 13789 13858 13790
subst 13937 13939 13697 13957 13958
refl 13933
law 13960
subst 13936 13932 13697 13959 13961
spec 13789 13859 13790
subst 13931 13933 13698 13962 13963
refl 13927
law 13965
subst 13930 13926 13698 13964 13966
spec 13789 13860 13790
subst 13925 13927 13699 13967 13968
refl 13921
law 13970
subst 13924 13920 13699 13969 13971
spec 13789 13861 13790
subst 13919 13921 13700 13972 13973
refl 13915
law 13975
subst 13918 13914 13700 13974 13976
spec 13822 13862 13823
subst 13913 13915 13701 13977 13978
refl 13909
law 13980
subst 13912 13908 13701 13979 13981
spec 13822 13863 13823
subst 13907 13909 13702 13982 13983
refl 13903
law 13985
subst 13906 13902 13702 13984 13986
spec 13822 13864 13823
subst 13901 13903 13703 13987 13988
refl 13897
law 13990
subst 13900 13896 13703 13989 13991
spec 13822 13865 13823
subst 13895 13897 13704 13992 13993
refl 13891
law 13995
subst 13894 13890 13704 13994 13996
spec 13822 13866 13823
subst 13889 13891 13705 13997 13998
refl 13885
law 14000
subst 13888 13884 13705 13999 14001
spec 13822 13867 13823
subst 13883 13885 13706 14002 14003
+ 255 13443
+ 255 14005
+ 392 13456
+ 392 14007
= 14008 6587
= 14007 1
+ 255 13442
+ 17 14011
+ 392 13455
+ 127 14013
= 14014 128
= 14013 1
+ 255 13441
+ 17 14017
+ 392 13454
+ 127 14019
= 14020 128
= 14019 1
+ 255 13440
+ 17 14023
+ 392 13453
+ 127 14025
= 14026 128
= 14025 1
+ 255 13439
+ 17 14029
+ 392 13452
+ 127 14031
= 14032 128
= 14031 1
+ 255 13438
+ 17 14035
+ 392 13451
+ 127 14037
= 14038 128
= 14037 1
+ 255 13437
+ 17 14041
+ 392 13450
+ 127 14043
= 14044 128
= 14043 1
+ 255 13436
+ 142 14047
+ 392 13449
+ 255 14049
= 14050 5199
= 14049 1
+ 255 13435
+ 142 14053
+ 392 13448
+ 255 14055
= 14056 5199
= 14055 1
+ 255 13434
+ 142 14059
+ 392 13063
+ 255 14061
= 14062 5199
= 14061 1
+ 255 13433
+ 142 14065
+ 392 13062
+ 255 14067
= 14068 5199
= 14067 1
+ 255 142
+ 142 14071
+ 392 255
+ 255 14073
= 14074 5199
spec 13249 142 13250
refl 14072
law 14077
subst 14075 14071 13857 14076 14078
spec 13789 142 13790
subst 14070 14072 13858 14079 14080
refl 14066
law 14082
subst 14069 14065 13858 14081 14083
spec 13789 13433 13790
subst 14064 14066 13859 14084 14085
refl 14060
law 14087
subst 14063 14059 13859 14086 14088
spec 13789 13434 13790
subst 14058 14060 13860 14089 14090
refl 14054
law 14092
subst 14057 14053 13860 14091 14093
spec 13789 13435 13790
subst 14052 14054 13861 14094 14095
refl 14048
law 14097
subst 14051 14047 13861 14096 14098
spec 13789 13436 13790
subst 14046 14048 13862 14099 14100
refl 14042
law 14102
subst 14045 14041 13862 14101 14103
spec 13822 13437 13823
subst 14040 14042 13863 14104 14105
refl 14036
law 14107
subst 14039 14035 13863 14106 14108
spec 13822 13438 13823
subst 14034 14036 13864 14109 14110
refl 14030
law 14112
subst 14033 14029 13864 14111 14113
spec 13822 13439 13823
subst 14028 14030 13865 14114 14115
refl 14024
law 14117
subst 14027 14023 13865 14116 14118
spec 13822 13440 13823
subst 14022 14024 13866 14119 14120
refl 14018
law 14122
subst 14021 14017 13866 14121 14123
spec 13822 13441 13823
subst 14016 14018 13867 14124 14125
refl 14012
law 14127
subst 14015 14011 13867 14126 14128
spec 13822 13442 13823
subst 14010 14012 13868 14129 14130
refl 14006
law 14132
subst 14009 14005 13868 14131 14133
spec 13257 13443 13263
subst 13856 14006 13869 14134 14135
subst 13856 13869 13706 14004 14136
refl 13852
law 14138
subst 13855 13851 13706 14137 14139
spec 13272 13443 13273
subst 13694 13852 13707 14140 14141
subst 13694 13707 13624 13850 14142
refl 13690
law 14144
subst 13693 13689 13624 14143 14145
+ 13445 1
+ 142 13270
= 14147 14148
spec 13351 13063 13352
spec 14149 13443 14150
subst 13618 13690 13625 14146 14151
subst 13618 13625 13548 13688 14152
refl 13614
law 14154
subst 13617 13613 13548 14153 14155
+ 13446 1
+ 142 14147
= 14157 14158
spec 13351 13216 13352
spec 14159 13443 14160
subst 13542 13614 13549 14156 14161
subst 13542 13549 13464 13612 14162
refl 13538
law 14164
subst 13541 13537 13464 14163 14165
+ 13447 1
+ 142 14157
= 14167 14168
spec 13351 13431 13352
spec 14169 13443 14170
subst 13458 13538 13465 14166 14171
subst 13458 13465 13092 13536 14172
+ 13432 12994
+ 13447 13082
= 14175 14167
= 13082 1
+ 17 17
+ 17 14178
+ 17 14179
+ 17 14180
+ 17 14181
+ 13437 14182
+ 127 127
+ 127 14184
+ 127 14185
+ 127 14186
+ 127 14187
+ 13450 14188
= 14189 1
+ 17 13436
+ 17 14191
+ 17 14192
+ 17 14193
+ 17 14194
+ 17 14195
+ 142 14196
+ 127 13449
+ 127 14198
+ 127 14199
+ 127 14200
+ 127 14201
+ 127 14202
+ 255 14203
= 14204 1
+ 142 14195
+ 17 14206
+ 255 14202
+ 127 14208
= 14209 128
= 14208 1
+ 142 14194
+ 17 14212
+ 255 14201
+ 127 14214
= 14215 128
= 14214 1
+ 142 14193
+ 17 14218
+ 255 14200
+ 127 14220
= 14221 128
= 14220 1
+ 142 14192
+ 17 14224
+ 255 14199
+ 127 14226
= 14227 128
= 14226 1
+ 142 14191
+ 17 14230
+ 255 14198
+ 127 14232
= 14233 128
+ 255 128
= 14235 6649
spec 6590 17 6591
spec 14236 13436 14237
refl 14231
law 14239
subst 14234 14230 13438 14238 14240
spec 14236 14191 14237
subst 14229 14231 13439 14241 14242
refl 14225
law 14244
subst 14228 14224 13439 14243 14245
spec 14236 14192 14237
subst 14223 14225 13440 14246 14247
refl 14219
law 14249
subst 14222 14218 13440 14248 14250
spec 14236 14193 14237
subst 14217 14219 13441 14251 14252
refl 14213
law 14254
subst 14216 14212 13441 14253 14255
spec 14236 14194 14237
subst 14211 14213 13442 14256 14257
refl 14207
law 14259
subst 14210 14206 13442 14258 14260
spec 14236 14195 14237
subst 14205 14207 13443 14261 14262
+ 13436 14182
+ 142 14264
+ 13449 14188
+ 255 14266
= 14267 5199
= 14266 1
+ 17 13435
+ 17 14270
+ 17 14271
+ 17 14272
+ 17 14273
+ 17 14274
+ 142 14275
+ 127 13448
+ 127 14277
+ 127 14278
+ 127 14279
+ 127 14280
+ 127 14281
+ 255 14282
= 14283 1
+ 142 14274
+ 17 14285
+ 255 14281
+ 127 14287
= 14288 128
= 14287 1
+ 142 14273
+ 17 14291
+ 255 14280
+ 127 14293
= 14294 128
= 14293 1
+ 142 14272
+ 17 14297
+ 255 14279
+ 127 14299
= 14300 128
= 14299 1
+ 142 14271
+ 17 14303
+ 255 14278
+ 127 14305
= 14306 128
= 14305 1
+ 142 14270
+ 17 14309
+ 255 14277
+ 127 14311
= 14312 128
spec 14236 13435 14237
refl 14310
law 14315
subst 14313 14309 14191 14314 14316
spec 14236 14270 14237
subst 14308 14310 14192 14317 14318
refl 14304
law 14320
subst 14307 14303 14192 14319 14321
spec 14236 14271 14237
subst 14302 14304 14193 14322 14323
refl 14298
law 14325
subst 14301 14297 14193 14324 14326
spec 14236 14272 14237
subst 14296 14298 14194 14327 14328
refl 14292
law 14330
subst 14295 14291 14194 14329 14331
spec 14236 14273 14237
subst 14290 14292 14195 14332 14333
refl 14286
law 14335
subst 14289 14285 14195 14334 14336
spec 14236 14274 14237
subst 14284 14286 14196 14337 14338
+ 13435 14182
+ 142 14340
+ 13448 14188
+ 255 14342
= 14343 5199
= 14342 1
+ 17 13434
+ 17 14346
+ 17 14347
+ 17 14348
+ 17 14349
+ 17 14350
+ 142 14351
+ 127 13432
+ 127 14353
+ 127 14354
+ 255 14355
= 14356 1
+ 142 14350
+ 17 14358
+ 255 14354
+ 127 14360
= 14361 128
= 14360 1
+ 142 14349
+ 17 14364
+ 255 14353
+ 127 14366
= 14367 128
= 14366 1
+ 142 14348
+ 17 14370
+ 255 13432
+ 127 14372
= 14373 128
= 14372 1
+ 142 14347
+ 17 14376
+ 255 13431
+ 127 14378
= 14379 128
= 14378 1
+ 142 14346
+ 17 14382
+ 255 13216
+ 127 14384
= 14385 128
spec 14236 13434 14237
refl 14383
law 14388
subst 14386 14382 14270 14387 14389
spec 14236 14346 14237
subst 14381 14383 14271 14390 14391
refl 14377
law 14393
subst 14380 14376 14271 14392 14394
spec 14236 14347 14237
subst 14375 14377 14272 14395 14396
refl 14371
law 14398
subst 14374 14370 14272 14397 14399
spec 14236 14348 14237
subst 14369 14371 14273 14400 14401
refl 14365
law 14403
subst 14368 14364 14273 14402 14404
spec 14236 14349 14237
subst 14363 14365 14274 14405 14406
refl 14359
law 14408
subst 14362 14358 14274 14407 14409
spec 14236 14350 14237
subst 14357 14359 14275 14410 14411
+ 13434 14182
+ 142 14413
+ 13063 14188
+ 255 14415
= 14416 5199
= 14415 1
+ 17 13433
+ 17 14419
+ 17 14420
+ 17 14421
+ 17 14422
+ 17 14423
+ 142 14424
+ 127 13225
+ 127 14426
+ 127 14427
+ 127 14428
+ 127 14429
+ 255 14430
= 14431 1
+ 142 14423
+ 17 14433
+ 255 14429
+ 127 14435
= 14436 128
= 14435 1
+ 142 14422
+ 17 14439
+ 255 14428
+ 127 14441
= 14442 128
= 14441 1
+ 142 14421
+ 17 14445
+ 255 14427
+ 127 14447
= 14448 128
= 14447 1
+ 142 14420
+ 17 14451
+ 255 14426
+ 127 14453
= 14454 128
= 14453 1
+ 142 14419
+ 17 14457
+ 127 13226
= 14459 128
spec 14236 13433 14237
refl 14458
law 14462
subst 14460 14457 14346 14461 14463
spec 14236 14419 14237
subst 14456 14458 14347 14464 14465
refl 14452
law 14467
subst 14455 14451 14347 14466 14468
spec 14236 14420 14237
subst 14450 14452 14348 14469 14470
refl 14446
law 14472
subst 14449 14445 14348 14471 14473
spec 14236 14421 14237
subst 14444 14446 14349 14474 14475
refl 14440
law 14477
subst 14443 14439 14349 14476 14478
spec 14236 14422 14237
subst 14438 14440 14350 14479 14480
refl 14434
law 14482
subst 14437 14433 14350 14481 14483
spec 14236 14423 14237
subst 14432 14434 14351 14484 14485
+ 13433 14182
+ 142 14487
+ 13062 14188
+ 255 14489
= 14490 5199
= 14489 1
+ 17 1202
+ 17 14493
+ 17 14494
+ 17 14495
+ 17 14496
+ 142 14497
+ 127 6624
+ 127 14499
+ 127 14500
+ 127 14501
+ 127 14502
+ 255 14503
= 14504 1
+ 142 14496
+ 17 14506
+ 255 14502
+ 127 14508
= 14509 128
= 14508 1
+ 142 14495
+ 17 14512
+ 255 14501
+ 127 14514
= 14515 128
= 14514 1
+ 142 14494
+ 17 14518
+ 255 14500
+ 127 14520
= 14521 128
= 14520 1
+ 142 14493
+ 17 14524
+ 255 14499
+ 127 14526
= 14527 128
= 14526 1
+ 142 1202
+ 17 14530
+ 127 13243
= 14532 128
spec 14236 142 14237
refl 14531
law 14535
subst 14533 14530 14419 14534 14536
spec 14236 1202 14237
subst 14529 14531 14420 14537 14538
refl 14525
law 14540
subst 14528 14524 14420 14539 14541
spec 14236 14493 14237
subst 14523 14525 14421 14542 14543
refl 14519
law 14545
subst 14522 14518 14421 14544 14546
spec 14236 14494 14237
subst 14517 14519 14422 14547 14548
refl 14513
law 14550
subst 14516 14512 14422 14549 14551
spec 14236 14495 14237
subst 14511 14513 14423 14552 14553
refl 14507
law 14555
subst 14510 14506 14423 14554 14556
spec 14236 14496 14237
subst 14505 14507 14424 14557 14558
+ 142 14182
+ 142 14560
+ 255 14188
+ 255 14562
= 14563 5199
= 14562 1
+ 142 14181
+ 17 14566
+ 255 14187
+ 127 14568
= 14569 128
= 14568 1
+ 142 14180
+ 17 14572
+ 255 14186
+ 127 14574
= 14575 128
= 14574 1
+ 142 14179
+ 17 14578
+ 255 14185
+ 127 14580
= 14581 128
= 14580 1
+ 142 14178
+ 17 14584
+ 255 14184
+ 127 14586
= 14587 128
= 14586 1
+ 17 148
+ 127 3077
= 14591 128
refl 14590
law 14593
subst 14592 148 1202 6579 14594
spec 14236 17 14237
subst 14589 14590 14493 14595 14596
refl 14585
law 14598
subst 14588 14584 14493 14597 14599
spec 14236 14178 14237
subst 14583 14585 14494 14600 14601
refl 14579
law 14603
subst 14582 14578 14494 14602 14604
spec 14236 14179 14237
subst 14577 14579 14495 14605 14606
refl 14573
law 14608
subst 14576 14572 14495 14607 14609
spec 14236 14180 14237
subst 14571 14573 14496 14610 14611
refl 14567
law 14613
subst 14570 14566 14496 14612 14614
spec 14236 14181 14237
subst 14565 14567 14497 14615 14616
refl 14561
law 14618
subst 14564 14560 14497 14617 14619
+ 13062 1
+ 255 5199
= 14621 14622
spec 13286 142 13287
spec 14623 14182 14624
subst 14492 14561 14498 14620 14625
subst 14492 14498 14424 14559 14626
refl 14488
law 14628
subst 14491 14487 14424 14627 14629
+ 13063 1
+ 255 14621
= 14631 14632
spec 13286 13433 13287
spec 14633 14182 14634
subst 14418 14488 14425 14630 14635
subst 14418 14425 14351 14486 14636
refl 14414
law 14638
subst 14417 14413 14351 14637 14639
+ 13448 1
+ 255 14631
= 14641 14642
spec 13286 13434 13287
spec 14643 14182 14644
subst 14345 14414 14352 14640 14645
subst 14345 14352 14275 14412 14646
refl 14341
law 14648
subst 14344 14340 14275 14647 14649
+ 13449 1
+ 255 14641
= 14651 14652
spec 13286 13435 13287
spec 14653 14182 14654
subst 14269 14341 14276 14650 14655
subst 14269 14276 14196 14339 14656
refl 14265
law 14658
subst 14268 14264 14196 14657 14659
+ 13450 1
+ 255 14651
= 14661 14662
spec 13286 13436 13287
spec 14663 14182 14664
subst 14190 14265 14197 14660 14665
subst 14190 14197 13443 14263 14666
+ 13437 12993
+ 13450 13081
= 14669 14661
= 13081 1
+ 51 51
+ 51 14672
+ 51 14673
+ 51 14674
+ 51 14675
* 14676 17
* 14676 127
= 14678 1
* 51 17
* 14675 17
+ 14680 14681
* 14675 127
+ 1946 14683
= 14684 1
+ 17 14681
+ 127 14683
= 14687 128
= 14683 1
* 14674 17
+ 14680 14690
* 14674 127
+ 1946 14692
= 14693 1
+ 17 14690
+ 127 14692
= 14696 128
= 14692 1
* 14673 17
+ 14680 14699
* 14673 127
+ 1946 14701
= 14702 1
+ 17 14699
+ 127 14701
= 14705 128
= 14701 1
* 14672 17
+ 14680 14708
* 14672 127
+ 1946 14710
= 14711 1
+ 17 14708
+ 127 14710
= 14714 128
= 14710 1
+ 14680 14680
+ 1946 1946
= 14718 1
+ 17 14680
+ 127 1946
= 14721 128
spec 56 17 4256
refl 14720
law 14724
subst 14722 14680 17 14723 14725
+ 1 1946
= 14718 14727
refl 14717
law 14729
subst 14728 14680 17 14723 14730
subst 14719 14720 14178 14726 14731
* 14672 1
+ 55 55
= 14733 14734
* 11248 1
+ 55 59
= 14736 14737
all 14738
spec 80 51 4256
spec 14739 51 14740
spec 14735 17 14741
subst 14716 14717 14178 14732 14742
refl 14713
law 14744
subst 14715 14708 14178 14743 14745
+ 1 14710
= 14711 14747
refl 14709
law 14749
subst 14748 14680 17 14723 14750
subst 14712 14713 14179 14746 14751
* 14673 1
+ 55 14733
= 14753 14754
spec 14739 14672 14740
spec 14755 17 14756
subst 14707 14709 14179 14752 14757
refl 14704
law 14759
subst 14706 14699 14179 14758 14760
+ 1 14701
= 14702 14762
refl 14700
law 14764
subst 14763 14680 17 14723 14765
subst 14703 14704 14180 14761 14766
* 14674 1
+ 55 14753
= 14768 14769
spec 14739 14673 14740
spec 14770 17 14771
subst 14698 14700 14180 14767 14772
refl 14695
law 14774
subst 14697 14690 14180 14773 14775
+ 1 14692
= 14693 14777
refl 14691
law 14779
subst 14778 14680 17 14723 14780
subst 14694 14695 14181 14776 14781
* 14675 1
+ 55 14768
= 14783 14784
spec 14739 14674 14740
spec 14785 17 14786
subst 14689 14691 14181 14782 14787
refl 14686
law 14789
subst 14688 14681 14181 14788 14790
+ 1 14683
= 14684 14792
refl 14682
law 14794
subst 14793 14680 17 14723 14795
subst 14685 14686 14182 14791 14796
* 14676 1
+ 55 14783
= 14798 14799
spec 14739 14675 14740
spec 14800 17 14801
subst 14679 14682 14182 14797 14802
= 13081 649
= 12956 1
+ 14675 51
= 14806 1
+ 14674 51
+ 51 14808
= 14809 445
= 14808 1
+ 14673 51
+ 51 14812
= 14813 445
= 14812 1
+ 14672 51
+ 51 14816
= 14817 445
+ 14672 1
+ 51 445
= 14819 14820
spec 11252 51 11253
spec 14821 51 14822
refl 14817
law 14824
subst 14818 14816 14673 14823 14825
+ 14673 1
+ 51 14819
= 14827 14828
spec 11252 14672 11253
spec 14829 51 14830
subst 14815 14817 14674 14826 14831
refl 14813
law 14833
subst 14814 14812 14674 14832 14834
+ 14674 1
+ 51 14827
= 14836 14837
spec 11252 14673 11253
spec 14838 51 14839
subst 14811 14813 14675 14835 14840
refl 14809
law 14842
subst 14810 14808 14675 14841 14843
+ 14675 1
+ 51 14836
= 14845 14846
spec 11252 14674 11253
spec 14847 51 14848
subst 14807 14809 14676 14844 14849
s 14675
= 1 14806
+ 14675 0
s 14853
= 14854 208
add0 14675
law 14856
refl 14854
law 14858
subst 14855 14853 14675 14857 14859
addS 14675 0
law 14861
subst 14807 14854 14851 14860 14862
refl 14806
law 14864
subst 14852 14806 14851 14863 14865
= 12956 208
= 12955 1
s 14674
= 1 14808
+ 14674 0
s 14871
= 14872 208
add0 14674
law 14874
refl 14872
law 14876
subst 14873 14871 14674 14875 14877
addS 14674 0
law 14879
subst 14811 14872 14869 14878 14880
refl 14808
law 14882
subst 14870 14808 14869 14881 14883
= 12955 208
= 12954 1
s 14673
= 1 14812
+ 14673 0
s 14889
= 14890 208
add0 14673
law 14892
refl 14890
law 14894
subst 14891 14889 14673 14893 14895
addS 14673 0
law 14897
subst 14815 14890 14887 14896 14898
refl 14812
law 14900
subst 14888 14812 14887 14899 14901
= 12954 208
= 2053 1
s 14672
= 1 14816
= 14816 1
+ 14672 0
s 14908
= 14909 208
add0 14672
law 14911
refl 14909
law 14913
subst 14910 14908 14672 14912 14914
addS 14672 0
law 14916
subst 14907 14909 14905 14915 14917
refl 14816
law 14919
subst 14906 14816 14905 14918 14920
= 2053 208
= 1 14672
= 14672 1
+ 51 0
s 14925
= 14926 208
add0 51
law 14928
refl 14926
law 14930
subst 14927 14925 51 14929 14931
addS 51 0
law 14933
subst 14924 14926 371 14932 14934
refl 14672
law 14936
subst 14923 14672 371 14935 14937
refl 2053
law 14939
subst 14922 371 14672 14938 14940
subst 14904 14905 14816 14921 14941
subst 14904 14816 14673 14823 14942
refl 12954
law 14944
subst 14903 2053 14673 14943 14945
subst 14886 14887 14812 14902 14946
subst 14886 14812 14674 14832 14947
refl 12955
law 14949
subst 14885 12954 14674 14948 14950
subst 14868 14869 14808 14884 14951
subst 14868 14808 14675 14841 14952
refl 12956
law 14954
subst 14867 12955 14675 14953 14955
subst 14805 14851 14806 14866 14956
subst 14805 14806 14676 14850 14957
refl 12993
law 14959
subst 14804 12956 14676 14958 14960
subst 14671 14677 14182 14803 14961
refl 14668
law 14963
subst 14670 12993 14182 14962 14964
+ 1 13081
= 13082 14966
= 13042 1
* 14676 142
* 14676 255
= 14970 1
* 51 142
* 14675 142
+ 14972 14973
* 51 255
* 14675 255
+ 14975 14976
= 14977 1
+ 142 14973
+ 255 14976
= 14980 5199
= 14976 1
* 14674 142
+ 14972 14983
* 14674 255
+ 14975 14985
= 14986 1
+ 142 14983
+ 255 14985
= 14989 5199
= 14985 1
* 14673 142
+ 14972 14992
* 14673 255
+ 14975 14994
= 14995 1
+ 142 14992
+ 255 14994
= 14998 5199
= 14994 1
* 14672 142
+ 14972 15001
* 14672 255
+ 14975 15003
= 15004 1
+ 142 15001
+ 255 15003
= 15007 5199
= 15003 1
+ 14972 14972
+ 14975 14975
= 15011 1
+ 142 14972
+ 255 14975
= 15014 5199
spec 56 142 4256
refl 15013
law 15017
subst 15015 14972 142 15016 15018
+ 1 14975
= 15011 15020
refl 15010
law 15022
subst 15021 14972 142 15016 15023
subst 15012 15013 13433 15019 15024
spec 14735 142 14741
subst 15009 15010 13433 15025 15026
refl 15006
law 15028
subst 15008 15001 13433 15027 15029
+ 1 15003
= 15004 15031
refl 15002
law 15033
subst 15032 14972 142 15016 15034
subst 15005 15006 13434 15030 15035
spec 14755 142 14756
subst 15000 15002 13434 15036 15037
refl 14997
law 15039
subst 14999 14992 13434 15038 15040
+ 1 14994
= 14995 15042
refl 14993
law 15044
subst 15043 14972 142 15016 15045
subst 14996 14997 13435 15041 15046
spec 14770 142 14771
subst 14991 14993 13435 15047 15048
refl 14988
law 15050
subst 14990 14983 13435 15049 15051
+ 1 14985
= 14986 15053
refl 14984
law 15055
subst 15054 14972 142 15016 15056
subst 14987 14988 13436 15052 15057
spec 14785 142 14786
subst 14982 14984 13436 15058 15059
refl 14979
law 15061
subst 14981 14973 13436 15060 15062
+ 1 14976
= 14977 15064
refl 14974
law 15066
subst 15065 14972 142 15016 15067
subst 14978 14979 13437 15063 15068
spec 14800 142 14801
subst 14971 14974 13437 15069 15070
= 13042 6320
refl 12958
law 15073
subst 15072 12956 14676 14958 15074
subst 14968 14969 13437 15071 15075
refl 12994
law 15077
subst 14967 12958 13437 15076 15078
subst 14177 14668 14183 14965 15079
subst 14177 14183 13443 14667 15080
refl 14174
law 15082
subst 14176 12994 13443 15081 15083
+ 1 13082
= 13083 15085
= 13080 1
+ 13063 14185
+ 13095 13434
= 15089 1
+ 142 13094
+ 142 15091
+ 142 15092
+ 392 15093
= 15094 1
+ 392 15092
+ 142 15096
= 15097 143
= 15096 1
+ 392 15091
+ 142 15100
= 15101 143
refl 14459
law 15103
subst 15102 13226 13216 13236 15104
spec 13229 13225 13235
subst 15099 14459 13431 15105 15106
refl 14454
law 15108
subst 15098 14453 13431 15107 15109
spec 13229 14426 13235
subst 15095 14454 13432 15110 15111
+ 13062 14185
+ 255 15113
+ 13094 13434
+ 392 15115
= 15116 6587
= 15115 1
+ 142 392
+ 142 15119
+ 142 15120
+ 392 15121
= 15122 1
+ 392 15120
+ 142 15124
= 15125 143
= 15124 1
+ 392 15119
+ 142 15128
= 15129 143
refl 14532
law 15131
subst 15130 13243 13225 13244 15132
spec 13229 6624 13235
subst 15127 14532 14426 15133 15134
refl 14527
law 15136
subst 15126 14526 14426 15135 15137
spec 13229 14499 13235
subst 15123 14527 14427 15138 15139
+ 255 14580
+ 392 13434
+ 392 15142
= 15143 6587
= 15142 1
+ 392 13433
+ 142 15146
= 15147 143
= 15146 1
+ 142 4017
= 15150 143
refl 14591
law 15152
subst 15151 3077 6624 13251 15153
spec 13229 127 13235
subst 15149 14591 14499 15154 15155
refl 14587
law 15157
subst 15148 14586 14499 15156 15158
spec 13229 14184 13235
subst 15145 14587 14500 15159 15160
refl 15141
law 15162
subst 15144 14580 14500 15161 15163
spec 13257 14185 13263
subst 15118 15141 14520 15164 15165
subst 15118 14520 14427 15140 15166
refl 15114
law 15168
subst 15117 15113 14427 15167 15169
spec 13272 14185 13273
subst 15090 15114 14447 15170 15171
subst 15090 14447 13432 15112 15172
+ 13063 12261
+ 13095 2054
= 15175 13270
= 2054 1
= 14992 1
= 15002 1
= 15006 143
= 15001 1
= 15010 1
= 15013 143
spec 56 127 4256
refl 14721
law 15185
subst 15183 1946 127 15184 15186
+ 1 14972
= 15010 15188
refl 14718
law 15190
subst 15189 1946 127 15184 15191
subst 15182 14721 14184 15187 15192
spec 14735 127 14741
subst 15181 14718 14184 15193 15194
refl 14714
law 15196
subst 15180 14710 14184 15195 15197
+ 1 15001
= 15002 15199
refl 14711
law 15201
subst 15200 1946 127 15184 15202
subst 15179 14714 14185 15198 15203
spec 14755 127 14756
subst 15178 14711 14185 15204 15205
= 2054 6505
refl 12261
law 15208
subst 15207 2053 14673 14943 15209
subst 15177 14701 14185 15206 15210
refl 15174
law 15212
subst 15176 12261 14185 15211 15213
+ 1 2054
= 13080 15215
= 2961 1
* 14673 392
= 15218 1
* 51 392
* 14672 392
+ 15220 15221
= 15222 1
+ 392 15221
= 15224 6587
= 15221 1
+ 15220 15220
= 15227 1
+ 392 15220
= 15229 6587
spec 56 255 4256
refl 15014
law 15232
subst 15230 14975 255 15231 15233
+ 1 15220
= 15227 15235
refl 15011
law 15237
subst 15236 14975 255 15231 15238
subst 15228 15014 13062 15234 15239
spec 14735 255 14741
subst 15226 15011 13062 15240 15241
refl 15007
law 15243
subst 15225 15003 13062 15242 15244
+ 1 15221
= 15222 15246
refl 15004
law 15248
subst 15247 14975 255 15231 15249
subst 15223 15007 13063 15245 15250
spec 14755 255 14756
subst 15219 15004 13063 15251 15252
= 2961 6368
refl 12239
law 15255
subst 15254 2053 14673 14943 15256
subst 15217 14994 13063 15253 15257
refl 12992
law 15259
subst 15216 12239 13063 15258 15260
subst 15087 15174 15088 15214 15261
subst 15087 15088 13432 15173 15262
refl 12995
law 15264
subst 15086 12992 13432 15263 15265
subst 13430 14174 13444 15084 15266
subst 13430 13444 13092 14173 15267
refl 13057
law 15269
subst 13429 12995 13092 15268 15270
subst 13086 13093 13079 13427 15271
subst 13085 13057 13079 15272 15270
+ 17 14186
+ 17 15274
+ 17 15275
+ 17 15276
+ 17 15277
+ 17 15278
+ 15279 13069
+ 127 13435
+ 127 15281
+ 127 15282
+ 127 15283
+ 127 15284
+ 127 15285
+ 15286 13101
= 15287 1
+ 15278 13069
+ 17 15289
+ 15285 13101
+ 127 15291
= 15292 128
= 15291 1
+ 15277 13069
+ 17 15295
+ 15284 13101
+ 127 15297
= 15298 128
= 15297 1
+ 15276 13069
+ 17 15301
+ 15283 13101
+ 127 15303
= 15304 128
= 15303 1
+ 15275 13069
+ 17 15307
+ 15282 13101
+ 127 15309
= 15310 128
= 15309 1
+ 15274 13069
+ 17 15313
+ 15281 13101
+ 127 15315
= 15316 128
= 15315 1
+ 14186 13069
+ 17 15319
+ 13435 13101
+ 127 15321
= 15322 128
= 15321 1
+ 14185 13069
+ 127 15325
+ 13434 13101
+ 142 15327
= 15328 143
= 15327 1
+ 14184 13069
+ 127 15331
+ 13433 13101
+ 142 15333
= 15334 143
+ 13433 1
+ 142 143
= 15336 15337
spec 13351 127 13352
spec 15338 13069 15339
refl 15332
law 15341
subst 15335 15331 13071 15340 15342
+ 13434 1
+ 142 15336
= 15344 15345
spec 13351 14184 13352
spec 15346 13069 15347
subst 15330 15332 13072 15343 15348
refl 15326
law 15350
subst 15329 15325 13072 15349 15351
+ 13435 1
+ 142 15344
= 15353 15354
spec 13351 14185 13352
spec 15355 13069 15356
subst 15324 15326 13073 15352 15357
refl 15320
law 15359
subst 15323 15319 13073 15358 15360
+ 15281 1
+ 127 15353
= 15362 15363
spec 6654 14186 6655
spec 15364 13069 15365
subst 15318 15320 13074 15361 15366
refl 15314
law 15368
subst 15317 15313 13074 15367 15369
+ 15282 1
+ 127 15362
= 15371 15372
spec 6654 15274 6655
spec 15373 13069 15374
subst 15312 15314 13075 15370 15375
refl 15308
law 15377
subst 15311 15307 13075 15376 15378
+ 15283 1
+ 127 15371
= 15380 15381
spec 6654 15275 6655
spec 15382 13069 15383
subst 15306 15308 13076 15379 15384
refl 15302
law 15386
subst 15305 15301 13076 15385 15387
+ 15284 1
+ 127 15380
= 15389 15390
spec 6654 15276 6655
spec 15391 13069 15392
subst 15300 15302 13077 15388 15393
refl 15296
law 15395
subst 15299 15295 13077 15394 15396
+ 15285 1
+ 127 15389
= 15398 15399
spec 6654 15277 6655
spec 15400 13069 15401
subst 15294 15296 13078 15397 15402
refl 15290
law 15404
subst 15293 15289 13078 15403 15405
+ 15286 1
+ 127 15398
= 15407 15408
spec 6654 15278 6655
spec 15409 13069 15410
subst 15288 15290 13079 15406 15411
+ 15279 13055
+ 15286 13059
= 15414 15407
= 13059 1
* 14673 13858
* 14673 13871
= 15418 1
+ 13858 13698
+ 13871 13711
= 15421 1
+ 13857 13698
+ 142 15423
+ 13870 13711
+ 255 15425
= 15426 5199
= 15425 1
+ 13870 1
= 15429 13788
spec 13286 255 13287
spec 15430 13698 15431
subst 15428 13765 13068 13809 15432
refl 15424
law 15434
subst 15427 15423 13068 15433 15435
+ 13871 1
+ 255 15429
= 15437 15438
spec 13286 13857 13287
spec 15439 13698 15440
subst 15422 15424 13069 15436 15441
* 51 13858
* 14672 13858
+ 15443 15444
* 51 13871
* 14672 13871
+ 15446 15447
= 15448 1
+ 13858 15444
+ 13871 15447
= 15451 15437
= 15447 1
+ 13858 13858
+ 13871 13871
= 15455 1
+ 13857 13858
+ 142 15457
+ 13870 13871
+ 255 15459
= 15460 5199
= 15459 1
spec 15430 13858 15431
subst 15462 13939 13697 13957 15463
refl 15458
law 15465
subst 15461 15457 13697 15464 15466
spec 15439 13858 15440
subst 15456 15458 13698 15467 15468
+ 15443 15443
+ 15446 15446
= 15471 1
+ 13858 15443
+ 13871 15446
= 15474 15437
= 15446 1
* 51 13857
+ 14972 15477
* 51 13870
+ 14975 15479
= 15480 1
+ 142 15477
+ 255 15479
= 15483 5199
= 15479 1
+ 14972 14975
+ 14975 15220
= 15487 1
+ 142 14975
+ 255 15220
= 15490 5199
refl 15489
law 15492
subst 15491 14975 255 15231 15493
= 15487 15235
refl 15486
law 15496
subst 15495 14972 142 15016 15497
subst 15488 15489 13857 15494 15498
* 51 5199
+ 14975 55
= 15500 15501
* 51 8
+ 373 55
= 15503 15504
all 15505
spec 74 51 4256
spec 15506 142 15507
spec 15502 255 15508
subst 15485 15486 13857 15499 15509
refl 15482
law 15511
subst 15484 15477 13857 15510 15512
+ 1 15479
= 15480 15514
refl 15478
law 15516
subst 15515 14972 142 15016 15517
subst 15481 15482 13858 15513 15518
spec 15502 13857 15508
subst 15476 15478 13858 15519 15520
refl 15473
law 15522
subst 15475 15443 13858 15521 15523
+ 1 15446
= 15471 15525
refl 15470
law 15527
subst 15526 15443 13858 15521 15528
subst 15472 15473 15454 15524 15529
spec 14735 13858 14741
subst 15453 15470 15454 15530 15531
subst 15453 15454 13698 15469 15532
refl 15450
law 15534
subst 15452 15444 13698 15533 15535
+ 1 15447
= 15448 15537
refl 15445
law 15539
subst 15538 15443 13858 15521 15540
subst 15449 15450 15420 15536 15541
spec 14755 13858 14756
subst 15419 15445 15420 15542 15543
subst 15419 15420 13069 15442 15544
* 14673 2069
* 14673 12249
= 15547 14753
= 12249 1
= 12249 6587
= 2052 1
= 2052 6320
refl 2068
law 15553
subst 15552 371 14672 14938 15554
subst 15551 15001 13433 15027 15555
refl 2069
law 15557
subst 15550 2068 13433 15556 15558
subst 15549 14065 13858 14081 15559
refl 15546
law 15561
subst 15548 2069 13858 15560 15562
* 1 12249
= 13059 15564
refl 13055
law 15566
subst 15565 2053 14673 14943 15567
subst 15416 15546 15417 15563 15568
subst 15416 15417 13069 15545 15569
refl 15413
law 15571
subst 15415 13055 13069 15570 15572
+ 1 13059
= 13060 15574
= 13058 1
+ 17 14184
+ 17 15577
+ 17 15578
* 14672 15579
+ 127 13433
+ 127 15581
+ 127 15582
* 14672 15583
= 15584 1
+ 15579 15579
+ 15583 15583
= 15587 1
+ 15578 15579
+ 17 15589
+ 15582 15583
+ 127 15591
= 15592 128
= 15591 1
+ 15577 15579
+ 17 15595
+ 15581 15583
+ 127 15597
= 15598 128
= 15597 1
+ 14184 15579
+ 17 15601
+ 13433 15583
+ 127 15603
= 15604 128
= 15603 1
+ 17 14185
+ 17 15607
+ 17 15608
+ 127 15609
+ 127 13434
+ 127 15611
+ 127 15612
+ 142 15613
= 15614 1
+ 127 15608
+ 17 15616
+ 142 15612
+ 127 15618
= 15619 128
= 15618 1
+ 127 15607
+ 17 15622
+ 142 15611
+ 127 15624
= 15625 128
spec 13505 14185 13510
refl 15623
law 15628
subst 15626 15622 15274 15627 15629
spec 13505 15607 13510
subst 15621 15623 15275 15630 15631
refl 15617
law 15633
subst 15620 15616 15275 15632 15634
spec 13505 15608 13510
subst 15615 15617 15276 15635 15636
+ 127 15579
+ 127 15638
+ 142 15583
+ 142 15640
= 15641 143
= 15640 1
+ 127 15578
+ 17 15644
+ 142 15582
+ 127 15646
= 15647 128
= 15646 1
+ 127 15577
+ 17 15650
+ 142 15581
+ 127 15652
= 15653 128
spec 13505 14184 13510
refl 15651
law 15656
subst 15654 15650 15607 15655 15657
spec 13505 15577 13510
subst 15649 15651 15608 15658 15659
refl 15645
law 15661
subst 15648 15644 15608 15660 15662
spec 13505 15578 13510
subst 15643 15645 15609 15663 15664
refl 15639
law 15666
subst 15642 15638 15609 15665 15667
spec 15338 15579 15339
subst 15606 15639 15610 15668 15669
subst 15606 15610 15276 15637 15670
refl 15602
law 15672
subst 15605 15601 15276 15671 15673
+ 15581 1
+ 127 15336
= 15675 15676
spec 6654 14184 6655
spec 15677 15579 15678
subst 15600 15602 15277 15674 15679
refl 15596
law 15681
subst 15599 15595 15277 15680 15682
+ 15582 1
+ 127 15675
= 15684 15685
spec 6654 15577 6655
spec 15686 15579 15687
subst 15594 15596 15278 15683 15688
refl 15590
law 15690
subst 15593 15589 15278 15689 15691
+ 15583 1
+ 127 15684
= 15693 15694
spec 6654 15578 6655
spec 15695 15579 15696
subst 15588 15590 15279 15692 15697
* 51 15579
+ 15699 15699
* 51 15583
+ 15701 15701
= 15702 1
+ 15579 15699
+ 15583 15701
= 15705 15693
= 15701 1
* 51 15578
+ 14680 15708
* 51 15582
+ 1946 15710
= 15711 1
+ 17 15708
+ 127 15710
= 15714 128
= 15710 1
* 51 15577
+ 14680 15717
* 51 15581
+ 1946 15719
= 15720 1
+ 17 15717
+ 127 15719
= 15723 128
= 15719 1
* 51 14184
+ 14680 15726
* 51 13433
+ 1946 15728
= 15729 1
+ 17 15726
+ 127 15728
= 15732 128
= 15728 1
* 51 143
+ 14972 55
= 15735 15736
spec 15506 127 15507
spec 15737 127 15738
subst 15734 14718 14184 15193 15739
refl 15731
law 15741
subst 15733 15726 14184 15740 15742
+ 1 15728
= 15729 15744
refl 15727
law 15746
subst 15745 14680 17 14723 15747
subst 15730 15731 15577 15743 15748
* 51 128
+ 1946 55
= 15750 15751
spec 15506 17 15507
spec 15752 14184 15753
subst 15725 15727 15577 15749 15754
refl 15722
law 15756
subst 15724 15717 15577 15755 15757
+ 1 15719
= 15720 15759
refl 15718
law 15761
subst 15760 14680 17 14723 15762
subst 15721 15722 15578 15758 15763
spec 15752 15577 15753
subst 15716 15718 15578 15764 15765
refl 15713
law 15767
subst 15715 15708 15578 15766 15768
+ 1 15710
= 15711 15770
refl 15709
law 15772
subst 15771 14680 17 14723 15773
subst 15712 15713 15579 15769 15774
spec 15752 15578 15753
subst 15707 15709 15579 15775 15776
refl 15704
law 15778
subst 15706 15699 15579 15777 15779
+ 1 15701
= 15702 15781
refl 15700
law 15783
subst 15782 15699 15579 15777 15784
subst 15703 15704 15586 15780 15785
spec 14735 15579 14741
subst 15585 15700 15586 15786 15787
subst 15585 15586 15279 15698 15788
* 14672 2901
* 14672 12262
= 15791 14733
= 12262 1
+ 14184 14179
+ 13433 14185
= 15795 1
+ 17 1204
+ 17 15797
+ 127 15798
+ 127 142
+ 127 15800
+ 127 15801
+ 142 15802
= 15803 1
+ 127 15797
+ 17 15805
+ 142 15801
+ 127 15807
= 15808 128
= 15807 1
+ 127 1204
+ 17 15811
+ 142 15800
+ 127 15813
= 15814 128
spec 13505 127 13510
refl 15812
law 15817
subst 15815 15811 15577 15816 15818
spec 13505 1204 13510
subst 15810 15812 15578 15819 15820
refl 15806
law 15822
subst 15809 15805 15578 15821 15823
spec 13505 15797 13510
subst 15804 15806 15579 15824 15825
+ 127 14179
+ 127 15827
+ 142 14185
+ 142 15829
= 15830 143
= 15829 1
+ 127 14178
+ 17 15833
+ 142 14184
+ 127 15835
= 15836 128
= 15835 1
+ 17 1223
+ 142 127
+ 127 15840
= 15841 128
= 143 13428
spec 15 127 4256
spec 15843 17 15844
refl 15839
law 15846
subst 15842 1223 1204 15845 15847
spec 13505 17 13510
subst 15838 15839 15797 15848 15849
refl 15834
law 15851
subst 15837 15833 15797 15850 15852
spec 13505 14178 13510
subst 15832 15834 15798 15853 15854
refl 15828
law 15856
subst 15831 15827 15798 15855 15857
spec 15338 14179 15339
subst 15796 15828 15799 15858 15859
subst 15796 15799 15579 15826 15860
+ 14184 2900
+ 13433 12261
= 15863 15336
= 12261 1
= 12261 649
refl 2900
law 15867
subst 15866 2053 14673 14943 15868
subst 15865 14699 14179 14758 15869
refl 15862
law 15871
subst 15864 2900 14179 15870 15872
+ 1 12261
= 12262 15874
= 2068 1
= 2068 6505
refl 2899
law 15878
subst 15877 371 14672 14938 15879
subst 15876 14710 14184 15195 15880
refl 2901
law 15882
subst 15875 2899 14184 15881 15883
subst 15793 15862 15794 15873 15884
subst 15793 15794 15579 15861 15885
refl 15790
law 15887
subst 15792 2901 15579 15886 15888
* 1 12262
= 13058 15890
refl 13054
law 15892
subst 15891 371 14672 14938 15893
subst 15576 15790 15580 15889 15894
subst 15576 15580 15279 15789 15895
refl 13056
law 15897
subst 15575 13054 15279 15896 15898
subst 13061 15413 15280 15573 15899
subst 13061 15280 13079 15412 15900
subst 13061 13079 13057 15273 15901
+ 17 12911
* 371 12240
* 2053 12344
+ 15904 15905
+ 15906 12913
= 15903 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
* 371 2055
* 2053 2912
+ 15915 15916
+ 12995 255
* 2053 12271
+ 15904 15919
= 15920 1
+ 142 13448
+ 142 15922
+ 142 15923
+ 142 15924
+ 142 15925
+ 142 15926
+ 127 15927
+ 127 15928
+ 127 15929
+ 17 15930
+ 17 15931
+ 17 15932
+ 17 15933
+ 17 15934
+ 17 15935
+ 13083 392
= 1 15937
= 15937 1
+ 13092 255
+ 13110 392
= 15941 1
+ 13091 255
+ 17 15943
+ 13109 392
+ 127 15945
= 15946 128
= 15945 1
+ 13090 255
+ 17 15949
+ 13108 392
+ 127 15951
= 15952 128
= 15951 1
+ 13089 255
+ 17 15955
+ 13107 392
+ 127 15957
= 15958 128
= 15957 1
+ 13088 255
+ 17 15961
+ 13106 392
+ 127 15963
= 15964 128
= 15963 1
+ 13087 255
+ 17 15967
+ 13105 392
+ 127 15969
= 15970 128
= 15969 1
+ 13072 255
+ 17 15973
+ 13104 392
+ 127 15975
= 15976 128
= 15975 1
+ 13071 255
+ 127 15979
+ 13103 392
+ 142 15981
= 15982 143
= 15981 1
+ 13070 255
+ 127 15985
+ 13102 392
+ 142 15987
= 15988 143
= 15987 1
+ 13069 255
+ 127 15991
+ 13101 392
+ 142 15993
= 15994 143
= 15993 1
+ 13068 255
+ 142 15997
+ 13100 392
+ 255 15999
= 16000 5199
= 15999 1
+ 13067 255
+ 142 16003
+ 13099 392
+ 255 16005
= 16006 5199
= 16005 1
+ 13066 255
+ 142 16009
+ 13098 392
+ 255 16011
= 16012 5199
= 16011 1
+ 13065 255
+ 142 16015
+ 13097 392
+ 255 16017
= 16018 5199
= 16017 1
+ 13064 255
+ 142 16021
+ 13096 392
+ 255 16023
= 16024 5199
= 16023 1
+ 13063 255
+ 142 16027
+ 13095 392
+ 255 16029
= 16030 5199
= 16029 1
+ 13062 255
+ 255 16033
+ 13094 392
+ 392 16035
= 16036 6587
spec 13257 255 13263
refl 16034
law 16039
subst 16037 16033 13063 16038 16040
spec 13272 255 13273
subst 16032 16034 13448 16041 16042
refl 16028
law 16044
subst 16031 16027 13448 16043 16045
spec 13282 255 13288
subst 16026 16028 15922 16046 16047
refl 16022
law 16049
subst 16025 16021 15922 16048 16050
spec 13297 255 13298
subst 16020 16022 15923 16051 16052
refl 16016
law 16054
subst 16019 16015 15923 16053 16055
spec 13307 255 13308
subst 16014 16016 15924 16056 16057
refl 16010
law 16059
subst 16013 16009 15924 16058 16060
spec 13317 255 13318
subst 16008 16010 15925 16061 16062
refl 16004
law 16064
subst 16007 16003 15925 16063 16065
spec 13327 255 13328
subst 16002 16004 15926 16066 16067
refl 15998
law 16069
subst 16001 15997 15926 16068 16070
spec 13337 255 13338
subst 15996 15998 15927 16071 16072
refl 15992
law 16074
subst 15995 15991 15927 16073 16075
spec 13347 255 13353
subst 15990 15992 15928 16076 16077
refl 15986
law 16079
subst 15989 15985 15928 16078 16080
spec 13361 255 13362
subst 15984 15986 15929 16081 16082
refl 15980
law 16084
subst 15983 15979 15929 16083 16085
spec 13370 255 13371
subst 15978 15980 15930 16086 16087
refl 15974
law 16089
subst 15977 15973 15930 16088 16090
spec 13379 255 13380
subst 15972 15974 15931 16091 16092
refl 15968
law 16094
subst 15971 15967 15931 16093 16095
spec 13388 255 13389
subst 15966 15968 15932 16096 16097
refl 15962
law 16099
subst 15965 15961 15932 16098 16100
spec 13397 255 13398
subst 15960 15962 15933 16101 16102
refl 15956
law 16104
subst 15959 15955 15933 16103 16105
spec 13406 255 13407
subst 15954 15956 15934 16106 16107
refl 15950
law 16109
subst 15953 15949 15934 16108 16110
spec 13415 255 13416
subst 15948 15950 15935 16111 16112
refl 15944
law 16114
subst 15947 15943 15935 16113 16115
spec 13424 255 13425
subst 15942 15944 15936 16116 16117
= 15937 13248
refl 15918
law 16120
subst 16119 12995 13092 15268 16121
subst 15939 15940 15936 16118 16122
subst 15938 15918 15936 16123 16121
+ 17 15609
+ 17 16125
+ 17 16126
+ 15927 16127
+ 392 13095
+ 255 16129
+ 255 16130
+ 255 16131
+ 255 16132
+ 255 16133
+ 255 16134
+ 127 15613
+ 127 16136
+ 127 16137
+ 16135 16138
= 16139 1
+ 127 15926
+ 127 16141
+ 127 16142
+ 17 16143
+ 17 16144
+ 17 16145
+ 17 16146
+ 17 16147
+ 17 16148
+ 142 16149
+ 142 16134
+ 142 16151
+ 142 16152
+ 127 16153
+ 127 16154
+ 127 16155
+ 127 16156
+ 127 16157
+ 127 16158
+ 255 16159
= 16160 1
+ 142 16148
+ 17 16162
+ 255 16158
+ 127 16164
= 16165 128
= 16164 1
+ 142 16147
+ 17 16168
+ 255 16157
+ 127 16170
= 16171 128
= 16170 1
+ 142 16146
+ 17 16174
+ 255 16156
+ 127 16176
= 16177 128
= 16176 1
+ 142 16145
+ 17 16180
+ 255 16155
+ 127 16182
= 16183 128
= 16182 1
+ 142 16144
+ 17 16186
+ 255 16154
+ 127 16188
= 16189 128
= 16188 1
+ 142 16143
+ 17 16192
+ 255 16153
+ 127 16194
= 16195 128
= 16194 1
+ 142 16142
+ 127 16198
+ 255 16152
+ 142 16200
= 16201 143
= 16200 1
+ 142 16141
+ 127 16204
+ 255 16151
+ 142 16206
= 16207 143
spec 13171 15926 13172
refl 16205
law 16210
subst 16208 16204 15928 16209 16211
spec 13171 16141 13172
subst 16203 16205 15929 16212 16213
refl 16199
law 16215
subst 16202 16198 15929 16214 16216
spec 13171 16142 13172
subst 16197 16199 15930 16217 16218
refl 16193
law 16220
subst 16196 16192 15930 16219 16221
spec 14236 16143 14237
subst 16191 16193 15931 16222 16223
refl 16187
law 16225
subst 16190 16186 15931 16224 16226
spec 14236 16144 14237
subst 16185 16187 15932 16227 16228
refl 16181
law 16230
subst 16184 16180 15932 16229 16231
spec 14236 16145 14237
subst 16179 16181 15933 16232 16233
refl 16175
law 16235
subst 16178 16174 15933 16234 16236
spec 14236 16146 14237
subst 16173 16175 15934 16237 16238
refl 16169
law 16240
subst 16172 16168 15934 16239 16241
spec 14236 16147 14237
subst 16167 16169 15935 16242 16243
refl 16163
law 16245
subst 16166 16162 15935 16244 16246
spec 14236 16148 14237
subst 16161 16163 15936 16247 16248
+ 15926 16127
+ 142 16250
+ 16134 16138
+ 255 16252
= 16253 5199
= 16252 1
+ 127 15925
+ 127 16256
+ 127 16257
+ 17 16258
+ 17 16259
+ 17 16260
+ 17 16261
+ 17 16262
+ 17 16263
+ 142 16264
+ 142 16133
+ 142 16266
+ 142 16267
+ 127 16268
+ 127 16269
+ 127 16270
+ 127 16271
+ 127 16272
+ 127 16273
+ 255 16274
= 16275 1
+ 142 16263
+ 17 16277
+ 255 16273
+ 127 16279
= 16280 128
= 16279 1
+ 142 16262
+ 17 16283
+ 255 16272
+ 127 16285
= 16286 128
= 16285 1
+ 142 16261
+ 17 16289
+ 255 16271
+ 127 16291
= 16292 128
= 16291 1
+ 142 16260
+ 17 16295
+ 255 16270
+ 127 16297
= 16298 128
= 16297 1
+ 142 16259
+ 17 16301
+ 255 16269
+ 127 16303
= 16304 128
= 16303 1
+ 142 16258
+ 17 16307
+ 255 16268
+ 127 16309
= 16310 128
= 16309 1
+ 142 16257
+ 127 16313
+ 255 16267
+ 142 16315
= 16316 143
= 16315 1
+ 142 16256
+ 127 16319
+ 255 16266
+ 142 16321
= 16322 143
spec 13171 15925 13172
refl 16320
law 16325
subst 16323 16319 16141 16324 16326
spec 13171 16256 13172
subst 16318 16320 16142 16327 16328
refl 16314
law 16330
subst 16317 16313 16142 16329 16331
spec 13171 16257 13172
subst 16312 16314 16143 16332 16333
refl 16308
law 16335
subst 16311 16307 16143 16334 16336
spec 14236 16258 14237
subst 16306 16308 16144 16337 16338
refl 16302
law 16340
subst 16305 16301 16144 16339 16341
spec 14236 16259 14237
subst 16300 16302 16145 16342 16343
refl 16296
law 16345
subst 16299 16295 16145 16344 16346
spec 14236 16260 14237
subst 16294 16296 16146 16347 16348
refl 16290
law 16350
subst 16293 16289 16146 16349 16351
spec 14236 16261 14237
subst 16288 16290 16147 16352 16353
refl 16284
law 16355
subst 16287 16283 16147 16354 16356
spec 14236 16262 14237
subst 16282 16284 16148 16357 16358
refl 16278
law 16360
subst 16281 16277 16148 16359 16361
spec 14236 16263 14237
subst 16276 16278 16149 16362 16363
+ 15925 16127
+ 142 16365
+ 16133 16138
+ 255 16367
= 16368 5199
= 16367 1
+ 127 15924
+ 127 16371
+ 127 16372
+ 17 16373
+ 17 16374
+ 17 16375
+ 17 16376
+ 17 16377
+ 17 16378
+ 142 16379
+ 142 16132
+ 142 16381
+ 142 16382
+ 127 16383
+ 127 16384
+ 127 16385
+ 127 16386
+ 127 16387
+ 127 16388
+ 255 16389
= 16390 1
+ 142 16378
+ 17 16392
+ 255 16388
+ 127 16394
= 16395 128
= 16394 1
+ 142 16377
+ 17 16398
+ 255 16387
+ 127 16400
= 16401 128
= 16400 1
+ 142 16376
+ 17 16404
+ 255 16386
+ 127 16406
= 16407 128
= 16406 1
+ 142 16375
+ 17 16410
+ 255 16385
+ 127 16412
= 16413 128
= 16412 1
+ 142 16374
+ 17 16416
+ 255 16384
+ 127 16418
= 16419 128
= 16418 1
+ 142 16373
+ 17 16422
+ 255 16383
+ 127 16424
= 16425 128
= 16424 1
+ 142 16372
+ 127 16428
+ 255 16382
+ 142 16430
= 16431 143
= 16430 1
+ 142 16371
+ 127 16434
+ 255 16381
+ 142 16436
= 16437 143
spec 13171 15924 13172
refl 16435
law 16440
subst 16438 16434 16256 16439 16441
spec 13171 16371 13172
subst 16433 16435 16257 16442 16443
refl 16429
law 16445
subst 16432 16428 16257 16444 16446
spec 13171 16372 13172
subst 16427 16429 16258 16447 16448
refl 16423
law 16450
subst 16426 16422 16258 16449 16451
spec 14236 16373 14237
subst 16421 16423 16259 16452 16453
refl 16417
law 16455
subst 16420 16416 16259 16454 16456
spec 14236 16374 14237
subst 16415 16417 16260 16457 16458
refl 16411
law 16460
subst 16414 16410 16260 16459 16461
spec 14236 16375 14237
subst 16409 16411 16261 16462 16463
refl 16405
law 16465
subst 16408 16404 16261 16464 16466
spec 14236 16376 14237
subst 16403 16405 16262 16467 16468
refl 16399
law 16470
subst 16402 16398 16262 16469 16471
spec 14236 16377 14237
subst 16397 16399 16263 16472 16473
refl 16393
law 16475
subst 16396 16392 16263 16474 16476
spec 14236 16378 14237
subst 16391 16393 16264 16477 16478
+ 15924 16127
+ 142 16480
+ 16132 16138
+ 255 16482
= 16483 5199
= 16482 1
+ 127 15923
+ 127 16486
+ 127 16487
+ 17 16488
+ 17 16489
+ 17 16490
+ 17 16491
+ 17 16492
+ 17 16493
+ 142 16494
+ 142 16131
+ 142 16496
+ 142 16497
+ 127 16498
+ 127 16499
+ 127 16500
+ 127 16501
+ 127 16502
+ 127 16503
+ 255 16504
= 16505 1
+ 142 16493
+ 17 16507
+ 255 16503
+ 127 16509
= 16510 128
= 16509 1
+ 142 16492
+ 17 16513
+ 255 16502
+ 127 16515
= 16516 128
= 16515 1
+ 142 16491
+ 17 16519
+ 255 16501
+ 127 16521
= 16522 128
= 16521 1
+ 142 16490
+ 17 16525
+ 255 16500
+ 127 16527
= 16528 128
= 16527 1
+ 142 16489
+ 17 16531
+ 255 16499
+ 127 16533
= 16534 128
= 16533 1
+ 142 16488
+ 17 16537
+ 255 16498
+ 127 16539
= 16540 128
= 16539 1
+ 142 16487
+ 127 16543
+ 255 16497
+ 142 16545
= 16546 143
= 16545 1
+ 142 16486
+ 127 16549
+ 255 16496
+ 142 16551
= 16552 143
spec 13171 15923 13172
refl 16550
law 16555
subst 16553 16549 16371 16554 16556
spec 13171 16486 13172
subst 16548 16550 16372 16557 16558
refl 16544
law 16560
subst 16547 16543 16372 16559 16561
spec 13171 16487 13172
subst 16542 16544 16373 16562 16563
refl 16538
law 16565
subst 16541 16537 16373 16564 16566
spec 14236 16488 14237
subst 16536 16538 16374 16567 16568
refl 16532
law 16570
subst 16535 16531 16374 16569 16571
spec 14236 16489 14237
subst 16530 16532 16375 16572 16573
refl 16526
law 16575
subst 16529 16525 16375 16574 16576
spec 14236 16490 14237
subst 16524 16526 16376 16577 16578
refl 16520
law 16580
subst 16523 16519 16376 16579 16581
spec 14236 16491 14237
subst 16518 16520 16377 16582 16583
refl 16514
law 16585
subst 16517 16513 16377 16584 16586
spec 14236 16492 14237
subst 16512 16514 16378 16587 16588
refl 16508
law 16590
subst 16511 16507 16378 16589 16591
spec 14236 16493 14237
subst 16506 16508 16379 16592 16593
+ 15923 16127
+ 142 16595
+ 16131 16138
+ 255 16597
= 16598 5199
= 16597 1
+ 127 15922
+ 127 16601
+ 127 16602
+ 17 16603
+ 17 16604
+ 17 16605
+ 17 16606
+ 17 16607
+ 17 16608
+ 142 16609
+ 142 16130
+ 142 16611
+ 142 16612
+ 127 16613
+ 127 16614
+ 127 16615
+ 127 16616
+ 127 16617
+ 127 16618
+ 255 16619
= 16620 1
+ 142 16608
+ 17 16622
+ 255 16618
+ 127 16624
= 16625 128
= 16624 1
+ 142 16607
+ 17 16628
+ 255 16617
+ 127 16630
= 16631 128
= 16630 1
+ 142 16606
+ 17 16634
+ 255 16616
+ 127 16636
= 16637 128
= 16636 1
+ 142 16605
+ 17 16640
+ 255 16615
+ 127 16642
= 16643 128
= 16642 1
+ 142 16604
+ 17 16646
+ 255 16614
+ 127 16648
= 16649 128
= 16648 1
+ 142 16603
+ 17 16652
+ 255 16613
+ 127 16654
= 16655 128
= 16654 1
+ 142 16602
+ 127 16658
+ 255 16612
+ 142 16660
= 16661 143
= 16660 1
+ 142 16601
+ 127 16664
+ 255 16611
+ 142 16666
= 16667 143
spec 13171 15922 13172
refl 16665
law 16670
subst 16668 16664 16486 16669 16671
spec 13171 16601 13172
subst 16663 16665 16487 16672 16673
refl 16659
law 16675
subst 16662 16658 16487 16674 16676
spec 13171 16602 13172
subst 16657 16659 16488 16677 16678
refl 16653
law 16680
subst 16656 16652 16488 16679 16681
spec 14236 16603 14237
subst 16651 16653 16489 16682 16683
refl 16647
law 16685
subst 16650 16646 16489 16684 16686
spec 14236 16604 14237
subst 16645 16647 16490 16687 16688
refl 16641
law 16690
subst 16644 16640 16490 16689 16691
spec 14236 16605 14237
subst 16639 16641 16491 16692 16693
refl 16635
law 16695
subst 16638 16634 16491 16694 16696
spec 14236 16606 14237
subst 16633 16635 16492 16697 16698
refl 16629
law 16700
subst 16632 16628 16492 16699 16701
spec 14236 16607 14237
subst 16627 16629 16493 16702 16703
refl 16623
law 16705
subst 16626 16622 16493 16704 16706
spec 14236 16608 14237
subst 16621 16623 16494 16707 16708
+ 15922 16127
+ 142 16710
+ 16130 16138
+ 255 16712
= 16713 5199
= 16712 1
+ 17 14279
+ 17 16716
+ 17 16717
+ 17 16718
+ 17 16719
+ 17 16720
+ 142 16721
+ 142 16129
+ 142 16723
+ 142 16724
+ 127 16725
+ 127 16726
+ 127 16727
+ 127 16728
+ 127 16729
+ 127 16730
+ 255 16731
= 16732 1
+ 142 16720
+ 17 16734
+ 255 16730
+ 127 16736
= 16737 128
= 16736 1
+ 142 16719
+ 17 16740
+ 255 16729
+ 127 16742
= 16743 128
= 16742 1
+ 142 16718
+ 17 16746
+ 255 16728
+ 127 16748
= 16749 128
= 16748 1
+ 142 16717
+ 17 16752
+ 255 16727
+ 127 16754
= 16755 128
= 16754 1
+ 142 16716
+ 17 16758
+ 255 16726
+ 127 16760
= 16761 128
= 16760 1
+ 142 14279
+ 17 16764
+ 255 16725
+ 127 16766
= 16767 128
= 16766 1
+ 142 14278
+ 127 16770
+ 255 16724
+ 142 16772
= 16773 143
= 16772 1
+ 142 14277
+ 127 16776
+ 255 16723
+ 142 16778
= 16779 143
spec 13171 13448 13172
refl 16777
law 16782
subst 16780 16776 16601 16781 16783
spec 13171 14277 13172
subst 16775 16777 16602 16784 16785
refl 16771
law 16787
subst 16774 16770 16602 16786 16788
spec 13171 14278 13172
subst 16769 16771 16603 16789 16790
refl 16765
law 16792
subst 16768 16764 16603 16791 16793
spec 14236 14279 14237
subst 16763 16765 16604 16794 16795
refl 16759
law 16797
subst 16762 16758 16604 16796 16798
spec 14236 16716 14237
subst 16757 16759 16605 16799 16800
refl 16753
law 16802
subst 16756 16752 16605 16801 16803
spec 14236 16717 14237
subst 16751 16753 16606 16804 16805
refl 16747
law 16807
subst 16750 16746 16606 16806 16808
spec 14236 16718 14237
subst 16745 16747 16607 16809 16810
refl 16741
law 16812
subst 16744 16740 16607 16811 16813
spec 14236 16719 14237
subst 16739 16741 16608 16814 16815
refl 16735
law 16817
subst 16738 16734 16608 16816 16818
spec 14236 16720 14237
subst 16733 16735 16609 16819 16820
+ 13448 16127
+ 142 16822
+ 16129 16138
+ 255 16824
= 16825 5199
= 16824 1
+ 17 13432
+ 17 16828
+ 17 16829
+ 17 16830
+ 17 16831
+ 17 16832
+ 255 16833
+ 127 13447
+ 127 16835
+ 127 16836
+ 127 16837
+ 127 16838
+ 127 16839
+ 392 16840
= 16841 1
+ 255 16832
+ 17 16843
+ 392 16839
+ 127 16845
= 16846 128
= 16845 1
+ 255 16831
+ 17 16849
+ 392 16838
+ 127 16851
= 16852 128
= 16851 1
+ 255 16830
+ 17 16855
+ 392 16837
+ 127 16857
= 16858 128
= 16857 1
+ 255 16829
+ 17 16861
+ 392 16836
+ 127 16863
= 16864 128
= 16863 1
+ 255 16828
+ 17 16867
+ 392 16835
+ 127 16869
= 16870 128
= 16869 1
+ 17 14372
+ 392 13447
+ 127 16874
= 16875 128
= 16874 1
+ 392 13446
+ 142 16878
= 16879 143
= 16878 1
+ 392 13445
+ 142 16882
= 16883 143
spec 13229 13063 13235
refl 14385
law 16886
subst 16884 14384 14277 16885 16887
spec 13229 13216 13235
subst 16881 14385 14278 16888 16889
refl 14379
law 16891
subst 16880 14378 14278 16890 16892
spec 13229 13431 13235
subst 16877 14379 14279 16893 16894
refl 16873
law 16896
subst 16876 14372 14279 16895 16897
spec 13822 13432 13823
subst 16872 16873 16716 16898 16899
refl 16868
law 16901
subst 16871 16867 16716 16900 16902
spec 13822 16828 13823
subst 16866 16868 16717 16903 16904
refl 16862
law 16906
subst 16865 16861 16717 16905 16907
spec 13822 16829 13823
subst 16860 16862 16718 16908 16909
refl 16856
law 16911
subst 16859 16855 16718 16910 16912
spec 13822 16830 13823
subst 16854 16856 16719 16913 16914
refl 16850
law 16916
subst 16853 16849 16719 16915 16917
spec 13822 16831 13823
subst 16848 16850 16720 16918 16919
refl 16844
law 16921
subst 16847 16843 16720 16920 16922
spec 13822 16832 13823
subst 16842 16844 16721 16923 16924
+ 13063 16127
+ 255 16926
+ 13095 16138
+ 392 16928
= 16929 6587
= 16928 1
+ 17 14427
+ 17 16932
+ 17 16933
+ 17 16934
+ 17 16935
+ 17 16936
+ 255 16937
+ 127 15093
+ 127 16939
+ 127 16940
+ 127 16941
+ 127 16942
+ 127 16943
+ 392 16944
= 16945 1
+ 255 16936
+ 17 16947
+ 392 16943
+ 127 16949
= 16950 128
= 16949 1
+ 255 16935
+ 17 16953
+ 392 16942
+ 127 16955
= 16956 128
= 16955 1
+ 255 16934
+ 17 16959
+ 392 16941
+ 127 16961
= 16962 128
= 16961 1
+ 255 16933
+ 17 16965
+ 392 16940
+ 127 16967
= 16968 128
= 16967 1
+ 255 16932
+ 17 16971
+ 392 16939
+ 127 16973
= 16974 128
= 16973 1
+ 17 14447
+ 127 15094
= 16978 128
refl 16977
law 16980
subst 16979 14447 13432 15112 16981
spec 13822 14427 13823
subst 16976 16977 16828 16982 16983
refl 16972
law 16985
subst 16975 16971 16828 16984 16986
spec 13822 16932 13823
subst 16970 16972 16829 16987 16988
refl 16966
law 16990
subst 16969 16965 16829 16989 16991
spec 13822 16933 13823
subst 16964 16966 16830 16992 16993
refl 16960
law 16995
subst 16963 16959 16830 16994 16996
spec 13822 16934 13823
subst 16958 16960 16831 16997 16998
refl 16954
law 17000
subst 16957 16953 16831 16999 17001
spec 13822 16935 13823
subst 16952 16954 16832 17002 17003
refl 16948
law 17005
subst 16951 16947 16832 17004 17006
spec 13822 16936 13823
subst 16946 16948 16833 17007 17008
+ 13062 16127
+ 255 17010
+ 13094 16138
+ 392 17012
= 17013 6587
= 17012 1
+ 17 14500
+ 17 17016
+ 17 17017
+ 17 17018
+ 17 17019
+ 17 17020
+ 255 17021
+ 127 15121
+ 127 17023
+ 127 17024
+ 127 17025
+ 127 17026
+ 127 17027
+ 392 17028
= 17029 1
+ 255 17020
+ 17 17031
+ 392 17027
+ 127 17033
= 17034 128
= 17033 1
+ 255 17019
+ 17 17037
+ 392 17026
+ 127 17039
= 17040 128
= 17039 1
+ 255 17018
+ 17 17043
+ 392 17025
+ 127 17045
= 17046 128
= 17045 1
+ 255 17017
+ 17 17049
+ 392 17024
+ 127 17051
= 17052 128
= 17051 1
+ 255 17016
+ 17 17055
+ 392 17023
+ 127 17057
= 17058 128
= 17057 1
+ 17 14520
+ 127 15122
= 17062 128
refl 17061
law 17064
subst 17063 14520 14427 15140 17065
spec 13822 14500 13823
subst 17060 17061 16932 17066 17067
refl 17056
law 17069
subst 17059 17055 16932 17068 17070
spec 13822 17016 13823
subst 17054 17056 16933 17071 17072
refl 17050
law 17074
subst 17053 17049 16933 17073 17075
spec 13822 17017 13823
subst 17048 17050 16934 17076 17077
refl 17044
law 17079
subst 17047 17043 16934 17078 17080
spec 13822 17018 13823
subst 17042 17044 16935 17081 17082
refl 17038
law 17084
subst 17041 17037 16935 17083 17085
spec 13822 17019 13823
subst 17036 17038 16936 17086 17087
refl 17032
law 17089
subst 17035 17031 16936 17088 17090
spec 13822 17020 13823
subst 17030 17032 16937 17091 17092
+ 255 16127
+ 255 17094
+ 392 16138
+ 392 17096
= 17097 6587
= 17096 1
+ 255 16126
+ 17 17100
+ 392 16137
+ 127 17102
= 17103 128
= 17102 1
+ 255 16125
+ 17 17106
+ 392 16136
+ 127 17108
= 17109 128
= 17108 1
+ 255 15609
+ 17 17112
+ 392 15613
+ 127 17114
= 17115 128
= 17114 1
+ 255 15608
+ 17 17118
+ 392 15612
+ 127 17120
= 17121 128
= 17120 1
+ 255 15607
+ 17 17124
+ 392 15611
+ 127 17126
= 17127 128
= 17126 1
+ 17 14580
+ 127 15142
= 17131 128
refl 17130
law 17133
subst 17132 14580 14500 15161 17134
spec 13822 14185 13823
subst 17129 17130 17016 17135 17136
refl 17125
law 17138
subst 17128 17124 17016 17137 17139
spec 13822 15607 13823
subst 17123 17125 17017 17140 17141
refl 17119
law 17143
subst 17122 17118 17017 17142 17144
spec 13822 15608 13823
subst 17117 17119 17018 17145 17146
refl 17113
law 17148
subst 17116 17112 17018 17147 17149
spec 13822 15609 13823
subst 17111 17113 17019 17150 17151
refl 17107
law 17153
subst 17110 17106 17019 17152 17154
spec 13822 16125 13823
subst 17105 17107 17020 17155 17156
refl 17101
law 17158
subst 17104 17100 17020 17157 17159
spec 13822 16126 13823
subst 17099 17101 17021 17160 17161
refl 17095
law 17163
subst 17098 17094 17021 17162 17164
spec 13257 16127 13263
subst 17015 17095 17022 17165 17166
subst 17015 17022 16937 17093 17167
refl 17011
law 17169
subst 17014 17010 16937 17168 17170
spec 13272 16127 13273
subst 16931 17011 16938 17171 17172
subst 16931 16938 16833 17009 17173
refl 16927
law 17175
subst 16930 16926 16833 17174 17176
+ 16129 1
+ 392 13270
= 17178 17179
spec 13261 13063 13262
spec 17180 16127 17181
subst 16827 16927 16834 17177 17182
subst 16827 16834 16721 16925 17183
refl 16823
law 17185
subst 16826 16822 16721 17184 17186
+ 16130 1
+ 255 17178
= 17188 17189
spec 13286 13448 13287
spec 17190 16127 17191
subst 16715 16823 16722 17187 17192
subst 16715 16722 16609 16821 17193
refl 16711
law 17195
subst 16714 16710 16609 17194 17196
+ 16131 1
+ 255 17188
= 17198 17199
spec 13286 15922 13287
spec 17200 16127 17201
subst 16600 16711 16610 17197 17202
subst 16600 16610 16494 16709 17203
refl 16596
law 17205
subst 16599 16595 16494 17204 17206
+ 16132 1
+ 255 17198
= 17208 17209
spec 13286 15923 13287
spec 17210 16127 17211
subst 16485 16596 16495 17207 17212
subst 16485 16495 16379 16594 17213
refl 16481
law 17215
subst 16484 16480 16379 17214 17216
+ 16133 1
+ 255 17208
= 17218 17219
spec 13286 15924 13287
spec 17220 16127 17221
subst 16370 16481 16380 17217 17222
subst 16370 16380 16264 16479 17223
refl 16366
law 17225
subst 16369 16365 16264 17224 17226
+ 16134 1
+ 255 17218
= 17228 17229
spec 13286 15925 13287
spec 17230 16127 17231
subst 16255 16366 16265 17227 17232
subst 16255 16265 16149 16364 17233
refl 16251
law 17235
subst 16254 16250 16149 17234 17236
+ 16135 1
+ 255 17228
= 17238 17239
spec 13286 15926 13287
spec 17240 16127 17241
subst 16140 16251 16150 17237 17242
subst 16140 16150 15936 16249 17243
+ 15927 15916
+ 16135 15919
= 17246 17238
= 15919 1
* 14673 15797
* 14673 15801
= 17250 1
+ 17 15579
+ 15797 17252
+ 127 15583
+ 15801 17254
= 17255 1
+ 1204 17252
+ 17 17257
+ 15800 17254
+ 127 17259
= 17260 128
= 17259 1
+ 127 17252
+ 17 17263
+ 142 17254
+ 127 17265
= 17266 128
= 17265 1
+ 17 15638
+ 127 15640
= 17270 128
refl 17269
law 17272
subst 17271 15638 15609 15665 17273
spec 13505 15579 13510
subst 17268 17269 16125 17274 17275
refl 17264
law 17277
subst 17267 17263 16125 17276 17278
+ 15800 1
= 17280 13504
spec 6654 127 6655
spec 17281 17252 17282
subst 17262 17264 16126 17279 17283
refl 17258
law 17285
subst 17261 17257 16126 17284 17286
+ 15801 1
+ 127 17280
= 17288 17289
spec 6654 1204 6655
spec 17290 17252 17291
subst 17256 17258 16127 17287 17292
* 51 15797
* 14672 15797
+ 17294 17295
* 51 15801
* 14672 15801
+ 17297 17298
= 17299 1
+ 15797 17295
+ 15801 17298
= 17302 17288
= 17298 1
+ 15797 15797
+ 15801 15801
= 17306 1
+ 1204 15797
+ 17 17308
+ 15800 15801
+ 127 17310
= 17311 128
= 17310 1
spec 17281 15797 17282
subst 17313 15806 15579 15824 17314
refl 17309
law 17316
subst 17312 17308 15579 17315 17317
spec 17290 15797 17291
subst 17307 17309 17252 17318 17319
+ 17294 17294
+ 17297 17297
= 17322 1
+ 15797 17294
+ 15801 17297
= 17325 17288
= 17297 1
* 51 1204
+ 14680 17328
* 51 15800
+ 1946 17330
= 17331 1
+ 17 17328
+ 127 17330
= 17334 128
= 17330 1
+ 14680 1946
+ 1946 14972
= 17338 1
+ 17 1946
+ 127 14972
= 17341 128
refl 17340
law 17343
subst 17342 1946 127 15184 17344
= 17338 15188
refl 17337
law 17347
subst 17346 14680 17 14723 17348
subst 17339 17340 1204 17345 17349
spec 15752 127 15753
subst 17336 17337 1204 17350 17351
refl 17333
law 17353
subst 17335 17328 1204 17352 17354
+ 1 17330
= 17331 17356
refl 17329
law 17358
subst 17357 14680 17 14723 17359
subst 17332 17333 15797 17355 17360
spec 15752 1204 15753
subst 17327 17329 15797 17361 17362
refl 17324
law 17364
subst 17326 17294 15797 17363 17365
+ 1 17297
= 17322 17367
refl 17321
law 17369
subst 17368 17294 15797 17363 17370
subst 17323 17324 17305 17366 17371
spec 14735 15797 14741
subst 17304 17321 17305 17372 17373
subst 17304 17305 17252 17320 17374
refl 17301
law 17376
subst 17303 17295 17252 17375 17377
+ 1 17298
= 17299 17379
refl 17296
law 17381
subst 17380 17294 15797 17363 17382
subst 17300 17301 17253 17378 17383
spec 14755 15797 14756
subst 17251 17296 17253 17384 17385
subst 17251 17253 16127 17293 17386
* 14673 2912
* 14673 12271
= 17389 14753
= 12271 1
= 12271 143
= 2899 1
= 2899 649
refl 2911
law 17395
subst 17394 371 14672 14938 17396
subst 17393 14708 14178 14743 17397
refl 2912
law 17399
subst 17392 2911 14178 17398 17400
subst 17391 15833 15797 15850 17401
refl 17388
law 17403
subst 17390 2912 15797 17402 17404
* 1 12271
= 15919 17406
refl 15916
law 17408
subst 17407 2053 14673 14943 17409
subst 17248 17388 17249 17405 17410
subst 17248 17249 16127 17387 17411
refl 17245
law 17413
subst 17247 15916 16127 17412 17414
+ 1 15919
= 15920 17416
= 15904 1
* 14672 13697
* 14672 13710
= 17420 1
+ 13697 13697
+ 13710 13710
= 17423 1
+ 13696 13697
+ 142 17425
+ 13709 13710
+ 255 17427
= 17428 5199
= 17427 1
+ 13695 13697
+ 142 17431
+ 13708 13710
+ 255 17433
= 17434 5199
= 17433 1
+ 13062 13697
+ 142 17437
+ 13094 13710
+ 255 17439
= 17440 5199
= 17439 1
+ 255 13066
+ 392 13098
= 17444 1
+ 255 13065
+ 142 17446
+ 392 13097
+ 255 17448
= 17449 5199
= 17448 1
+ 255 13064
+ 142 17452
+ 392 13096
+ 255 17454
= 17455 5199
spec 13789 13063 13790
refl 17453
law 17458
subst 17456 17452 15922 17457 17459
spec 13789 13064 13790
subst 17451 17453 15923 17460 17461
refl 17447
law 17463
subst 17450 17446 15923 17462 17464
spec 13789 13065 13790
subst 17445 17447 15924 17465 17466
+ 255 13770
+ 392 13772
= 17469 6587
refl 17468
law 17471
subst 17470 13770 13066 13801 17472
spec 13257 13697 13263
subst 17442 17468 17443 17473 17474
subst 17442 17443 15924 17467 17475
refl 17438
law 17477
subst 17441 17437 15924 17476 17478
+ 13708 1
+ 255 13255
= 17480 17481
spec 13286 13062 13287
spec 17482 13697 17483
subst 17436 17438 15925 17479 17484
refl 17432
law 17486
subst 17435 17431 15925 17485 17487
+ 13709 1
+ 255 17480
= 17489 17490
spec 13286 13695 13287
spec 17491 13697 17492
subst 17430 17432 15926 17488 17493
refl 17426
law 17495
subst 17429 17425 15926 17494 17496
+ 13710 1
+ 255 17489
= 17498 17499
spec 13286 13696 13287
spec 17500 13697 17501
subst 17424 17426 15927 17497 17502
* 51 13697
+ 17504 17504
* 51 13710
+ 17506 17506
= 17507 1
+ 13697 17504
+ 13710 17506
= 17510 17498
= 17506 1
* 51 13696
+ 14972 17513
* 51 13709
+ 14975 17515
= 17516 1
+ 142 17513
+ 255 17515
= 17519 5199
= 17515 1
* 51 13695
+ 14972 17522
* 51 13708
+ 14975 17524
= 17525 1
+ 142 17522
+ 255 17524
= 17528 5199
= 17524 1
* 51 13062
+ 14972 17531
* 51 13094
+ 14975 17533
= 17534 1
+ 142 17531
+ 255 17533
= 17537 5199
= 17533 1
* 51 6587
+ 15220 55
= 17540 17541
spec 15506 255 15507
spec 17542 255 17543
subst 17539 15011 13062 15240 17544
refl 17536
law 17546
subst 17538 17531 13062 17545 17547
+ 1 17533
= 17534 17549
refl 17532
law 17551
subst 17550 14972 142 15016 17552
subst 17535 17536 13695 17548 17553
spec 15502 13062 15508
subst 17530 17532 13695 17554 17555
refl 17527
law 17557
subst 17529 17522 13695 17556 17558
+ 1 17524
= 17525 17560
refl 17523
law 17562
subst 17561 14972 142 15016 17563
subst 17526 17527 13696 17559 17564
spec 15502 13695 15508
subst 17521 17523 13696 17565 17566
refl 17518
law 17568
subst 17520 17513 13696 17567 17569
+ 1 17515
= 17516 17571
refl 17514
law 17573
subst 17572 14972 142 15016 17574
subst 17517 17518 13697 17570 17575
spec 15502 13696 15508
subst 17512 17514 13697 17576 17577
refl 17509
law 17579
subst 17511 17504 13697 17578 17580
+ 1 17506
= 17507 17582
refl 17505
law 17584
subst 17583 17504 13697 17578 17585
subst 17508 17509 17422 17581 17586
spec 14735 13697 14741
subst 17421 17505 17422 17587 17588
subst 17421 17422 15927 17503 17589
* 14672 2055
* 14672 12240
= 17592 14733
= 12240 1
+ 13062 13434
+ 13094 13063
= 17596 1
+ 255 14059
+ 392 14061
= 17599 6587
refl 17598
law 17601
subst 17600 14059 13859 14086 17602
spec 13257 13434 13263
subst 17597 17598 13932 17603 17604
subst 17597 13932 13697 13959 17605
+ 13062 2054
+ 13094 12239
= 17608 13255
= 12239 1
= 12239 6320
refl 2054
law 17612
subst 17611 2053 14673 14943 17613
subst 17610 14992 13434 15038 17614
refl 17607
law 17616
subst 17609 2054 13434 17615 17617
+ 1 12239
= 12240 17619
= 2974 1
= 2974 6368
refl 2052
law 17623
subst 17622 371 14672 14938 17624
subst 17621 15003 13062 15242 17625
refl 2055
law 17627
subst 17620 2052 13062 17626 17628
subst 17594 17607 17595 17618 17629
subst 17594 17595 13697 17606 17630
refl 17591
law 17632
subst 17593 2055 13697 17631 17633
* 1 12240
= 15904 17635
refl 15915
law 17637
subst 17636 371 14672 14938 17638
subst 17418 17591 17419 17634 17639
subst 17418 17419 15927 17590 17640
refl 15917
law 17642
subst 17417 15915 15927 17641 17643
subst 15921 17245 16128 17415 17644
subst 15921 16128 15936 17244 17645
subst 15921 15936 15918 16124 17646
+ 13055 2963
* 2053 2975
+ 17649 2965
= 17648 17650
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
* 371 2962
+ 17658 2963
+ 15915 2965
= 17659 17660
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
all 17665
imp 17666 89
* 371 12335
+ 17668 12911
+ 15904 12913
= 17669 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
+ 13059 12911
= 17678 12914
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
+ 17668 13059
+ 17686 12911
+ 15904 17
+ 17688 12913
= 17687 17689
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 17685 17696
imp 17677 17697
* 371 3169
+ 17699 3374
+ 17658 3376
= 17700 17701
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
+ 17699 127
+ 17709 3374
+ 17658 17
+ 17711 3376
= 17710 17712
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 12941 17719
imp 17708 17720
all 17721
* 2053 1785
+ 12459 17723
* 371 17724
+ 17725 2324
= 17726 10190
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
+ 127 2324
= 17734 2336
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
all 17739
imp 17740 89
+ 17725 127
+ 17742 2324
+ 148 2326
= 17743 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17741 17751
imp 17733 17752
all 17753
all 17754
+ 255 2247
= 17756 3156
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
+ 127 2247
= 17764 2259
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
+ 3077 2247
+ 148 2249
= 17772 17773
imp 17774 89
all 17775
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17771 17780
imp 17763 17781
all 17782
all 17783
all 17784
spec 3092 392 4256
spec 17785 15915 17786
spec 17755 13054 17787
spec 17722 15916 17788
spec 17698 13055 17789
+ 2055 2965
= 2964 17791
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
+ 371 2963
+ 371 2965
= 17799 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
all 17805
imp 17806 89
+ 371 12911
+ 371 12913
= 17808 17809
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
all 17814
imp 17815 89
+ 12335 12911
= 17817 12914
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
all 17822
imp 17823 89
+ 2911 12913
= 17669 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17824 17832
imp 17816 17833
+ 371 3374
+ 371 3376
= 17835 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
+ 2899 3374
+ 2911 3376
= 17844 17845
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
imp 12941 17852
imp 17843 17853
all 17854
+ 371 2324
= 17856 10190
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
+ 2899 2324
+ 161 2326
= 17864 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17741 17872
imp 17863 17873
all 17874
all 17875
+ 3122 2247
+ 161 2249
= 17877 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
imp 17771 17885
imp 17763 17886
all 17887
all 17888
all 17889
spec 3137 392 4256
spec 17890 371 17891
spec 17876 371 17892
spec 17855 2055 17893
spec 17834 2901 17894
= 15903 12914
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
spec 1278 392 4256
spec 17902 371 17903
mp 17807 17895 17904
+ 127 2963
= 17906 17791
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
+ 142 12913
= 17817 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
+ 142 12911
= 17922 12914
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
imp 17929 17824
imp 17921 17930
+ 3169 3374
= 17932 3377
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
= 17932 3389
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 12941 17946
imp 17939 17947
all 17948
= 13025 2336
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17741 17956
imp 13032 17957
all 17958
all 17959
spec 843 392 4256
spec 17960 2055 17961
spec 17949 5 17962
spec 17931 2901 17963
mp 2995 4256 4256
intro 17965
intro 17966
mp 3005 4256 17967
intro 17968
dne 17969
mp 2995 17964 17970
+ 12240 12911
= 17972 12914
imp 17973 89
all 17974
imp 17975 89
imp 17976 89
all 17977
imp 17978 89
+ 12240 12913
= 15903 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17979 17987
+ 17 3374
= 17989 3377
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
imp 12941 17996
all 17997
spec 867 392 4256
spec 17998 2901 17999
spec 17988 5 18000
mp 3733 4256 4256
intro 18002
intro 18003
mp 3743 4256 18004
intro 18005
dne 18006
mp 3733 18001 18007
mp 17913 17971 18008
mp 17798 17905 18009
mp 17667 17790 18010
+ 2975 2965
= 3734 18012
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
+ 2053 2963
+ 2053 2965
= 18020 18021
imp 18022 89
all 18023
imp 18024 89
imp 18025 89
all 18026
imp 18027 89
+ 2053 12911
+ 2053 12913
= 18029 18030
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
+ 12249 12911
= 18038 12914
imp 18039 89
all 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
+ 2900 12913
= 17678 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18045 18053
imp 18037 18054
+ 2053 3374
+ 2053 3376
= 18056 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
+ 12261 3374
+ 2900 3376
= 18065 18066
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 12941 18073
imp 18064 18074
all 18075
+ 2053 2324
= 18077 10190
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
+ 12261 2324
= 18085 17865
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 17741 18092
imp 18084 18093
all 18094
all 18095
spec 17890 2053 17891
spec 18096 2053 18097
spec 18076 2912 18098
spec 18055 2069 18099
spec 17902 2053 17903
mp 18028 18100 18101
+ 2069 2965
= 2976 18103
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
+ 12344 12911
= 18111 12914
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
+ 12344 12913
= 15903 18119
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
all 18124
imp 18125 89
imp 18118 18126
spec 17998 2069 17999
spec 18127 2912 18128
+ 17 2963
= 18130 18103
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
+ 127 12913
= 18111 18138
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
+ 127 12911
= 18146 12914
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
imp 18153 18118
imp 18145 18154
+ 3180 3374
= 18156 3377
imp 18157 89
all 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
= 18156 3389
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 12941 18170
imp 18163 18171
all 18172
spec 17960 2069 17961
spec 18173 1 18174
spec 18155 2912 18175
mp 3003 4256 4256
intro 18177
intro 18178
mp 3005 4256 18179
intro 18180
dne 18181
mp 3003 18176 18182
+ 12249 12913
= 15903 18184
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
all 18189
imp 18190 89
imp 18045 18191
spec 17998 2912 17999
spec 18192 1 18193
mp 3741 4256 4256
intro 18195
intro 18196
mp 3743 4256 18197
intro 18198
dne 18199
mp 3741 18194 18200
mp 18137 18183 18201
mp 18110 18129 18202
mp 18019 18102 18203
mp 17657 18011 18204
subst 15914 15917 15918 17647 18205
subst 13053 13056 13057 15902 18206
mp 12971 13039 18207
mp 12910 12952 18208
mp 3718 4256 4256
intro 18210
intro 18211
mp 3724 4256 18212
intro 18213
dne 18214
mp 3718 18209 18215
mp 2945 4256 4256
intro 18217
intro 18218
mp 2951 4256 18219
intro 18220
dne 18221
mp 2945 18216 18222
mp 3745 4256 18223
+ 392 2963
= 18225 2977
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
+ 550 12911
= 18233 12914
imp 18234 89
all 18235
imp 18236 89
imp 18237 89
all 18238
imp 18239 89
= 2575 602
imp 18241 89
all 18242
imp 18243 89
= 255 1
imp 12929 18245
imp 18244 18246
imp 18240 18247
spec 12949 142 12950
spec 18248 17 18249
+ 2960 2052
+ 18251 13080
+ 18252 392
+ 18253 2963
+ 18252 142
+ 18255 2965
= 18254 18256
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
+ 17 550
+ 18264 12911
+ 17 255
+ 18266 12913
= 18265 18267
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
+ 255 12913
= 18233 18275
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18274 18282
+ 2052 2899
+ 2054 2900
+ 18284 18285
+ 12972 3374
= 18287 12998
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
+ 602 3374
= 18295 3377
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18294 18302
all 18303
spec 13035 142 13036
spec 18304 17 18305
spec 18283 18286 18306
+ 3179 2974
+ 18308 12953
+ 18309 550
+ 18310 12911
= 18311 12914
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
* 371 2912
+ 18319 2055
+ 18286 17
* 371 12271
+ 18322 12240
= 18323 1
+ 127 13697
+ 127 18325
+ 17 18326
+ 17 18327
+ 17 18328
+ 17 18329
+ 2974 2068
+ 18331 12992
+ 18332 127
= 1 18333
= 18333 1
+ 18329 17
+ 142 13710
+ 142 18337
+ 127 18338
+ 127 18339
+ 127 18340
+ 18341 127
= 18342 1
+ 18328 17
+ 17 18344
+ 18340 127
+ 127 18346
= 18347 128
= 18346 1
+ 18327 17
+ 17 18350
+ 18339 127
+ 127 18352
= 18353 128
= 18352 1
+ 18326 17
+ 17 18356
+ 18338 127
+ 127 18358
= 18359 128
= 18358 1
+ 17 18325
+ 127 18362
spec 13505 18325 13510
+ 18325 17
+ 127 18365
+ 18337 127
+ 142 18367
= 18368 143
= 18367 1
+ 17 13697
+ 127 18371
spec 13505 13697 13510
+ 13697 17
+ 127 18374
+ 13710 127
+ 142 18376
= 18377 143
= 18376 1
+ 17 13696
+ 142 18380
spec 14236 13696 14237
+ 13696 17
+ 142 18383
+ 13709 127
+ 255 18385
= 18386 5199
= 18385 1
+ 17 13695
+ 142 18389
spec 14236 13695 14237
+ 13695 17
+ 142 18392
+ 13708 127
+ 255 18394
= 18395 5199
= 18394 1
+ 17 13062
+ 142 18398
spec 14236 13062 14237
+ 13062 17
+ 142 18401
+ 13094 127
+ 255 18403
= 18404 5199
= 18403 1
+ 255 18266
spec 13822 255 13823
+ 255 17
+ 255 18409
+ 392 127
+ 392 18411
= 18412 6587
spec 13249 17 13250
refl 18410
law 18415
subst 18413 18409 18266 18414 18416
spec 13257 17 13263
subst 18406 18410 18407 18417 18418
subst 18406 18407 18398 18408 18419
refl 18402
law 18421
subst 18405 18401 18398 18420 18422
spec 17482 17 17483
subst 18397 18402 18399 18423 18424
subst 18397 18399 18389 18400 18425
refl 18393
law 18427
subst 18396 18392 18389 18426 18428
spec 17491 17 17492
subst 18388 18393 18390 18429 18430
subst 18388 18390 18380 18391 18431
refl 18384
law 18433
subst 18387 18383 18380 18432 18434
spec 17500 17 17501
subst 18379 18384 18381 18435 18436
subst 18379 18381 18371 18382 18437
refl 18375
law 18439
subst 18378 18374 18371 18438 18440
+ 18337 1
+ 142 17498
= 18442 18443
spec 13351 13697 13352
spec 18444 17 18445
subst 18370 18375 18372 18441 18446
subst 18370 18372 18362 18373 18447
refl 18366
law 18449
subst 18369 18365 18362 18448 18450
+ 18338 1
+ 142 18442
= 18452 18453
spec 13351 18325 13352
spec 18454 17 18455
subst 18361 18366 18363 18451 18456
subst 18361 18363 18327 18364 18457
refl 18357
law 18459
subst 18360 18356 18327 18458 18460
+ 18339 1
+ 127 18452
= 18462 18463
spec 6654 18326 6655
spec 18464 17 18465
subst 18355 18357 18328 18461 18466
refl 18351
law 18468
subst 18354 18350 18328 18467 18469
+ 18340 1
+ 127 18462
= 18471 18472
spec 6654 18327 6655
spec 18473 17 18474
subst 18349 18351 18329 18470 18475
refl 18345
law 18477
subst 18348 18344 18329 18476 18478
+ 18341 1
+ 127 18471
= 18480 18481
spec 6654 18328 6655
spec 18482 17 18483
subst 18343 18345 18330 18479 18484
= 18333 6598
= 18332 1
+ 14426 14348
+ 15092 13432
= 18489 1
+ 17 18362
+ 17 18491
+ 127 18492
+ 127 18337
+ 127 18494
+ 127 18495
+ 142 18496
= 18497 1
+ 127 18491
+ 17 18499
+ 142 18495
+ 127 18501
= 18502 128
= 18501 1
+ 17 18363
+ 142 18494
+ 127 18506
= 18507 128
refl 18505
law 18509
subst 18508 18363 18327 18364 18510
spec 13505 18362 13510
subst 18504 18505 18328 18511 18512
refl 18500
law 18514
subst 18503 18499 18328 18513 18515
spec 13505 18491 13510
subst 18498 18500 18329 18516 18517
+ 13225 14348
+ 127 18519
+ 15091 13432
+ 142 18521
= 18522 143
= 18521 1
+ 17 18371
+ 17 18525
+ 127 18526
+ 127 13710
+ 127 18528
+ 127 18529
+ 142 18530
= 18531 1
+ 127 18525
+ 17 18533
+ 142 18529
+ 127 18535
= 18536 128
= 18535 1
+ 17 18372
+ 142 18528
+ 127 18540
= 18541 128
refl 18539
law 18543
subst 18542 18372 18362 18373 18544
spec 13505 18371 13510
subst 18538 18539 18491 18545 18546
refl 18534
law 18548
subst 18537 18533 18491 18547 18549
spec 13505 18525 13510
subst 18532 18534 18492 18550 18551
+ 13062 14348
+ 127 18553
+ 13094 13432
+ 142 18555
= 18556 143
= 18555 1
+ 17 13859
+ 17 18559
+ 17 18560
+ 255 18561
+ 127 13872
+ 127 18563
+ 127 18564
+ 392 18565
= 18566 1
+ 255 18560
+ 17 18568
+ 392 18564
+ 127 18570
= 18571 128
= 18570 1
+ 255 18559
+ 17 18574
+ 392 18563
+ 127 18576
= 18577 128
= 18576 1
+ 17 13932
+ 127 13934
= 18581 128
refl 18580
law 18583
subst 18582 13932 13697 13959 18584
spec 13822 13859 13823
subst 18579 18580 18371 18585 18586
refl 18575
law 18588
subst 18578 18574 18371 18587 18589
spec 13822 18559 13823
subst 18573 18575 18525 18590 18591
refl 18569
law 18593
subst 18572 18568 18525 18592 18594
spec 13822 18560 13823
subst 18567 18569 18526 18595 18596
+ 255 14348
+ 255 18598
+ 392 13432
+ 392 18600
= 18601 6587
= 18600 1
+ 255 14347
+ 17 18604
+ 392 13431
+ 127 18606
= 18607 128
= 18606 1
+ 255 14346
+ 17 18610
+ 392 13216
+ 127 18612
= 18613 128
= 18612 1
+ 17 14059
+ 127 14061
= 18617 128
refl 18616
law 18619
subst 18618 14059 13859 14086 18620
spec 13822 13434 13823
subst 18615 18616 18559 18621 18622
refl 18611
law 18624
subst 18614 18610 18559 18623 18625
spec 13822 14346 13823
subst 18609 18611 18560 18626 18627
refl 18605
law 18629
subst 18608 18604 18560 18628 18630
spec 13822 14347 13823
subst 18603 18605 18561 18631 18632
refl 18599
law 18634
subst 18602 18598 18561 18633 18635
spec 13257 14348 13263
subst 18558 18599 18562 18636 18637
subst 18558 18562 18526 18597 18638
refl 18554
law 18640
subst 18557 18553 18526 18639 18641
+ 15091 1
+ 142 13255
= 18643 18644
spec 13351 13062 13352
spec 18645 14348 18646
subst 18524 18554 18527 18642 18647
subst 18524 18527 18492 18552 18648
refl 18520
law 18650
subst 18523 18519 18492 18649 18651
+ 15092 1
+ 142 18643
= 18653 18654
spec 13351 13225 13352
spec 18655 14348 18656
subst 18490 18520 18493 18652 18657
subst 18490 18493 18329 18518 18658
+ 14426 18285
+ 15092 12992
= 18661 18653
= 12992 1
+ 13434 14179
= 15088 1
+ 13433 14179
+ 142 18666
= 15114 5199
= 15113 1
+ 142 14578
= 15141 5199
refl 18670
law 18672
subst 18671 14578 14494 14602 18673
spec 14623 14179 14624
subst 18669 18670 14518 18674 18675
subst 18669 14518 14421 14544 18676
refl 18667
law 18678
subst 18668 18666 14421 18677 18679
spec 14633 14179 14634
subst 18665 18667 14445 18680 18681
subst 18665 14445 14348 14471 18682
+ 13434 2900
= 15174 14631
refl 18684
law 18686
subst 18685 2900 14179 15870 18687
= 12992 15874
refl 18285
law 18690
subst 18689 2054 13434 17615 18691
subst 18663 18684 18664 18688 18692
subst 18663 18664 14348 18683 18693
refl 18660
law 18695
subst 18662 18285 14348 18694 18696
+ 1 12992
= 18332 18698
= 18331 1
+ 13062 14184
+ 13094 13433
= 18702 1
+ 255 14586
+ 392 15146
= 18705 6587
refl 18704
law 18707
subst 18706 14586 14499 15156 18708
spec 13257 14184 13263
subst 18703 18704 14526 18709 18710
subst 18703 14526 14426 15135 18711
+ 13062 2899
+ 13094 2068
= 18714 13255
refl 18713
law 18716
subst 18715 2899 14184 15881 18717
+ 1 2068
= 18331 18719
refl 18284
law 18721
subst 18720 2052 13062 17626 18722
subst 18700 18713 18701 18718 18723
subst 18700 18701 14426 18712 18724
refl 18286
law 18726
subst 18699 18284 14426 18725 18727
subst 18487 18660 18488 18697 18728
subst 18487 18488 18329 18659 18729
refl 18321
law 18731
subst 18486 18286 18329 18730 18732
subst 18335 18336 18330 18485 18733
subst 18334 18321 18330 18734 18732
+ 17252 13697
+ 17254 13710
= 18737 1
+ 15579 13697
+ 17 18739
+ 15583 13710
+ 127 18741
= 18742 128
= 18741 1
+ 15578 13697
+ 17 18745
+ 15582 13710
+ 127 18747
= 18748 128
= 18747 1
+ 15577 13697
+ 17 18751
+ 15581 13710
+ 127 18753
= 18754 128
= 18753 1
+ 14184 13697
+ 17 18757
+ 13433 13710
+ 127 18759
= 18760 128
spec 15338 13697 15339
refl 18758
law 18763
subst 18761 18757 18326 18762 18764
spec 15677 13697 15678
subst 18756 18758 18327 18765 18766
refl 18752
law 18768
subst 18755 18751 18327 18767 18769
spec 15686 13697 15687
subst 18750 18752 18328 18770 18771
refl 18746
law 18773
subst 18749 18745 18328 18772 18774
spec 15695 13697 15696
subst 18744 18746 18329 18775 18776
refl 18740
law 18778
subst 18743 18739 18329 18777 18779
+ 17254 1
+ 127 15693
= 18781 18782
spec 6654 15579 6655
spec 18783 13697 18784
subst 18738 18740 18330 18780 18785
+ 17252 2055
+ 17254 12240
= 18788 18781
refl 18787
law 18790
subst 18789 2055 13697 17631 18791
+ 1 12240
= 18323 18793
= 18322 1
* 14672 2912
* 14672 12271
= 18797 14733
refl 18796
law 18799
subst 18798 2912 15797 17402 18800
= 18322 17406
refl 18319
law 18803
subst 18802 371 14672 14938 18804
subst 18795 18796 17295 18801 18805
subst 18795 17295 17252 17375 18806
refl 18320
law 18808
subst 18794 18319 17252 18807 18809
subst 18324 18787 18736 18792 18810
subst 18324 18736 18330 18786 18811
subst 18324 18330 18321 18735 18812
* 371 12249
+ 18814 12335
+ 18815 12913
= 15903 18816
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
* 371 2069
+ 18824 2901
+ 18286 142
+ 18814 12262
= 18827 1
+ 127 13698
+ 127 18829
+ 17 18830
+ 17 18831
+ 17 18832
+ 18332 255
= 1 18834
= 18834 1
+ 18329 142
+ 18341 255
= 18838 1
+ 18328 142
+ 17 18840
+ 18340 255
+ 127 18842
= 18843 128
= 18842 1
+ 18327 142
+ 17 18846
+ 18339 255
+ 127 18848
= 18849 128
= 18848 1
+ 18326 142
+ 17 18852
+ 18338 255
+ 127 18854
= 18855 128
= 18854 1
+ 18325 142
+ 127 18858
+ 18337 255
+ 142 18860
= 18861 143
= 18860 1
+ 13697 142
+ 127 18864
+ 13710 255
+ 142 18866
= 18867 143
= 18866 1
+ 13696 142
+ 142 18870
+ 13709 255
+ 255 18872
= 18873 5199
= 18872 1
+ 13695 142
+ 142 18876
+ 13708 255
+ 255 18878
= 18879 5199
= 18878 1
+ 13062 142
+ 142 18882
+ 13094 255
+ 255 18884
= 18885 5199
= 18884 1
+ 255 14071
+ 392 14073
= 18889 6587
refl 18888
law 18891
subst 18890 14071 13857 14076 18892
spec 13257 142 13263
subst 18887 18888 13944 18893 18894
subst 18887 13944 13695 13949 18895
refl 18883
law 18897
subst 18886 18882 13695 18896 18898
spec 17482 142 17483
subst 18881 18883 13696 18899 18900
refl 18877
law 18902
subst 18880 18876 13696 18901 18903
spec 17491 142 17492
subst 18875 18877 13697 18904 18905
refl 18871
law 18907
subst 18874 18870 13697 18906 18908
spec 17500 142 17501
subst 18869 18871 13698 18909 18910
refl 18865
law 18912
subst 18868 18864 13698 18911 18913
spec 18444 142 18445
subst 18863 18865 18829 18914 18915
refl 18859
law 18917
subst 18862 18858 18829 18916 18918
spec 18454 142 18455
subst 18857 18859 18830 18919 18920
refl 18853
law 18922
subst 18856 18852 18830 18921 18923
spec 18464 142 18465
subst 18851 18853 18831 18924 18925
refl 18847
law 18927
subst 18850 18846 18831 18926 18928
spec 18473 142 18474
subst 18845 18847 18832 18929 18930
refl 18841
law 18932
subst 18844 18840 18832 18931 18933
spec 18482 142 18483
subst 18839 18841 18833 18934 18935
= 18834 6576
refl 18826
law 18938
subst 18937 18286 18329 18730 18939
subst 18836 18837 18833 18936 18940
subst 18835 18826 18833 18941 18939
+ 13698 15579
+ 13711 15583
= 18944 1
+ 142 18329
+ 255 18341
= 18947 1
+ 142 18328
+ 17 18949
+ 255 18340
+ 127 18951
= 18952 128
= 18951 1
+ 142 18327
+ 17 18955
+ 255 18339
+ 127 18957
= 18958 128
= 18957 1
+ 142 18326
+ 17 18961
+ 255 18338
+ 127 18963
= 18964 128
= 18963 1
+ 142 18325
+ 127 18967
+ 255 18337
+ 142 18969
= 18970 143
spec 13171 13697 13172
refl 18968
law 18973
subst 18971 18967 18829 18972 18974
spec 13171 18325 13172
subst 18966 18968 18830 18975 18976
refl 18962
law 18978
subst 18965 18961 18830 18977 18979
spec 14236 18326 14237
subst 18960 18962 18831 18980 18981
refl 18956
law 18983
subst 18959 18955 18831 18982 18984
spec 14236 18327 14237
subst 18954 18956 18832 18985 18986
refl 18950
law 18988
subst 18953 18949 18832 18987 18989
spec 14236 18328 14237
subst 18948 18950 18833 18990 18991
+ 13697 15579
+ 142 18993
+ 13710 15583
+ 255 18995
= 18996 5199
= 18995 1
+ 127 13696
+ 127 18999
+ 17 19000
+ 17 19001
+ 17 19002
+ 142 19003
+ 142 13709
+ 142 19005
+ 127 19006
+ 127 19007
+ 127 19008
+ 255 19009
= 19010 1
+ 142 19002
+ 17 19012
+ 255 19008
+ 127 19014
= 19015 128
= 19014 1
+ 142 19001
+ 17 19018
+ 255 19007
+ 127 19020
= 19021 128
= 19020 1
+ 142 19000
+ 17 19024
+ 255 19006
+ 127 19026
= 19027 128
= 19026 1
+ 142 18999
+ 127 19030
+ 255 19005
+ 142 19032
= 19033 143
spec 13171 13696 13172
refl 19031
law 19036
subst 19034 19030 18325 19035 19037
spec 13171 18999 13172
subst 19029 19031 18326 19038 19039
refl 19025
law 19041
subst 19028 19024 18326 19040 19042
spec 14236 19000 14237
subst 19023 19025 18327 19043 19044
refl 19019
law 19046
subst 19022 19018 18327 19045 19047
spec 14236 19001 14237
subst 19017 19019 18328 19048 19049
refl 19013
law 19051
subst 19016 19012 18328 19050 19052
spec 14236 19002 14237
subst 19011 19013 18329 19053 19054
+ 13696 15579
+ 142 19056
+ 13709 15583
+ 255 19058
= 19059 5199
= 19058 1
+ 127 13695
+ 127 19062
+ 17 19063
+ 17 19064
+ 17 19065
+ 142 19066
+ 142 13708
+ 142 19068
+ 127 19069
+ 127 19070
+ 127 19071
+ 255 19072
= 19073 1
+ 142 19065
+ 17 19075
+ 255 19071
+ 127 19077
= 19078 128
= 19077 1
+ 142 19064
+ 17 19081
+ 255 19070
+ 127 19083
= 19084 128
= 19083 1
+ 142 19063
+ 17 19087
+ 255 19069
+ 127 19089
= 19090 128
= 19089 1
+ 142 19062
+ 127 19093
+ 255 19068
+ 142 19095
= 19096 143
spec 13171 13695 13172
refl 19094
law 19099
subst 19097 19093 18999 19098 19100
spec 13171 19062 13172
subst 19092 19094 19000 19101 19102
refl 19088
law 19104
subst 19091 19087 19000 19103 19105
spec 14236 19063 14237
subst 19086 19088 19001 19106 19107
refl 19082
law 19109
subst 19085 19081 19001 19108 19110
spec 14236 19064 14237
subst 19080 19082 19002 19111 19112
refl 19076
law 19114
subst 19079 19075 19002 19113 19115
spec 14236 19065 14237
subst 19074 19076 19003 19116 19117
+ 13695 15579
+ 142 19119
+ 13708 15583
+ 255 19121
= 19122 5199
= 19121 1
+ 17 14426
+ 17 19125
+ 17 19126
+ 142 19127
+ 127 15092
+ 127 19129
+ 127 19130
+ 255 19131
= 19132 1
+ 142 19126
+ 17 19134
+ 255 19130
+ 127 19136
= 19137 128
= 19136 1
+ 142 19125
+ 17 19140
+ 255 19129
+ 127 19142
= 19143 128
= 19142 1
+ 142 14426
+ 17 19146
+ 255 15092
+ 127 19148
= 19149 128
= 19148 1
+ 142 13225
+ 127 19152
+ 255 15091
+ 142 19154
= 19155 143
spec 13171 13062 13172
refl 19153
law 19158
subst 19156 19152 19062 19157 19159
spec 13171 13225 13172
subst 19151 19153 19063 19160 19161
refl 19147
law 19163
subst 19150 19146 19063 19162 19164
spec 14236 14426 14237
subst 19145 19147 19064 19165 19166
refl 19141
law 19168
subst 19144 19140 19064 19167 19169
spec 14236 19125 14237
subst 19139 19141 19065 19170 19171
refl 19135
law 19173
subst 19138 19134 19065 19172 19174
spec 14236 19126 14237
subst 19133 19135 19066 19175 19176
+ 13062 15579
+ 142 19178
+ 13094 15583
+ 255 19180
= 19181 5199
= 19180 1
+ 17 14499
+ 17 19184
+ 17 19185
+ 255 19186
+ 127 15120
+ 127 19188
+ 127 19189
+ 392 19190
= 19191 1
+ 255 19185
+ 17 19193
+ 392 19189
+ 127 19195
= 19196 128
= 19195 1
+ 255 19184
+ 17 19199
+ 392 19188
+ 127 19201
= 19202 128
= 19201 1
+ 17 14526
+ 127 15124
= 19206 128
refl 19205
law 19208
subst 19207 14526 14426 15135 19209
spec 13822 14499 13823
subst 19204 19205 19125 19210 19211
refl 19200
law 19213
subst 19203 19199 19125 19212 19214
spec 13822 19184 13823
subst 19198 19200 19126 19215 19216
refl 19194
law 19218
subst 19197 19193 19126 19217 19219
spec 13822 19185 13823
subst 19192 19194 19127 19220 19221
+ 255 15579
+ 255 19223
+ 392 15583
+ 392 19225
= 19226 6587
= 19225 1
+ 255 15578
+ 17 19229
+ 392 15582
+ 127 19231
= 19232 128
= 19231 1
+ 255 15577
+ 17 19235
+ 392 15581
+ 127 19237
= 19238 128
= 19237 1
+ 17 14586
+ 127 15146
= 19242 128
refl 19241
law 19244
subst 19243 14586 14499 15156 19245
spec 13822 14184 13823
subst 19240 19241 19184 19246 19247
refl 19236
law 19249
subst 19239 19235 19184 19248 19250
spec 13822 15577 13823
subst 19234 19236 19185 19251 19252
refl 19230
law 19254
subst 19233 19229 19185 19253 19255
spec 13822 15578 13823
subst 19228 19230 19186 19256 19257
refl 19224
law 19259
subst 19227 19223 19186 19258 19260
spec 13257 15579 13263
subst 19183 19224 19187 19261 19262
subst 19183 19187 19127 19222 19263
refl 19179
law 19265
subst 19182 19178 19127 19264 19266
spec 17482 15579 17483
subst 19124 19179 19128 19267 19268
subst 19124 19128 19066 19177 19269
refl 19120
law 19271
subst 19123 19119 19066 19270 19272
spec 17491 15579 17492
subst 19061 19120 19067 19273 19274
subst 19061 19067 19003 19118 19275
refl 19057
law 19277
subst 19060 19056 19003 19276 19278
spec 17500 15579 17501
subst 18998 19057 19004 19279 19280
subst 18998 19004 18329 19055 19281
refl 18994
law 19283
subst 18997 18993 18329 19282 19284
+ 13711 1
+ 255 17498
= 19286 19287
spec 13286 13697 13287
spec 19288 15579 19289
subst 18945 18994 18946 19285 19290
subst 18945 18946 18833 18992 19291
+ 13698 2901
+ 13711 12262
= 19294 19286
refl 19293
law 19296
subst 19295 2901 15579 15886 19297
+ 1 12262
= 18827 19299
= 18814 1
* 14672 2069
* 14672 12249
= 19303 14733
refl 19302
law 19305
subst 19304 2069 13858 15560 19306
= 18814 15564
refl 18824
law 19309
subst 19308 371 14672 14938 19310
subst 19301 19302 15444 19307 19311
subst 19301 15444 13698 15533 19312
refl 18825
law 19314
subst 19300 18824 13698 19313 19315
subst 18828 19293 18943 19298 19316
subst 18828 18943 18833 19292 19317
subst 18828 18833 18826 18942 19318
+ 2962 2965
= 3726 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
* 371 2975
+ 19328 2963
+ 18824 2965
= 19329 19330
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
* 371 12344
+ 19338 12911
+ 18814 12913
= 19339 19340
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
+ 19338 12240
+ 19348 12911
+ 18814 17
+ 19350 12913
= 19349 19351
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 17979 19358
imp 19347 19359
* 371 3180
+ 19361 3374
+ 19328 3376
= 19362 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
+ 19361 127
+ 19371 3374
+ 19328 17
+ 19373 3376
= 19372 19374
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
imp 12941 19381
imp 19370 19382
all 19383
+ 1974 3167
* 371 19385
+ 19386 2324
= 19387 10190
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
+ 19386 127
+ 19395 2324
= 19396 17744
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 17741 19403
imp 19394 19404
all 19405
all 19406
spec 17785 18824 17786
spec 19407 18319 19408
spec 19384 2901 19409
spec 19360 2055 19410
= 19339 17825
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 18118 19418
imp 17816 19419
spec 17855 2069 17893
spec 19420 2912 19421
mp 17807 19422 17904
mp 18110 19423 18202
mp 19337 19411 19424
+ 12335 12913
= 15903 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 17824 19433
spec 17998 2055 17999
spec 19434 2901 19435
mp 17798 19436 18009
mp 19327 19425 19437
subst 18823 18825 18826 19319 19438
subst 18318 18320 18321 18813 19439
mp 18263 18307 19440
mp 18232 18250 19441
mp 3722 4256 4256
intro 19443
intro 19444
mp 3724 4256 19445
intro 19446
dne 19447
mp 3722 19442 19448
mp 2949 4256 4256
intro 19450
intro 19451
mp 2951 4256 19452
intro 19453
dne 19454
mp 2949 19449 19455
mp 3746 18224 19456
intro 19457
intro 19458
intro 19459
intro 19460
intro 19461
gen 19462
gen 19463
gen 19464
gen 19465
gen 19466
gen 19467
gen 19468
mp 3760 12902 19469
intro 19470
* 2235 3480
= 1973 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 2088
all 19477
all 19478
all 19479
all 19480
all 19481
* 392 256
s 19483
* 19484 127
s 19485
= 372 19486
imp 19487 89
all 19488
imp 19489 89
* 1 19486
+ 19491 51
= 142 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 19490 19497
imp 19498 89
* 19484 5
s 19500
= 445 19501
imp 19502 89
all 19503
imp 19504 89
* 1 19501
+ 19506 0
= 17 19507
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
imp 19505 19512
imp 19513 89
imp 19514 89
imp 19499 19515
imp 19516 89
imp 19517 89
imp 19482 19518
imp 19519 89
imp 19520 89
imp 1972 19521
imp 19522 89
imp 19523 89
imp 1960 19524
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
imp 3709 19538
all 19539
* 1974 0
= 1973 19541
imp 19542 89
all 19543
imp 19544 89
imp 19545 2276
all 19546
all 19547
all 19548
all 19549
all 19550
* 255 0
s 19552
* 19553 127
s 19554
= 372 19555
imp 19556 89
all 19557
imp 19558 89
* 1 19555
+ 19560 51
= 142 19561
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 19559 19566
imp 19567 89
* 19553 5
s 19569
= 445 19570
imp 19571 89
all 19572
imp 19573 89
* 1 19570
+ 19575 0
= 17 19576
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 19574 19581
imp 19582 89
imp 19583 89
imp 19568 19584
imp 19585 89
imp 19586 89
imp 19551 19587
imp 19588 89
imp 19589 89
imp 1972 19590
imp 19591 89
imp 19592 89
imp 1960 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
ind 3709
* 1 0
* 5 0
= 1 19610
mul0 1
law 19612
refl 19609
law 19614
subst 19611 19609 0 19613 19615
spec 2383 5 4256
subst 2145 0 19609 19616 19617
mp 19607 19608 19618
* 2056 2040
+ 19620 2056
= 1973 19621
imp 19622 89
all 19623
imp 19624 89
imp 19625 4207
all 19626
all 19627
all 19628
all 19629
all 19630
* 602 550
+ 19632 602
s 19633
* 19634 127
s 19635
= 2575 19636
imp 19637 89
all 19638
imp 19639 89
* 1 19636
+ 19641 392
= 142 19642
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
imp 19640 19647
imp 19648 89
* 19634 5
s 19650
= 1973 19651
imp 19652 89
all 19653
imp 19654 89
* 1 19651
+ 19656 255
= 17 19657
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 19655 19662
imp 19663 89
imp 19664 89
imp 19649 19665
imp 19666 89
imp 19667 89
imp 19631 19668
imp 19669 89
imp 19670 89
imp 1972 19671
imp 19672 89
imp 19673 89
imp 1960 19674
imp 19675 89
imp 19676 89
all 19677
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
imp 19691 89
all 19692
imp 2643 2468
all 19694
all 19695
all 19696
all 19697
all 19698
imp 19699 2683
imp 19700 89
imp 19701 89
imp 1972 19702
imp 19703 89
imp 19704 89
imp 1960 19705
imp 19706 89
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
+ 59 5
spec 2711 17 4256
spec 7607 17 7612
mp 1165 19728 7614
mp 3871 19729 4256
mp 702 19727 19730
spec 19725 19726 19731
* 2040 5269
= 1973 19733
imp 19734 89
all 19735
imp 19736 89
imp 19737 2190
all 19738
all 19739
all 19740
all 19741
all 19742
* 550 545
s 19744
* 19745 127
s 19746
= 372 19747
imp 19748 89
all 19749
imp 19750 89
* 1 19747
+ 19752 51
= 142 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 19751 19758
imp 19759 89
* 19745 5
s 19761
= 445 19762
imp 19763 89
all 19764
imp 19765 89
* 1 19762
+ 19767 0
= 17 19768
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
imp 19766 19773
imp 19774 89
imp 19775 89
imp 19760 19776
imp 19777 89
imp 19778 89
imp 19743 19779
imp 19780 89
imp 19781 89
imp 1972 19782
imp 19783 89
imp 19784 89
imp 1960 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
* 2056 2774
= 1973 19800
imp 19801 89
all 19802
imp 19803 89
imp 19804 4207
all 19805
all 19806
all 19807
all 19808
all 19809
* 602 2493
s 19811
* 19812 127
s 19813
= 372 19814
imp 19815 89
all 19816
imp 19817 89
* 1 19814
+ 19819 51
= 142 19820
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 19818 19825
imp 19826 89
* 19812 5
s 19828
= 445 19829
imp 19830 89
all 19831
imp 19832 89
* 1 19829
+ 19834 0
= 17 19835
imp 19836 89
all 19837
imp 19838 89
imp 19839 89
imp 19833 19840
imp 19841 89
imp 19842 89
imp 19827 19843
imp 19844 89
imp 19845 89
imp 19810 19846
imp 19847 89
imp 19848 89
imp 1972 19849
imp 19850 89
imp 19851 89
imp 1960 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
= 51 5
imp 19867 7530
imp 19868 89
+ 914 127
* 127 183
+ 946 142
= 19872 1
+ 1100 127
* 142 276
= 1 19875
= 19875 1
* 127 6568
* 142 6570
= 19879 1
+ 127 1100
spec 15843 1100 15844
+ 3026 914
* 142 51
+ 19884 946
= 19885 1
+ 127 914
+ 142 946
= 19888 143
spec 6506 17 6507
refl 19887
law 19891
subst 19889 914 1100 19890 19892
+ 1 946
= 19885 19894
spec 53 127 4256
refl 19883
law 19897
subst 19895 3026 127 19896 19898
subst 19886 19887 19881 19893 19899
* 142 445
+ 19884 847
= 19901 19902
* 255 8
+ 812 814
= 19904 19905
all 19906
spec 74 127 4256
spec 19907 51 19908
spec 19903 17 19909
subst 19880 19883 19881 19900 19910
subst 19880 19881 19874 19882 19911
= 19875 847
refl 19871
law 19914
subst 19913 183 6568 6617 19915
subst 19877 19878 19874 19912 19916
subst 19876 19871 19874 19917 19915
= 19872 13428
refl 19870
law 19920
subst 19919 914 1100 19890 19921
subst 19873 19874 19871 19918 19922
* 2160 2056
+ 19924 2160
= 1973 19925
imp 19926 89
all 19927
imp 19928 89
imp 19929 2468
all 19930
all 19931
all 19932
all 19933
all 19934
* 1785 602
+ 19936 1785
s 19937
* 19938 127
s 19939
= 372 19940
imp 19941 89
all 19942
imp 19943 89
* 1 19940
+ 19945 51
= 142 19946
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
imp 19944 19951
imp 19952 89
* 19938 5
s 19954
= 1973 19955
imp 19956 89
all 19957
imp 19958 89
* 1 19955
+ 19960 255
= 17 19961
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
imp 19959 19966
imp 19967 89
imp 19968 89
imp 19953 19969
imp 19970 89
imp 19971 89
imp 19935 19972
imp 19973 89
imp 19974 89
imp 1972 19975
imp 19976 89
imp 19977 89
imp 1960 19978
imp 19979 89
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
all 19990
imp 19991 89
= 1973 19940
imp 19993 89
all 19994
imp 19995 89
+ 19945 255
= 142 19997
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
imp 19996 20002
imp 20003 89
= 2575 19955
imp 20005 89
all 20006
imp 20007 89
+ 19960 392
= 17 20009
imp 20010 89
all 20011
imp 20012 89
imp 20013 89
imp 20008 20014
imp 20015 89
imp 20016 89
imp 20004 20017
imp 20018 89
imp 20019 89
imp 19935 20020
imp 20021 89
imp 20022 89
imp 1972 20023
imp 20024 89
imp 20025 89
imp 1960 20026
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
refl 51
law 20041
subst 441 51 5 4256 20042
subst 20040 5 51 20043 4256
subst 19992 1 0 7539 20044
subst 4297 19870 19871 19923 20045
intro 20046
mp 7529 4256 4256
intro 20048
intro 20049
mp 19868 4256 20050
intro 20051
dne 20052
mp 7529 20047 20053
intro 20054
mp 19867 4256 4256
intro 20056
intro 20057
mp 19868 4256 20058
intro 20059
dne 20060
mp 19867 20055 20061
intro 20062
= 1973 19620
imp 20064 89
all 20065
imp 20066 89
imp 20067 4207
all 20068
all 20069
all 20070
all 20071
all 20072
s 19632
* 20074 127
s 20075
= 372 20076
imp 20077 89
all 20078
imp 20079 89
* 1 20076
+ 20081 51
= 142 20082
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
imp 20080 20087
imp 20088 89
* 20074 5
s 20090
= 445 20091
imp 20092 89
all 20093
imp 20094 89
* 1 20091
+ 20096 0
= 17 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20095 20102
imp 20103 89
imp 20104 89
imp 20089 20105
imp 20106 89
imp 20107 89
imp 20073 20108
imp 20109 89
imp 20110 89
imp 1972 20111
imp 20112 89
imp 20113 89
imp 1960 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 2474 4988
imp 20129 89
imp 20130 89
imp 1972 20131
imp 20132 89
imp 20133 89
imp 1960 20134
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
imp 20145 89
all 20146
imp 20147 89
= 1973 19924
imp 20149 89
all 20150
imp 20151 89
imp 20152 2468
all 20153
all 20154
all 20155
all 20156
all 20157
s 19936
* 20159 127
s 20160
= 372 20161
imp 20162 89
all 20163
imp 20164 89
* 1 20161
+ 20166 51
= 142 20167
imp 20168 89
all 20169
imp 20170 89
imp 20171 89
imp 20165 20172
imp 20173 89
* 20159 5
s 20175
= 445 20176
imp 20177 89
all 20178
imp 20179 89
* 1 20176
+ 20181 0
= 17 20182
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 20180 20187
imp 20188 89
imp 20189 89
imp 20174 20190
imp 20191 89
imp 20192 89
imp 20158 20193
imp 20194 89
imp 20195 89
imp 1972 20196
imp 20197 89
imp 20198 89
imp 1960 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
all 20211
imp 20212 89
= 2494 19940
imp 20214 89
all 20215
imp 20216 89
+ 19945 550
= 142 20218
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
imp 20217 20223
imp 20224 89
imp 20225 19969
imp 20226 89
imp 20227 89
imp 19935 20228
imp 20229 89
imp 20230 89
imp 1972 20231
imp 20232 89
imp 20233 89
imp 1960 20234
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
= 51 17
imp 20249 7530
imp 20250 89
imp 20248 20251
imp 20213 20252
imp 20148 20253
imp 4558 20254
* 2426 2160
= 1973 20256
imp 20257 89
all 20258
imp 20259 89
imp 20260 3473
all 20261
all 20262
all 20263
all 20264
all 20265
s 3153
* 20267 127
s 20268
= 372 20269
imp 20270 89
all 20271
imp 20272 89
* 1 20269
+ 20274 51
= 142 20275
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
imp 20273 20280
imp 20281 89
* 20267 5
s 20283
= 445 20284
imp 20285 89
all 20286
imp 20287 89
* 1 20284
+ 20289 0
= 17 20290
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 20288 20295
imp 20296 89
imp 20297 89
imp 20282 20298
imp 20299 89
imp 20300 89
imp 20266 20301
imp 20302 89
imp 20303 89
imp 1972 20304
imp 20305 89
imp 20306 89
imp 1960 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
+ 20256 2426
= 1973 20322
imp 20323 89
all 20324
imp 20325 89
imp 20326 3473
all 20327
all 20328
all 20329
all 20330
all 20331
+ 3153 1974
s 20333
* 20334 127
s 20335
= 2575 20336
imp 20337 89
all 20338
imp 20339 89
* 1 20336
+ 20341 392
= 142 20342
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
imp 20340 20347
imp 20348 89
* 20334 5
s 20350
= 1973 20351
imp 20352 89
all 20353
imp 20354 89
* 1 20351
+ 20356 255
= 17 20357
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 20355 20362
imp 20363 89
imp 20364 89
imp 20349 20365
imp 20366 89
imp 20367 89
imp 20332 20368
imp 20369 89
imp 20370 89
imp 1972 20371
imp 20372 89
imp 20373 89
imp 1960 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
all 20386
imp 20387 89
imp 20388 19869
imp 20321 20389
imp 3534 20390
imp 3428 20391
all 20392
= 372 8561
imp 20394 89
all 20395
imp 20396 89
+ 8566 51
= 142 20398
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
imp 20397 20403
imp 20404 89
= 445 8576
imp 20406 89
all 20407
imp 20408 89
+ 8581 0
= 17 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
imp 20409 20415
imp 20416 89
imp 20417 89
imp 20405 20418
imp 20419 89
imp 20420 89
imp 9599 20421
imp 20422 89
imp 20423 89
imp 1972 20424
imp 20425 89
imp 20426 89
imp 1960 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
* 2438 2426
= 1973 20442
imp 20443 89
all 20444
imp 20445 89
imp 20446 4665
all 20447
all 20448
all 20449
all 20450
all 20451
s 3643
* 20453 127
s 20454
= 372 20455
imp 20456 89
all 20457
imp 20458 89
* 1 20455
+ 20460 51
= 142 20461
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 20459 20466
imp 20467 89
* 20453 5
s 20469
= 2494 20470
imp 20471 89
all 20472
imp 20473 89
* 1 20470
+ 20475 550
= 17 20476
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 20474 20481
imp 20482 89
imp 20483 89
imp 20468 20484
imp 20485 89
imp 20486 89
imp 20452 20487
imp 20488 89
imp 20489 89
imp 1972 20490
imp 20491 89
imp 20492 89
imp 1960 20493
imp 20494 89
imp 20495 89
all 20496
imp 20497 89
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
+ 20442 2438
= 1973 20508
imp 20509 89
all 20510
imp 20511 89
imp 20512 4665
all 20513
all 20514
all 20515
all 20516
all 20517
+ 3643 2235
s 20519
* 20520 127
s 20521
= 2575 20522
imp 20523 89
all 20524
imp 20525 89
* 1 20522
+ 20527 392
= 142 20528
imp 20529 89
all 20530
imp 20531 89
imp 20532 89
imp 20526 20533
imp 20534 89
* 20520 5
s 20536
= 1973 20537
imp 20538 89
all 20539
imp 20540 89
* 1 20537
+ 20542 255
= 17 20543
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
imp 20541 20548
imp 20549 89
imp 20550 89
imp 20535 20551
imp 20552 89
imp 20553 89
imp 20518 20554
imp 20555 89
imp 20556 89
imp 1972 20557
imp 20558 89
imp 20559 89
imp 1960 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
imp 19867 963
imp 20575 89
imp 20574 20576
imp 20507 20577
imp 20441 20578
imp 5132 20579
all 20580
all 20581
= 372 1785
imp 20583 89
all 20584
imp 20585 89
= 372 8766
imp 20587 89
all 20588
imp 20589 89
+ 8771 51
= 142 20591
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
imp 20590 20596
imp 20597 89
= 445 8781
imp 20599 89
all 20600
imp 20601 89
+ 8786 0
= 17 20603
imp 20604 89
all 20605
imp 20606 89
imp 20607 89
imp 20602 20608
imp 20609 89
imp 20610 89
imp 20598 20611
imp 20612 89
imp 20613 89
imp 9676 20614
imp 20615 89
imp 20616 89
imp 1972 20617
imp 20618 89
imp 20619 89
imp 1960 20620
imp 20621 89
imp 20622 89
all 20623
imp 20624 89
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
all 20632
imp 20633 89
* 3302 2438
= 1973 20635
imp 20636 89
all 20637
imp 20638 89
imp 20639 3275
all 20640
all 20641
all 20642
all 20643
all 20644
* 2040 2235
s 20646
* 20647 127
s 20648
= 2476 20649
imp 20650 89
all 20651
imp 20652 89
* 1 20649
+ 20654 602
= 142 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
imp 20653 20660
imp 20661 89
* 20647 5
s 20663
= 2494 20664
imp 20665 89
all 20666
imp 20667 89
* 1 20664
+ 20669 550
= 17 20670
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
imp 20668 20675
imp 20676 89
imp 20677 89
imp 20662 20678
imp 20679 89
imp 20680 89
imp 20645 20681
imp 20682 89
imp 20683 89
imp 1972 20684
imp 20685 89
imp 20686 89
imp 1960 20687
imp 20688 89
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
all 20693
imp 20694 89
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
+ 20635 3302
= 1973 20702
imp 20703 89
all 20704
imp 20705 89
imp 20706 3275
all 20707
all 20708
all 20709
all 20710
all 20711
+ 20646 2040
s 20713
* 20714 127
s 20715
= 2575 20716
imp 20717 89
all 20718
imp 20719 89
* 1 20716
+ 20721 392
= 142 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20720 20727
imp 20728 89
* 20714 5
s 20730
= 1973 20731
imp 20732 89
all 20733
imp 20734 89
* 1 20731
+ 20736 255
= 17 20737
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 20735 20742
imp 20743 89
imp 20744 89
imp 20729 20745
imp 20746 89
imp 20747 89
imp 20712 20748
imp 20749 89
imp 20750 89
imp 1972 20751
imp 20752 89
imp 20753 89
imp 1960 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 965
imp 20701 20769
imp 20634 20770
imp 20586 20771
all 20772
all 20773
all 20774
= 372 1974
imp 20776 89
all 20777
imp 20778 89
= 372 9764
imp 20780 89
all 20781
imp 20782 89
+ 9769 51
= 142 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20783 20789
imp 20790 89
= 445 9779
imp 20792 89
all 20793
imp 20794 89
+ 9784 0
= 17 20796
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
imp 20795 20801
imp 20802 89
imp 20803 89
imp 20791 20804
imp 20805 89
imp 20806 89
imp 9761 20807
imp 20808 89
imp 20809 89
imp 1972 20810
imp 20811 89
imp 20812 89
imp 1960 20813
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 2425 8213
all 20828
all 20829
all 20830
all 20831
all 20832
imp 20833 2513
imp 20834 89
imp 20835 89
imp 1972 20836
imp 20837 89
imp 20838 89
imp 1960 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
all 20851
imp 20852 89
+ 2160 3233
= 1973 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 8213
all 20859
all 20860
all 20861
all 20862
all 20863
+ 1785 2056
s 20865
* 20866 127
s 20867
= 2575 20868
imp 20869 89
all 20870
imp 20871 89
* 1 20868
+ 20873 392
= 142 20874
imp 20875 89
all 20876
imp 20877 89
imp 20878 89
imp 20872 20879
imp 20880 89
* 20866 5
s 20882
= 1973 20883
imp 20884 89
all 20885
imp 20886 89
* 1 20883
+ 20888 255
= 17 20889
imp 20890 89
all 20891
imp 20892 89
imp 20893 89
imp 20887 20894
imp 20895 89
imp 20896 89
imp 20881 20897
imp 20898 89
imp 20899 89
imp 20864 20900
imp 20901 89
imp 20902 89
imp 1972 20903
imp 20904 89
imp 20905 89
imp 1960 20906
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
imp 20920 965
imp 20853 20921
imp 20827 20922
imp 20779 20923
all 20924
all 20925
all 20926
all 20927
imp 3432 8420
all 20929
all 20930
all 20931
all 20932
all 20933
imp 20934 3514
imp 20935 89
imp 20936 89
imp 1972 20937
imp 20938 89
imp 20939 89
imp 1960 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 3565 8420
all 20955
all 20956
all 20957
all 20958
all 20959
imp 20960 3607
imp 20961 89
imp 20962 89
imp 1972 20963
imp 20964 89
imp 20965 89
imp 1960 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
imp 20980 965
imp 9895 20981
imp 20954 20982
imp 12548 20983
all 20984
all 20985
all 20986
all 20987
all 20988
spec 3637 142 4256
spec 20989 127 20990
spec 20928 914 20991
spec 20775 51 20992
spec 20582 0 20993
spec 20393 5 20994
spec 20255 1 20995
mp 4554 20996 4256
mp 7515 20997 4256
mp 20128 20998 4256
mp 19688 20999 4256
mp 19869 20063 21000
mp 19866 4256 21001
intro 21002
gen 21003
mp 19690 4256 21004
intro 21005
dne 21006
mp 19799 4256 21007
intro 21008
gen 21009
mp 19693 19732 21010
intro 21011
dne 21012
intro 21013
gen 21014
mp 19540 19619 21015
intro 21016
intro 21017
gen 21018
gen 21019
mp 3714 19471 21020
intro 21021
+ 255 2963
= 21023 2988
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
+ 392 12911
= 21031 12914
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
= 1973 602
imp 21039 89
all 21040
imp 21041 89
imp 12929 7166
imp 21042 21043
imp 21038 21044
spec 12949 127 12950
spec 21045 5 21046
= 15903 17914
imp 21048 89
all 21049
imp 21050 89
imp 21051 89
all 21052
imp 21053 89
* 2053 3038
+ 19884 21055
= 21056 1
add0 127
law 21058
+ 127 3028
+ 142 21055
= 21061 143
= 21055 1
* 14673 0
mul0 14673
law 21065
* 14673 3027
* 14673 3038
= 21068 14753
mul0 17
law 21070
refl 21067
law 21072
subst 21069 3027 0 21071 21073
* 1 3038
= 21055 21075
refl 3028
law 21077
subst 21076 2053 14673 14943 21078
subst 21063 21067 21064 21074 21079
subst 21063 21064 0 21066 21080
refl 21060
law 21082
subst 21062 3028 0 21081 21083
+ 1 21055
= 21056 21085
refl 3029
law 21087
subst 21086 3026 127 19896 21088
subst 21057 21060 6278 21084 21089
subst 21057 6278 127 21059 21090
* 255 51
* 142 0
* 2053 21093
+ 21092 21094
+ 21095 2963
= 21096 2988
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
+ 19552 19884
+ 21104 2963
= 21105 2996
imp 21106 89
all 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 21103 21113
= 1973 10872
imp 21115 89
all 21116
imp 21117 89
imp 21118 4665
all 21119
all 21120
all 21121
all 21122
all 21123
+ 1974 2235
s 21125
* 21126 127
s 21127
= 2494 21128
imp 21129 89
all 21130
imp 21131 89
* 1 21128
+ 21133 550
= 142 21134
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
imp 21132 21139
imp 21140 89
* 21126 5
s 21142
= 1973 21143
imp 21144 89
all 21145
imp 21146 89
* 1 21143
+ 21148 255
= 17 21149
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 21147 21154
imp 21155 89
imp 21156 89
imp 21141 21157
imp 21158 89
imp 21159 89
imp 21124 21160
imp 21161 89
imp 21162 89
imp 1972 21163
imp 21164 89
imp 21165 89
imp 1960 21166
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
* 392 51
* 2053 19552
+ 21181 21182
+ 21183 12911
= 21184 17914
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
* 392 0
+ 21192 21092
+ 21193 12911
= 21194 12914
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
imp 21191 21202
imp 21203 89
imp 21180 21204
imp 20441 21205
= 1973 10560
imp 21207 89
all 21208
imp 21209 89
imp 21210 3275
all 21211
all 21212
all 21213
all 21214
all 21215
* 10574 127
s 21217
= 2575 21218
imp 21219 89
all 21220
imp 21221 89
* 1 21218
+ 21223 392
= 142 21224
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
imp 21222 21229
imp 21230 89
* 10574 5
s 21232
= 1973 21233
imp 21234 89
all 21235
imp 21236 89
* 1 21233
+ 21238 255
= 17 21239
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
imp 21237 21244
imp 21245 89
imp 21246 89
imp 21231 21247
imp 21248 89
imp 21249 89
imp 21216 21250
imp 21251 89
imp 21252 89
imp 1972 21253
imp 21254 89
imp 21255 89
imp 1960 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
* 550 51
* 2053 21192
+ 21271 21272
+ 21273 3374
= 21274 3377
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
all 21279
imp 21280 89
* 550 0
+ 21282 21181
+ 21283 3374
= 21284 3389
imp 21285 89
all 21286
imp 21287 89
imp 21288 89
all 21289
imp 21290 89
imp 21291 89
imp 21281 21292
imp 21293 89
imp 21270 21294
imp 20634 21295
all 21296
imp 20791 9793
imp 21298 89
imp 21299 89
imp 9761 21300
imp 21301 89
imp 21302 89
imp 1972 21303
imp 21304 89
imp 21305 89
imp 1960 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
= 1973 10630
imp 21321 89
all 21322
imp 21323 89
imp 21324 8213
all 21325
all 21326
all 21327
all 21328
all 21329
* 10644 127
s 21331
= 2575 21332
imp 21333 89
all 21334
imp 21335 89
* 1 21332
+ 21337 392
= 142 21338
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
imp 21336 21343
imp 21344 89
* 10644 5
s 21346
= 1973 21347
imp 21348 89
all 21349
imp 21350 89
* 1 21347
+ 21352 255
= 17 21353
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
imp 21351 21358
imp 21359 89
imp 21360 89
imp 21345 21361
imp 21362 89
imp 21363 89
imp 21330 21364
imp 21365 89
imp 21366 89
imp 1972 21367
imp 21368 89
imp 21369 89
imp 1960 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
* 602 51
+ 21385 3372
+ 21386 2324
= 21387 2327
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
all 21392
imp 21393 89
+ 3385 21271
+ 21395 2324
= 21396 2336
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
imp 21394 21404
imp 21405 89
imp 21384 21406
imp 21320 21407
all 21408
all 21409
= 2476 11304
imp 21411 89
all 21412
imp 21413 89
+ 11309 602
= 142 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 21414 21420
imp 21421 89
= 2494 11319
imp 21423 89
all 21424
imp 21425 89
+ 11324 550
= 17 21427
imp 21428 89
all 21429
imp 21430 89
imp 21431 89
imp 21426 21432
imp 21433 89
imp 21434 89
imp 21422 21435
imp 21436 89
imp 21437 89
imp 11302 21438
imp 21439 89
imp 21440 89
imp 1972 21441
imp 21442 89
imp 21443 89
imp 1960 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
all 21450
imp 21451 89
imp 21452 89
all 21453
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
* 1785 255
* 2053 3385
+ 21459 21460
+ 21461 2247
= 21462 2250
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
* 1785 142
+ 21470 3370
+ 21471 2247
= 21472 2259
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 21469 21480
imp 21481 89
imp 10518 21482
imp 21458 21483
all 21484
all 21485
all 21486
+ 3245 2160
= 1973 21488
imp 21489 89
all 21490
imp 21491 89
imp 21492 8661
all 21493
all 21494
all 21495
all 21496
all 21497
+ 2160 1785
s 21499
* 21500 127
s 21501
= 2575 21502
imp 21503 89
all 21504
imp 21505 89
* 1 21502
+ 21507 392
= 142 21508
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 21506 21513
imp 21514 89
* 21500 5
s 21516
= 1973 21517
imp 21518 89
all 21519
imp 21520 89
* 1 21517
+ 21522 255
= 17 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21521 21528
imp 21529 89
imp 21530 89
imp 21515 21531
imp 21532 89
imp 21533 89
imp 21498 21534
imp 21535 89
imp 21536 89
imp 1972 21537
imp 21538 89
imp 21539 89
imp 1960 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
* 1974 255
* 2053 21470
+ 21555 21556
+ 21557 2057
= 21558 2060
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
* 1974 142
+ 21566 21459
+ 21567 2057
= 21568 2071
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
imp 21565 21576
imp 21577 89
imp 21554 21578
imp 8687 21579
all 21580
all 21581
all 21582
all 21583
imp 3432 4665
all 21585
all 21586
all 21587
all 21588
all 21589
imp 21590 9568
imp 21591 89
imp 21592 89
imp 1972 21593
imp 21594 89
imp 21595 89
imp 1960 21596
imp 21597 89
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
all 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
+ 8183 2160
= 1973 21611
imp 21612 89
all 21613
imp 21614 89
imp 21615 8867
all 21616
all 21617
all 21618
all 21619
all 21620
+ 2426 1785
s 21622
* 21623 127
s 21624
= 2575 21625
imp 21626 89
all 21627
imp 21628 89
* 1 21625
+ 21630 392
= 142 21631
imp 21632 89
all 21633
imp 21634 89
imp 21635 89
imp 21629 21636
imp 21637 89
* 21623 5
s 21639
= 1973 21640
imp 21641 89
all 21642
imp 21643 89
* 1 21640
+ 21645 255
= 17 21646
imp 21647 89
all 21648
imp 21649 89
imp 21650 89
imp 21644 21651
imp 21652 89
imp 21653 89
imp 21638 21654
imp 21655 89
imp 21656 89
imp 21621 21657
imp 21658 89
imp 21659 89
imp 1972 21660
imp 21661 89
imp 21662 89
imp 1960 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
all 21675
imp 21676 89
+ 8974 3372
+ 21678 2161
= 21679 2164
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
all 21684
imp 21685 89
* 2235 142
+ 21687 3386
+ 21688 2161
= 21689 2173
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
imp 21686 21697
imp 21698 89
imp 21677 21699
imp 8893 21700
all 21701
all 21702
all 21703
all 21704
all 21705
imp 21610 21706
imp 11047 2513
imp 21708 89
imp 21709 89
imp 1972 21710
imp 21711 89
imp 21712 89
imp 1960 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
imp 21724 89
all 21725
imp 21726 89
+ 8390 2160
= 1973 21728
imp 21729 89
all 21730
imp 21731 89
imp 21732 11041
all 21733
all 21734
all 21735
all 21736
all 21737
+ 2438 1785
s 21739
* 21740 127
s 21741
= 2575 21742
imp 21743 89
all 21744
imp 21745 89
* 1 21742
+ 21747 392
= 142 21748
imp 21749 89
all 21750
imp 21751 89
imp 21752 89
imp 21746 21753
imp 21754 89
* 21740 5
s 21756
= 1973 21757
imp 21758 89
all 21759
imp 21760 89
* 1 21757
+ 21762 255
= 17 21763
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
imp 21761 21768
imp 21769 89
imp 21770 89
imp 21755 21771
imp 21772 89
imp 21773 89
imp 21738 21774
imp 21775 89
imp 21776 89
imp 1972 21777
imp 21778 89
imp 21779 89
imp 1960 21780
imp 21781 89
imp 21782 89
all 21783
imp 21784 89
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
+ 3373 4178
= 21795 4181
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
+ 3387 4178
= 21803 4190
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 21802 21811
imp 21812 89
imp 21794 21813
imp 21727 21814
all 21815
all 21816
all 21817
all 21818
all 21819
imp 10037 21820
all 21821
imp 2643 8213
all 21823
all 21824
all 21825
all 21826
all 21827
imp 21828 2683
imp 21829 89
imp 21830 89
imp 1972 21831
imp 21832 89
imp 21833 89
imp 1960 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
all 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 2425 11997
all 21849
all 21850
all 21851
all 21852
all 21853
imp 21854 2513
imp 21855 89
imp 21856 89
imp 1972 21857
imp 21858 89
imp 21859 89
imp 1960 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 3307 11997
all 21875
all 21876
all 21877
all 21878
all 21879
imp 21880 3349
imp 21881 89
imp 21882 89
imp 1972 21883
imp 21884 89
imp 21885 89
imp 1960 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
+ 3373 2439
= 21901 2442
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
+ 3387 2439
= 21909 2451
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
imp 21908 21917
imp 21918 89
imp 21900 21919
imp 21874 21920
all 21921
all 21922
all 21923
all 21924
all 21925
imp 21848 21926
all 21927
all 21928
spec 3410 392 4256
spec 21929 142 21930
spec 21822 127 21931
spec 21707 17 21932
mp 3560 21933 4256
spec 21584 255 21934
spec 21487 51 21935
spec 21410 0 21936
spec 21297 5 21937
spec 21206 1 21938
mp 3534 21939 4256
mp 3627 21940 4256
mp 21103 4256 4256
intro 21942
intro 21943
mp 21114 21941 21944
intro 21945
dne 21946
subst 21054 3029 127 21091 21947
subst 21038 5 5 6488 21948
mp 21030 21047 21949
imp 12929 89
imp 21042 21951
imp 21952 89
imp 21610 21953
imp 5132 21954
imp 12945 89
imp 4786 21956
imp 21957 89
imp 10037 21958
imp 20586 21959
all 21960
imp 21848 2323
imp 20779 21962
all 21963
all 21964
spec 3423 392 4256
spec 21965 142 21966
spec 21961 127 21967
spec 21955 17 21968
mp 3428 21969 4256
mp 3560 21970 4256
mp 2951 21971 18219
intro 21972
dne 21973
mp 2945 21950 21974
= 416 602
imp 21976 89
all 21977
imp 21978 89
imp 21979 21951
imp 21980 89
imp 21180 21981
imp 5132 21982
imp 21270 21958
imp 20586 21984
all 21985
spec 21965 13857 21966
spec 21986 5 21987
spec 21983 1 21988
mp 3428 21989 4256
mp 3627 21990 4256
mp 601 4256 4256
intro 21992
intro 21993
mp 2958 21991 21994
intro 21995
dne 21996
mp 601 21975 21997
mp 961 4256 21998
+ 142 2963
= 22000 2996
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
+ 255 12911
= 22008 12914
imp 22009 89
all 22010
imp 22011 89
imp 22012 89
all 22013
imp 22014 89
= 254 602
imp 22016 89
all 22017
imp 22018 89
imp 12929 5325
imp 22019 22020
imp 22015 22021
spec 12949 17 12950
spec 22022 1 22023
= 15903 18138
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
all 22029
imp 22030 89
+ 21093 3026
= 22032 1
+ 0 17
spec 3 17 4256
+ 0 3039
+ 0 3026
= 22037 2
spec 53 17 4256
refl 22036
law 22040
subst 22038 3039 17 22039 22041
+ 1 3026
= 22032 22043
mul0 127
law 22045
refl 3040
law 22047
subst 22044 3038 0 22046 22048
subst 22033 22036 22034 22042 22049
subst 22033 22034 17 22035 22050
mp 21112 4256 4256
intro 22052
intro 22053
mp 21114 21941 22054
intro 22055
dne 22056
subst 22031 3040 17 22051 22057
subst 22015 1 1 6243 22058
mp 22007 22024 22059
mp 2951 21971 19452
intro 22061
dne 22062
mp 2949 22060 22063
mp 2956 4256 4256
intro 22065
intro 22066
mp 2958 21991 22067
intro 22068
dne 22069
mp 2956 22064 22070
mp 962 21999 22071
intro 22072
intro 22073
intro 22074
intro 22075
intro 22076
gen 22077
gen 22078
gen 22079
gen 22080
gen 22081
gen 22082
gen 22083
mp 3638 21022 22084
intro 22085
= 127 208
imp 22087 89
all 22088
spec 676 17 4256
= 0 17
imp 22091 89
= 2 127
imp 22093 89
all 22094
imp 22095 89
spec 7532 17 7533
spec 112 17 4256
mp 22096 22097 22098
subst 206 0 17 4256 7538
mp 696 4256 22100
intro 22101
mp 22092 22099 22102
mp 702 22090 22103
imp 1307 89
imp 945 22105
imp 22106 89
imp 2945 89
imp 3722 22108
imp 22109 89
+ 2901 2963
+ 392 2965
= 22111 22112
imp 22113 89
all 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
+ 2912 2963
= 22120 2966
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
imp 22119 22128
imp 22129 89
imp 22130 89
imp 22110 22131
imp 22132 89
imp 22133 89
imp 7563 22134
imp 22135 89
imp 22136 89
all 22137
imp 22138 89
imp 22139 89
all 22140
= 1973 3480
imp 22142 89
all 22143
imp 22144 89
imp 22145 4207
all 22146
all 22147
all 22148
all 22149
all 22150
* 2009 127
s 22152
= 2494 22153
imp 22154 89
all 22155
imp 22156 89
* 1 22153
+ 22158 550
= 142 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 22157 22164
imp 22165 89
= 2575 4114
imp 22167 89
all 22168
imp 22169 89
+ 4119 392
= 17 22171
imp 22172 89
all 22173
imp 22174 89
imp 22175 89
imp 22170 22176
imp 22177 89
imp 22178 89
imp 22166 22179
imp 22180 89
imp 22181 89
imp 22151 22182
imp 22183 89
imp 22184 89
imp 1972 22185
imp 22186 89
imp 22187 89
imp 1960 22188
imp 22189 89
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 22199 89
all 22200
imp 22201 89
= 1973 5269
imp 22203 89
all 22204
imp 22205 89
imp 22206 2468
all 22207
all 22208
all 22209
all 22210
all 22211
* 4355 127
s 22213
= 2476 22214
imp 22215 89
all 22216
imp 22217 89
* 1 22214
+ 22219 602
= 142 22220
imp 22221 89
all 22222
imp 22223 89
imp 22224 89
imp 22218 22225
imp 22226 89
= 1973 4357
imp 22228 89
all 22229
imp 22230 89
+ 4362 255
= 17 22232
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
imp 22231 22237
imp 22238 89
imp 22239 89
imp 22227 22240
imp 22241 89
imp 22242 89
imp 22212 22243
imp 22244 89
imp 22245 89
imp 1972 22246
imp 22247 89
imp 22248 89
imp 1960 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
= 2575 4727
imp 22264 89
all 22265
imp 22266 89
+ 4732 392
= 142 22268
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
imp 22267 22273
imp 22274 89
imp 22275 7215
imp 22276 89
imp 22277 89
imp 7624 22278
imp 22279 89
imp 22280 89
imp 1972 22281
imp 22282 89
imp 22283 89
imp 1960 22284
imp 22285 89
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 21979 89
imp 18244 22299
imp 22300 89
+ 2901 12911
+ 550 12913
= 22302 22303
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
+ 2912 12911
= 22311 17914
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
imp 22310 22319
imp 22320 89
imp 22321 89
imp 22301 22322
imp 22323 89
imp 22324 89
imp 22298 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 89
all 22331
imp 22332 89
imp 22263 22333
imp 2778 3473
all 22335
all 22336
all 22337
all 22338
all 22339
imp 22340 2819
imp 22341 89
imp 22342 89
imp 1972 22343
imp 22344 89
imp 22345 89
imp 1960 22346
imp 22347 89
imp 22348 89
all 22349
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
= 254 1785
imp 22361 89
all 22362
imp 22363 89
= 416 1785
imp 22365 89
all 22366
imp 22367 89
imp 22368 89
imp 22364 22369
imp 22370 89
+ 255 3376
= 10049 22372
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
all 22377
imp 22378 89
+ 142 3376
= 10058 22380
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
imp 22379 22388
imp 22389 89
imp 22390 89
imp 22371 22391
imp 22392 89
imp 22393 89
imp 8162 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 22360 22402
all 22403
imp 2778 4665
all 22405
all 22406
all 22407
all 22408
all 22409
imp 22410 2819
imp 22411 89
imp 22412 89
imp 1972 22413
imp 22414 89
imp 22415 89
imp 1960 22416
imp 22417 89
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
imp 20833 2867
imp 22431 89
imp 22432 89
imp 1972 22433
imp 22434 89
imp 22435 89
imp 1960 22436
imp 22437 89
imp 22438 89
all 22439
imp 22440 89
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
= 254 1974
imp 22451 89
all 22452
imp 22453 89
imp 22454 10177
imp 22455 89
+ 255 2326
= 10180 22457
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
imp 22464 10198
imp 22465 89
imp 22466 89
imp 22456 22467
imp 22468 89
imp 22469 89
imp 22450 22470
imp 22471 89
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22430 22478
all 22479
all 22480
spec 2940 142 4256
spec 22481 1 22482
spec 22404 17 22483
spec 22334 5 22484
= 2476 2096
imp 22486 89
all 22487
imp 22488 89
+ 2101 602
= 142 22490
imp 22491 89
all 22492
imp 22493 89
imp 22494 89
imp 22489 22495
imp 22496 89
= 2494 623
imp 22498 89
all 22499
imp 22500 89
+ 628 550
= 17 22502
imp 22503 89
all 22504
imp 22505 89
imp 22506 89
imp 22501 22507
imp 22508 89
imp 22509 89
imp 22497 22510
imp 22511 89
imp 22512 89
imp 4277 22513
imp 22514 89
imp 22515 89
imp 1972 22516
imp 22517 89
imp 22518 89
imp 1960 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
subst 22533 127 208 4256 4256
mp 22202 22485 22534
mp 22133 4256 4256
intro 22536
intro 22537
mp 22135 4256 22538
intro 22539
dne 22540
mp 22110 4256 4256
intro 22542
intro 22543
mp 22132 22541 22544
intro 22545
dne 22546
mp 22110 4256 22547
intro 22548
gen 22549
mp 22138 4256 22550
intro 22551
dne 22552
mp 2898 4256 22553
intro 22554
gen 22555
mp 22141 22535 22556
intro 22557
dne 22558
mp 22107 4256 22559
intro 22560
gen 22561
mp 22089 22104 22562
intro 22563
dne 22564
mp 3418 4256 22565
intro 22566
imp 945 2385
imp 22568 89
imp 2312 2190
all 22570
all 22571
all 22572
all 22573
all 22574
imp 22575 2746
imp 22576 89
imp 22577 89
imp 1972 22578
imp 22579 89
imp 22580 89
imp 1960 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
all 22593
imp 22594 89
imp 2312 4207
all 22596
all 22597
all 22598
all 22599
all 22600
= 2494 1947
imp 22602 89
all 22603
imp 22604 89
+ 1952 550
= 142 22606
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 22605 22611
imp 22612 89
imp 22613 2743
imp 22614 89
imp 22615 89
imp 22601 22616
imp 22617 89
imp 22618 89
imp 1972 22619
imp 22620 89
imp 22621 89
imp 1960 22622
imp 22623 89
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 22636 8005
imp 9294 2746
imp 22638 89
imp 22639 89
imp 1972 22640
imp 22641 89
imp 22642 89
imp 1960 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 2769
all 22658
spec 2772 127 4256
spec 22659 5 22660
spec 22637 1 22661
= 2494 2096
imp 22663 89
all 22664
imp 22665 89
+ 2101 550
= 142 22667
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
imp 22666 22672
imp 22673 89
= 2575 623
imp 22675 89
all 22676
imp 22677 89
+ 628 392
= 17 22679
imp 22680 89
all 22681
imp 22682 89
imp 22683 89
imp 22678 22684
imp 22685 89
imp 22686 89
imp 22674 22687
imp 22688 89
imp 22689 89
imp 4213 22690
imp 22691 89
imp 22692 89
imp 1972 22693
imp 22694 89
imp 22695 89
imp 1960 22696
imp 22697 89
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
all 22708
imp 22709 89
subst 22710 17 0 4256 4256
mp 22595 22662 22711
mp 2768 22712 7688
intro 22713
dne 22714
subst 1160 1 0 22715 6243
imp 1303 89
imp 955 22717
imp 22718 89
mp 2768 22712 7696
intro 22720
dne 22721
subst 722 5 51 22722 6488
mp 3415 4256 4256
spec 7607 127 7612
mp 1165 22725 7614
mp 3415 22726 4256
mp 1005 22724 22727
intro 22728
subst 22719 51 5 22723 22729
subst 22569 0 1 22716 22730
mp 3418 4256 22731
intro 22732
mp 1063 22567 22733
intro 22734
dne 22735
intro 22736
intro 22737
gen 22738
gen 22739
gen 22740
gen 22741
mp 3424 22086 22742
intro 22743
imp 2568 3275
all 22745
all 22746
all 22747
all 22748
all 22749
imp 22750 9193
imp 22751 89
imp 22752 89
imp 1972 22753
imp 22754 89
imp 22755 89
imp 1960 22756
imp 22757 89
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
all 22768
imp 22769 89
+ 3302 2564
= 1973 22771
imp 22772 89
all 22773
imp 22774 89
imp 22775 3275
all 22776
all 22777
all 22778
all 22779
all 22780
+ 2040 2477
s 22782
* 22783 127
s 22784
= 2575 22785
imp 22786 89
all 22787
imp 22788 89
* 1 22785
+ 22790 392
= 142 22791
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
imp 22789 22796
imp 22797 89
* 22783 5
s 22799
= 1973 22800
imp 22801 89
all 22802
imp 22803 89
* 1 22800
+ 22805 255
= 17 22806
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
imp 22804 22811
imp 22812 89
imp 22813 89
imp 22798 22814
imp 22815 89
imp 22816 89
imp 22781 22817
imp 22818 89
imp 22819 89
imp 1972 22820
imp 22821 89
imp 22822 89
imp 1960 22823
imp 22824 89
imp 22825 89
all 22826
imp 22827 89
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 22834 89
all 22835
imp 22836 89
imp 22837 3399
imp 22770 22838
all 22839
all 22840
all 22841
all 22842
imp 3405 22843
all 22844
imp 9471 9322
imp 22846 89
imp 22847 89
imp 1972 22848
imp 22849 89
imp 22850 89
imp 1960 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
+ 2438 0
= 1973 22866
imp 22867 89
all 22868
imp 22869 89
imp 22870 4665
all 22871
all 22872
all 22873
all 22874
all 22875
+ 2235 0
s 22877
* 22878 127
s 22879
= 2575 22880
imp 22881 89
all 22882
imp 22883 89
* 1 22880
+ 22885 392
= 142 22886
imp 22887 89
all 22888
imp 22889 89
imp 22890 89
imp 22884 22891
imp 22892 89
* 22878 5
s 22894
= 1973 22895
imp 22896 89
all 22897
imp 22898 89
* 1 22895
+ 22900 255
= 17 22901
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
imp 22899 22906
imp 22907 89
imp 22908 89
imp 22893 22909
imp 22910 89
imp 22911 89
imp 22876 22912
imp 22913 89
imp 22914 89
imp 1972 22915
imp 22916 89
imp 22917 89
imp 1960 22918
imp 22919 89
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
all 22927
imp 22928 89
imp 22929 89
all 22930
imp 22931 89
* 2053 6413
+ 3386 22933
+ 22934 12911
= 22935 18138
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
+ 3371 3654
+ 22943 12911
= 22944 12914
imp 22945 89
all 22946
imp 22947 89
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
imp 22942 22952
imp 22953 89
imp 22932 22954
imp 22865 22955
all 22956
all 22957
all 22958
all 22959
ind 3405
* 602 392
* 550 17
* 2053 22963
+ 22962 22964
+ 22965 3374
= 22966 22380
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
* 602 17
* 550 392
+ 22974 22975
+ 22976 3374
= 22977 3377
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
imp 22973 22985
imp 22986 89
imp 2312 3275
all 22988
all 22989
all 22990
all 22991
all 22992
imp 22993 9441
imp 22994 89
imp 22995 89
imp 1972 22996
imp 22997 89
imp 22998 89
imp 1960 22999
imp 23000 89
imp 23001 89
all 23002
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
imp 23013 9464
imp 2312 8213
all 23015
all 23016
all 23017
all 23018
all 23019
imp 23020 2746
imp 23021 89
imp 23022 89
imp 1972 23023
imp 23024 89
imp 23025 89
imp 1960 23026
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
imp 23037 89
all 23038
imp 23039 89
imp 23040 2769
all 23041
spec 2772 550 4256
spec 23042 127 23043
spec 23014 17 23044
mp 22865 23045 4256
mp 9419 23046 9991
intro 23047
dne 23048
subst 697 17 0 23049 7176
* 2053 21282
+ 22974 23051
+ 23052 3374
= 23053 22380
imp 23054 89
all 23055
imp 23056 89
imp 23057 89
all 23058
imp 23059 89
* 602 0
+ 23061 22963
+ 23062 3374
= 23063 3377
imp 23064 89
all 23065
imp 23066 89
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
imp 23060 23071
imp 23072 89
mp 9419 23046 9500
intro 23074
dne 23075
subst 12782 127 51 23076 12790
+ 21385 23051
+ 23078 3374
= 23079 22380
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
+ 23061 21271
+ 23087 3374
= 23088 3389
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 23086 23096
imp 23097 89
= 255 5
imp 7166 89
imp 23099 23100
= 10572 8561
imp 23102 89
all 23103
imp 23104 89
+ 8566 1974
= 142 23106
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
imp 23105 23111
imp 23112 89
= 9426 8576
imp 23114 89
all 23115
imp 23116 89
+ 8581 1785
= 17 23118
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
imp 23117 23123
imp 23124 89
imp 23125 89
imp 23113 23126
imp 23127 89
imp 23128 89
imp 9599 23129
imp 23130 89
imp 23131 89
imp 1972 23132
imp 23133 89
imp 23134 89
imp 1960 23135
imp 23136 89
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
all 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
= 10642 8766
imp 23150 89
all 23151
imp 23152 89
+ 8771 2235
= 142 23154
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
imp 23153 23159
imp 23160 89
= 10572 8781
imp 23162 89
all 23163
imp 23164 89
+ 8786 1974
= 17 23166
imp 23167 89
all 23168
imp 23169 89
imp 23170 89
imp 23165 23171
imp 23172 89
imp 23173 89
imp 23161 23174
imp 23175 89
imp 23176 89
imp 9676 23177
imp 23178 89
imp 23179 89
imp 1972 23180
imp 23181 89
imp 23182 89
imp 1960 23183
imp 23184 89
imp 23185 89
all 23186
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
= 2494 8766
imp 23198 89
all 23199
imp 23200 89
+ 8771 550
= 142 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23201 23207
imp 23208 89
imp 23209 8795
imp 23210 89
imp 23211 89
imp 9676 23212
imp 23213 89
imp 23214 89
imp 1972 23215
imp 23216 89
imp 23217 89
imp 1960 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 18245 89
imp 12430 23233
imp 23234 89
imp 23232 23235
imp 23197 23236
+ 2774 1
= 23238 9764
imp 23239 89
all 23240
imp 23241 89
+ 9769 2040
= 142 23243
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 23242 23248
imp 23249 89
= 10642 9779
imp 23251 89
all 23252
imp 23253 89
+ 9784 2235
= 17 23255
imp 23256 89
all 23257
imp 23258 89
imp 23259 89
imp 23254 23260
imp 23261 89
imp 23262 89
imp 23250 23263
imp 23264 89
imp 23265 89
imp 9761 23266
imp 23267 89
imp 23268 89
imp 1972 23269
imp 23270 89
imp 23271 89
imp 1960 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
all 23278
imp 23279 89
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
= 550 5
imp 12930 89
imp 23287 23288
imp 23289 89
imp 9864 23290
imp 23286 23291
all 23292
+ 9762 1
= 23294 11304
imp 23295 89
all 23296
imp 23297 89
+ 11309 2056
= 142 23299
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
imp 23298 23304
imp 23305 89
imp 23306 21435
imp 23307 89
imp 23308 89
imp 11302 23309
imp 23310 89
imp 23311 89
imp 1972 23312
imp 23313 89
imp 23314 89
imp 1960 23315
imp 23316 89
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
= 2575 11304
imp 23330 89
all 23331
imp 23332 89
+ 11309 392
= 142 23334
imp 23335 89
all 23336
imp 23337 89
imp 23338 89
imp 23333 23339
imp 23340 89
imp 23341 12565
imp 23342 89
imp 23343 89
imp 11302 23344
imp 23345 89
imp 23346 89
imp 1972 23347
imp 23348 89
imp 23349 89
imp 1960 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 23355 89
all 23356
imp 23357 89
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
all 23362
imp 23363 89
= 602 5
imp 23365 963
imp 23366 89
imp 23364 23367
imp 23329 23368
all 23369
all 23370
= 2476 11538
imp 23372 89
all 23373
imp 23374 89
+ 11543 602
= 142 23376
imp 23377 89
all 23378
imp 23379 89
imp 23380 89
imp 23375 23381
imp 23382 89
= 2494 11553
imp 23384 89
all 23385
imp 23386 89
+ 11558 550
= 17 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 23387 23393
imp 23394 89
imp 23395 89
imp 23383 23396
imp 23397 89
imp 23398 89
imp 11536 23399
imp 23400 89
imp 23401 89
imp 1972 23402
imp 23403 89
imp 23404 89
imp 1960 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 11536 12611
imp 23420 89
imp 23421 89
imp 1972 23422
imp 23423 89
imp 23424 89
imp 1960 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
all 23437
imp 23438 89
imp 23439 965
imp 23419 23440
all 23441
all 23442
all 23443
imp 8873 2867
imp 23445 89
imp 23446 89
imp 1972 23447
imp 23448 89
imp 23449 89
imp 1960 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 23464 965
imp 8893 23465
all 23466
all 23467
all 23468
all 23469
spec 3024 550 4256
spec 23470 392 23471
spec 23444 255 23472
spec 23371 142 23473
spec 23293 5 23474
spec 23237 1 23475
mp 23149 23476 4256
imp 1978 3275
all 23478
all 23479
all 23480
all 23481
all 23482
imp 23483 22690
imp 23484 89
imp 23485 89
imp 1972 23486
imp 23487 89
imp 23488 89
imp 1960 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
subst 23503 6193 392 11268 4256
mp 9667 23477 23504
mp 7166 4256 4256
intro 23506
intro 23507
mp 23101 23505 23508
intro 23509
dne 23510
= 23079 3389
imp 23512 89
all 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
= 23088 10050
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
imp 23525 89
imp 23518 23526
imp 23527 89
mp 23099 4256 4256
intro 23529
intro 23530
mp 23101 23505 23531
intro 23532
dne 23533
+ 21385 3028
+ 23535 3374
+ 602 3376
= 23536 23537
imp 23538 89
all 23539
imp 23540 89
imp 23541 89
all 23542
imp 23543 89
+ 23061 3039
+ 23545 3374
= 23546 3389
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
all 23551
imp 23552 89
imp 23553 89
imp 23544 23554
imp 23555 89
+ 3029 2324
= 23557 2327
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
+ 3040 2324
= 23565 2336
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23572 89
imp 23564 23573
imp 23574 89
all 23575
spec 3053 550 4256
spec 23576 255 23577
spec 23556 142 23578
subst 23528 255 5 23534 23579
subst 23098 142 1 23511 23580
subst 23073 51 127 23077 23581
subst 22987 0 17 23050 23582
intro 23583
intro 23584
gen 23585
gen 23586
gen 23587
gen 23588
mp 22960 22961 23589
= 2575 2235
imp 23591 89
all 23592
imp 23593 89
imp 3875 89
imp 23594 23595
imp 23596 89
= 10317 3171
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
= 10325 3182
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
all 23609
imp 23610 89
imp 23611 89
imp 23604 23612
imp 23613 89
imp 23614 89
imp 23597 23615
imp 23616 89
imp 23617 89
imp 8613 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
imp 23623 89
all 23624
imp 10085 8213
all 23626
all 23627
all 23628
all 23629
all 23630
imp 23631 10122
imp 23632 89
imp 23633 89
imp 1972 23634
imp 23635 89
imp 23636 89
imp 1960 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
imp 23648 89
all 23649
imp 23650 89
= 2494 2040
imp 23652 89
all 23653
imp 23654 89
imp 23655 10404
imp 23656 89
+ 602 2059
= 10407 23658
imp 23659 89
all 23660
imp 23661 89
imp 23662 89
all 23663
imp 23664 89
imp 23665 10425
imp 23666 89
imp 23667 89
imp 23657 23668
imp 23669 89
imp 23670 89
imp 8818 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
all 23677
imp 23678 89
imp 23651 23679
imp 10218 8420
all 23681
all 23682
all 23683
all 23684
all 23685
imp 23686 10259
imp 23687 89
imp 23688 89
imp 1972 23689
imp 23690 89
imp 23691 89
imp 1960 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
imp 9755 8867
all 23707
all 23708
all 23709
all 23710
all 23711
imp 23712 9844
imp 23713 89
imp 23714 89
imp 1972 23715
imp 23716 89
imp 23717 89
imp 1960 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
imp 23732 10963
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
all 23738
imp 23739 89
imp 23706 23740
all 23741
spec 11114 142 11116
spec 23742 127 23743
spec 23680 17 23744
mp 22770 23745 4256
* 1785 392
* 2053 3370
+ 23747 23748
+ 23749 2324
= 23750 10190
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
all 23755
imp 23756 89
+ 21459 22962
+ 23758 2324
= 23759 2327
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
imp 23757 23767
imp 23768 89
* 2053 23747
+ 3206 23770
+ 23771 2247
= 23772 3144
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
all 23777
imp 23778 89
* 1785 550
+ 3194 23780
+ 23781 2247
= 23782 3156
imp 23783 89
all 23784
imp 23785 89
imp 23786 89
all 23787
imp 23788 89
imp 23789 89
imp 23779 23790
imp 23791 89
+ 8390 3233
= 1973 23793
imp 23794 89
all 23795
imp 23796 89
imp 23797 8867
all 23798
all 23799
all 23800
all 23801
all 23802
+ 2438 2056
s 23804
* 23805 127
s 23806
= 2575 23807
imp 23808 89
all 23809
imp 23810 89
* 1 23807
+ 23812 392
= 142 23813
imp 23814 89
all 23815
imp 23816 89
imp 23817 89
imp 23811 23818
imp 23819 89
* 23805 5
s 23821
= 1973 23822
imp 23823 89
all 23824
imp 23825 89
* 1 23822
+ 23827 255
= 17 23828
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
imp 23826 23833
imp 23834 89
imp 23835 89
imp 23820 23836
imp 23837 89
imp 23838 89
imp 23803 23839
imp 23840 89
imp 23841 89
imp 1972 23842
imp 23843 89
imp 23844 89
imp 1960 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
+ 550 2163
= 10939 23860
imp 23861 89
all 23862
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
+ 392 2163
= 10948 23868
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 23867 23876
imp 23877 89
imp 23878 89
imp 12296 23879
imp 23880 89
imp 23881 89
imp 23859 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
+ 3245 2438
s 23890
= 1973 23891
imp 23892 89
all 23893
imp 23894 89
imp 23895 8420
all 23896
all 23897
all 23898
all 23899
all 23900
+ 2160 2235
s 23902
s 23903
* 23904 127
s 23905
= 2476 23906
imp 23907 89
all 23908
imp 23909 89
* 1 23906
+ 23911 602
= 142 23912
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
imp 23910 23917
imp 23918 89
* 23904 5
s 23920
= 2494 23921
imp 23922 89
all 23923
imp 23924 89
* 1 23921
+ 23926 550
= 17 23927
imp 23928 89
all 23929
imp 23930 89
imp 23931 89
imp 23925 23932
imp 23933 89
imp 23934 89
imp 23919 23935
imp 23936 89
imp 23937 89
imp 23901 23938
imp 23939 89
imp 23940 89
imp 1972 23941
imp 23942 89
imp 23943 89
imp 1960 23944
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
+ 8183 3302
s 23959
= 1973 23960
imp 23961 89
all 23962
imp 23963 89
imp 23964 8661
all 23965
all 23966
all 23967
all 23968
all 23969
+ 2426 2040
s 23971
s 23972
* 23973 127
s 23974
= 9426 23975
imp 23976 89
all 23977
imp 23978 89
* 1 23975
+ 23980 1785
= 142 23981
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
imp 23979 23986
imp 23987 89
* 23973 5
s 23989
= 1973 23990
imp 23991 89
all 23992
imp 23993 89
* 1 23990
+ 23995 255
= 17 23996
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
imp 23994 24001
imp 24002 89
imp 24003 89
imp 23988 24004
imp 24005 89
imp 24006 89
imp 23970 24007
imp 24008 89
imp 24009 89
imp 1972 24010
imp 24011 89
imp 24012 89
imp 1960 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
all 24025
imp 24026 89
+ 8631 3245
= 1973 24028
imp 24029 89
all 24030
imp 24031 89
imp 24032 11041
all 24033
all 24034
all 24035
all 24036
all 24037
s 3303
* 24039 127
s 24040
= 2575 24041
imp 24042 89
all 24043
imp 24044 89
* 1 24041
+ 24046 392
= 142 24047
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
imp 24045 24052
imp 24053 89
* 24039 5
s 24055
= 1973 24056
imp 24057 89
all 24058
imp 24059 89
* 1 24056
+ 24061 255
= 17 24062
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
imp 24060 24067
imp 24068 89
imp 24069 89
imp 24054 24070
imp 24071 89
imp 24072 89
imp 24038 24073
imp 24074 89
imp 24075 89
imp 1972 24076
imp 24077 89
imp 24078 89
imp 1960 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 12324 11076
imp 24094 89
+ 602 4180
= 11079 24096
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
all 24101
imp 24102 89
imp 24103 11097
imp 24104 89
imp 24105 89
imp 24095 24106
imp 24107 89
imp 24108 89
imp 24093 24109
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 24027 24117
s 23793
= 1973 24119
imp 24120 89
all 24121
imp 24122 89
imp 24123 8867
all 24124
all 24125
all 24126
all 24127
all 24128
s 23805
* 24130 127
s 24131
= 2575 24132
imp 24133 89
all 24134
imp 24135 89
* 1 24132
+ 24137 392
= 142 24138
imp 24139 89
all 24140
imp 24141 89
imp 24142 89
imp 24136 24143
imp 24144 89
* 24130 5
s 24146
= 1973 24147
imp 24148 89
all 24149
imp 24150 89
* 1 24147
+ 24152 255
= 17 24153
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
imp 24151 24158
imp 24159 89
imp 24160 89
imp 24145 24161
imp 24162 89
imp 24163 89
imp 24129 24164
imp 24165 89
imp 24166 89
imp 1972 24167
imp 24168 89
imp 24169 89
imp 1960 24170
imp 24171 89
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
all 24179
imp 24180 89
imp 24181 89
all 24182
imp 24183 89
+ 8837 8183
= 1973 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 11997
all 24190
all 24191
all 24192
all 24193
all 24194
+ 3233 2426
s 24196
* 24197 127
s 24198
= 2575 24199
imp 24200 89
all 24201
imp 24202 89
* 1 24199
+ 24204 392
= 142 24205
imp 24206 89
all 24207
imp 24208 89
imp 24209 89
imp 24203 24210
imp 24211 89
* 24197 5
s 24213
= 1973 24214
imp 24215 89
all 24216
imp 24217 89
* 1 24214
+ 24219 255
= 17 24220
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
imp 24218 24225
imp 24226 89
imp 24227 89
imp 24212 24228
imp 24229 89
imp 24230 89
imp 24195 24231
imp 24232 89
imp 24233 89
imp 1972 24234
imp 24235 89
imp 24236 89
imp 1960 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
all 24249
imp 24250 89
+ 2901 2439
+ 255 2441
= 24252 24253
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
+ 2912 2439
+ 142 2441
= 24261 24262
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
imp 24260 24270
imp 24271 89
imp 24272 89
imp 12409 24273
imp 24274 89
imp 24275 89
imp 24251 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
imp 24184 24284
all 24285
imp 2778 11041
all 24287
all 24288
all 24289
all 24290
all 24291
imp 24292 2819
imp 24293 89
imp 24294 89
imp 1972 24295
imp 24296 89
imp 24297 89
imp 1960 24298
imp 24299 89
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
= 184 11967
imp 24313 89
all 24314
imp 24315 89
= 7 11967
imp 24317 89
all 24318
imp 24319 89
imp 24320 89
imp 24316 24321
imp 24322 89
v n26
* 24324 5
+ 2055 24325
* 24324 1
+ 127 24327
= 24326 24328
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
+ 2069 24325
+ 17 24327
= 24336 24337
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 24335 24345
imp 24346 89
imp 24347 89
imp 24323 24348
imp 24349 89
imp 2039 24350
imp 2024 24351
imp 2008 24352
imp 1993 24353
imp 2425 24354
all 24355
all 24356
all 24357
all 24358
all 24359
imp 24360 2867
imp 24361 89
imp 24362 89
imp 1972 24363
imp 24364 89
imp 24365 89
imp 1960 24366
imp 24367 89
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
all 24372
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
+ 2901 3444
+ 255 3446
= 24381 24382
imp 24383 89
all 24384
imp 24385 89
imp 24386 89
all 24387
imp 24388 89
+ 2912 3444
+ 142 3446
= 24390 24391
imp 24392 89
all 24393
imp 24394 89
imp 24395 89
all 24396
imp 24397 89
imp 24398 89
imp 24389 24399
imp 24400 89
imp 24401 89
imp 12458 24402
imp 24403 89
imp 24404 89
imp 24380 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
all 24411
imp 24412 89
imp 24312 24413
all 24414
all 24415
+ 1785 392
spec 2940 1974 4256
spec 24416 24417 24418
spec 24286 127 24419
spec 24118 17 24420
imp 1978 8661
all 24422
all 24423
all 24424
all 24425
all 24426
imp 24427 9956
imp 24428 89
imp 24429 89
imp 1972 24430
imp 24431 89
imp 24432 89
imp 1960 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
+ 1785 545
s 24417
+ 1974 2493
= 24450 1
+ 392 1785
+ 51 24452
+ 1974 550
s 24454
= 1 24455
= 24455 1
+ 24452 51
+ 550 1974
+ 24459 51
= 24460 1
+ 51 1785
+ 392 24462
spec 11190 1785 11197
+ 1785 51
+ 392 24465
+ 1974 51
+ 550 24467
= 24468 9039
+ 1974 1
+ 1 1974
= 24470 24471
spec 15 1785 4256
spec 24472 51 24473
refl 24466
law 24475
subst 24469 24465 24462 24474 24476
+ 24459 1
+ 550 24470
= 24478 24479
spec 11217 1785 11218
spec 24480 51 24481
subst 24461 24466 24463 24477 24482
subst 24461 24463 24453 24464 24483
s 24452
= 1 24460
+ 24452 0
s 24487
+ 24459 0
s 24489
= 24490 208
add0 24452
law 24492
refl 24488
law 24494
subst 24491 24487 24452 24493 24495
addS 24452 0
law 24497
subst 24461 24488 24485 24496 24498
refl 24458
law 24500
subst 24486 24458 24485 24499 24501
= 24455 208
spec 24472 392 24473
refl 24449
law 24505
subst 24503 24417 24452 24504 24506
subst 24457 24485 24458 24502 24507
subst 24457 24458 24453 24484 24508
subst 24456 24449 24453 24509 24506
+ 1785 11244
+ 1974 11186
= 24512 1
+ 51 24417
+ 51 24454
= 24515 445
refl 24514
law 24517
subst 24516 24417 24452 24504 24518
+ 1974 445
+ 51 24470
= 24520 24521
+ 2235 8
+ 2235 1
+ 5 24524
= 24523 24525
all 24526
spec 34 1785 4256
spec 24527 51 24528
spec 24522 392 24529
subst 24513 24514 24453 24519 24530
= 24450 24470
refl 24448
law 24533
subst 24532 545 11244 11278 24534
subst 24451 24511 24453 24531 24535
subst 24451 24453 24449 24510 24536
subst 24447 24448 24449 24537 4256
mp 23958 24421 24538
* 2053 3206
+ 3152 24540
+ 24541 2057
+ 392 2059
= 24542 24543
imp 24544 89
all 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
+ 3193 3140
+ 24551 2057
= 24552 10408
imp 24553 89
all 24554
imp 24555 89
imp 24556 89
all 24557
imp 24558 89
imp 24559 89
imp 24550 24560
imp 24561 89
* 2040 1785
* 2053 3152
+ 24563 24564
+ 24565 2161
= 24566 23860
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
* 2040 602
+ 24574 3139
+ 24575 2161
= 24576 23868
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
imp 24573 24584
imp 24585 89
+ 1785 2163
= 2162 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
all 24592
imp 24593 89
+ 602 2163
= 2172 24595
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
imp 24594 24603
imp 24604 89
* 2040 255
* 2053 21687
+ 24606 24607
+ 24608 2161
= 24609 2164
imp 24610 89
all 24611
imp 24612 89
imp 24613 89
all 24614
imp 24615 89
* 2040 142
+ 24617 8974
+ 24618 2161
= 24619 2173
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
all 24624
imp 24625 89
imp 24626 89
imp 24616 24627
imp 24628 89
* 2056 392
* 2053 24606
+ 24630 24631
+ 24632 4178
= 24633 11089
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
* 2056 255
* 2040 392
+ 24641 24642
+ 24643 4178
= 24644 4181
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
imp 24640 24652
imp 24653 89
+ 12240 4178
+ 1974 4180
= 24655 24656
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
+ 12249 4178
+ 1785 4180
= 24664 24665
imp 24666 89
all 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
imp 24663 24673
imp 24674 89
+ 12262 4178
= 24676 24096
imp 24677 89
all 24678
imp 24679 89
imp 24680 89
all 24681
imp 24682 89
+ 12271 4178
= 24684 4190
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 24691 89
imp 24683 24692
imp 24693 89
* 2053 24563
+ 5009 24695
+ 24696 4178
= 24697 24096
imp 24698 89
all 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
* 2056 1785
+ 24705 8020
+ 24706 4178
= 24707 4190
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
all 24712
imp 24713 89
imp 24714 89
imp 24704 24715
imp 24716 89
imp 24694 24717
imp 24675 24718
imp 24654 24719
* 2160 550
* 2053 24630
+ 24721 24722
+ 24723 2439
= 24724 24253
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
* 2160 392
* 2056 550
+ 24732 24733
+ 24734 2439
= 24735 24262
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
imp 24731 24743
imp 24744 89
+ 2962 2439
+ 2235 2441
= 24746 24747
imp 24748 89
all 24749
imp 24750 89
imp 24751 89
all 24752
imp 24753 89
+ 2975 2439
+ 1974 2441
= 24755 24756
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 24763 89
imp 24754 24764
imp 24765 89
* 2160 2235
* 2053 5009
+ 24767 24768
+ 24769 2439
= 24770 2442
imp 24771 89
all 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
* 2160 1974
+ 24778 8220
+ 24779 2439
= 24780 2451
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
imp 24777 24788
imp 24789 89
imp 2461 24790
imp 24766 24791
imp 24745 24792
all 24793
* 2426 602
* 2053 24721
+ 24795 24796
+ 24797 3444
+ 392 3446
= 24798 24799
imp 24800 89
all 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
* 2426 550
* 2160 602
+ 24807 24808
+ 24809 3444
= 24810 24391
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
all 24815
imp 24816 89
imp 24817 89
imp 24806 24818
imp 24819 89
+ 12335 3444
+ 2040 3446
= 24821 24822
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
+ 12344 3444
+ 2235 3446
= 24830 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
all 24836
imp 24837 89
imp 24838 89
imp 24829 24839
imp 24840 89
+ 12356 3444
= 24842 3447
imp 24843 89
all 24844
imp 24845 89
imp 24846 89
all 24847
imp 24848 89
+ 12365 3444
= 24850 3456
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 24849 24858
imp 24859 89
* 2426 2040
* 2053 24767
+ 24861 24862
+ 24863 3444
= 24864 3447
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
all 24869
imp 24870 89
* 2426 2235
+ 24872 8427
+ 24873 3444
= 24874 3456
imp 24875 89
all 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
imp 24871 24882
imp 24883 89
imp 24860 24884
imp 24841 24885
imp 24820 24886
all 24887
all 24888
* 2438 1785
* 2053 24795
+ 24890 24891
+ 24892 4636
+ 255 4638
= 24893 24894
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
all 24899
imp 24900 89
* 2438 602
* 2426 1785
+ 24902 24903
+ 24904 4636
+ 142 4638
= 24905 24906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
all 24911
imp 24912 89
imp 24913 89
imp 24901 24914
imp 24915 89
+ 3169 4636
+ 2056 4638
= 24917 24918
imp 24919 89
all 24920
imp 24921 89
imp 24922 89
all 24923
imp 24924 89
+ 3180 4636
+ 2040 4638
= 24926 24927
imp 24928 89
all 24929
imp 24930 89
imp 24931 89
all 24932
imp 24933 89
imp 24934 89
imp 24925 24935
imp 24936 89
* 2438 2056
* 2053 24861
+ 24938 24939
+ 24940 4636
= 24941 4639
imp 24942 89
all 24943
imp 24944 89
imp 24945 89
all 24946
imp 24947 89
* 2438 2040
+ 24949 7702
+ 24950 4636
= 24951 4648
imp 24952 89
all 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 24958 89
imp 24948 24959
imp 24960 89
imp 4658 24961
imp 24937 24962
imp 24916 24963
all 24964
all 24965
all 24966
* 3302 1974
* 2053 24890
+ 24968 24969
+ 24970 3246
+ 255 3248
= 24971 24972
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
all 24977
imp 24978 89
* 3302 1785
+ 24980 8963
+ 24981 3246
+ 142 3248
= 24982 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
imp 24979 24991
imp 24992 89
+ 17724 3246
+ 2160 3248
= 24994 24995
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
all 25000
imp 25001 89
+ 19385 3246
+ 392 3248
= 25003 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
imp 25002 25012
imp 25013 89
* 3302 2160
* 2438 392
* 2053 25016
+ 25015 25017
+ 25018 3246
= 25019 3249
imp 25020 89
all 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
* 3302 392
+ 25027 7835
+ 25028 3246
= 25029 3258
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 25036 89
imp 25026 25037
imp 25038 89
imp 3268 25039
imp 25014 25040
imp 24993 25041
all 25042
all 25043
all 25044
all 25045
* 3233 2235
* 2053 24968
+ 25047 25048
+ 25049 8184
+ 255 8186
= 25050 25051
imp 25052 89
all 25053
imp 25054 89
imp 25055 89
all 25056
imp 25057 89
* 3233 1974
* 3302 2235
+ 25059 25060
+ 25061 8184
+ 142 8186
= 25062 25063
imp 25064 89
all 25065
imp 25066 89
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
imp 25058 25071
imp 25072 89
* 371 2235
* 2053 1974
+ 25074 25075
+ 25076 8184
+ 550 8186
= 25077 25078
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
+ 2235 12459
+ 25086 8184
+ 392 8186
= 25087 25088
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 25085 25096
imp 25097 89
* 3233 550
* 2053 25027
+ 25099 25100
+ 25101 8184
= 25102 8187
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
* 3233 392
* 3302 550
+ 25110 25111
+ 25112 8184
= 25113 8196
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
imp 25109 25121
imp 25122 89
imp 8206 25123
imp 25098 25124
imp 25073 25125
all 25126
all 25127
all 25128
all 25129
all 25130
* 3245 2040
* 3233 602
* 2053 25133
+ 25132 25134
+ 25135 8391
+ 255 8393
= 25136 25137
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
* 3245 602
* 3233 2040
+ 25145 25146
+ 25147 8391
+ 142 8393
= 25148 25149
imp 25150 89
all 25151
imp 25152 89
imp 25153 89
all 25154
imp 25155 89
imp 25156 89
imp 25144 25157
imp 25158 89
* 371 2040
+ 25160 3168
+ 25161 8391
+ 550 8393
= 25162 25163
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
+ 2040 3179
+ 25171 8391
+ 392 8393
= 25172 25173
imp 25174 89
all 25175
imp 25176 89
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
imp 25170 25181
imp 25182 89
* 3245 550
* 2053 25110
+ 25184 25185
+ 25186 8391
= 25187 8394
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
* 3245 392
+ 25195 25099
+ 25196 8391
= 25197 8403
imp 25198 89
all 25199
imp 25200 89
imp 25201 89
all 25202
imp 25203 89
imp 25204 89
imp 25194 25205
imp 25206 89
imp 8413 25207
imp 25183 25208
imp 25159 25209
all 25210
all 25211
all 25212
all 25213
all 25214
all 25215
* 8183 1785
* 2053 25145
+ 25217 25218
+ 25219 8632
+ 255 8634
= 25220 25221
imp 25222 89
all 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
* 8183 602
* 3245 1785
+ 25229 25230
+ 25231 8632
+ 142 8634
= 25232 25233
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
imp 25228 25241
imp 25242 89
+ 3169 8632
+ 550 8634
= 25244 25245
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
all 25250
imp 25251 89
+ 3180 8632
+ 392 8634
= 25253 25254
imp 25255 89
all 25256
imp 25257 89
imp 25258 89
all 25259
imp 25260 89
imp 25261 89
imp 25252 25262
imp 25263 89
* 8183 550
* 2053 25195
+ 25265 25266
+ 25267 8632
= 25268 8635
imp 25269 89
all 25270
imp 25271 89
imp 25272 89
all 25273
imp 25274 89
* 8183 392
+ 25276 25184
+ 25277 8632
= 25278 8644
imp 25279 89
all 25280
imp 25281 89
imp 25282 89
all 25283
imp 25284 89
imp 25285 89
imp 25275 25286
imp 25287 89
imp 8654 25288
imp 25264 25289
imp 25243 25290
all 25291
all 25292
all 25293
all 25294
all 25295
all 25296
all 25297
* 8390 1785
+ 25299 3141
+ 25300 8838
+ 255 8840
= 25301 25302
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
all 25307
imp 25308 89
* 8390 602
+ 25310 3153
+ 25311 8838
+ 142 8840
= 25312 25313
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 25309 25321
imp 25322 89
+ 3169 8838
+ 550 8840
= 25324 25325
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
+ 3180 8838
+ 392 8840
= 25333 25334
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
imp 25332 25342
imp 25343 89
* 8390 550
+ 25345 3195
+ 25346 8838
= 25347 8841
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
* 8390 392
+ 25355 3206
+ 25356 8838
= 25357 8850
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
imp 25354 25365
imp 25366 89
imp 8860 25367
imp 25344 25368
imp 25323 25369
all 25370
all 25371
all 25372
all 25373
all 25374
all 25375
all 25376
all 25377
+ 3142 11012
+ 255 11014
= 25379 25380
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
all 25385
imp 25386 89
+ 3154 11012
+ 142 11014
= 25388 25389
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
imp 25387 25397
imp 25398 89
+ 3169 11012
+ 550 11014
= 25400 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
+ 3180 11012
+ 392 11014
= 25409 25410
imp 25411 89
all 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 25408 25418
imp 25419 89
+ 3196 11012
= 25421 11015
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
+ 3207 11012
= 25429 11024
imp 25430 89
all 25431
imp 25432 89
imp 25433 89
all 25434
imp 25435 89
imp 25436 89
imp 25428 25437
imp 25438 89
imp 11034 25439
imp 25420 25440
imp 25399 25441
all 25442
all 25443
all 25444
all 25445
all 25446
all 25447
all 25448
all 25449
all 25450
spec 3231 2040 4256
spec 25451 1974 25452
spec 25378 1785 25453
spec 25298 127 25454
spec 25216 17 25455
spec 25131 550 25456
spec 25046 392 25457
spec 24967 5 25458
spec 24889 1 25459
spec 24794 255 25460
spec 24720 142 25461
imp 23712 9796
imp 25463 89
imp 25464 89
imp 1972 25465
imp 25466 89
imp 25467 89
imp 1960 25468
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
imp 25479 89
all 25480
imp 25481 89
imp 11296 11041
all 25483
all 25484
all 25485
all 25486
all 25487
imp 25488 11458
imp 25489 89
imp 25490 89
imp 1972 25491
imp 25492 89
imp 25493 89
imp 1960 25494
imp 25495 89
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
all 25500
imp 25501 89
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
= 2494 24041
imp 25509 89
all 25510
imp 25511 89
+ 24046 550
= 142 25513
imp 25514 89
all 25515
imp 25516 89
imp 25517 89
imp 25512 25518
imp 25519 89
imp 25520 24070
imp 25521 89
imp 25522 89
imp 24038 25523
imp 25524 89
imp 25525 89
imp 1972 25526
imp 25527 89
imp 25528 89
imp 1960 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
imp 25534 89
all 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
all 25541
imp 25542 89
= 24644 4190
imp 25544 89
all 25545
imp 25546 89
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
imp 24640 25551
imp 25552 89
imp 25543 25553
imp 25508 25554
imp 11530 11997
all 25556
all 25557
all 25558
all 25559
all 25560
imp 25561 11630
imp 25562 89
imp 25563 89
imp 1972 25564
imp 25565 89
imp 25566 89
imp 1960 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
all 25576
imp 25577 89
imp 25578 89
all 25579
imp 25580 89
= 24724 2442
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
all 25586
imp 25587 89
= 24735 2451
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
all 25593
imp 25594 89
imp 25595 89
imp 25588 25596
imp 25597 89
imp 24251 25598
imp 25581 25599
all 25600
imp 11702 24354
all 25602
all 25603
all 25604
all 25605
all 25606
imp 25607 11800
imp 25608 89
imp 25609 89
imp 1972 25610
imp 25611 89
imp 25612 89
imp 1960 25613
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
+ 11011 8390
= 1973 25628
imp 25629 89
all 25630
imp 25631 89
imp 25632 24354
all 25633
all 25634
all 25635
all 25636
all 25637
* 23891 127
s 25639
= 2575 25640
imp 25641 89
all 25642
imp 25643 89
* 1 25640
+ 25645 392
= 142 25646
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 25644 25651
imp 25652 89
* 23891 5
s 25654
= 1973 25655
imp 25656 89
all 25657
imp 25658 89
* 1 25655
+ 25660 255
= 17 25661
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
imp 25659 25666
imp 25667 89
imp 25668 89
imp 25653 25669
imp 25670 89
imp 25671 89
imp 25638 25672
imp 25673 89
imp 25674 89
imp 1972 25675
imp 25676 89
imp 25677 89
imp 1960 25678
imp 25679 89
imp 25680 89
all 25681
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
* 2160 142
* 2053 25693
+ 24795 25694
+ 25695 3444
= 25696 3447
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
all 25701
imp 25702 89
* 2426 142
+ 25704 24808
+ 25705 3444
= 25706 3456
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
imp 25703 25714
imp 25715 89
imp 25692 25716
imp 25627 25717
all 25718
all 25719
= 184 24324
imp 25721 89
all 25722
imp 25723 89
= 7 24324
imp 25725 89
all 25726
imp 25727 89
imp 25728 89
imp 25724 25729
imp 25730 89
v n27
* 25732 5
+ 2055 25733
* 25732 1
+ 127 25735
= 25734 25736
imp 25737 89
all 25738
imp 25739 89
imp 25740 89
all 25741
imp 25742 89
+ 2069 25733
+ 17 25735
= 25744 25745
imp 25746 89
all 25747
imp 25748 89
imp 25749 89
all 25750
imp 25751 89
imp 25752 89
imp 25743 25753
imp 25754 89
imp 25755 89
imp 25731 25756
imp 25757 89
imp 2039 25758
imp 2024 25759
imp 2008 25760
imp 1993 25761
imp 11889 25762
all 25763
all 25764
all 25765
all 25766
all 25767
imp 25768 12031
imp 25769 89
imp 25770 89
imp 1972 25771
imp 25772 89
imp 25773 89
imp 1960 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 25779 89
all 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
all 25786
imp 25787 89
+ 11967 8631
= 1973 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 25762
all 25794
all 25795
all 25796
all 25797
all 25798
* 23960 127
s 25800
= 2575 25801
imp 25802 89
all 25803
imp 25804 89
* 1 25801
+ 25806 392
= 142 25807
imp 25808 89
all 25809
imp 25810 89
imp 25811 89
imp 25805 25812
imp 25813 89
* 23960 5
s 25815
= 1973 25816
imp 25817 89
all 25818
imp 25819 89
* 1 25816
+ 25821 255
= 17 25822
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
imp 25820 25827
imp 25828 89
imp 25829 89
imp 25814 25830
imp 25831 89
imp 25832 89
imp 25799 25833
imp 25834 89
imp 25835 89
imp 1972 25836
imp 25837 89
imp 25838 89
imp 1960 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
* 2438 255
* 2053 25704
+ 25854 25855
+ 25856 4636
= 25857 4639
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
* 2438 142
* 2426 255
+ 25865 25866
+ 25867 4636
= 25868 4648
imp 25869 89
all 25870
imp 25871 89
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
imp 25864 25876
imp 25877 89
imp 25853 25878
imp 25788 25879
all 25880
all 25881
all 25882
spec 25883 127 4256
spec 25720 17 25884
spec 25601 5 25885
spec 25555 1 25886
mp 25482 25887 4256
mp 23859 25888 4256
mp 24629 25462 25889
mp 24605 25890 4256
mp 23878 25891 4256
intro 25892
mp 23878 4256 4256
intro 25894
intro 25895
mp 23880 4256 25896
intro 25897
dne 25898
mp 23878 25893 25899
intro 25900
mp 12296 4256 4256
intro 25902
intro 25903
mp 23880 4256 25904
intro 25905
dne 25906
mp 12296 25901 25907
intro 25908
mp 23881 4256 4256
intro 25910
intro 25911
mp 23883 4256 25912
intro 25913
dne 25914
mp 23881 25909 25915
intro 25916
mp 23859 4256 4256
intro 25918
intro 25919
mp 23883 4256 25920
intro 25921
dne 25922
mp 23859 25917 25923
intro 25924
mp 23884 25925 4256
mp 24586 4256 25926
intro 25927
gen 25928
mp 23886 4256 25929
intro 25930
dne 25931
mp 24562 4256 25932
intro 25933
gen 25934
mp 23889 24539 25935
intro 25936
dne 25937
intro 25938
mp 23614 4256 4256
intro 25940
intro 25941
mp 23616 4256 25942
intro 25943
dne 25944
mp 23614 25939 25945
intro 25946
mp 23597 4256 4256
intro 25948
intro 25949
mp 23616 4256 25950
intro 25951
dne 25952
mp 23597 25947 25953
intro 25954
mp 23617 4256 4256
intro 25956
intro 25957
mp 23619 4256 25958
intro 25959
dne 25960
mp 23617 25955 25961
intro 25962
mp 8613 4256 4256
intro 25964
intro 25965
mp 23619 4256 25966
intro 25967
dne 25968
mp 8613 25963 25969
intro 25970
mp 23620 25971 4256
mp 23792 4256 25972
intro 25973
gen 25974
mp 23622 4256 25975
intro 25976
dne 25977
mp 23769 4256 25978
intro 25979
gen 25980
mp 23625 23746 25981
intro 25982
dne 25983
intro 25984
intro 25985
gen 25986
gen 25987
gen 25988
gen 25989
intro 25990
gen 25991
mp 22845 23590 25992
intro 25993
gen 25994
gen 25995
gen 25996
gen 25997
mp 3411 22744 25998
intro 25999
+ 2055 2249
= 3197 26001
imp 26002 89
all 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
* 2053 3193
+ 24574 26009
+ 26010 2057
+ 12240 2059
= 26011 26012
imp 26013 89
all 26014
imp 26015 89
imp 26016 89
all 26017
imp 26018 89
= 12241 2071
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
= 26011 2071
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26026 26033
imp 26019 26034
* 2053 24574
+ 24705 26036
+ 26037 2161
= 26038 2164
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
+ 127 2161
= 26046 2173
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
all 26051
imp 26052 89
= 26038 2173
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
imp 26053 26060
imp 26045 26061
all 26062
+ 142 4178
= 26064 4181
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
all 26069
imp 26070 89
+ 127 4178
= 26072 4190
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
= 26064 4190
imp 26080 89
all 26081
imp 26082 89
imp 26083 89
all 26084
imp 26085 89
imp 26079 26086
imp 26071 26087
all 26088
all 26089
spec 843 1974 4256
spec 26090 21461 26091
spec 26063 2901 26092
spec 26035 5 26093
* 371 3142
* 2053 3154
+ 26095 26096
+ 26097 2247
= 26098 26001
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
+ 26097 2249
= 3197 26106
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
all 26111
imp 26112 89
* 2053 3139
+ 8020 26114
* 371 26115
+ 24563 3643
* 2053 26117
+ 26116 26118
+ 26119 2059
= 26011 26120
imp 26121 89
all 26122
imp 26123 89
imp 26124 89
all 26125
imp 26126 89
+ 26119 2057
= 26128 2071
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
all 26133
imp 26134 89
imp 26135 26033
imp 26127 26136
* 2053 22962
+ 23780 26138
* 371 26139
+ 23747 19632
* 2053 26141
+ 26140 26142
spec 26063 26143 26092
spec 26137 2901 26144
* 1785 2962
* 3168 2975
+ 26146 26147
* 1974 12335
* 17723 12344
+ 26149 26150
= 26151 1
* 392 602
* 392 1785
* 550 602
* 550 1785
+ 26156 26156
+ 26155 26157
+ 26155 26158
+ 26155 26159
+ 26154 26160
+ 26154 26161
+ 26154 26162
+ 26153 26163
+ 26153 26164
+ 26153 26165
+ 26153 26166
+ 26153 26167
+ 26153 26168
* 2053 23780
+ 3140 26170
* 371 26171
+ 3206 19936
* 2053 26173
+ 26172 26174
= 1 26175
= 26175 1
+ 26153 26157
+ 26153 26178
+ 26153 26179
+ 26153 26180
+ 26153 26181
+ 26153 26182
+ 26155 26155
+ 26155 26184
+ 26154 26185
+ 26154 26186
+ 26154 26187
+ 26183 26188
* 602 1974
+ 26190 26190
+ 26156 26191
+ 26156 26192
+ 26156 26193
+ 26156 26194
+ 26156 26195
+ 26156 26196
* 550 1974
* 602 1785
+ 26199 26199
+ 26199 26200
+ 26198 26201
+ 26198 26202
+ 26198 26203
+ 26197 26204
= 26205 1
+ 26182 26188
+ 26153 26207
+ 26196 26204
+ 26156 26209
+ 26156 1
= 26210 26211
= 26209 1
+ 26181 26188
+ 26153 26214
+ 26195 26204
+ 26156 26216
= 26217 26211
= 26216 1
+ 26180 26188
+ 26153 26220
+ 26194 26204
+ 26156 26222
= 26223 26211
= 26222 1
+ 26179 26188
+ 26153 26226
+ 26193 26204
+ 26156 26228
= 26229 26211
= 26228 1
+ 26178 26188
+ 26153 26232
+ 26192 26204
+ 26156 26234
= 26235 26211
= 26234 1
+ 26157 26188
+ 26153 26238
+ 26191 26204
+ 26156 26240
= 26241 26211
= 26240 1
+ 26155 26156
+ 26155 26244
+ 26155 26245
+ 26154 26246
+ 26154 26247
+ 26154 26248
+ 26156 26249
+ 26199 26190
+ 26199 26251
+ 26199 26252
+ 26198 26253
+ 26198 26254
+ 26198 26255
+ 26190 26256
= 26257 1
+ 26156 26248
+ 26154 26259
+ 26190 26255
+ 26198 26261
+ 26198 1
= 26262 26263
= 26261 1
+ 26156 26247
+ 26154 26266
+ 26190 26254
+ 26198 26268
= 26269 26263
= 26268 1
+ 26156 26246
+ 26154 26272
+ 26190 26253
+ 26198 26274
= 26275 26263
= 26274 1
+ 26156 26245
+ 26155 26278
+ 26190 26252
+ 26199 26280
+ 26199 1
= 26281 26282
= 26280 1
+ 26156 26244
+ 26155 26285
+ 26190 26251
+ 26199 26287
= 26288 26282
+ 26190 26282
+ 26190 1
+ 26199 26291
= 26290 26292
* 1785 2235
+ 26294 8
+ 26294 1
+ 5 26296
= 26295 26297
all 26298
spec 34 26156 4256
spec 26299 26155 26300
spec 26293 26156 26301
refl 26286
law 26303
subst 26289 26285 26158 26302 26304
spec 26293 26244 26301
subst 26284 26286 26159 26305 26306
refl 26279
law 26308
subst 26283 26278 26159 26307 26309
spec 26293 26245 26301
subst 26277 26279 26160 26310 26311
refl 26273
law 26313
subst 26276 26272 26160 26312 26314
+ 26190 26263
+ 26198 26291
= 26316 26317
spec 26299 26154 26300
spec 26318 26246 26319
subst 26271 26273 26161 26315 26320
refl 26267
law 26322
subst 26270 26266 26161 26321 26323
spec 26318 26247 26319
subst 26265 26267 26162 26324 26325
refl 26260
law 26327
subst 26264 26259 26162 26326 26328
spec 26318 26248 26319
subst 26258 26260 26163 26329 26330
+ 26156 26188
+ 26156 26332
+ 26190 26204
+ 26190 26334
= 26335 26291
= 26334 1
+ 26156 26187
+ 26154 26338
+ 26190 26203
+ 26198 26340
= 26341 26263
= 26340 1
+ 26156 26186
+ 26154 26344
+ 26190 26202
+ 26198 26346
= 26347 26263
= 26346 1
+ 26156 26185
+ 26154 26350
+ 26190 26201
+ 26198 26352
= 26353 26263
= 26352 1
+ 26156 26184
+ 26155 26356
+ 26190 26200
+ 26199 26358
= 26359 26282
= 26358 1
+ 26156 26155
+ 26155 26362
+ 26190 26199
+ 26199 26364
= 26365 26282
+ 1 26190
= 26291 26367
spec 15 26156 4256
spec 26368 26155 26369
refl 26363
law 26371
subst 26366 26362 26244 26370 26372
spec 26293 26155 26301
subst 26361 26363 26245 26373 26374
refl 26357
law 26376
subst 26360 26356 26245 26375 26377
spec 26293 26184 26301
subst 26355 26357 26246 26378 26379
refl 26351
law 26381
subst 26354 26350 26246 26380 26382
spec 26318 26185 26319
subst 26349 26351 26247 26383 26384
refl 26345
law 26386
subst 26348 26344 26247 26385 26387
spec 26318 26186 26319
subst 26343 26345 26248 26388 26389
refl 26339
law 26391
subst 26342 26338 26248 26390 26392
spec 26318 26187 26319
subst 26337 26339 26249 26393 26394
refl 26333
law 26396
subst 26336 26332 26249 26395 26397
+ 26191 1
+ 26190 26291
= 26399 26400
+ 26294 5
+ 26402 1
= 26403 26295
all 26404
spec 23 26156 4256
spec 26405 26156 26406
spec 26401 26188 26407
subst 26243 26333 26250 26398 26408
subst 26243 26250 26163 26331 26409
refl 26239
law 26411
subst 26242 26238 26163 26410 26412
+ 26192 1
+ 26156 26399
= 26414 26415
+ 26190 5
+ 26417 1
+ 26190 8
= 26418 26419
all 26420
spec 23 26153 4256
spec 26421 26157 26422
spec 26416 26188 26423
subst 26237 26239 26164 26413 26424
refl 26233
law 26426
subst 26236 26232 26164 26425 26427
+ 26193 1
+ 26156 26414
= 26429 26430
spec 26421 26178 26422
spec 26431 26188 26432
subst 26231 26233 26165 26428 26433
refl 26227
law 26435
subst 26230 26226 26165 26434 26436
+ 26194 1
+ 26156 26429
= 26438 26439
spec 26421 26179 26422
spec 26440 26188 26441
subst 26225 26227 26166 26437 26442
refl 26221
law 26444
subst 26224 26220 26166 26443 26445
+ 26195 1
+ 26156 26438
= 26447 26448
spec 26421 26180 26422
spec 26449 26188 26450
subst 26219 26221 26167 26446 26451
refl 26215
law 26453
subst 26218 26214 26167 26452 26454
+ 26196 1
+ 26156 26447
= 26456 26457
spec 26421 26181 26422
spec 26458 26188 26459
subst 26213 26215 26168 26455 26460
refl 26208
law 26462
subst 26212 26207 26168 26461 26463
+ 26197 1
+ 26156 26456
= 26465 26466
spec 26421 26182 26422
spec 26467 26188 26468
subst 26206 26208 26169 26464 26469
+ 26183 26142
+ 26197 26174
= 26472 26465
= 26174 1
+ 26154 26155
* 14673 26475
+ 26198 26199
* 14673 26477
= 26478 1
+ 26154 26184
+ 26154 26480
+ 26475 26481
+ 26198 26200
+ 26198 26483
+ 26477 26484
= 26485 1
+ 26155 26481
+ 26154 26487
+ 26199 26484
+ 26198 26489
= 26490 26263
= 26489 1
+ 26155 26480
+ 26154 26493
+ 26199 26483
+ 26198 26495
= 26496 26263
+ 26199 26263
+ 26198 26282
= 26498 26499
* 1785 1974
+ 26501 8
+ 26501 1
+ 5 26503
= 26502 26504
all 26505
spec 34 26155 4256
spec 26506 26154 26507
spec 26500 26184 26508
refl 26494
law 26510
subst 26497 26493 26186 26509 26511
spec 26500 26480 26508
subst 26492 26494 26187 26512 26513
refl 26488
law 26515
subst 26491 26487 26187 26514 26516
+ 26477 1
= 26518 26499
* 602 2235
+ 26520 5
+ 26521 1
+ 26520 8
= 26522 26523
all 26524
spec 23 26154 4256
spec 26525 26155 26526
spec 26519 26481 26527
subst 26486 26488 26188 26517 26528
* 51 26475
* 14672 26475
+ 26530 26531
* 51 26477
* 14672 26477
+ 26533 26534
= 26535 1
+ 26475 26531
+ 26477 26534
= 26538 26518
= 26534 1
+ 26475 26475
+ 26477 26477
= 26542 1
+ 26155 26475
+ 26154 26544
+ 26199 26477
+ 26198 26546
= 26547 26263
spec 26500 26155 26508
refl 26545
law 26550
subst 26548 26544 26480 26549 26551
spec 26519 26475 26527
subst 26543 26545 26481 26552 26553
+ 26530 26530
+ 26533 26533
= 26556 1
+ 26475 26530
+ 26477 26533
= 26559 26518
= 26533 1
* 51 26154
* 51 26155
+ 26562 26563
* 51 26198
* 51 26199
+ 26565 26566
= 26567 1
+ 26154 26563
+ 26198 26566
= 26570 26263
spec 56 26155 4256
refl 26569
law 26573
subst 26571 26563 26155 26572 26574
+ 1 26566
= 26567 26576
spec 56 26154 4256
refl 26564
law 26579
subst 26577 26562 26154 26578 26580
subst 26568 26569 26475 26575 26581
* 51 26263
+ 26565 55
= 26583 26584
spec 15506 26154 15507
spec 26585 26155 26586
subst 26561 26564 26475 26582 26587
refl 26558
law 26589
subst 26560 26530 26475 26588 26590
+ 1 26533
= 26556 26592
refl 26555
law 26594
subst 26593 26530 26475 26588 26595
subst 26557 26558 26541 26591 26596
spec 14735 26475 14741
subst 26540 26555 26541 26597 26598
subst 26540 26541 26481 26554 26599
refl 26537
law 26601
subst 26539 26531 26481 26600 26602
+ 1 26534
= 26535 26604
refl 26532
law 26606
subst 26605 26530 26475 26588 26607
subst 26536 26537 26482 26603 26608
spec 14755 26475 14756
subst 26479 26532 26482 26609 26610
subst 26479 26482 26188 26529 26611
* 14673 26141
* 14673 26173
= 26614 14753
= 26173 1
+ 26154 19632
+ 26198 19936
= 26618 26263
* 1 1785
= 12913 26620
spec 66 602 4256
spec 26621 550 26622
refl 26617
law 26624
subst 26619 19632 26155 26623 26625
+ 1 19936
= 26173 26627
* 1 1974
= 3376 26629
spec 66 1785 4256
spec 26630 392 26631
refl 26141
law 26633
subst 26628 23747 26154 26632 26634
subst 26616 26617 26475 26626 26635
refl 26613
law 26637
subst 26615 26141 26475 26636 26638
* 1 26173
= 26174 26640
refl 26142
law 26642
subst 26641 2053 14673 14943 26643
subst 26474 26613 26476 26639 26644
subst 26474 26476 26188 26612 26645
refl 26471
law 26647
subst 26473 26142 26188 26646 26648
+ 1 26174
= 26175 26650
= 26172 1
+ 26153 26156
+ 26153 26653
+ 26153 26654
* 14672 26655
+ 26156 26190
+ 26156 26657
+ 26156 26658
* 14672 26659
= 26660 1
+ 26655 26655
+ 26659 26659
= 26663 1
+ 26654 26655
+ 26153 26665
+ 26658 26659
+ 26156 26667
= 26668 26211
= 26667 1
+ 26653 26655
+ 26153 26671
+ 26657 26659
+ 26156 26673
= 26674 26211
= 26673 1
+ 26156 26655
+ 26153 26677
+ 26190 26659
+ 26156 26679
= 26680 26211
= 26679 1
+ 26156 26654
+ 26153 26683
+ 26190 26658
+ 26156 26685
= 26686 26211
= 26685 1
+ 26156 26653
+ 26153 26689
+ 26190 26657
+ 26156 26691
= 26692 26211
+ 26190 26211
+ 26156 26291
= 26694 26695
spec 26299 26153 26300
spec 26696 26156 26697
refl 26690
law 26699
subst 26693 26689 26178 26698 26700
spec 26696 26653 26697
subst 26688 26690 26179 26701 26702
refl 26684
law 26704
subst 26687 26683 26179 26703 26705
spec 26696 26654 26697
subst 26682 26684 26180 26706 26707
refl 26678
law 26709
subst 26681 26677 26180 26708 26710
+ 26657 1
= 26712 26695
spec 26421 26156 26422
spec 26713 26655 26714
subst 26676 26678 26181 26711 26715
refl 26672
law 26717
subst 26675 26671 26181 26716 26718
+ 26658 1
+ 26156 26712
= 26720 26721
spec 26421 26653 26422
spec 26722 26655 26723
subst 26670 26672 26182 26719 26724
refl 26666
law 26726
subst 26669 26665 26182 26725 26727
+ 26659 1
+ 26156 26720
= 26729 26730
spec 26421 26654 26422
spec 26731 26655 26732
subst 26664 26666 26183 26728 26733
* 51 26655
+ 26735 26735
* 51 26659
+ 26737 26737
= 26738 1
+ 26655 26735
+ 26659 26737
= 26741 26729
= 26737 1
* 51 26153
* 51 26654
+ 26744 26745
* 51 26156
* 51 26658
+ 26747 26748
= 26749 1
+ 26153 26745
+ 26156 26748
= 26752 26211
= 26748 1
* 51 26653
+ 26744 26755
* 51 26657
+ 26747 26757
= 26758 1
+ 26153 26755
+ 26156 26757
= 26761 26211
= 26757 1
+ 26744 26747
* 51 26190
+ 26747 26765
= 26766 1
+ 26153 26747
+ 26156 26765
= 26769 26211
spec 56 26156 4256
refl 26768
law 26772
subst 26770 26747 26156 26771 26773
+ 1 26765
= 26766 26775
spec 56 26153 4256
refl 26764
law 26778
subst 26776 26744 26153 26777 26779
subst 26767 26768 26653 26774 26780
* 51 26211
+ 26747 55
= 26782 26783
spec 15506 26153 15507
spec 26784 26156 26785
subst 26763 26764 26653 26781 26786
refl 26760
law 26788
subst 26762 26755 26653 26787 26789
+ 1 26757
= 26758 26791
refl 26756
law 26793
subst 26792 26744 26153 26777 26794
subst 26759 26760 26654 26790 26795
spec 26784 26653 26785
subst 26754 26756 26654 26796 26797
refl 26751
law 26799
subst 26753 26745 26654 26798 26800
+ 1 26748
= 26749 26802
refl 26746
law 26804
subst 26803 26744 26153 26777 26805
subst 26750 26751 26655 26801 26806
spec 26784 26654 26785
subst 26743 26746 26655 26807 26808
refl 26740
law 26810
subst 26742 26735 26655 26809 26811
+ 1 26737
= 26738 26813
refl 26736
law 26815
subst 26814 26735 26655 26809 26816
subst 26739 26740 26662 26812 26817
spec 14735 26655 14741
subst 26661 26736 26662 26818 26819
subst 26661 26662 26183 26734 26820
* 14672 26139
* 14672 26171
= 26823 14733
= 26171 1
+ 26153 26153
+ 26153 26826
+ 26156 26827
+ 26156 26157
+ 26190 26829
= 26830 1
+ 26156 26826
+ 26153 26832
+ 26190 26157
+ 26156 26834
= 26835 26211
= 26834 1
+ 26156 26153
+ 26153 26838
+ 26190 26156
+ 26156 26840
= 26841 26211
spec 26368 26153 26369
refl 26839
law 26844
subst 26842 26838 26653 26843 26845
spec 26696 26153 26697
subst 26837 26839 26654 26846 26847
refl 26833
law 26849
subst 26836 26832 26654 26848 26850
spec 26696 26826 26697
subst 26831 26833 26655 26851 26852
+ 26156 26138
+ 26190 26170
= 26855 26291
= 26170 1
* 14673 26153
* 14673 26156
= 26859 1
* 14672 26153
+ 26744 26861
* 14672 26156
+ 26747 26863
= 26864 1
+ 26153 26861
+ 26156 26863
= 26867 26211
= 26863 1
+ 26744 26744
+ 26747 26747
= 26871 1
+ 26153 26744
+ 26156 26747
= 26874 26211
refl 26873
law 26876
subst 26875 26744 26153 26777 26877
+ 1 26747
= 26871 26879
refl 26870
law 26881
subst 26880 26744 26153 26777 26882
subst 26872 26873 26826 26878 26883
spec 14735 26153 14741
subst 26869 26870 26826 26884 26885
refl 26866
law 26887
subst 26868 26861 26826 26886 26888
+ 1 26863
= 26864 26890
refl 26862
law 26892
subst 26891 26744 26153 26777 26893
subst 26865 26866 26827 26889 26894
spec 14755 26153 14756
subst 26860 26862 26827 26895 26896
* 14673 22962
* 14673 23780
= 26899 14753
spec 26621 392 26622
refl 26898
law 26902
subst 26900 22962 26153 26901 26903
* 1 23780
= 26170 26905
refl 26138
law 26907
subst 26906 2053 14673 14943 26908
subst 26857 26898 26858 26904 26909
subst 26857 26858 26827 26897 26910
refl 26854
law 26912
subst 26856 26138 26827 26911 26913
+ 1 26170
= 26171 26915
spec 26630 550 26631
refl 26139
law 26918
subst 26916 23780 26156 26917 26919
subst 26825 26854 26828 26914 26920
subst 26825 26828 26655 26853 26921
refl 26822
law 26923
subst 26824 26139 26655 26922 26924
* 1 26171
= 26172 26926
refl 26140
law 26928
subst 26927 371 14672 14938 26929
subst 26652 26822 26656 26925 26930
subst 26652 26656 26183 26821 26931
refl 26143
law 26933
subst 26651 26140 26183 26932 26934
subst 26177 26471 26189 26649 26935
subst 26177 26189 26169 26470 26936
subst 26176 26143 26169 26937 26934
+ 26154 26157
+ 26154 26939
+ 26154 26940
+ 26153 26185
+ 26153 26942
+ 26153 26943
+ 26153 26944
+ 26153 26945
+ 26153 26946
+ 26941 26947
+ 26198 26191
+ 26198 26949
+ 26198 26950
+ 26156 26201
+ 26156 26952
+ 26156 26953
+ 26156 26954
+ 26156 26955
+ 26156 26956
+ 26951 26957
= 26958 1
+ 26153 26162
+ 26153 26960
+ 26153 26961
+ 26153 26962
+ 26153 26963
+ 26153 26964
+ 26154 26965
+ 26199 26191
+ 26199 26967
+ 26199 26968
+ 26198 26969
+ 26198 26970
+ 26156 26971
+ 26156 26972
+ 26156 26973
+ 26156 26974
+ 26156 26975
+ 26156 26976
+ 26198 26977
= 26978 1
+ 26154 26964
+ 26153 26980
+ 26198 26976
+ 26156 26982
= 26983 26211
= 26982 1
+ 26154 26963
+ 26153 26986
+ 26198 26975
+ 26156 26988
= 26989 26211
= 26988 1
+ 26154 26962
+ 26153 26992
+ 26198 26974
+ 26156 26994
= 26995 26211
= 26994 1
+ 26154 26961
+ 26153 26998
+ 26198 26973
+ 26156 27000
= 27001 26211
= 27000 1
+ 26154 26960
+ 26153 27004
+ 26198 26972
+ 26156 27006
= 27007 26211
+ 26198 26211
+ 26156 26263
= 27009 27010
+ 26520 1
+ 5 27012
= 26523 27013
all 27014
spec 34 26154 4256
spec 27015 26153 27016
spec 27011 26162 27017
refl 27005
law 27019
subst 27008 27004 26164 27018 27020
spec 27011 26960 27017
subst 27003 27005 26165 27021 27022
refl 26999
law 27024
subst 27002 26998 26165 27023 27025
spec 27011 26961 27017
subst 26997 26999 26166 27026 27027
refl 26993
law 27029
subst 26996 26992 26166 27028 27030
spec 27011 26962 27017
subst 26991 26993 26167 27031 27032
refl 26987
law 27034
subst 26990 26986 26167 27033 27035
spec 27011 26963 27017
subst 26985 26987 26168 27036 27037
refl 26981
law 27039
subst 26984 26980 26168 27038 27040
spec 27011 26964 27017
subst 26979 26981 26169 27041 27042
+ 26940 26947
+ 26154 27044
+ 26950 26957
+ 26198 27046
= 27047 26263
= 27046 1
+ 26153 26161
+ 26153 27050
+ 26153 27051
+ 26153 27052
+ 26153 27053
+ 26153 27054
+ 26154 27055
+ 26156 26970
+ 26156 27057
+ 26156 27058
+ 26156 27059
+ 26156 27060
+ 26156 27061
+ 26198 27062
= 27063 1
+ 26154 27054
+ 26153 27065
+ 26198 27061
+ 26156 27067
= 27068 26211
= 27067 1
+ 26154 27053
+ 26153 27071
+ 26198 27060
+ 26156 27073
= 27074 26211
= 27073 1
+ 26154 27052
+ 26153 27077
+ 26198 27059
+ 26156 27079
= 27080 26211
= 27079 1
+ 26154 27051
+ 26153 27083
+ 26198 27058
+ 26156 27085
= 27086 26211
= 27085 1
+ 26154 27050
+ 26153 27089
+ 26198 27057
+ 26156 27091
= 27092 26211
spec 27011 26161 27017
refl 27090
law 27095
subst 27093 27089 26960 27094 27096
spec 27011 27050 27017
subst 27088 27090 26961 27097 27098
refl 27084
law 27100
subst 27087 27083 26961 27099 27101
spec 27011 27051 27017
subst 27082 27084 26962 27102 27103
refl 27078
law 27105
subst 27081 27077 26962 27104 27106
spec 27011 27052 27017
subst 27076 27078 26963 27107 27108
refl 27072
law 27110
subst 27075 27071 26963 27109 27111
spec 27011 27053 27017
subst 27070 27072 26964 27112 27113
refl 27066
law 27115
subst 27069 27065 26964 27114 27116
spec 27011 27054 27017
subst 27064 27066 26965 27117 27118
+ 26939 26947
+ 26154 27120
+ 26949 26957
+ 26198 27122
= 27123 26263
= 27122 1
+ 26153 26160
+ 26153 27126
+ 26153 27127
+ 26153 27128
+ 26153 27129
+ 26153 27130
+ 26154 27131
+ 26156 26969
+ 26156 27133
+ 26156 27134
+ 26156 27135
+ 26156 27136
+ 26156 27137
+ 26198 27138
= 27139 1
+ 26154 27130
+ 26153 27141
+ 26198 27137
+ 26156 27143
= 27144 26211
= 27143 1
+ 26154 27129
+ 26153 27147
+ 26198 27136
+ 26156 27149
= 27150 26211
= 27149 1
+ 26154 27128
+ 26153 27153
+ 26198 27135
+ 26156 27155
= 27156 26211
= 27155 1
+ 26154 27127
+ 26153 27159
+ 26198 27134
+ 26156 27161
= 27162 26211
= 27161 1
+ 26154 27126
+ 26153 27165
+ 26198 27133
+ 26156 27167
= 27168 26211
spec 27011 26160 27017
refl 27166
law 27171
subst 27169 27165 27050 27170 27172
spec 27011 27126 27017
subst 27164 27166 27051 27173 27174
refl 27160
law 27176
subst 27163 27159 27051 27175 27177
spec 27011 27127 27017
subst 27158 27160 27052 27178 27179
refl 27154
law 27181
subst 27157 27153 27052 27180 27182
spec 27011 27128 27017
subst 27152 27154 27053 27183 27184
refl 27148
law 27186
subst 27151 27147 27053 27185 27187
spec 27011 27129 27017
subst 27146 27148 27054 27188 27189
refl 27142
law 27191
subst 27145 27141 27054 27190 27192
spec 27011 27130 27017
subst 27140 27142 27055 27193 27194
+ 26157 26947
+ 26154 27196
+ 26191 26957
+ 26198 27198
= 27199 26263
= 27198 1
+ 26153 26246
+ 26153 27202
+ 26153 27203
+ 26153 27204
+ 26153 27205
+ 26153 27206
+ 26156 27207
+ 26156 26253
+ 26156 27209
+ 26156 27210
+ 26156 27211
+ 26156 27212
+ 26156 27213
+ 26190 27214
= 27215 1
+ 26156 27206
+ 26153 27217
+ 26190 27213
+ 26156 27219
= 27220 26211
= 27219 1
+ 26156 27205
+ 26153 27223
+ 26190 27212
+ 26156 27225
= 27226 26211
= 27225 1
+ 26156 27204
+ 26153 27229
+ 26190 27211
+ 26156 27231
= 27232 26211
= 27231 1
+ 26156 27203
+ 26153 27235
+ 26190 27210
+ 26156 27237
= 27238 26211
= 27237 1
+ 26156 27202
+ 26153 27241
+ 26190 27209
+ 26156 27243
= 27244 26211
= 27243 1
+ 26153 26272
+ 26156 26274
= 27248 26211
refl 27247
law 27250
subst 27249 26272 26160 26312 27251
spec 26696 26246 26697
subst 27246 27247 27126 27252 27253
refl 27242
law 27255
subst 27245 27241 27126 27254 27256
spec 26696 27202 26697
subst 27240 27242 27127 27257 27258
refl 27236
law 27260
subst 27239 27235 27127 27259 27261
spec 26696 27203 26697
subst 27234 27236 27128 27262 27263
refl 27230
law 27265
subst 27233 27229 27128 27264 27266
spec 26696 27204 26697
subst 27228 27230 27129 27267 27268
refl 27224
law 27270
subst 27227 27223 27129 27269 27271
spec 26696 27205 26697
subst 27222 27224 27130 27272 27273
refl 27218
law 27275
subst 27221 27217 27130 27274 27276
spec 26696 27206 26697
subst 27216 27218 27131 27277 27278
+ 26156 26947
+ 26156 27280
+ 26190 26957
+ 26190 27282
= 27283 26291
= 27282 1
+ 26156 26946
+ 26153 27286
+ 26190 26956
+ 26156 27288
= 27289 26211
= 27288 1
+ 26156 26945
+ 26153 27292
+ 26190 26955
+ 26156 27294
= 27295 26211
= 27294 1
+ 26156 26944
+ 26153 27298
+ 26190 26954
+ 26156 27300
= 27301 26211
= 27300 1
+ 26156 26943
+ 26153 27304
+ 26190 26953
+ 26156 27306
= 27307 26211
= 27306 1
+ 26156 26942
+ 26153 27310
+ 26190 26952
+ 26156 27312
= 27313 26211
= 27312 1
+ 26153 26350
+ 26156 26352
= 27317 26211
refl 27316
law 27319
subst 27318 26350 26246 26380 27320
spec 26696 26185 26697
subst 27315 27316 27202 27321 27322
refl 27311
law 27324
subst 27314 27310 27202 27323 27325
spec 26696 26942 26697
subst 27309 27311 27203 27326 27327
refl 27305
law 27329
subst 27308 27304 27203 27328 27330
spec 26696 26943 26697
subst 27303 27305 27204 27331 27332
refl 27299
law 27334
subst 27302 27298 27204 27333 27335
spec 26696 26944 26697
subst 27297 27299 27205 27336 27337
refl 27293
law 27339
subst 27296 27292 27205 27338 27340
spec 26696 26945 26697
subst 27291 27293 27206 27341 27342
refl 27287
law 27344
subst 27290 27286 27206 27343 27345
spec 26696 26946 26697
subst 27285 27287 27207 27346 27347
refl 27281
law 27349
subst 27284 27280 27207 27348 27350
spec 26401 26947 26407
subst 27201 27281 27208 27351 27352
subst 27201 27208 27131 27279 27353
refl 27197
law 27355
subst 27200 27196 27131 27354 27356
+ 26949 1
+ 26198 26399
= 27358 27359
spec 26525 26157 26526
spec 27360 26947 27361
subst 27125 27197 27132 27357 27362
subst 27125 27132 27055 27195 27363
refl 27121
law 27365
subst 27124 27120 27055 27364 27366
+ 26950 1
+ 26198 27358
= 27368 27369
spec 26525 26939 26526
spec 27370 26947 27371
subst 27049 27121 27056 27367 27372
subst 27049 27056 26965 27119 27373
refl 27045
law 27375
subst 27048 27044 26965 27374 27376
+ 26951 1
+ 26198 27368
= 27378 27379
spec 26525 26940 26526
spec 27380 26947 27381
subst 26959 27045 26966 27377 27382
subst 26959 26966 26169 27043 27383
+ 26941 26147
+ 26951 26150
= 27386 27378
= 26150 1
+ 602 602
+ 602 27389
+ 392 11115
* 27390 27391
+ 1785 1785
+ 1785 27393
+ 550 11179
* 27394 27395
= 27396 1
+ 26153 26155
+ 26153 27398
+ 26153 26184
+ 26153 27400
+ 26153 27401
+ 26153 27402
+ 27399 27403
+ 26156 26199
+ 26156 27405
+ 26156 26200
+ 26156 27407
+ 26156 27408
+ 26156 27409
+ 27406 27410
= 27411 1
+ 27398 27403
+ 26153 27413
+ 27405 27410
+ 26156 27415
= 27416 26211
= 27415 1
+ 26155 27403
+ 26153 27419
+ 26199 27410
+ 26156 27421
= 27422 26211
= 27421 1
+ 26155 27402
+ 26153 27425
+ 26199 27409
+ 26156 27427
= 27428 26211
= 27427 1
+ 26155 27401
+ 26153 27431
+ 26199 27408
+ 26156 27433
= 27434 26211
= 27433 1
+ 26155 27400
+ 26153 27437
+ 26199 27407
+ 26156 27439
= 27440 26211
+ 26199 26211
+ 26156 26282
= 27442 27443
spec 26506 26153 26507
spec 27444 26184 27445
refl 27438
law 27447
subst 27441 27437 26942 27446 27448
spec 27444 27400 27445
subst 27436 27438 26943 27449 27450
refl 27432
law 27452
subst 27435 27431 26943 27451 27453
spec 27444 27401 27445
subst 27430 27432 26944 27454 27455
refl 27426
law 27457
subst 27429 27425 26944 27456 27458
spec 27444 27402 27445
subst 27424 27426 26945 27459 27460
refl 27420
law 27462
subst 27423 27419 26945 27461 27463
+ 27405 1
= 27465 27443
spec 26421 26155 26422
spec 27466 27403 27467
subst 27418 27420 26946 27464 27468
refl 27414
law 27470
subst 27417 27413 26946 27469 27471
+ 27406 1
+ 26156 27465
= 27473 27474
spec 26421 27398 26422
spec 27475 27403 27476
subst 27412 27414 26947 27472 27477
* 602 27391
* 27389 27391
+ 27479 27480
* 1785 27395
* 27393 27395
+ 27482 27483
= 27484 1
+ 27399 27480
+ 27406 27483
= 27487 27473
= 27483 1
+ 27399 27399
+ 27406 27406
= 27491 1
+ 27398 27399
+ 26153 27493
+ 27405 27406
+ 26156 27495
= 27496 26211
= 27495 1
+ 26155 27399
+ 26153 27499
+ 26199 27406
+ 26156 27501
= 27502 26211
= 27501 1
+ 26155 27398
+ 26153 27505
+ 26199 27405
+ 26156 27507
= 27508 26211
spec 27444 26155 27445
refl 27506
law 27511
subst 27509 27505 27400 27510 27512
spec 27444 27398 27445
subst 27504 27506 27401 27513 27514
refl 27500
law 27516
subst 27503 27499 27401 27515 27517
spec 27466 27399 27467
subst 27498 27500 27402 27518 27519
refl 27494
law 27521
subst 27497 27493 27402 27520 27522
spec 27475 27399 27476
subst 27492 27494 27403 27523 27524
+ 27479 27479
+ 27482 27482
= 27527 1
+ 27399 27479
+ 27406 27482
= 27530 27473
= 27482 1
* 602 11115
+ 22962 27533
* 1785 11179
+ 23780 27535
= 27536 1
+ 26153 27533
+ 26156 27535
= 27539 26211
= 27535 1
+ 22962 19632
+ 23780 19936
= 27543 1
+ 26153 19632
+ 26156 19936
= 27546 26211
refl 27545
law 27548
subst 27547 19632 26155 26623 27549
= 27543 26627
refl 27542
law 27552
subst 27551 22962 26153 26901 27553
subst 27544 27545 27398 27550 27554
* 1785 9039
+ 23780 12913
= 27556 27557
* 1974 8
+ 3374 3376
= 27559 27560
all 27561
spec 74 602 4256
spec 27562 392 27563
spec 27558 550 27564
subst 27541 27542 27398 27555 27565
refl 27538
law 27567
subst 27540 27533 27398 27566 27568
+ 1 27535
= 27536 27570
refl 27534
law 27572
subst 27571 22962 26153 26901 27573
subst 27537 27538 27399 27569 27574
spec 27558 11115 27564
subst 27532 27534 27399 27575 27576
refl 27529
law 27578
subst 27531 27479 27399 27577 27579
+ 1 27482
= 27527 27581
refl 27526
law 27583
subst 27582 27479 27399 27577 27584
subst 27528 27529 27490 27580 27585
* 27393 1
+ 12913 12913
= 27587 27588
+ 1974 5
* 27590 1
+ 3376 59
= 27591 27592
all 27593
spec 80 602 4256
spec 27594 602 27595
spec 27589 27391 27596
subst 27489 27526 27490 27586 27597
subst 27489 27490 27403 27525 27598
refl 27486
law 27600
subst 27488 27480 27403 27599 27601
+ 1 27483
= 27484 27603
refl 27481
law 27605
subst 27604 27479 27399 27577 27606
subst 27485 27486 27404 27602 27607
* 27394 1
+ 12913 27587
= 27609 27610
spec 27594 27389 27595
spec 27611 27391 27612
subst 27397 27481 27404 27608 27613
subst 27397 27404 26947 27478 27614
* 27390 2975
* 27394 12344
= 27617 27609
= 12344 1
+ 550 13094
+ 550 550
+ 602 27621
= 27622 1
+ 550 392
+ 392 27624
+ 602 550
+ 550 27626
= 27627 9039
spec 11205 392 11206
refl 27625
law 27630
subst 27628 27624 11115 27629 27631
+ 602 9039
= 27633 11212
+ 1785 8
+ 1785 1
+ 5 27636
= 27635 27637
all 27638
spec 34 550 4256
spec 27639 392 27640
spec 27634 392 27641
subst 27623 27625 27391 27632 27642
= 12344 11192
= 2960 1
* 14672 550
= 27646 1
* 51 550
+ 27648 27648
= 27649 1
+ 550 27648
= 27651 9039
spec 56 392 4256
refl 15229
law 27654
subst 27652 15220 392 27653 27655
+ 1 27648
= 27649 27657
refl 15227
law 27659
subst 27658 15220 392 27653 27660
subst 27650 15229 13094 27656 27661
spec 14735 392 14741
subst 27647 15227 13094 27662 27663
= 2960 6391
refl 2974
law 27666
subst 27665 371 14672 14938 27667
subst 27645 15221 13094 27664 27668
refl 2975
law 27670
subst 27644 2974 13094 27669 27671
subst 27619 27620 27391 27643 27672
refl 27616
law 27674
subst 27618 2975 27391 27673 27675
* 1 12344
= 26150 27677
= 17723 1
* 14673 602
* 14673 1785
= 27681 1
* 51 602
* 14672 602
+ 27683 27684
* 51 1785
* 14672 1785
+ 27686 27687
= 27688 1
+ 602 27684
+ 1785 27687
= 27691 27636
= 27687 1
+ 27683 27683
+ 27686 27686
= 27695 1
+ 602 27683
+ 1785 27686
= 27698 27636
spec 56 602 4256
refl 27697
law 27701
subst 27699 27683 602 27700 27702
+ 1 27686
= 27695 27704
refl 27694
law 27706
subst 27705 27683 602 27700 27707
subst 27696 27697 27389 27703 27708
spec 14735 602 14741
subst 27693 27694 27389 27709 27710
refl 27690
law 27712
subst 27692 27684 27389 27711 27713
+ 1 27687
= 27688 27715
refl 27685
law 27717
subst 27716 27683 602 27700 27718
subst 27689 27690 27390 27714 27719
spec 14755 602 14756
subst 27682 27685 27390 27720 27721
= 17723 26620
refl 3168
law 27724
subst 27723 2053 14673 14943 27725
subst 27679 27680 27390 27722 27726
refl 26147
law 27728
subst 27678 3168 27390 27727 27729
subst 27388 27616 27392 27676 27730
subst 27388 27392 26947 27615 27731
refl 27385
law 27733
subst 27387 26147 26947 27732 27734
+ 1 26150
= 26151 27736
= 26149 1
+ 392 27621
+ 392 27739
+ 392 27740
* 1785 27741
+ 550 27389
+ 550 27743
+ 550 27744
* 1974 27745
= 27746 1
* 1785 27740
+ 23747 27748
* 1974 27744
+ 3206 27750
= 27751 1
+ 26154 27748
+ 26198 27750
= 27754 26263
= 27750 1
* 1785 27739
+ 23747 27757
* 1974 27743
+ 3206 27759
= 27760 1
+ 26154 27757
+ 26198 27759
= 27763 26263
= 27759 1
* 1785 27621
+ 23747 27766
* 1974 27389
+ 3206 27768
= 27769 1
+ 26154 27766
+ 26198 27768
= 27772 26263
= 27768 1
+ 23780 23780
+ 3140 3140
= 27776 1
+ 26156 23780
+ 26190 3140
= 27779 26291
refl 27778
law 27781
subst 27780 23780 26156 26917 27782
+ 1 3140
= 27776 27784
refl 27775
law 27786
subst 27785 23780 26156 26917 27787
subst 27777 27778 26157 27783 27788
* 1974 11192
+ 3140 3376
= 27790 27791
* 2235 8
+ 2324 2326
= 27793 27794
all 27795
spec 74 1785 4256
spec 27796 550 27797
spec 27792 550 27798
subst 27774 27775 26157 27789 27799
refl 27771
law 27801
subst 27773 27766 26157 27800 27802
+ 1 27768
= 27769 27804
refl 27767
law 27806
subst 27805 23747 26154 26632 27807
subst 27770 27771 26939 27803 27808
* 1974 9039
+ 3206 3376
= 27810 27811
spec 27796 392 27797
spec 27812 27621 27813
subst 27765 27767 26939 27809 27814
refl 27762
law 27816
subst 27764 27757 26939 27815 27817
+ 1 27759
= 27760 27819
refl 27758
law 27821
subst 27820 23747 26154 26632 27822
subst 27761 27762 26940 27818 27823
spec 27812 27739 27813
subst 27756 27758 26940 27824 27825
refl 27753
law 27827
subst 27755 27748 26940 27826 27828
+ 1 27750
= 27751 27830
refl 27749
law 27832
subst 27831 23747 26154 26632 27833
subst 27752 27753 26941 27829 27834
spec 27812 27740 27813
subst 27747 27749 26941 27835 27836
= 26149 3376
= 12335 1
+ 27621 13095
+ 550 27621
+ 27389 27841
= 27842 1
+ 392 27391
+ 550 27844
+ 550 27395
+ 602 27846
= 27847 1
+ 550 27391
+ 392 27849
+ 602 27395
+ 550 27851
= 27852 9039
= 27851 1
+ 550 11115
+ 392 27855
+ 602 11179
+ 550 27857
= 27858 9039
spec 27634 550 27641
refl 27856
law 27861
subst 27859 27855 27739 27860 27862
spec 27634 11115 27641
subst 27854 27856 27740 27863 27864
refl 27850
law 27866
subst 27853 27849 27740 27865 27867
spec 27634 27391 27641
subst 27848 27850 27741 27868 27869
+ 550 13095
+ 550 27871
+ 602 27841
+ 602 27873
= 27874 11192
= 27873 1
+ 392 27620
+ 550 27622
= 27878 9039
refl 27877
law 27880
subst 27879 27620 27391 27643 27881
spec 27634 13094 27641
subst 27876 27877 27844 27882 27883
refl 27872
law 27885
subst 27875 27871 27844 27884 27886
+ 27389 1
+ 602 11192
= 27888 27889
+ 1785 5
+ 27891 1
= 27892 27635
all 27893
spec 23 550 4256
spec 27894 550 27895
spec 27890 13095 27896
subst 27843 27872 27845 27887 27897
subst 27843 27845 27741 27870 27898
+ 27621 2961
+ 27389 12334
= 27901 27888
= 12334 1
* 14673 550
= 27904 1
+ 27648 27646
= 27906 1
+ 550 27646
= 27908 9039
refl 15224
law 27910
subst 27909 15221 13094 27664 27911
+ 1 27646
= 27906 27913
refl 15222
law 27915
subst 27914 15220 392 27653 27916
subst 27907 15224 13095 27912 27917
spec 14755 392 14756
subst 27905 15222 13095 27918 27919
= 12334 6391
refl 2961
law 27922
subst 27921 2053 14673 14943 27923
subst 27903 15218 13095 27920 27924
refl 27900
law 27926
subst 27902 2961 13095 27925 27927
+ 1 12334
= 12335 27929
= 3179 1
= 27684 1
= 27694 1
= 27697 11192
spec 56 550 4256
refl 27651
law 27936
subst 27934 27648 550 27935 27937
+ 1 27683
= 27694 27939
refl 27649
law 27941
subst 27940 27648 550 27935 27942
subst 27933 27651 27621 27938 27943
spec 14735 550 14741
subst 27932 27649 27621 27944 27945
* 1 602
= 3179 27947
refl 2960
law 27949
subst 27948 371 14672 14938 27950
subst 27931 27646 27621 27946 27951
refl 2962
law 27953
subst 27930 2960 27621 27952 27954
subst 27839 27900 27840 27928 27955
subst 27839 27840 27741 27899 27956
refl 26146
law 27958
subst 27838 2962 27741 27957 27959
subst 27738 27742 26941 27837 27960
refl 26148
law 27962
subst 27737 26146 26941 27961 27963
subst 26152 27385 26948 27735 27964
subst 26152 26948 26169 27384 27965
subst 26152 26169 26143 26938 27966
+ 17 2057
* 2040 17724
* 2053 2235
* 27970 19385
+ 27969 27971
+ 27972 2059
= 27968 27973
imp 27974 89
all 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
* 3168 142
+ 21459 27981
* 17723 255
+ 3194 27983
= 27984 1
* 142 602
* 255 1785
+ 27986 27987
+ 27986 27988
+ 27986 27989
* 2053 21459
+ 3194 27991
= 1 27992
= 27992 1
+ 27986 27986
+ 27986 27995
+ 27987 27996
* 392 1974
+ 27987 27987
+ 27987 27999
+ 27998 28000
= 28001 1
+ 27987 27995
+ 27986 28003
+ 27998 27999
+ 27987 28005
+ 27987 1
= 28006 28007
= 28005 1
+ 27987 27986
+ 27986 28010
+ 27998 27987
+ 27987 28012
= 28013 28007
+ 27998 1
+ 1 27998
= 28015 28016
spec 15 27987 4256
spec 28017 27986 28018
refl 28011
law 28020
subst 28014 28010 27988 28019 28021
+ 27998 28007
+ 27987 28015
= 28023 28024
* 550 2235
+ 28026 8
+ 28026 1
+ 5 28028
= 28027 28029
all 28030
spec 34 27987 4256
spec 28031 27986 28032
spec 28025 27986 28033
subst 28009 28011 27989 28022 28034
refl 28004
law 28036
subst 28008 28003 27989 28035 28037
spec 28025 27995 28033
subst 28002 28004 27990 28038 28039
+ 27987 21460
+ 27998 27991
= 28042 28015
= 27991 1
* 14673 27986
* 14673 27987
= 28046 1
* 51 27986
* 14672 27986
+ 28048 28049
* 51 27987
* 14672 27987
+ 28051 28052
= 28053 1
+ 27986 28049
+ 27987 28052
= 28056 28007
= 28052 1
+ 28048 28048
+ 28051 28051
= 28060 1
+ 27986 28048
+ 27987 28051
= 28063 28007
spec 56 27986 4256
refl 28062
law 28066
subst 28064 28048 27986 28065 28067
+ 1 28051
= 28060 28069
refl 28059
law 28071
subst 28070 28048 27986 28065 28072
subst 28061 28062 27995 28068 28073
spec 14735 27986 14741
subst 28058 28059 27995 28074 28075
refl 28055
law 28077
subst 28057 28049 27995 28076 28078
+ 1 28052
= 28053 28080
refl 28050
law 28082
subst 28081 28048 27986 28065 28083
subst 28054 28055 27996 28079 28084
spec 14755 27986 14756
subst 28047 28050 27996 28085 28086
* 14673 3385
* 14673 21459
= 28089 14753
spec 26621 142 26622
refl 28088
law 28092
subst 28090 3385 27986 28091 28093
* 1 21459
= 27991 28095
refl 21460
law 28097
subst 28096 2053 14673 14943 28098
subst 28044 28088 28045 28094 28099
subst 28044 28045 27996 28087 28100
refl 28041
law 28102
subst 28043 21460 27996 28101 28103
+ 1 27991
= 27992 28105
spec 26630 255 26631
refl 21461
law 28108
subst 28106 21459 27987 28107 28109
subst 27994 28041 27997 28104 28110
subst 27994 27997 27990 28040 28111
subst 27993 21461 27990 28112 28109
+ 27987 27981
+ 27998 27983
= 28115 28015
= 27983 1
* 27390 142
* 27394 255
= 28119 1
* 27389 142
+ 3385 28121
* 27393 255
+ 21459 28123
= 28124 1
+ 27986 28121
+ 27987 28123
= 28127 28007
= 28123 1
+ 3385 3385
+ 21459 21459
= 28131 1
+ 27986 3385
+ 27987 21459
= 28134 28007
refl 28133
law 28136
subst 28135 3385 27986 28091 28137
+ 1 21459
= 28131 28139
refl 28130
law 28141
subst 28140 3385 27986 28091 28142
subst 28132 28133 27995 28138 28143
spec 27589 142 27596
subst 28129 28130 27995 28144 28145
refl 28126
law 28147
subst 28128 28121 27995 28146 28148
+ 1 28123
= 28124 28150
refl 28122
law 28152
subst 28151 3385 27986 28091 28153
subst 28125 28126 27996 28149 28154
spec 27611 142 27612
subst 28120 28122 27996 28155 28156
= 27983 6320
refl 27981
law 28159
subst 28158 3168 27390 27727 28160
subst 28117 28118 27996 28157 28161
refl 28114
law 28163
subst 28116 27981 27996 28162 28164
+ 1 27983
= 27984 28166
refl 27982
law 28168
subst 28167 21459 27987 28107 28169
subst 27985 28114 27997 28165 28170
subst 27985 27997 27990 28040 28171
subst 27985 27990 21461 28113 28172
* 25075 392
+ 28174 2247
* 25075 3180
+ 28176 2249
= 28175 28177
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
all 28182
imp 28183 89
+ 3193 2247
* 2235 3169
+ 28186 2249
= 28185 28187
imp 28188 89
all 28189
imp 28190 89
imp 28191 89
all 28192
imp 28193 89
+ 24574 2057
+ 27969 2059
= 28195 28196
imp 28197 89
all 28198
imp 28199 89
imp 28200 89
all 28201
imp 28202 89
* 27970 550
+ 28204 2057
= 28205 2071
imp 28206 89
all 28207
imp 28208 89
imp 28209 89
all 28210
imp 28211 89
+ 24574 28204
+ 28213 2057
+ 27969 17
+ 28215 2059
= 28214 28216
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 28212 28223
imp 28203 28224
+ 24705 2161
* 2056 25076
+ 28227 2163
= 28226 28228
imp 28229 89
all 28230
imp 28231 89
imp 28232 89
all 28233
imp 28234 89
+ 24705 127
+ 28236 2161
+ 28227 17
+ 28238 2163
= 28237 28239
imp 28240 89
all 28241
imp 28242 89
imp 28243 89
all 28244
imp 28245 89
imp 26053 28246
imp 28235 28247
all 28248
+ 24778 4178
= 28250 11089
imp 28251 89
all 28252
imp 28253 89
imp 28254 89
all 28255
imp 28256 89
+ 24778 127
+ 28258 4178
+ 148 4180
= 28259 28260
imp 28261 89
all 28262
imp 28263 89
imp 28264 89
all 28265
imp 28266 89
imp 26079 28267
imp 28257 28268
all 28269
all 28270
+ 255 2439
= 28272 24262
imp 28273 89
all 28274
imp 28275 89
imp 28276 89
all 28277
imp 28278 89
+ 127 2439
= 28280 2451
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
all 28285
imp 28286 89
+ 3077 2439
+ 148 2441
= 28288 28289
imp 28290 89
all 28291
imp 28292 89
imp 28293 89
all 28294
imp 28295 89
imp 28287 28296
imp 28279 28297
all 28298
all 28299
all 28300
spec 3092 1974 4256
spec 28301 21459 28302
spec 28271 26146 28303
spec 28249 27981 28304
spec 28225 26147 28305
+ 550 2247
+ 3169 2249
= 28307 28308
imp 28309 89
all 28310
imp 28311 89
imp 28312 89
all 28313
imp 28314 89
+ 2235 2247
+ 2235 2249
= 28316 28317
imp 28318 89
all 28319
imp 28320 89
imp 28321 89
all 28322
imp 28323 89
+ 2040 2057
+ 2040 2059
= 28325 28326
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
all 28331
imp 28332 89
+ 602 2057
= 28334 2071
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
all 28339
imp 28340 89
* 2040 17
+ 28342 2059
= 28195 28343
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
all 28348
imp 28349 89
imp 28341 28350
imp 28333 28351
+ 2056 2161
+ 2056 2163
= 28353 28354
imp 28355 89
all 28356
imp 28357 89
imp 28358 89
all 28359
imp 28360 89
* 2056 127
+ 28362 2161
* 2056 17
+ 28364 2163
= 28363 28365
imp 28366 89
all 28367
imp 28368 89
imp 28369 89
all 28370
imp 28371 89
imp 26053 28372
imp 28361 28373
all 28374
+ 2160 4178
= 28376 11089
imp 28377 89
all 28378
imp 28379 89
imp 28380 89
all 28381
imp 28382 89
* 2160 127
+ 28384 4178
+ 161 4180
= 28385 28386
imp 28387 89
all 28388
imp 28389 89
imp 28390 89
all 28391
imp 28392 89
imp 26079 28393
imp 28383 28394
all 28395
all 28396
+ 3122 2439
+ 161 2441
= 28398 28399
imp 28400 89
all 28401
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 28287 28406
imp 28279 28407
all 28408
all 28409
all 28410
spec 3137 1974 4256
spec 28411 1785 28412
spec 28397 1785 28413
spec 28375 255 28414
spec 28352 2962 28415
= 27968 2071
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
spec 1278 1974 4256
spec 28423 1785 28424
mp 28324 28416 28425
+ 17724 2057
= 28427 2071
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
+ 17724 2059
= 27968 28435
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
all 28440
imp 28441 89
imp 28434 28442
+ 17 2161
= 28444 2164
imp 28445 89
all 28446
imp 28447 89
imp 28448 89
all 28449
imp 28450 89
imp 26053 28451
all 28452
spec 867 1974 4256
spec 28453 2962 28454
spec 28443 255 28455
mp 3178 4256 4256
intro 28457
intro 28458
mp 3191 4256 28459
intro 28460
dne 28461
mp 3178 28456 28462
mp 28315 28426 28463
mp 28194 28306 28464
+ 392 2247
+ 3180 2249
= 28466 28467
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
all 28472
imp 28473 89
+ 25075 2247
+ 25075 2249
= 28475 28476
imp 28477 89
all 28478
imp 28479 89
imp 28480 89
all 28481
imp 28482 89
+ 27970 2057
+ 27970 2059
= 28484 28485
imp 28486 89
all 28487
imp 28488 89
imp 28489 89
all 28490
imp 28491 89
+ 550 2057
= 28493 2071
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
* 27970 17
+ 28501 2059
= 28205 28502
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
imp 28500 28509
imp 28492 28510
* 2053 2040
+ 28512 2161
+ 28512 2163
= 28513 28514
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
* 28512 127
+ 28522 2161
* 28512 17
+ 28524 2163
= 28523 28525
imp 28526 89
all 28527
imp 28528 89
imp 28529 89
all 28530
imp 28531 89
imp 26053 28532
imp 28521 28533
all 28534
* 2053 2056
+ 28536 4178
= 28537 11089
imp 28538 89
all 28539
imp 28540 89
imp 28541 89
all 28542
imp 28543 89
* 28536 127
+ 28545 4178
= 28546 28386
imp 28547 89
all 28548
imp 28549 89
imp 28550 89
all 28551
imp 28552 89
imp 26079 28553
imp 28544 28554
all 28555
all 28556
spec 28411 3168 28412
spec 28557 3168 28558
spec 28535 142 28559
spec 28511 2975 28560
spec 28423 3168 28424
mp 28483 28561 28562
+ 19385 2057
= 28564 2071
imp 28565 89
all 28566
imp 28567 89
imp 28568 89
all 28569
imp 28570 89
+ 19385 2059
= 27968 28572
imp 28573 89
all 28574
imp 28575 89
imp 28576 89
all 28577
imp 28578 89
imp 28571 28579
spec 28453 2975 28454
spec 28580 142 28581
mp 3189 4256 4256
intro 28583
intro 28584
mp 3191 4256 28585
intro 28586
dne 28587
mp 3189 28582 28588
mp 28474 28563 28589
mp 28184 28465 28590
subst 27980 27982 21461 28173 28591
subst 26033 26148 26143 27967 28592
mp 26113 26145 28593
+ 26096 2247
+ 2054 2249
= 28595 28596
imp 28597 89
all 28598
imp 28599 89
imp 28600 89
all 28601
imp 28602 89
+ 26095 2247
+ 2052 2249
= 28604 28605
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
all 28610
imp 28611 89
+ 26116 2057
+ 2974 2059
= 28613 28614
imp 28615 89
all 28616
imp 28617 89
imp 28618 89
all 28619
imp 28620 89
+ 26118 2057
= 28622 2071
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
+ 2974 17
+ 28630 2059
= 26128 28631
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
imp 28629 28638
imp 28621 28639
* 2053 8020
+ 8220 28641
* 371 28642
+ 28643 2161
+ 2960 2163
= 28644 28645
imp 28646 89
all 28647
imp 28648 89
imp 28649 89
all 28650
imp 28651 89
+ 28643 127
+ 28653 2161
+ 2960 17
+ 28655 2163
= 28654 28656
imp 28657 89
all 28658
imp 28659 89
imp 28660 89
all 28661
imp 28662 89
imp 26053 28663
imp 28652 28664
all 28665
* 2053 8220
+ 8427 28667
* 371 28668
+ 28669 4178
= 28670 11089
imp 28671 89
all 28672
imp 28673 89
imp 28674 89
all 28675
imp 28676 89
+ 28669 127
+ 28678 4178
= 28679 28260
imp 28680 89
all 28681
imp 28682 89
imp 28683 89
all 28684
imp 28685 89
imp 26079 28686
imp 28677 28687
all 28688
all 28689
spec 28301 26140 28302
spec 28690 2899 28691
spec 28666 26142 28692
spec 28640 2900 28693
+ 371 2247
+ 371 2249
= 28695 28696
imp 28697 89
all 28698
imp 28699 89
imp 28700 89
all 28701
imp 28702 89
+ 371 2057
+ 371 2059
= 28704 28705
imp 28706 89
all 28707
imp 28708 89
imp 28709 89
all 28710
imp 28711 89
+ 26115 2057
= 28713 2071
imp 28714 89
all 28715
imp 28716 89
imp 28717 89
all 28718
imp 28719 89
+ 2911 2059
= 28613 28721
imp 28722 89
all 28723
imp 28724 89
imp 28725 89
all 28726
imp 28727 89
imp 28720 28728
imp 28712 28729
+ 371 2161
+ 371 2163
= 28731 28732
imp 28733 89
all 28734
imp 28735 89
imp 28736 89
all 28737
imp 28738 89
+ 2899 2161
+ 2911 2163
= 28740 28741
imp 28742 89
all 28743
imp 28744 89
imp 28745 89
all 28746
imp 28747 89
imp 26053 28748
imp 28739 28749
all 28750
+ 371 4178
= 28752 11089
imp 28753 89
all 28754
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
+ 2899 4178
= 28760 28386
imp 28761 89
all 28762
imp 28763 89
imp 28764 89
all 28765
imp 28766 89
imp 26079 28767
imp 28759 28768
all 28769
all 28770
spec 28411 371 28412
spec 28771 371 28772
spec 28751 26139 28773
spec 28730 127 28774
spec 28423 371 28424
mp 28703 28775 28776
mp 3151 4256 4256
intro 28778
intro 28779
mp 3165 4256 28780
intro 28781
dne 28782
mp 3151 28777 28783
mp 28612 28694 28784
+ 2053 2247
+ 2053 2249
= 28786 28787
imp 28788 89
all 28789
imp 28790 89
imp 28791 89
all 28792
imp 28793 89
+ 2053 2057
+ 2053 2059
= 28795 28796
imp 28797 89
all 28798
imp 28799 89
imp 28800 89
all 28801
imp 28802 89
+ 26117 2057
= 28804 2071
imp 28805 89
all 28806
imp 28807 89
imp 28808 89
all 28809
imp 28810 89
+ 2900 2059
= 28622 28812
imp 28813 89
all 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
imp 28811 28819
imp 28803 28820
+ 2053 2161
+ 2053 2163
= 28822 28823
imp 28824 89
all 28825
imp 28826 89
imp 28827 89
all 28828
imp 28829 89
+ 12261 2161
+ 2900 2163
= 28831 28832
imp 28833 89
all 28834
imp 28835 89
imp 28836 89
all 28837
imp 28838 89
imp 26053 28839
imp 28830 28840
all 28841
+ 2053 4178
= 28843 11089
imp 28844 89
all 28845
imp 28846 89
imp 28847 89
all 28848
imp 28849 89
+ 12261 4178
= 28851 28386
imp 28852 89
all 28853
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
imp 26079 28858
imp 28850 28859
all 28860
all 28861
spec 28411 2053 28412
spec 28862 2053 28863
spec 28842 26141 28864
spec 28821 17 28865
spec 28423 2053 28424
mp 28794 28866 28867
mp 3163 4256 4256
intro 28869
intro 28870
mp 3165 4256 28871
intro 28872
dne 28873
mp 3163 28868 28874
mp 28603 28785 28875
mp 26105 28594 28876
mp 26008 26094 28877
mp 2257 4256 4256
intro 28879
intro 28880
mp 2268 4256 28881
intro 28882
dne 28883
mp 2257 28878 28884
mp 3204 4256 28885
+ 2069 2249
= 3208 28887
imp 28888 89
all 28889
imp 28890 89
imp 28891 89
all 28892
imp 28893 89
* 2040 550
+ 28895 3152
+ 28896 2057
+ 12249 2059
= 28897 28898
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
all 28903
imp 28904 89
= 28897 2071
imp 28906 89
all 28907
imp 28908 89
imp 28909 89
all 28910
imp 28911 89
imp 12257 28912
imp 28905 28913
* 2056 602
+ 28915 24563
+ 28916 2161
= 28917 2164
imp 28918 89
all 28919
imp 28920 89
imp 28921 89
all 28922
imp 28923 89
= 28917 2173
imp 28925 89
all 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
imp 26053 28931
imp 28924 28932
all 28933
spec 26090 21471 26091
spec 28934 2912 28935
spec 28914 1 28936
* 371 3154
+ 3142 28938
+ 28939 2247
= 28940 28887
imp 28941 89
all 28942
imp 28943 89
imp 28944 89
all 28945
imp 28946 89
+ 28939 2249
= 3208 28948
imp 28949 89
all 28950
imp 28951 89
imp 28952 89
all 28953
imp 28954 89
* 371 26117
+ 26115 28956
+ 28957 2059
= 28897 28958
imp 28959 89
all 28960
imp 28961 89
imp 28962 89
all 28963
imp 28964 89
+ 28957 2057
= 28966 2071
imp 28967 89
all 28968
imp 28969 89
imp 28970 89
all 28971
imp 28972 89
imp 28973 28912
imp 28965 28974
* 371 26141
+ 26139 28976
spec 28934 28977 28935
spec 28975 2912 28978
* 1785 2975
* 602 2962
+ 28980 28981
* 1974 12344
* 1785 12335
+ 28983 28984
= 28985 1
+ 26154 26245
+ 26154 28987
+ 26153 28988
+ 26153 28989
+ 26153 28990
* 371 26173
+ 26171 28992
= 1 28993
= 28993 1
+ 26655 26481
+ 26659 26484
= 28997 1
+ 26654 26481
+ 26153 28999
+ 26658 26484
+ 26156 29001
= 29002 26211
= 29001 1
+ 26653 26481
+ 26153 29005
+ 26657 26484
+ 26156 29007
= 29008 26211
= 29007 1
+ 26156 26481
+ 26153 29011
+ 26190 26484
+ 26156 29013
= 29014 26211
= 29013 1
+ 26156 26480
+ 26154 29017
+ 26190 26483
+ 26198 29019
= 29020 26263
= 29019 1
+ 26154 26356
+ 26198 26358
= 29024 26263
refl 29023
law 29026
subst 29025 26356 26245 26375 29027
spec 26318 26184 26319
subst 29022 29023 28987 29028 29029
refl 29018
law 29031
subst 29021 29017 28987 29030 29032
spec 26318 26480 26319
subst 29016 29018 28988 29033 29034
refl 29012
law 29036
subst 29015 29011 28988 29035 29037
spec 26713 26481 26714
subst 29010 29012 28989 29038 29039
refl 29006
law 29041
subst 29009 29005 28989 29040 29042
spec 26722 26481 26723
subst 29004 29006 28990 29043 29044
refl 29000
law 29046
subst 29003 28999 28990 29045 29047
spec 26731 26481 26732
subst 28998 29000 28991 29048 29049
+ 26655 28976
+ 26659 28992
= 29052 26729
= 28992 1
* 14672 26141
* 14672 26173
= 29056 14733
refl 29055
law 29058
subst 29057 26141 26475 26636 29059
= 28992 26640
refl 28976
law 29062
subst 29061 371 14672 14938 29063
subst 29054 29055 26531 29060 29064
subst 29054 26531 26481 26600 29065
refl 29051
law 29067
subst 29053 28976 26481 29066 29068
+ 1 28992
= 28993 29070
refl 28977
law 29072
subst 29071 26139 26655 26922 29073
subst 28995 29051 28996 29069 29074
subst 28995 28996 28991 29050 29075
subst 28994 28977 28991 29076 29073
+ 26154 26156
+ 26154 29078
+ 29079 27402
+ 26198 26190
+ 26198 29081
+ 29082 27409
= 29083 1
+ 26153 28987
+ 26153 29085
+ 26153 29086
+ 26154 29087
+ 26198 26252
+ 26156 29089
+ 26156 29090
+ 26156 29091
+ 26198 29092
= 29093 1
+ 26154 29086
+ 26153 29095
+ 26198 29091
+ 26156 29097
= 29098 26211
= 29097 1
+ 26154 29085
+ 26153 29101
+ 26198 29090
+ 26156 29103
= 29104 26211
spec 27011 28987 27017
refl 29102
law 29107
subst 29105 29101 28989 29106 29108
spec 27011 29085 27017
subst 29100 29102 28990 29109 29110
refl 29096
law 29112
subst 29099 29095 28990 29111 29113
spec 27011 29086 27017
subst 29094 29096 28991 29114 29115
+ 29078 27402
+ 26154 29117
+ 29081 27409
+ 26198 29119
= 29120 26263
= 29119 1
+ 26153 26245
+ 26153 29123
+ 26153 29124
+ 26154 29125
+ 26156 26252
+ 26156 29127
+ 26156 29128
+ 26198 29129
= 29130 1
+ 26154 29124
+ 26153 29132
+ 26198 29128
+ 26156 29134
= 29135 26211
= 29134 1
+ 26154 29123
+ 26153 29138
+ 26198 29127
+ 26156 29140
= 29141 26211
spec 27011 26245 27017
refl 29139
law 29144
subst 29142 29138 29085 29143 29145
spec 27011 29123 27017
subst 29137 29139 29086 29146 29147
refl 29133
law 29149
subst 29136 29132 29086 29148 29150
spec 27011 29124 27017
subst 29131 29133 29087 29151 29152
+ 26156 27402
+ 26154 29154
+ 26190 27409
+ 26198 29156
= 29157 26263
= 29156 1
+ 26156 27401
+ 26153 29160
+ 26190 27408
+ 26156 29162
= 29163 26211
= 29162 1
+ 26156 27400
+ 26153 29166
+ 26190 27407
+ 26156 29168
= 29169 26211
= 29168 1
+ 26153 26356
+ 26156 26358
= 29173 26211
refl 29172
law 29175
subst 29174 26356 26245 26375 29176
spec 26696 26184 26697
subst 29171 29172 29123 29177 29178
refl 29167
law 29180
subst 29170 29166 29123 29179 29181
spec 26696 27400 26697
subst 29165 29167 29124 29182 29183
refl 29161
law 29185
subst 29164 29160 29124 29184 29186
spec 26696 27401 26697
subst 29159 29161 29125 29187 29188
refl 29155
law 29190
subst 29158 29154 29125 29189 29191
+ 29081 1
= 29193 26317
spec 26525 26156 26526
spec 29194 27402 29195
subst 29122 29155 29126 29192 29196
subst 29122 29126 29087 29153 29197
refl 29118
law 29199
subst 29121 29117 29087 29198 29200
+ 29082 1
+ 26198 29193
= 29202 29203
spec 26525 29078 26526
spec 29204 27402 29205
subst 29084 29118 29088 29201 29206
subst 29084 29088 28991 29116 29207
+ 29079 28981
+ 29082 28984
= 29210 29202
= 28984 1
* 602 27741
* 1785 27745
= 29214 1
* 602 27740
+ 22962 29216
* 1785 27744
+ 23780 29218
= 29219 1
+ 26153 29216
+ 26156 29218
= 29222 26211
= 29218 1
* 602 27739
+ 22962 29225
* 1785 27743
+ 23780 29227
= 29228 1
+ 26153 29225
+ 26156 29227
= 29231 26211
= 29227 1
* 602 27621
+ 22962 29234
* 1785 27389
+ 23780 29236
= 29237 1
+ 26153 29234
+ 26156 29236
= 29240 26211
= 29236 1
+ 19632 19632
+ 19936 19936
= 29244 1
+ 26155 19632
+ 26199 19936
= 29247 26282
refl 29246
law 29249
subst 29248 19632 26155 26623 29250
= 29244 26627
refl 29243
law 29253
subst 29252 19632 26155 26623 29254
subst 29245 29246 26184 29251 29255
* 1785 11192
+ 19936 12913
= 29257 29258
spec 27562 550 27563
spec 29259 550 29260
subst 29242 29243 26184 29256 29261
refl 29239
law 29263
subst 29241 29234 26184 29262 29264
+ 1 29236
= 29237 29266
refl 29235
law 29268
subst 29267 22962 26153 26901 29269
subst 29238 29239 27400 29265 29270
spec 27558 27621 27564
subst 29233 29235 27400 29271 29272
refl 29230
law 29274
subst 29232 29225 27400 29273 29275
+ 1 29227
= 29228 29277
refl 29226
law 29279
subst 29278 22962 26153 26901 29280
subst 29229 29230 27401 29276 29281
spec 27558 27739 27564
subst 29224 29226 27401 29282 29283
refl 29221
law 29285
subst 29223 29216 27401 29284 29286
+ 1 29218
= 29219 29288
refl 29217
law 29290
subst 29289 22962 26153 26901 29291
subst 29220 29221 27402 29287 29292
spec 27558 27740 27564
subst 29215 29217 27402 29293 29294
= 28984 12913
refl 28981
law 29297
subst 29296 2962 27741 27957 29298
subst 29212 29213 27402 29295 29299
refl 29209
law 29301
subst 29211 28981 27402 29300 29302
+ 1 28984
= 28985 29304
= 28983 1
* 1785 27391
* 1974 27395
= 29308 1
* 1785 11115
+ 23747 29310
* 1974 11179
+ 3206 29312
= 29313 1
+ 26154 29310
+ 26198 29312
= 29316 26263
= 29312 1
+ 23747 23780
+ 3206 3140
= 29320 1
+ 26154 23780
+ 26198 3140
= 29323 26263
refl 29322
law 29325
subst 29324 23780 26156 26917 29326
= 29320 27784
refl 29319
law 29329
subst 29328 23747 26154 26632 29330
subst 29321 29322 29078 29327 29331
spec 27812 550 27813
subst 29318 29319 29078 29332 29333
refl 29315
law 29335
subst 29317 29310 29078 29334 29336
+ 1 29312
= 29313 29338
refl 29311
law 29340
subst 29339 23747 26154 26632 29341
subst 29314 29315 29079 29337 29342
spec 27812 11115 27813
subst 29309 29311 29079 29343 29344
= 28983 3376
refl 28980
law 29347
subst 29346 2975 27391 27673 29348
subst 29306 29307 29079 29345 29349
refl 28982
law 29351
subst 29305 28980 29079 29350 29352
subst 28986 29209 29080 29303 29353
subst 28986 29080 28991 29208 29354
subst 28986 28991 28977 29077 29355
* 2040 19385
* 2235 17724
+ 29357 29358
+ 29359 2059
= 27968 29360
imp 29361 89
all 29362
imp 29363 89
imp 29364 89
all 29365
imp 29366 89
refl 21471
law 29368
+ 3206 2247
* 1974 3169
+ 29371 2249
= 29370 29372
imp 29373 89
all 29374
imp 29375 89
imp 29376 89
all 29377
imp 29378 89
+ 3205 2247
* 2235 3180
+ 29381 2249
= 29380 29382
imp 29383 89
all 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
+ 28895 2057
+ 29357 2059
= 29390 29391
imp 29392 89
all 29393
imp 29394 89
imp 29395 89
all 29396
imp 29397 89
+ 3152 2057
= 29399 2071
imp 29400 89
all 29401
imp 29402 89
imp 29403 89
all 29404
imp 29405 89
+ 29357 17
+ 29407 2059
= 28897 29408
imp 29409 89
all 29410
imp 29411 89
imp 29412 89
all 29413
imp 29414 89
imp 29406 29415
imp 29398 29416
+ 28915 2161
* 2056 25086
+ 29419 2163
= 29418 29420
imp 29421 89
all 29422
imp 29423 89
imp 29424 89
all 29425
imp 29426 89
+ 28915 127
+ 29428 2161
+ 29419 17
+ 29430 2163
= 29429 29431
imp 29432 89
all 29433
imp 29434 89
imp 29435 89
all 29436
imp 29437 89
imp 26053 29438
imp 29427 29439
all 29440
* 2160 1785
+ 29442 4178
= 29443 11089
imp 29444 89
all 29445
imp 29446 89
imp 29447 89
all 29448
imp 29449 89
+ 29442 127
+ 29451 4178
= 29452 28260
imp 29453 89
all 29454
imp 29455 89
imp 29456 89
all 29457
imp 29458 89
imp 26079 29459
imp 29450 29460
all 29461
all 29462
spec 28301 21470 28302
spec 29463 28980 29464
spec 29441 3370 29465
spec 29417 28981 29466
= 29390 28343
imp 29468 89
all 29469
imp 29470 89
imp 29471 89
all 29472
imp 29473 89
imp 28500 29474
imp 28333 29475
spec 28375 142 28414
spec 29476 2975 29477
mp 28324 29478 28425
mp 28474 29479 28589
mp 29389 29467 29480
+ 1974 2247
+ 1974 2249
= 29482 29483
imp 29484 89
all 29485
imp 29486 89
imp 29487 89
all 29488
imp 29489 89
+ 2235 2057
+ 2235 2059
= 29491 29492
imp 29493 89
all 29494
imp 29495 89
imp 29496 89
all 29497
imp 29498 89
* 2235 17
+ 29500 2059
= 29399 29501
imp 29502 89
all 29503
imp 29504 89
imp 29505 89
all 29506
imp 29507 89
imp 28341 29508
imp 29499 29509
+ 2040 2161
+ 2040 2163
= 29511 29512
imp 29513 89
all 29514
imp 29515 89
imp 29516 89
all 29517
imp 29518 89
* 2040 127
+ 29520 2161
+ 28342 2163
= 29521 29522
imp 29523 89
all 29524
imp 29525 89
imp 29526 89
all 29527
imp 29528 89
imp 26053 29529
imp 29519 29530
all 29531
+ 2056 4178
= 29533 11089
imp 29534 89
all 29535
imp 29536 89
imp 29537 89
all 29538
imp 29539 89
+ 28362 4178
= 29541 28386
imp 29542 89
all 29543
imp 29544 89
imp 29545 89
all 29546
imp 29547 89
imp 26079 29548
imp 29540 29549
all 29550
all 29551
spec 28411 602 28412
spec 29552 602 29553
spec 29532 255 29554
spec 29510 2962 29555
spec 28423 602 28424
mp 29490 29556 29557
mp 28315 29558 28463
mp 29379 29481 29559
subst 29367 21471 21471 29369 29560
subst 28912 28982 28977 29356 29561
mp 28955 28979 29562
+ 28938 2247
+ 2068 2249
= 29564 29565
imp 29566 89
all 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
= 28713 24543
imp 29573 89
all 29574
imp 29575 89
imp 29576 89
all 29577
imp 29578 89
+ 28956 2057
= 29580 2071
imp 29581 89
all 29582
imp 29583 89
imp 29584 89
all 29585
imp 29586 89
+ 392 17
+ 29588 2059
= 28966 29589
imp 29590 89
all 29591
imp 29592 89
imp 29593 89
all 29594
imp 29595 89
imp 29587 29596
imp 29579 29597
+ 28642 2161
= 29599 23860
imp 29600 89
all 29601
imp 29602 89
imp 29603 89
all 29604
imp 29605 89
+ 28642 127
+ 29607 2161
+ 550 17
+ 29609 2163
= 29608 29610
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
all 29615
imp 29616 89
imp 26053 29617
imp 29606 29618
all 29619
+ 28668 4178
= 29621 11089
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
+ 28668 127
+ 29629 4178
= 29630 28260
imp 29631 89
all 29632
imp 29633 89
imp 29634 89
all 29635
imp 29636 89
imp 26079 29637
imp 29628 29638
all 29639
all 29640
spec 28301 26139 28302
spec 29641 127 29642
spec 29620 28976 29643
spec 29598 2911 29644
mp 3151 29645 28783
= 29580 28721
imp 29647 89
all 29648
imp 29649 89
imp 29650 89
all 29651
imp 29652 89
imp 28811 29653
imp 28712 29654
spec 28751 26141 28773
spec 29655 17 29656
mp 28703 29657 28776
mp 3163 29658 28874
mp 29572 29646 29659
mp 28947 29563 29660
mp 28894 28937 29661
mp 2266 4256 4256
intro 29663
intro 29664
mp 2268 4256 29665
intro 29666
dne 29667
mp 2266 29662 29668
mp 3215 28886 29669
intro 29670
intro 29671
intro 29672
intro 29673
gen 29674
gen 29675
gen 29676
gen 29677
gen 29678
gen 29679
gen 29680
gen 29681
gen 29682
gen 29683
gen 29684
mp 3232 26000 29685
intro 29686
+ 946 1333
= 29688 3124
imp 29689 89
all 29690
imp 29691 89
imp 29692 89
all 29693
imp 29694 89
+ 946 1335
= 3123 29696
imp 29697 89
all 29698
imp 29699 89
imp 29700 89
all 29701
imp 29702 89
+ 6413 2541
* 255 142
+ 29705 2543
= 29704 29706
imp 29707 89
all 29708
imp 29709 89
imp 29710 89
all 29711
imp 29712 89
+ 29705 2541
= 29714 2553
imp 29715 89
all 29716
imp 29717 89
imp 29718 89
all 29719
imp 29720 89
= 29704 2553
imp 29722 89
all 29723
imp 29724 89
imp 29725 89
all 29726
imp 29727 89
imp 29721 29728
imp 29713 29729
+ 3386 2963
= 29731 2988
imp 29732 89
all 29733
imp 29734 89
imp 29735 89
all 29736
imp 29737 89
= 17906 2996
imp 29739 89
all 29740
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
= 29731 2996
imp 29746 89
all 29747
imp 29748 89
imp 29749 89
all 29750
imp 29751 89
imp 29745 29752
imp 29738 29753
all 29754
= 17922 18138
imp 29756 89
all 29757
imp 29758 89
imp 29759 89
all 29760
imp 29761 89
imp 18153 17929
imp 29762 29763
all 29764
all 29765
spec 843 142 4256
spec 29766 163 29767
spec 29755 69 29768
spec 29730 70 29769
+ 392 2541
= 29771 2903
imp 29772 89
all 29773
imp 29774 89
imp 29775 89
all 29776
imp 29777 89
* 392 17
+ 29779 2541
* 255 17
+ 29781 2543
= 29780 29782
imp 29783 89
all 29784
imp 29785 89
imp 29786 89
all 29787
imp 29788 89
imp 29778 29789
= 12903 2988
imp 29791 89
all 29792
imp 29793 89
imp 29794 89
all 29795
imp 29796 89
+ 22963 2963
+ 914 2965
= 29798 29799
imp 29800 89
all 29801
imp 29802 89
imp 29803 89
all 29804
imp 29805 89
imp 29797 29806
all 29807
+ 161 12911
+ 914 12913
= 29809 29810
imp 29811 89
all 29812
imp 29813 89
imp 29814 89
all 29815
imp 29816 89
imp 29762 29817
all 29818
all 29819
spec 3106 142 4256
spec 29820 127 29821
spec 29808 17 29822
spec 29790 5 29823
mp 1343 29824 4256
mp 29703 29770 29825
+ 142 2541
= 29827 2544
imp 29828 89
all 29829
imp 29830 89
imp 29831 89
all 29832
imp 29833 89
+ 1095 2541
+ 1100 2543
= 29835 29836
imp 29837 89
all 29838
imp 29839 89
imp 29840 89
all 29841
imp 29842 89
imp 29834 29843
+ 1090 2963
+ 1100 2965
= 29845 29846
imp 29847 89
all 29848
imp 29849 89
imp 29850 89
all 29851
imp 29852 89
imp 21030 29853
all 29854
+ 1095 12911
+ 1100 12913
= 29856 29857
imp 29858 89
all 29859
imp 29860 89
imp 29861 89
all 29862
imp 29863 89
imp 29762 29864
all 29865
all 29866
spec 3120 142 4256
spec 29867 5 29868
spec 29855 1 29869
spec 29844 17 29870
mp 3076 29871 4256
mp 29695 29826 29872
intro 29873
intro 29874
gen 29875
gen 29876
gen 29877
gen 29878
gen 29879
mp 3138 29687 29880
intro 29881
+ 1831 1333
* 127 142
+ 29884 1335
= 29883 29885
imp 29886 89
all 29887
imp 29888 89
imp 29889 89
all 29890
imp 29891 89
* 142 392
+ 29893 2541
* 142 255
+ 29895 2543
= 29894 29896
imp 29897 89
all 29898
imp 29899 89
imp 29900 89
all 29901
imp 29902 89
* 392 914
+ 1831 29904
= 29905 29885
imp 29906 89
all 29907
imp 29908 89
spec 29901 69 4256
* 255 69
+ 1095 29911
* 255 70
+ 1100 29913
= 29912 29914
spec 29907 70 4256
= 29905 1
* 17 813
+ 255 29779
* 127 29919
= 29920 1
* 17 815
+ 142 1333
* 127 29923
= 29924 1
* 1 1090
+ 29926 1100
* 392 163
+ 29884 29928
= 1 29929
= 29929 1
+ 1100 29926
+ 29884 1
+ 1 29884
= 29933 29934
spec 15 1100 4256
spec 29935 29926 29936
= 29929 29933
= 29928 1
* 255 7312
* 392 9114
= 29941 1
* 1 29781
* 5 5574
= 29944 59
= 1335 6368
spec 66 255 4256
spec 29946 17 29947
refl 29943
law 29949
subst 29945 29781 1090 29948 29950
* 6320 17
* 393 1
* 5 1335
= 29953 29954
spec 85 255 6501
spec 29955 17 29956
* 814 17
* 1333 127
= 29959 649
spec 29946 1 29947
refl 29958
law 29962
subst 29960 814 6320 29961 29963
= 1 29959
* 1333 1
* 392 59
= 29966 29967
* 2541 1
* 550 59
= 29969 29970
all 29971
spec 86 255 4256
spec 29972 1 29973
spec 29968 17 29974
subst 29965 29958 29940 29975 29963
subst 29942 29958 29952 29964 29976
subst 29942 29952 29943 29957 29977
subst 29942 29943 29926 29951 29978
= 29928 1335
= 703 649
spec 66 17 4256
spec 29981 1 29982
refl 29913
law 29984
subst 29980 70 7312 29983 29985
subst 29939 29940 29926 29979 29986
refl 29914
law 29988
subst 29938 29913 29926 29987 29989
subst 29931 29932 29927 29937 29990
subst 29930 29914 29927 29991 29989
+ 6320 127
* 17 29993
+ 393 142
* 127 29995
= 29996 1
* 17 6320
+ 29998 1100
* 127 393
+ 30000 29884
= 30001 29934
= 30000 1
* 7312 255
* 9114 1
* 5 703
= 30005 30006
spec 85 17 6501
spec 30007 255 30008
* 70 255
* 163 392
= 30011 6368
refl 30010
law 30013
subst 30012 70 7312 29983 30014
= 1 30011
* 163 1
* 127 59
= 30017 30018
all 6515
spec 86 17 4256
spec 30020 1 30021
spec 30019 255 30022
subst 30016 30010 29998 30023 30014
subst 30003 30010 30004 30015 30024
subst 30003 30004 29926 30009 30025
refl 29999
law 30027
subst 30002 29998 29926 30026 30028
+ 393 1
* 127 30030
+ 30000 703
= 30031 30032
* 142 8
+ 845 847
= 30034 30035
all 30036
spec 74 17 4256
spec 30037 6320 30038
spec 30033 127 30039
subst 29997 29999 29927 30029 30040
= 29924 703
= 29923 1
+ 127 6320
spec 15843 6320 15844
= 29923 143
refl 815
law 30047
subst 30046 814 6320 29961 30048
subst 30043 30044 29993 30045 30049
refl 29922
law 30051
subst 30042 815 29993 30050 30052
subst 29925 29994 29927 30041 30053
subst 29925 29927 29914 29992 30054
= 29920 703
refl 29918
law 30057
subst 30056 813 815 4256 30058
subst 29921 29922 29914 30055 30059
* 5 1090
+ 30061 1095
= 1 29920
+ 485 142
* 17 30064
+ 7167 255
* 127 30066
= 30067 1
* 17 485
+ 30069 1095
* 127 7167
+ 30071 1831
+ 1 1831
= 30072 30073
= 30071 1
* 5 17
* 30076 255
* 1100 1
* 17 703
= 30078 30079
all 30019
spec 86 5 4256
spec 30081 17 30082
spec 30080 255 30083
* 69 255
* 914 392
= 30086 6368
spec 29981 5 29982
refl 30085
law 30089
subst 30087 69 30076 30088 30090
= 1 30086
* 127 70
= 1054 30093
spec 30020 5 30021
spec 30094 255 30095
subst 30092 30085 30069 30096 30090
subst 30075 30085 30077 30091 30097
subst 30075 30077 30061 30084 30098
refl 30070
law 30100
subst 30074 30069 30061 30099 30101
+ 7167 1
* 127 30103
+ 30071 703
= 30104 30105
spec 30037 485 30038
spec 30106 142 30107
subst 30068 30070 30062 30102 30108
= 29919 1
+ 142 485
spec 6577 485 6578
= 29919 5199
spec 29946 5 29947
refl 813
law 30115
subst 30113 812 485 30114 30116
subst 30110 30111 30064 30112 30117
subst 30056 813 30064 30118 30058
subst 29921 30065 30062 30109 30119
subst 30063 29918 30062 30120 30058
+ 1095 30061
+ 1831 1
= 30123 30073
spec 15 1095 4256
spec 30124 30061 30125
= 29905 30123
= 29904 1
* 255 30076
* 392 1100
= 30130 1
* 5 29781
* 17 5574
= 30133 70
refl 30132
law 30135
subst 30134 29781 1090 29948 30136
* 485 17
* 7167 1
* 17 1335
= 30139 30140
spec 30081 255 30082
spec 30141 17 30142
* 812 17
* 29779 127
= 30145 649
refl 30144
law 30147
subst 30146 812 485 30114 30148
= 1 30145
* 29779 1
* 392 70
= 30151 30152
spec 29972 5 29973
spec 30153 17 30154
subst 30150 30144 30129 30155 30148
subst 30131 30144 30138 30149 30156
subst 30131 30138 30132 30143 30157
subst 30131 30132 30061 30137 30158
= 29904 1335
refl 29911
law 30161
subst 30160 69 30076 30088 30162
subst 30128 30129 30061 30159 30163
refl 29912
law 30165
subst 30127 29911 30061 30164 30166
subst 29917 30122 30062 30126 30167
subst 29917 30062 29918 30121 30168
subst 29917 29918 29914 30060 30169
mp 29915 29916 30170
intro 30171
mp 29909 29910 30172
intro 30173
mp 29903 4256 30174
intro 30175
gen 30176
mp 818 4256 30177
intro 30178
dne 30179
mp 29892 4256 30180
intro 30181
gen 30182
mp 821 4256 30183
intro 30184
dne 30185
intro 30186
gen 30187
gen 30188
gen 30189
gen 30190
mp 3121 29882 30191
intro 30192
+ 3122 29904
= 30194 29696
imp 30195 89
all 30196
imp 30197 89
spec 29711 69 4256
+ 161 29911
+ 914 29913
= 30200 30201
spec 30196 70 4256
= 30194 1
* 813 17
* 29919 127
= 30206 1
* 815 17
* 29923 127
= 30209 1
+ 946 29928
= 1 30211
= 30211 1
+ 1 29928
= 30211 30214
refl 30201
law 30216
subst 30215 914 1100 19890 30217
subst 30213 29914 29932 29990 30218
subst 30213 29932 29927 29937 30219
subst 30212 30201 29927 30220 30217
* 29993 17
* 29995 127
= 30223 1
+ 29952 914
* 393 127
+ 30226 946
= 30227 1
+ 29926 914
* 5 7314
+ 30230 946
+ 30230 1
= 30231 30232
refl 30229
law 30234
subst 30233 914 1100 19890 30235
= 30227 19894
= 30226 1
subst 30238 29943 29926 29951 29957
refl 30225
law 30240
subst 30237 29952 29926 30239 30241
subst 30228 30229 29927 30236 30242
* 29995 1
+ 29953 847
= 30244 30245
* 17 550
+ 30247 5
* 30248 1
* 30247 1
+ 30250 59
= 30249 30251
all 30252
spec 80 6320 4256
spec 30253 127 30254
spec 30246 17 30255
subst 30224 30225 29927 30243 30256
= 30209 649
refl 30208
law 30259
subst 30258 815 29993 30050 30260
subst 30210 30222 29927 30257 30261
subst 30210 29927 30201 30221 30262
= 30206 649
refl 30205
law 30265
subst 30264 813 815 4256 30266
subst 30207 30208 30201 30263 30267
= 1 30206
* 30064 17
* 30066 127
= 30271 1
+ 30138 161
* 7167 127
+ 30274 3122
= 30275 1
+ 30061 161
* 17 7314
+ 30278 3122
+ 30278 1
= 30279 30280
= 814 6320
spec 66 142 4256
spec 30282 17 30283
refl 30277
law 30285
subst 30281 161 1095 30284 30286
+ 1 3122
= 30275 30288
= 30274 1
subst 30290 30132 30061 30137 30143
refl 30273
law 30292
subst 30289 30138 30061 30291 30293
subst 30276 30277 30062 30287 30294
* 30066 1
+ 30139 814
= 30296 30297
+ 7342 5
* 30299 1
* 7342 1
+ 30301 59
= 30300 30302
all 30303
spec 80 485 4256
spec 30304 142 30305
spec 30298 17 30306
subst 30272 30273 30062 30295 30307
subst 30264 813 30064 30118 30266
subst 30207 30270 30062 30308 30309
subst 30269 30205 30062 30310 30266
+ 1 29904
= 30194 30312
refl 30200
law 30314
subst 30313 161 1095 30284 30315
subst 30204 29912 30122 30167 30316
subst 30204 30122 30062 30126 30317
subst 30204 30062 30205 30311 30318
subst 30204 30205 30201 30268 30319
mp 30202 30203 30320
intro 30321
mp 30198 30199 30322
intro 30323
mp 29713 4256 30324
intro 30325
gen 30326
mp 818 4256 30327
intro 30328
dne 30329
mp 29703 4256 30330
intro 30331
gen 30332
mp 821 4256 30333
intro 30334
dne 30335
intro 30336
gen 30337
gen 30338
gen 30339
gen 30340
mp 3107 30193 30341
intro 30342
+ 15840 1333
= 30344 3079
imp 30345 89
all 30346
imp 30347 89
imp 30348 89
all 30349
imp 30350 89
+ 15840 1335
= 3078 30352
imp 30353 89
all 30354
imp 30355 89
imp 30356 89
all 30357
imp 30358 89
+ 4017 2541
+ 14071 2543
= 30360 30361
imp 30362 89
all 30363
imp 30364 89
imp 30365 89
all 30366
imp 30367 89
+ 14071 2541
= 30369 2553
imp 30370 89
all 30371
imp 30372 89
imp 30373 89
all 30374
imp 30375 89
= 30360 2553
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
all 30381
imp 30382 89
imp 30376 30383
imp 30368 30384
+ 6693 2963
= 30386 2988
imp 30387 89
all 30388
imp 30389 89
imp 30390 89
all 30391
imp 30392 89
= 30386 2996
imp 30394 89
all 30395
imp 30396 89
imp 30397 89
all 30398
imp 30399 89
imp 29745 30400
imp 30393 30401
all 30402
spec 29766 150 29767
spec 30403 18 30404
spec 30385 25 30405
+ 29588 2541
+ 18409 2543
= 30407 30408
imp 30409 89
all 30410
imp 30411 89
imp 30412 89
all 30413
imp 30414 89
imp 29778 30415
+ 29609 2963
+ 1223 2965
= 30417 30418
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
all 30423
imp 30424 89
imp 29797 30425
all 30426
+ 148 12911
+ 1223 12913
= 30428 30429
imp 30430 89
all 30431
imp 30432 89
imp 30433 89
all 30434
imp 30435 89
imp 29762 30436
all 30437
all 30438
spec 3067 142 4256
spec 30439 127 30440
spec 30427 17 30441
spec 30416 5 30442
mp 1343 30443 4256
mp 30359 30406 30444
+ 1202 2541
+ 1204 2543
= 30446 30447
imp 30448 89
all 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
imp 29834 30454
+ 18266 2963
+ 1204 2965
= 30456 30457
imp 30458 89
all 30459
imp 30460 89
imp 30461 89
all 30462
imp 30463 89
imp 21030 30464
all 30465
+ 1202 12911
+ 1204 12913
= 30467 30468
imp 30469 89
all 30470
imp 30471 89
imp 30472 89
all 30473
imp 30474 89
imp 29762 30475
all 30476
all 30477
spec 1221 142 4256
spec 30478 5 30479
spec 30466 1 30480
spec 30455 17 30481
mp 3076 30482 4256
mp 30351 30445 30483
intro 30484
intro 30485
gen 30486
gen 30487
gen 30488
gen 30489
gen 30490
mp 3093 30343 30491
intro 30492
+ 3077 29779
= 30494 30352
imp 30495 89
all 30496
imp 30497 89
spec 30366 5 4256
spec 30496 1 4256
= 30494 1
+ 813 17
+ 29919 127
= 30503 1
+ 815 17
+ 29923 127
= 30506 1
+ 6320 1204
= 1 30344
= 30344 1
+ 1204 6320
+ 15800 393
= 30512 1
+ 17 29993
+ 127 30030
+ 393 128
= 30515 30516
spec 6635 6320 6636
spec 30517 127 30518
+ 17 30044
+ 142 393
+ 127 30521
= 30522 128
refl 30520
law 30524
subst 30523 30044 29993 30045 30525
spec 17281 6320 17282
subst 30513 30520 30514 30526 30527
subst 30513 30514 30508 30519 30528
+ 15800 1333
= 30530 17280
refl 1205
law 30532
subst 30531 814 6320 29961 30533
+ 1 1333
= 30344 30535
refl 3056
law 30537
subst 30536 1223 1204 15845 30538
subst 30510 1205 30511 30534 30539
subst 30510 30511 30508 30529 30540
subst 30509 3056 30508 30541 30538
+ 29993 17
+ 29995 127
= 30544 1
+ 6320 1223
+ 393 15840
= 30547 30030
refl 30546
law 30549
subst 30548 1223 1204 15845 30550
+ 29995 1
+ 393 143
= 30552 30553
+ 30248 1
+ 30247 8
= 30555 30556
all 30557
spec 23 6320 4256
spec 30558 127 30559
spec 30554 17 30560
subst 30545 30546 30508 30551 30561
= 30506 6598
refl 30505
law 30564
subst 30563 815 29993 30050 30565
subst 30507 30543 30508 30562 30566
subst 30507 30508 3056 30542 30567
= 30503 6598
refl 30502
law 30570
subst 30569 813 815 4256 30571
subst 30504 30505 3056 30568 30572
+ 485 1202
= 1 30503
+ 30064 17
+ 30066 127
= 30577 1
+ 485 148
+ 7167 3077
= 30580 30103
refl 30579
law 30582
subst 30581 148 1202 6579 30583
+ 30066 1
+ 7167 5199
= 30585 30586
+ 30299 1
+ 7342 8
= 30588 30589
all 30590
spec 23 485 4256
spec 30591 142 30592
spec 30587 17 30593
subst 30578 30579 30574 30584 30594
subst 30569 813 30064 30118 30571
subst 30504 30576 30574 30595 30596
subst 30575 30502 30574 30597 30571
+ 1202 485
+ 6624 7167
= 30600 1
+ 17 30064
+ 127 30103
+ 7167 128
= 30603 30604
spec 6635 485 6636
spec 30605 142 30606
+ 17 30111
+ 255 7167
+ 127 30609
= 30610 128
refl 30608
law 30612
subst 30611 30111 30064 30112 30613
spec 6650 485 6656
subst 30601 30608 30602 30614 30615
subst 30601 30602 30574 30607 30616
+ 6624 29779
= 30618 6648
refl 1203
law 30620
subst 30619 812 485 30114 30621
+ 1 29779
= 30494 30623
refl 3055
law 30625
subst 30624 148 1202 6579 30626
subst 30501 1203 30599 30622 30627
subst 30501 30599 30574 30617 30628
subst 30501 30574 30502 30598 30629
subst 30501 30502 3056 30573 30630
mp 3057 30500 30631
intro 30632
mp 30498 30499 30633
intro 30634
mp 30368 4256 30635
intro 30636
gen 30637
mp 818 4256 30638
intro 30639
dne 30640
mp 30359 4256 30641
intro 30642
gen 30643
mp 821 4256 30644
intro 30645
dne 30646
intro 30647
gen 30648
gen 30649
gen 30650
gen 30651
mp 3068 30493 30652
intro 30653
+ 21056 812
= 30655 824
imp 30656 89
all 30657
imp 30658 89
imp 30659 89
all 30660
imp 30661 89
* 5 51
* 2053 19609
+ 30663 30664
* 2053 19610
+ 3039 30666
= 30667 1
+ 5 0
add0 5
law 30670
+ 5 30664
+ 17 30666
= 30673 25
= 30666 1
* 14673 19609
* 14673 19610
= 30677 14753
refl 30676
law 30679
subst 30678 19609 0 19613 30680
* 1 19610
= 30666 30682
refl 30664
law 30684
subst 30683 2053 14673 14943 30685
subst 30675 30676 21064 30681 30686
subst 30675 21064 0 21066 30687
refl 30672
law 30689
subst 30674 30664 0 30688 30690
+ 1 30666
= 30667 30692
refl 30665
law 30694
subst 30693 30663 5 6245 30695
subst 30668 30672 30669 30691 30696
subst 30668 30669 5 30671 30697
+ 17 812
+ 21056 814
= 30699 30700
imp 30701 89
all 30702
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
= 30699 824
imp 30708 89
all 30709
imp 30710 89
imp 30711 89
all 30712
imp 30713 89
spec 1278 17 4256
spec 30714 30665 30715
subst 30707 30665 30665 30695 30716
subst 30662 30665 5 30698 30717
mp 3037 4256 30718
+ 22032 812
= 30720 824
imp 30721 89
all 30722
imp 30723 89
imp 30724 89
all 30725
imp 30726 89
+ 19610 52
+ 3027 30663
= 30729 1
spec 3 1 4256
+ 0 52
+ 0 30663
= 30733 2
spec 53 1 4256
refl 30732
law 30736
subst 30734 52 1 30735 30737
+ 1 30663
= 30729 30739
mul0 5
law 30741
refl 30728
law 30743
subst 30740 19610 0 30742 30744
subst 30730 30732 2 30738 30745
subst 30730 2 1 30731 30746
+ 22032 814
= 30699 30748
imp 30749 89
all 30750
imp 30751 89
imp 30752 89
all 30753
imp 30754 89
spec 30714 30728 30715
subst 30755 30728 30728 30744 30756
subst 30727 30728 1 30747 30757
mp 3048 30719 30758
intro 30759
gen 30760
gen 30761
gen 30762
mp 3054 30654 30763
intro 30764
imp 2574 9193
imp 30766 89
imp 30767 89
imp 1972 30768
imp 30769 89
imp 30770 89
imp 1960 30771
imp 30772 89
imp 30773 89
all 30774
imp 30775 89
imp 30776 89
all 30777
imp 30778 89
imp 30779 89
all 30780
imp 30781 89
imp 30782 89
all 30783
imp 30784 89
imp 2630 965
imp 30785 30786
all 30787
all 30788
all 30789
all 30790
imp 3023 30791
all 30792
imp 22601 9322
imp 30794 89
imp 30795 89
imp 1972 30796
imp 30797 89
imp 30798 89
imp 1960 30799
imp 30800 89
imp 30801 89
all 30802
imp 30803 89
imp 30804 89
all 30805
imp 30806 89
imp 30807 89
all 30808
imp 30809 89
imp 30810 89
all 30811
imp 30812 89
imp 22601 2746
imp 30814 89
imp 30815 89
imp 1972 30816
imp 30817 89
imp 30818 89
imp 1960 30819
imp 30820 89
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
all 30825
imp 30826 89
imp 30827 89
all 30828
imp 30829 89
imp 30830 89
all 30831
imp 30832 89
imp 30833 965
imp 30813 30834
all 30835
all 30836
all 30837
all 30838
ind 3023
imp 9294 22616
imp 30841 89
imp 30842 89
imp 1972 30843
imp 30844 89
imp 30845 89
imp 1960 30846
imp 30847 89
imp 30848 89
all 30849
imp 30850 89
imp 30851 89
all 30852
imp 30853 89
imp 30854 89
all 30855
imp 30856 89
imp 30857 89
all 30858
imp 30859 89
imp 30860 8005
imp 9425 2746
imp 30862 89
imp 30863 89
imp 1972 30864
imp 30865 89
imp 30866 89
imp 1960 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
all 30879
imp 30880 89
imp 30881 2769
all 30882
spec 2772 142 4256
spec 30883 5 30884
spec 30861 1 30885
mp 30833 30886 4256
mp 2768 30887 7696
intro 30888
dne 30889
subst 722 5 51 30890 6488
imp 9294 9441
imp 30892 89
imp 30893 89
imp 1972 30894
imp 30895 89
imp 30896 89
imp 1960 30897
imp 30898 89
imp 30899 89
all 30900
imp 30901 89
imp 30902 89
all 30903
imp 30904 89
imp 30905 89
all 30906
imp 30907 89
imp 30908 89
all 30909
imp 30910 89
imp 30911 9464
spec 30883 127 30884
spec 30912 17 30913
mp 30813 30914 4256
mp 9419 30915 9500
intro 30916
dne 30917
subst 7166 51 5 30891 30918
mp 961 4256 30919
mp 2768 30887 7688
intro 30921
dne 30922
subst 1160 1 0 30923 6243
mp 9419 30915 9991
intro 30925
dne 30926
subst 5325 0 1 30924 30927
mp 962 30920 30928
intro 30929
intro 30930
intro 30931
gen 30932
gen 30933
gen 30934
gen 30935
mp 30839 30840 30936
imp 21042 89
imp 18244 30938
imp 30939 89
= 22311 12983
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
imp 30947 89
imp 22310 30948
imp 30949 89
imp 30950 89
imp 30940 30951
imp 30952 89
imp 30953 89
imp 9667 30954
imp 30955 89
imp 30956 89
all 30957
imp 30958 89
imp 30959 89
all 30960
imp 10085 3473
all 30962
all 30963
all 30964
all 30965
all 30966
imp 30967 10122
imp 30968 89
imp 30969 89
imp 1972 30970
imp 30971 89
imp 30972 89
imp 1960 30973
imp 30974 89
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
all 30979
imp 30980 89
imp 30981 89
all 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
= 2494 1785
imp 30988 89
all 30989
imp 30990 89
imp 30991 22369
imp 30992 89
= 10049 23537
imp 30994 89
all 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
imp 31000 22388
imp 31001 89
imp 31002 89
imp 30993 31003
imp 31004 89
imp 31005 89
imp 9744 31006
imp 31007 89
imp 31008 89
all 31009
imp 31010 89
imp 31011 89
all 31012
imp 31013 89
imp 30987 31014
imp 10218 4665
all 31016
all 31017
all 31018
all 31019
all 31020
imp 31021 10259
imp 31022 89
imp 31023 89
imp 1972 31024
imp 31025 89
imp 31026 89
imp 1960 31027
imp 31028 89
imp 31029 89
all 31030
imp 31031 89
imp 31032 89
all 31033
imp 31034 89
imp 31035 89
all 31036
imp 31037 89
imp 31038 89
all 31039
imp 31040 89
imp 9864 22470
imp 31042 89
imp 31043 89
all 31044
imp 31045 89
imp 31046 89
all 31047
imp 31048 89
imp 31041 31049
all 31050
imp 2778 3275
all 31052
all 31053
all 31054
all 31055
all 31056
imp 31057 2819
imp 31058 89
imp 31059 89
imp 1972 31060
imp 31061 89
imp 31062 89
imp 1960 31063
imp 31064 89
imp 31065 89
all 31066
imp 31067 89
imp 31068 89
all 31069
imp 31070 89
imp 31071 89
all 31072
imp 31073 89
imp 31074 89
all 31075
imp 31076 89
imp 9915 10339
imp 31078 89
imp 31079 89
all 31080
imp 31081 89
imp 31082 89
all 31083
imp 31084 89
imp 31077 31085
all 31086
all 31087
spec 2940 255 4256
spec 31088 142 31089
spec 31051 127 31090
spec 31015 17 31091
mp 30785 31092 4256
= 2575 1974
imp 31094 89
all 31095
imp 31096 89
imp 1978 89
imp 31097 31098
imp 31099 89
+ 550 2326
= 10180 31101
imp 31102 89
all 31103
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
+ 392 2326
= 10189 31109
imp 31110 89
all 31111
imp 31112 89
imp 31113 89
all 31114
imp 31115 89
imp 31116 89
imp 31108 31117
imp 31118 89
imp 31119 89
imp 31100 31120
imp 31121 89
imp 31122 89
imp 9864 31123
imp 31124 89
imp 31125 89
all 31126
imp 31127 89
imp 31128 89
all 31129
= 2476 10227
imp 31131 89
all 31132
imp 31133 89
+ 10232 602
= 142 31135
imp 31136 89
all 31137
imp 31138 89
imp 31139 89
imp 31134 31140
imp 31141 89
= 2494 10242
imp 31143 89
all 31144
imp 31145 89
+ 10247 550
= 17 31147
imp 31148 89
all 31149
imp 31150 89
imp 31151 89
imp 31146 31152
imp 31153 89
imp 31154 89
imp 31142 31155
imp 31156 89
imp 31157 89
imp 31021 31158
imp 31159 89
imp 31160 89
imp 1972 31161
imp 31162 89
imp 31163 89
imp 1960 31164
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
imp 31169 89
all 31170
imp 31171 89
imp 31172 89
all 31173
imp 31174 89
imp 31175 89
all 31176
imp 31177 89
= 1973 11896
imp 31179 89
all 31180
imp 31181 89
imp 31182 3275
all 31183
all 31184
all 31185
all 31186
all 31187
s 2774
* 31189 127
s 31190
= 9426 31191
imp 31192 89
all 31193
imp 31194 89
* 1 31191
+ 31196 1785
= 142 31197
imp 31198 89
all 31199
imp 31200 89
imp 31201 89
imp 31195 31202
imp 31203 89
* 31189 5
s 31205
= 1973 31206
imp 31207 89
all 31208
imp 31209 89
* 1 31206
+ 31211 255
= 17 31212
imp 31213 89
all 31214
imp 31215 89
imp 31216 89
imp 31210 31217
imp 31218 89
imp 31219 89
imp 31204 31220
imp 31221 89
imp 31222 89
imp 31188 31223
imp 31224 89
imp 31225 89
imp 1972 31226
imp 31227 89
imp 31228 89
imp 1960 31229
imp 31230 89
imp 31231 89
all 31232
imp 31233 89
imp 31234 89
all 31235
imp 31236 89
imp 31237 89
all 31238
imp 31239 89
imp 31240 89
all 31241
imp 31242 89
imp 10526 10314
imp 31244 89
= 10317 10538
imp 31246 89
all 31247
imp 31248 89
imp 31249 89
all 31250
imp 31251 89
imp 31252 10333
imp 31253 89
imp 31254 89
imp 31245 31255
imp 31256 89
imp 31257 89
imp 23364 31258
imp 31259 89
imp 31260 89
all 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 31243 31266
= 1973 12127
imp 31268 89
all 31269
imp 31270 89
imp 31271 8213
all 31272
all 31273
all 31274
all 31275
all 31276
s 9762
* 31278 127
s 31279
= 2575 31280
imp 31281 89
all 31282
imp 31283 89
* 1 31280
+ 31285 392
= 142 31286
imp 31287 89
all 31288
imp 31289 89
imp 31290 89
imp 31284 31291
imp 31292 89
* 31278 5
s 31294
= 1973 31295
imp 31296 89
all 31297
imp 31298 89
* 1 31295
+ 31300 255
= 17 31301
imp 31302 89
all 31303
imp 31304 89
imp 31305 89
imp 31299 31306
imp 31307 89
imp 31308 89
imp 31293 31309
imp 31310 89
imp 31311 89
imp 31277 31312
imp 31313 89
imp 31314 89
imp 1972 31315
imp 31316 89
imp 31317 89
imp 1960 31318
imp 31319 89
imp 31320 89
all 31321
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
imp 23439 10431
imp 31333 89
imp 31334 89
all 31335
imp 31336 89
imp 31337 89
all 31338
imp 31339 89
imp 31332 31340
all 31341
imp 2778 8420
all 31343
all 31344
all 31345
all 31346
all 31347
imp 31348 2819
imp 31349 89
imp 31350 89
imp 1972 31351
imp 31352 89
imp 31353 89
imp 1960 31354
imp 31355 89
imp 31356 89
all 31357
imp 31358 89
imp 31359 89
all 31360
imp 31361 89
imp 31362 89
all 31363
imp 31364 89
imp 31365 89
all 31366
imp 31367 89
imp 23464 10963
imp 31369 89
imp 31370 89
all 31371
imp 31372 89
imp 31373 89
all 31374
imp 31375 89
imp 31368 31376
all 31377
all 31378
spec 2940 550 4256
spec 31379 392 31380
spec 31342 127 31381
spec 31267 17 31382
mp 31178 31383 4256
imp 3745 89
imp 12377 31385
imp 31386 89
= 550 255
imp 12377 89
imp 31388 31389
imp 31390 89
= 2325 31101
imp 31392 89
all 31393
imp 31394 89
imp 31395 89
all 31396
imp 31397 89
= 2335 31109
imp 31399 89
all 31400
imp 31401 89
imp 31402 89
all 31403
imp 31404 89
imp 31405 89
imp 31398 31406
imp 31407 89
+ 1785 2326
= 2325 31409
imp 31410 89
all 31411
imp 31412 89
imp 31413 89
all 31414
imp 31415 89
= 2335 10181
imp 31417 89
all 31418
imp 31419 89
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
imp 31416 31424
imp 31425 89
= 2476 1974
imp 31427 89
all 31428
imp 31429 89
imp 10172 89
imp 31430 31431
imp 31432 89
= 9426 2235
imp 31434 89
all 31435
imp 31436 89
imp 10522 89
imp 31437 31438
imp 31439 89
imp 10526 2244
imp 31441 89
+ 12240 2247
= 31443 29483
imp 31444 89
all 31445
imp 31446 89
imp 31447 89
all 31448
imp 31449 89
+ 12249 2247
= 31451 10530
imp 31452 89
all 31453
imp 31454 89
imp 31455 89
all 31456
imp 31457 89
imp 31458 89
imp 31450 31459
imp 31460 89
= 31443 10538
imp 31462 89
all 31463
imp 31464 89
imp 31465 89
all 31466
imp 31467 89
= 31451 2259
imp 31469 89
all 31470
imp 31471 89
imp 31472 89
all 31473
imp 31474 89
imp 31475 89
imp 31468 31476
imp 31477 89
= 602 392
= 550 1
imp 31480 89
imp 31479 31481
imp 31482 89
imp 31478 31483
imp 31461 31484
imp 31442 31485
imp 31440 31486
= 10572 2040
imp 31488 89
all 31489
imp 31490 89
imp 10769 89
imp 31491 31492
imp 31493 89
+ 2962 2057
= 31495 29492
imp 31496 89
all 31497
imp 31498 89
imp 31499 89
all 31500
imp 31501 89
+ 2975 2057
= 31503 10772
imp 31504 89
all 31505
imp 31506 89
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
imp 31502 31511
imp 31512 89
= 31495 2060
imp 31514 89
all 31515
imp 31516 89
imp 31517 89
all 31518
imp 31519 89
= 31503 2071
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
all 31525
imp 31526 89
imp 31527 89
imp 31520 31528
imp 31529 89
= 1785 5
= 602 1
imp 31532 89
imp 31531 31533
imp 31534 89
imp 31530 31535
imp 31513 31536
imp 2051 31537
imp 31494 31538
all 31539
= 10642 2056
imp 31541 89
all 31542
imp 31543 89
imp 31544 10936
imp 31545 89
+ 12335 2161
= 31547 29512
imp 31548 89
all 31549
imp 31550 89
imp 31551 89
all 31552
imp 31553 89
+ 12344 2161
= 31555 10949
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
all 31560
imp 31561 89
imp 31562 89
imp 31554 31563
imp 31564 89
= 31547 2164
imp 31566 89
all 31567
imp 31568 89
imp 31569 89
all 31570
imp 31571 89
= 31555 2173
imp 31573 89
all 31574
imp 31575 89
imp 31576 89
all 31577
imp 31578 89
imp 31579 89
imp 31572 31580
imp 31581 89
= 1974 5
imp 31583 963
imp 31584 89
imp 31582 31585
imp 31565 31586
imp 2159 31587
imp 31546 31588
all 31589
all 31590
+ 3169 4178
= 31592 11080
imp 31593 89
all 31594
imp 31595 89
imp 31596 89
all 31597
imp 31598 89
+ 3180 4178
= 31600 11089
imp 31601 89
all 31602
imp 31603 89
imp 31604 89
all 31605
imp 31606 89
imp 31607 89
imp 31599 31608
imp 31609 89
= 31592 4181
imp 31611 89
all 31612
imp 31613 89
imp 31614 89
all 31615
imp 31616 89
= 31600 4190
imp 31618 89
all 31619
imp 31620 89
imp 31621 89
all 31622
imp 31623 89
imp 31624 89
imp 31617 31625
imp 31626 89
imp 31627 965
imp 31610 31628
imp 4177 31629
imp 11078 31630
all 31631
all 31632
all 31633
+ 12460 2439
= 31635 24253
imp 31636 89
all 31637
imp 31638 89
imp 31639 89
all 31640
imp 31641 89
+ 12469 2439
= 31643 24262
imp 31644 89
all 31645
imp 31646 89
imp 31647 89
all 31648
imp 31649 89
imp 31650 89
imp 31642 31651
imp 31652 89
= 31635 2442
imp 31654 89
all 31655
imp 31656 89
imp 31657 89
all 31658
imp 31659 89
= 31643 2451
imp 31661 89
all 31662
imp 31663 89
imp 31664 89
all 31665
imp 31666 89
imp 31667 89
imp 31660 31668
imp 31669 89
imp 31670 965
imp 31653 31671
imp 2437 31672
imp 12409 31673
all 31674
all 31675
all 31676
all 31677
+ 2962 3444
= 31679 24382
imp 31680 89
all 31681
imp 31682 89
imp 31683 89
all 31684
imp 31685 89
+ 2975 3444
= 31687 24391
imp 31688 89
all 31689
imp 31690 89
imp 31691 89
all 31692
imp 31693 89
imp 31694 89
imp 31686 31695
imp 31696 89
= 31679 3447
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
all 31702
imp 31703 89
= 31687 3456
imp 31705 89
all 31706
imp 31707 89
imp 31708 89
all 31709
imp 31710 89
imp 31711 89
imp 31704 31712
imp 31713 89
imp 31714 965
imp 31697 31715
imp 3443 31716
imp 12458 31717
all 31718
all 31719
all 31720
all 31721
all 31722
spec 3016 1785 4256
spec 31723 127 31724
spec 31678 17 31725
spec 31634 550 31726
spec 31591 392 31727
spec 31540 255 31728
spec 31487 142 31729
mp 31433 31730 4256
mp 31100 31731 4256
mp 31426 31732 4256
+ 2911 12239
+ 31734 2247
= 31735 10538
imp 31736 89
all 31737
imp 31738 89
imp 31739 89
all 31740
imp 31741 89
+ 17 2052
+ 31743 2247
= 31744 3171
imp 31745 89
all 31746
imp 31747 89
imp 31748 89
all 31749
imp 31750 89
imp 31751 89
imp 31742 31752
imp 31753 89
imp 11302 11458
imp 31755 89
imp 31756 89
imp 1972 31757
imp 31758 89
imp 31759 89
imp 1960 31760
imp 31761 89
imp 31762 89
all 31763
imp 31764 89
imp 31765 89
all 31766
imp 31767 89
imp 31768 89
all 31769
imp 31770 89
imp 31771 89
all 31772
imp 31773 89
= 2494 11304
imp 31775 89
all 31776
imp 31777 89
+ 11309 550
= 142 31779
imp 31780 89
all 31781
imp 31782 89
imp 31783 89
imp 31778 31784
imp 31785 89
imp 31786 12565
imp 31787 89
imp 31788 89
imp 11302 31789
imp 31790 89
imp 31791 89
imp 1972 31792
imp 31793 89
imp 31794 89
imp 1960 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 31803 89
all 31804
imp 31805 89
imp 31806 89
all 31807
imp 31808 89
imp 5325 89
imp 3746 31810
imp 31811 89
imp 31809 31812
imp 31774 31813
imp 11536 11630
imp 31815 89
imp 31816 89
imp 1972 31817
imp 31818 89
imp 31819 89
imp 1960 31820
imp 31821 89
imp 31822 89
all 31823
imp 31824 89
imp 31825 89
all 31826
imp 31827 89
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
imp 23101 89
imp 23439 31835
imp 31834 31836
all 31837
imp 11708 11800
imp 31839 89
imp 31840 89
imp 1972 31841
imp 31842 89
imp 31843 89
imp 1960 31844
imp 31845 89
imp 31846 89
all 31847
imp 31848 89
imp 31849 89
all 31850
imp 31851 89
imp 31852 89
all 31853
imp 31854 89
imp 31855 89
all 31856
imp 31857 89
= 392 5
imp 31859 963
imp 31860 89
imp 11762 31861
imp 31858 31862
all 31863
all 31864
imp 11895 12031
imp 31866 89
imp 31867 89
imp 1972 31868
imp 31869 89
imp 31870 89
imp 1960 31871
imp 31872 89
imp 31873 89
all 31874
imp 31875 89
imp 31876 89
all 31877
imp 31878 89
imp 31879 89
all 31880
imp 31881 89
imp 31882 89
all 31883
imp 31884 89
imp 11950 965
imp 31885 31886
all 31887
all 31888
all 31889
spec 31890 127 4256
spec 31865 17 31891
spec 31838 5 31892
spec 31814 1 31893
mp 9816 31894 4256
mp 9864 31895 4256
mp 964 31896 12785
intro 31897
dne 31898
subst 12782 127 5 31899 12790
+ 2068 2900
+ 31901 2247
= 31902 10538
imp 31903 89
all 31904
imp 31905 89
imp 31906 89
all 31907
imp 31908 89
+ 142 2911
+ 31910 2247
= 31911 3171
imp 31912 89
all 31913
imp 31914 89
imp 31915 89
all 31916
imp 31917 89
imp 31918 89
imp 31909 31919
imp 31920 89
mp 964 31896 12729
intro 31922
dne 31923
subst 697 17 1 31924 7176
subst 31921 1 17 31925 4256
subst 31754 5 127 31900 31926
mp 31408 31733 31927
intro 31928
mp 31119 4256 4256
intro 31930
intro 31931
mp 31121 4256 31932
intro 31933
dne 31934
mp 31119 31929 31935
intro 31936
mp 31100 4256 4256
intro 31938
intro 31939
mp 31121 4256 31940
intro 31941
dne 31942
mp 31100 31937 31943
intro 31944
mp 31122 4256 4256
intro 31946
intro 31947
mp 31124 4256 31948
intro 31949
dne 31950
mp 31122 31945 31951
intro 31952
mp 9864 4256 4256
intro 31954
intro 31955
mp 31124 4256 31956
intro 31957
dne 31958
mp 9864 31953 31959
intro 31960
mp 31125 31961 4256
mp 31391 4256 31962
intro 31963
gen 31964
mp 31127 4256 31965
intro 31966
dne 31967
mp 31387 4256 31968
intro 31969
gen 31970
mp 31130 31384 31971
intro 31972
dne 31973
intro 31974
mp 30950 4256 4256
intro 31976
intro 31977
mp 30952 4256 31978
intro 31979
dne 31980
mp 30950 31975 31981
intro 31982
mp 30940 4256 4256
intro 31984
intro 31985
mp 30952 4256 31986
intro 31987
dne 31988
mp 30940 31983 31989
intro 31990
mp 30953 4256 4256
intro 31992
intro 31993
mp 30955 4256 31994
intro 31995
dne 31996
mp 30953 31991 31997
intro 31998
mp 9667 4256 4256
intro 32000
intro 32001
mp 30955 4256 32002
intro 32003
dne 32004
mp 9667 31999 32005
intro 32006
mp 30956 32007 4256
mp 3749 4256 32008
intro 32009
gen 32010
mp 30958 4256 32011
intro 32012
dne 32013
mp 12285 4256 32014
intro 32015
gen 32016
mp 30961 31093 32017
intro 32018
dne 32019
intro 32020
intro 32021
gen 32022
gen 32023
gen 32024
gen 32025
intro 32026
gen 32027
mp 30793 30937 32028
gen 32029
mp 3025 30765 32030
intro 32031
= 21023 19320
imp 32033 89
all 32034
imp 32035 89
imp 32036 89
all 32037
imp 32038 89
= 21031 19426
imp 32040 89
all 32041
imp 32042 89
imp 32043 89
all 32044
imp 32045 89
imp 17824 21038
imp 32046 32047
+ 550 3374
= 32049 3377
imp 32050 89
all 32051
imp 32052 89
imp 32053 89
all 32054
imp 32055 89
= 32049 3389
imp 32057 89
all 32058
imp 32059 89
imp 32060 89
all 32061
imp 32062 89
imp 12941 32063
imp 32056 32064
all 32065
spec 17960 127 17961
spec 32066 2055 32067
spec 32048 5 32068
spec 19434 127 19435
mp 2973 4256 4256
intro 32071
intro 32072
mp 2986 4256 32073
intro 32074
dne 32075
mp 2973 32070 32076
mp 32039 32069 32077
mp 2995 32078 17970
mp 21030 21047 32079
mp 2945 32080 18222
mp 2958 4256 21994
intro 32082
dne 32083
mp 601 32081 32084
mp 961 4256 32085
= 22000 18012
imp 32087 89
all 32088
imp 32089 89
imp 32090 89
all 32091
imp 32092 89
= 22008 18119
imp 32094 89
all 32095
imp 32096 89
imp 32097 89
all 32098
imp 32099 89
imp 18118 22015
imp 32100 32101
+ 392 3374
= 32103 3377
imp 32104 89
all 32105
imp 32106 89
imp 32107 89
all 32108
imp 32109 89
= 32103 3389
imp 32111 89
all 32112
imp 32113 89
imp 32114 89
all 32115
imp 32116 89
imp 12941 32117
imp 32110 32118
all 32119
spec 17960 17 17961
spec 32120 2069 32121
spec 32102 1 32122
spec 18127 17 18128
mp 2984 4256 4256
intro 32125
intro 32126
mp 2986 4256 32127
intro 32128
dne 32129
mp 2984 32124 32130
mp 32093 32123 32131
mp 3003 32132 18182
mp 22007 22024 32133
mp 2949 32134 19455
mp 2958 4256 22067
intro 32136
dne 32137
mp 2956 32135 32138
mp 962 32086 32139
intro 32140
intro 32141
intro 32142
intro 32143
intro 32144
gen 32145
gen 32146
gen 32147
gen 32148
gen 32149
gen 32150
gen 32151
mp 3017 32032 32152
intro 32153
imp 3856 22134
imp 32155 89
imp 32156 89
all 32157
imp 32158 89
imp 32159 89
all 32160
imp 32161 89
imp 30961 89
imp 10041 89
imp 30991 32164
imp 32165 89
= 10058 10050
imp 32167 89
all 32168
imp 32169 89
imp 32170 89
all 32171
imp 32172 89
imp 32173 89
imp 31000 32174
imp 32175 89
imp 32176 89
imp 32166 32177
imp 32178 89
imp 32179 89
imp 9744 32180
imp 32181 89
imp 32182 89
all 32183
imp 32184 89
imp 32185 89
all 32186
imp 32187 89
= 10180 31409
imp 32189 89
all 32190
imp 32191 89
imp 32192 89
all 32193
imp 32194 89
= 10189 10181
imp 32196 89
all 32197
imp 32198 89
imp 32199 89
all 32200
imp 32201 89
imp 32202 89
imp 32195 32203
imp 32204 89
imp 32205 89
imp 31433 32206
imp 32207 89
imp 32208 89
imp 9864 32209
imp 32210 89
imp 32211 89
all 32212
imp 32213 89
imp 32214 89
all 32215
imp 32216 89
* 2475 142
s 32218
= 7 32219
imp 32220 89
all 32221
imp 32222 89
* 1 32219
+ 32224 5
= 255 32225
imp 32226 89
all 32227
imp 32228 89
imp 32229 89
imp 32223 32230
imp 32231 89
imp 32232 89
all 32233
= 7 1556
imp 32235 89
all 32236
imp 32237 89
* 1 1556
+ 32239 5
= 392 32240
imp 32241 89
all 32242
imp 32243 89
imp 32244 89
imp 32238 32245
imp 32246 89
imp 32247 89
all 32248
imp 32249 89
= 550 315
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
imp 313 32255
imp 32256 89
imp 32257 89
all 32258
imp 32259 89
all 32260
spec 543 127 4256
spec 32261 17 32262
spec 32250 392 32263
= 10317 29483
imp 32265 89
all 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
= 10325 10530
imp 32272 89
all 32273
imp 32274 89
imp 32275 89
all 32276
imp 32277 89
imp 32278 89
imp 32271 32279
imp 32280 89
imp 32281 89
imp 31440 32282
imp 32283 89
imp 32284 89
imp 23364 32285
imp 32286 89
imp 32287 89
all 32288
imp 32289 89
imp 32290 89
all 32291
imp 32292 89
= 7 2479
imp 32294 89
all 32295
imp 32296 89
+ 2484 5
= 142 32298
imp 32299 89
all 32300
imp 32301 89
imp 32302 89
imp 32297 32303
imp 32304 89
imp 32305 89
all 32306
imp 1805 89
all 32308
imp 32309 89
= 392 315
imp 32311 89
all 32312
imp 32313 89
imp 32314 89
imp 313 32315
imp 32316 89
imp 32317 89
all 32318
imp 32319 89
all 32320
spec 543 17 4256
spec 32321 5 32322
spec 32310 550 32323
= 10407 29492
imp 32325 89
all 32326
imp 32327 89
imp 32328 89
all 32329
imp 32330 89
= 10416 10772
imp 32332 89
all 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
imp 32338 89
imp 32331 32339
imp 32340 89
imp 32341 89
imp 31494 32342
imp 32343 89
imp 32344 89
imp 23439 32345
imp 32346 89
imp 32347 89
all 32348
imp 32349 89
imp 32350 89
all 32351
imp 32352 89
= 31902 29483
imp 32354 89
all 32355
imp 32356 89
imp 32357 89
all 32358
imp 32359 89
= 31911 10530
imp 32361 89
all 32362
imp 32363 89
imp 32364 89
all 32365
imp 32366 89
imp 32367 89
imp 32360 32368
imp 32369 89
imp 32370 89
imp 31440 32371
imp 32372 89
imp 32373 89
imp 31809 32374
imp 32375 89
imp 32376 89
all 32377
imp 32378 89
spec 32351 5 4256
spec 32377 1 4256
= 1785 1953
imp 32382 89
all 32383
imp 32384 89
imp 32385 89
imp 1951 32386
imp 32387 89
= 2160 1986
imp 32389 89
all 32390
imp 32391 89
imp 32392 89
imp 1984 32393
imp 32394 89
= 2160 2017
imp 32396 89
all 32397
imp 32398 89
imp 32399 89
imp 2015 32400
imp 32401 89
imp 32402 3272
imp 2008 32403
imp 32395 32404
imp 8758 32405
all 32406
all 32407
all 32408
all 32409
all 32410
= 1973 8766
imp 32412 89
all 32413
imp 32414 89
+ 8771 255
= 1785 32416
imp 32417 89
all 32418
imp 32419 89
imp 32420 89
imp 32415 32421
imp 32422 89
= 254 8781
imp 32424 89
all 32425
imp 32426 89
+ 8786 142
= 17 32428
imp 32429 89
all 32430
imp 32431 89
imp 32432 89
imp 32427 32433
imp 32434 89
imp 32435 89
imp 32423 32436
imp 32437 89
imp 32438 89
imp 32411 32439
imp 32440 89
imp 32441 89
imp 1972 32442
imp 32443 89
imp 32444 89
imp 32388 32445
imp 32446 89
imp 32447 89
all 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
all 32454
imp 32455 89
spec 9862 255 4256
s 27648
= 372 32458
imp 32459 89
all 32460
imp 32461 89
* 1 32458
+ 32463 51
= 602 32464
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
imp 32462 32469
imp 32470 89
* 256 2040
s 32472
= 254 32473
imp 32474 89
all 32475
imp 32476 89
* 1 32473
+ 32478 142
= 2056 32479
imp 32480 89
all 32481
imp 32482 89
imp 32483 89
imp 32477 32484
imp 32485 89
* 2009 2040
s 32487
= 184 32488
imp 32489 89
all 32490
imp 32491 89
* 1 32488
+ 32493 17
= 2056 32494
imp 32495 89
all 32496
imp 32497 89
imp 32498 89
imp 32492 32499
imp 32500 89
imp 32501 4662
imp 2008 32502
imp 32486 32503
imp 8553 32504
all 32505
all 32506
all 32507
all 32508
all 32509
* 5269 550
s 32511
= 254 32512
imp 32513 89
all 32514
imp 32515 89
* 1 32512
+ 32517 142
= 602 32518
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
imp 32516 32523
imp 32524 89
= 416 8576
imp 32526 89
all 32527
imp 32528 89
+ 8581 127
= 17 32530
imp 32531 89
all 32532
imp 32533 89
imp 32534 89
imp 32529 32535
imp 32536 89
imp 32537 89
imp 32525 32538
imp 32539 89
imp 32540 89
imp 32510 32541
imp 32542 89
imp 32543 89
imp 1972 32544
imp 32545 89
imp 32546 89
imp 32471 32547
imp 32548 89
imp 32549 89
all 32550
imp 32551 89
imp 32552 89
all 32553
imp 32554 89
spec 32454 142 4256
s 15220
= 372 32557
imp 32558 89
all 32559
imp 32560 89
* 1 32557
+ 32562 51
= 550 32563
imp 32564 89
all 32565
imp 32566 89
imp 32567 89
imp 32561 32568
imp 32569 89
= 255 1965
imp 32571 89
all 32572
imp 32573 89
imp 32574 89
imp 1964 32575
imp 32576 89
* 256 2235
s 32578
= 254 32579
imp 32580 89
all 32581
imp 32582 89
* 1 32579
+ 32584 142
= 2040 32585
imp 32586 89
all 32587
imp 32588 89
imp 32589 89
imp 32583 32590
imp 32591 89
= 1974 2001
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
imp 1999 32597
imp 32598 89
* 2009 2235
s 32600
= 184 32601
imp 32602 89
all 32603
imp 32604 89
* 1 32601
+ 32606 17
= 2040 32607
imp 32608 89
all 32609
imp 32610 89
imp 32611 89
imp 32605 32612
imp 32613 89
= 1974 2032
imp 32615 89
all 32616
imp 32617 89
imp 32618 89
imp 2030 32619
imp 32620 89
imp 32621 3469
imp 32614 32622
imp 32599 32623
imp 32592 32624
imp 3432 32625
all 32626
all 32627
all 32628
all 32629
all 32630
* 3480 392
s 32632
= 416 32633
imp 32634 89
all 32635
imp 32636 89
* 1 32633
+ 32638 127
= 550 32639
imp 32640 89
all 32641
imp 32642 89
imp 32643 89
imp 32637 32644
imp 32645 89
= 184 3497
imp 32647 89
all 32648
imp 32649 89
+ 3502 17
= 255 32651
imp 32652 89
all 32653
imp 32654 89
imp 32655 89
imp 32650 32656
imp 32657 89
imp 32658 89
imp 32646 32659
imp 32660 89
imp 32661 89
imp 32631 32662
imp 32663 89
imp 32664 89
imp 32577 32665
imp 32666 89
imp 32667 89
imp 32570 32668
imp 32669 89
imp 32670 89
all 32671
imp 32672 89
spec 32553 127 4256
s 14975
= 372 32675
imp 32676 89
all 32677
imp 32678 89
* 1 32675
+ 32680 51
= 392 32681
imp 32682 89
all 32683
imp 32684 89
imp 32685 89
imp 32679 32686
imp 32687 89
= 445 1947
imp 32689 89
all 32690
imp 32691 89
+ 1952 0
= 142 32693
imp 32694 89
all 32695
imp 32696 89
imp 32697 89
imp 32692 32698
imp 32699 89
* 256 1974
s 32701
= 254 32702
imp 32703 89
all 32704
imp 32705 89
* 1 32702
+ 32707 142
= 2235 32708
imp 32709 89
all 32710
imp 32711 89
imp 32712 89
imp 32706 32713
imp 32714 89
= 416 1980
imp 32716 89
all 32717
imp 32718 89
+ 1985 127
= 1785 32720
imp 32721 89
all 32722
imp 32723 89
imp 32724 89
imp 32719 32725
imp 32726 89
* 2009 1974
s 32728
= 184 32729
imp 32730 89
all 32731
imp 32732 89
* 1 32729
+ 32734 17
= 2235 32735
imp 32736 89
all 32737
imp 32738 89
imp 32739 89
imp 32733 32740
imp 32741 89
= 7 2011
imp 32743 89
all 32744
imp 32745 89
+ 2016 5
= 1785 32747
imp 32748 89
all 32749
imp 32750 89
imp 32751 89
imp 32746 32752
imp 32753 89
imp 32754 2464
imp 32742 32755
imp 32727 32756
imp 32715 32757
imp 2425 32758
all 32759
all 32760
all 32761
all 32762
all 32763
* 2477 255
s 32765
= 184 32766
imp 32767 89
all 32768
imp 32769 89
* 1 32766
+ 32771 17
= 392 32772
imp 32773 89
all 32774
imp 32775 89
imp 32776 89
imp 32770 32777
imp 32778 89
imp 32779 32306
imp 32780 89
imp 32781 89
imp 32764 32782
imp 32783 89
imp 32784 89
imp 32700 32785
imp 32786 89
imp 32787 89
imp 32688 32788
imp 32789 89
spec 32671 17 4256
mp 32688 4256 4256
mp 32700 4256 4256
= 2575 10081
imp 32794 89
all 32795
imp 32796 89
* 545 2235
s 32798
= 1973 32799
imp 32800 89
all 32801
imp 32802 89
* 1 32799
+ 32804 255
= 2040 32805
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
imp 32803 32810
imp 32811 89
* 545 1785
s 32813
= 254 32814
imp 32815 89
all 32816
imp 32817 89
* 1 32814
+ 32819 142
= 1974 32820
imp 32821 89
all 32822
imp 32823 89
imp 32824 89
imp 32818 32825
imp 32826 89
* 4355 2235
s 32828
= 416 32829
imp 32830 89
all 32831
imp 32832 89
* 1 32829
+ 32834 127
= 2040 32835
imp 32836 89
all 32837
imp 32838 89
imp 32839 89
imp 32833 32840
imp 32841 89
* 4355 1785
s 32843
= 7 32844
imp 32845 89
all 32846
imp 32847 89
* 1 32844
+ 32849 5
= 1974 32850
imp 32851 89
all 32852
imp 32853 89
imp 32854 89
imp 32848 32855
imp 32856 89
imp 12455 3441
imp 32858 89
+ 12240 3444
= 32860 24391
imp 32861 89
all 32862
imp 32863 89
imp 32864 89
all 32865
imp 32866 89
+ 12249 3444
= 32868 3456
imp 32869 89
all 32870
imp 32871 89
imp 32872 89
all 32873
imp 32874 89
imp 32875 89
imp 32867 32876
imp 32877 89
imp 32878 89
imp 32859 32879
imp 32880 89
imp 32857 32881
imp 32842 32882
imp 32827 32883
imp 32812 32884
imp 32797 32885
= 2494 10214
imp 32887 89
all 32888
imp 32889 89
* 2493 2040
s 32891
= 2575 32892
imp 32893 89
all 32894
imp 32895 89
* 1 32892
+ 32897 392
= 2056 32898
imp 32899 89
all 32900
imp 32901 89
imp 32902 89
imp 32896 32903
imp 32904 89
* 2493 1974
s 32906
= 1973 32907
imp 32908 89
all 32909
imp 32910 89
* 1 32907
+ 32912 255
= 2235 32913
imp 32914 89
all 32915
imp 32916 89
imp 32917 89
imp 32911 32918
imp 32919 89
* 2785 2040
s 32921
= 184 32922
imp 32923 89
all 32924
imp 32925 89
* 1 32922
+ 32927 17
= 2056 32928
imp 32929 89
all 32930
imp 32931 89
imp 32932 89
imp 32926 32933
imp 32934 89
* 2785 1974
s 32936
= 7 32937
imp 32938 89
all 32939
imp 32940 89
* 1 32937
+ 32942 5
= 2235 32943
imp 32944 89
all 32945
imp 32946 89
imp 32947 89
imp 32941 32948
imp 32949 89
imp 12528 89
imp 4635 32951
imp 32952 89
imp 32950 32953
imp 32935 32954
imp 32920 32955
imp 32905 32956
imp 32890 32957
all 32958
= 2476 11896
imp 32960 89
all 32961
imp 32962 89
* 2475 2056
s 32964
= 2494 32965
imp 32966 89
all 32967
imp 32968 89
* 1 32965
+ 32970 550
= 2160 32971
imp 32972 89
all 32973
imp 32974 89
imp 32975 89
imp 32969 32976
imp 32977 89
* 2475 2235
s 32979
= 416 32980
imp 32981 89
all 32982
imp 32983 89
* 1 32980
+ 32985 127
= 2040 32986
imp 32987 89
all 32988
imp 32989 89
imp 32990 89
imp 32984 32991
imp 32992 89
* 4481 2056
s 32994
= 184 32995
imp 32996 89
all 32997
imp 32998 89
* 1 32995
+ 33000 17
= 2160 33001
imp 33002 89
all 33003
imp 33004 89
imp 33005 89
imp 32999 33006
imp 33007 89
* 4481 2235
s 33009
= 7 33010
imp 33011 89
all 33012
imp 33013 89
* 1 33010
+ 33015 5
= 2040 33016
imp 33017 89
all 33018
imp 33019 89
imp 33020 89
imp 33014 33021
imp 33022 89
+ 3179 2054
+ 33024 3246
= 33025 3249
imp 33026 89
all 33027
imp 33028 89
imp 33029 89
all 33030
imp 33031 89
+ 602 2068
+ 33033 3246
= 33034 3258
imp 33035 89
all 33036
imp 33037 89
imp 33038 89
all 33039
imp 33040 89
imp 33041 89
imp 33032 33042
imp 33043 89
imp 33044 89
imp 3244 33045
imp 33046 89
imp 33023 33047
imp 33008 33048
imp 32993 33049
imp 32978 33050
imp 32963 33051
all 33052
all 33053
= 9426 12127
imp 33055 89
all 33056
imp 33057 89
* 2477 2160
s 33059
= 254 33060
imp 33061 89
all 33062
imp 33063 89
* 1 33060
+ 33065 142
= 2426 33066
imp 33067 89
all 33068
imp 33069 89
imp 33070 89
imp 33064 33071
imp 33072 89
* 2477 2040
s 33074
= 416 33075
imp 33076 89
all 33077
imp 33078 89
* 1 33075
+ 33080 127
= 2056 33081
imp 33082 89
all 33083
imp 33084 89
imp 33085 89
imp 33079 33086
imp 33087 89
* 2576 2160
s 33089
= 184 33090
imp 33091 89
all 33092
imp 33093 89
* 1 33090
+ 33095 17
= 2426 33096
imp 33097 89
all 33098
imp 33099 89
imp 33100 89
imp 33094 33101
imp 33102 89
* 2576 2040
s 33104
= 7 33105
imp 33106 89
all 33107
imp 33108 89
* 1 33105
+ 33110 5
= 2056 33111
imp 33112 89
all 33113
imp 33114 89
imp 33115 89
imp 33109 33116
imp 33117 89
imp 33118 8209
imp 33103 33119
imp 33088 33120
imp 33073 33121
imp 33058 33122
all 33123
all 33124
all 33125
s 3245
= 1973 33127
imp 33128 89
all 33129
imp 33130 89
* 256 2426
s 33132
= 254 33133
imp 33134 89
all 33135
imp 33136 89
* 1 33133
+ 33138 142
= 2438 33139
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
imp 33137 33144
imp 33145 89
* 256 2056
s 33147
= 416 33148
imp 33149 89
all 33150
imp 33151 89
* 1 33148
+ 33153 127
= 2160 33154
imp 33155 89
all 33156
imp 33157 89
imp 33158 89
imp 33152 33159
imp 33160 89
* 2009 2426
s 33162
= 184 33163
imp 33164 89
all 33165
imp 33166 89
* 1 33163
+ 33168 17
= 2438 33169
imp 33170 89
all 33171
imp 33172 89
imp 33173 89
imp 33167 33174
imp 33175 89
* 2009 2056
s 33177
= 7 33178
imp 33179 89
all 33180
imp 33181 89
* 1 33178
+ 33183 5
= 2160 33184
imp 33185 89
all 33186
imp 33187 89
imp 33188 89
imp 33182 33189
imp 33190 89
imp 33191 8416
imp 33176 33192
imp 33161 33193
imp 33146 33194
imp 33131 33195
all 33196
all 33197
all 33198
all 33199
spec 33200 142 4256
spec 33126 127 33201
spec 33054 17 33202
spec 32959 5 33203
spec 32886 1 33204
+ 2160 1
= 33206 2564
imp 33207 89
all 33208
imp 33209 89
= 2575 2426
imp 33211 89
all 33212
imp 33213 89
+ 2426 1
= 33215 5
imp 33216 89
all 33217
imp 33218 89
= 2575 5
imp 33220 89
all 33221
imp 33222 89
imp 33219 33223
imp 33214 33224
= 2494 17
imp 33226 89
all 33227
imp 33228 89
= 2494 5
imp 33230 89
all 33231
imp 33232 89
imp 123 33233
imp 33229 33234
all 33235
spec 140 253 4256
spec 33236 2056 33237
spec 33225 9762 33238
mp 2425 33239 4256
spec 117 2056 4256
mp 33210 33240 33241
mp 2568 33205 33242
mp 32715 33243 4256
mp 32727 33244 4256
mp 32742 33245 4256
mp 32754 33246 4256
intro 33247
intro 33248
intro 33249
intro 33250
intro 33251
gen 33252
gen 33253
gen 33254
gen 33255
gen 33256
mp 32764 4256 33257
mp 32779 4256 4256
mp 32305 33259 4256
intro 33260
mp 32781 33258 33261
intro 33262
mp 32784 32793 33263
intro 33264
mp 32787 32792 33265
intro 33266
mp 32790 32791 33267
intro 33268
mp 32673 32674 33269
intro 33270
mp 32555 32556 33271
intro 33272
mp 32456 32457 33273
intro 33274
mp 9864 4256 33275
= 2494 2578
imp 33277 89
all 33278
imp 33279 89
+ 2583 550
= 142 33281
imp 33282 89
all 33283
imp 33284 89
imp 33285 89
imp 33280 33286
imp 33287 89
* 2576 255
s 33289
= 2476 33290
imp 33291 89
all 33292
imp 33293 89
* 1 33290
+ 33295 602
= 392 33296
imp 33297 89
all 33298
imp 33299 89
imp 33300 89
imp 33294 33301
imp 33302 89
= 9426 2477
imp 33304 89
all 33305
imp 33306 89
= 10572 3480
imp 33308 89
all 33309
imp 33310 89
* 3480 142
s 33312
= 184 33313
imp 33314 89
all 33315
imp 33316 89
* 1 33313
+ 33318 17
= 255 33319
imp 33320 89
all 33321
imp 33322 89
imp 33323 89
imp 33317 33324
imp 33325 89
* 5335 392
s 33327
= 9426 33328
imp 33329 89
all 33330
imp 33331 89
* 1 33328
+ 33333 1785
= 550 33334
imp 33335 89
all 33336
imp 33337 89
imp 33338 89
imp 33332 33339
imp 33340 89
* 5335 142
s 33342
= 7 33343
imp 33344 89
all 33345
imp 33346 89
* 1 33343
+ 33348 5
= 255 33349
imp 33350 89
all 33351
imp 33352 89
imp 33353 89
imp 33347 33354
imp 33355 89
imp 31437 2244
imp 33357 89
+ 12262 2247
= 33359 29483
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
all 33364
imp 33365 89
+ 12271 2247
= 33367 2259
imp 33368 89
all 33369
imp 33370 89
imp 33371 89
all 33372
imp 33373 89
imp 33374 89
imp 33366 33375
imp 33376 89
imp 33377 89
imp 33358 33378
imp 33379 89
imp 33356 33380
imp 33341 33381
imp 33326 33382
imp 32646 33383
imp 33311 33384
= 10642 5269
imp 33386 89
all 33387
imp 33388 89
* 5269 255
s 33390
= 416 33391
imp 33392 89
all 33393
imp 33394 89
* 1 33391
+ 33396 127
= 392 33397
imp 33398 89
all 33399
imp 33400 89
imp 33401 89
imp 33395 33402
imp 33403 89
* 10225 550
s 33405
= 184 33406
imp 33407 89
all 33408
imp 33409 89
* 1 33406
+ 33411 17
= 602 33412
imp 33413 89
all 33414
imp 33415 89
imp 33416 89
imp 33410 33417
imp 33418 89
* 10225 255
s 33420
= 7 33421
imp 33422 89
all 33423
imp 33424 89
* 1 33421
+ 33426 5
= 392 33427
imp 33428 89
all 33429
imp 33430 89
imp 33431 89
imp 33425 33432
imp 33433 89
imp 33434 2084
imp 33419 33435
imp 33404 33436
imp 32525 33437
imp 33389 33438
all 33439
= 23238 2774
imp 33441 89
all 33442
imp 33443 89
* 2774 602
s 33445
= 1973 33446
imp 33447 89
all 33448
imp 33449 89
* 1 33446
+ 33451 255
= 1785 33452
imp 33453 89
all 33454
imp 33455 89
imp 33456 89
imp 33450 33457
imp 33458 89
* 2774 392
s 33460
= 416 33461
imp 33462 89
all 33463
imp 33464 89
* 1 33461
+ 33466 127
= 550 33467
imp 33468 89
all 33469
imp 33470 89
imp 33471 89
imp 33465 33472
imp 33473 89
* 31189 602
s 33475
= 184 33476
imp 33477 89
all 33478
imp 33479 89
* 1 33476
+ 33481 17
= 1785 33482
imp 33483 89
all 33484
imp 33485 89
imp 33486 89
imp 33480 33487
imp 33488 89
* 31189 392
s 33490
= 7 33491
imp 33492 89
all 33493
imp 33494 89
* 1 33491
+ 33496 5
= 550 33497
imp 33498 89
all 33499
imp 33500 89
imp 33501 89
imp 33495 33502
imp 33503 89
+ 12356 2161
= 33505 2164
imp 33506 89
all 33507
imp 33508 89
imp 33509 89
all 33510
imp 33511 89
+ 12365 2161
= 33513 2173
imp 33514 89
all 33515
imp 33516 89
imp 33517 89
all 33518
imp 33519 89
imp 33520 89
imp 33512 33521
imp 33522 89
imp 33523 89
imp 2159 33524
imp 33525 89
imp 33504 33526
imp 33489 33527
imp 33474 33528
imp 33459 33529
imp 33444 33530
all 33531
all 33532
= 23294 9762
imp 33534 89
all 33535
imp 33536 89
* 9762 1785
s 33538
= 254 33539
imp 33540 89
all 33541
imp 33542 89
* 1 33539
+ 33544 142
= 1974 33545
imp 33546 89
all 33547
imp 33548 89
imp 33549 89
imp 33543 33550
imp 33551 89
* 9762 550
s 33553
= 416 33554
imp 33555 89
all 33556
imp 33557 89
* 1 33554
+ 33559 127
= 602 33560
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
imp 33558 33565
imp 33566 89
* 31278 1785
s 33568
= 184 33569
imp 33570 89
all 33571
imp 33572 89
* 1 33569
+ 33574 17
= 1974 33575
imp 33576 89
all 33577
imp 33578 89
imp 33579 89
imp 33573 33580
imp 33581 89
* 31278 550
s 33583
= 7 33584
imp 33585 89
all 33586
imp 33587 89
* 1 33584
+ 33589 5
= 602 33590
imp 33591 89
all 33592
imp 33593 89
imp 33594 89
imp 33588 33595
imp 33596 89
imp 33597 4203
imp 33582 33598
imp 33567 33599
imp 33552 33600
imp 33537 33601
all 33602
all 33603
all 33604
imp 2568 32758
all 33606
all 33607
all 33608
all 33609
spec 33610 602 4256
spec 33605 5 33611
spec 33533 1 33612
spec 33440 550 33613
spec 33385 392 33614
spec 107 2475 4256
mp 33307 33615 33616
mp 32779 33617 4256
mp 32305 33618 4256
mp 33303 33619 4256
mp 33288 33620 4256
mp 32208 33276 33621
intro 33622
mp 32211 32381 33623
intro 33624
mp 32379 32380 33625
intro 33626
mp 32353 4256 33627
intro 33628
gen 33629
mp 32307 32324 33630
intro 33631
dne 33632
mp 32293 4256 33633
intro 33634
gen 33635
mp 32234 32264 33636
intro 33637
dne 33638
intro 33639
mp 2815 4256 4256
intro 33641
intro 33642
mp 2817 4256 33643
intro 33644
dne 33645
mp 2815 33640 33646
intro 33647
mp 2800 4256 4256
intro 33649
intro 33650
mp 2817 4256 33651
intro 33652
dne 33653
mp 2800 33648 33654
intro 33655
mp 2818 4256 4256
intro 33657
intro 33658
mp 2820 4256 33659
intro 33660
dne 33661
mp 2818 33656 33662
intro 33663
mp 2784 4256 4256
intro 33665
intro 33666
mp 2820 4256 33667
intro 33668
dne 33669
mp 2784 33664 33670
intro 33671
mp 2821 4256 4256
intro 33673
intro 33674
mp 2823 4256 33675
intro 33676
dne 33677
mp 2821 33672 33678
intro 33679
mp 1972 4256 4256
intro 33681
intro 33682
mp 2823 4256 33683
intro 33684
dne 33685
mp 1972 33680 33686
intro 33687
mp 2824 4256 4256
intro 33689
intro 33690
mp 2826 4256 33691
intro 33692
dne 33693
mp 2824 33688 33694
intro 33695
mp 1960 4256 4256
intro 33697
intro 33698
mp 2826 4256 33699
intro 33700
dne 33701
mp 1960 33696 33702
intro 33703
mp 2827 33704 4256
mp 32217 4256 33705
intro 33706
gen 33707
mp 2829 4256 33708
intro 33709
dne 33710
mp 32188 4256 33711
intro 33712
gen 33713
mp 2832 4256 33714
intro 33715
dne 33716
mp 32163 4256 33717
intro 33718
gen 33719
mp 2835 4256 33720
intro 33721
dne 33722
mp 32162 4256 33723
intro 33724
gen 33725
mp 2838 4256 33726
intro 33727
dne 33728
intro 33729
gen 33730
gen 33731
gen 33732
gen 33733
mp 2941 32154 33734
intro 33735
s 14972
= 2494 33737
imp 33738 89
all 33739
imp 33740 89
* 1 33737
+ 33742 550
= 255 33743
imp 33744 89
all 33745
imp 33746 89
imp 33747 89
imp 33741 33748
imp 33749 89
= 7 33737
imp 33751 89
all 33752
imp 33753 89
+ 33742 5
= 255 33755
imp 33756 89
all 33757
imp 33758 89
imp 33759 89
imp 33754 33760
imp 33761 89
imp 33762 12930
imp 33750 33763
= 184 32675
imp 33765 89
all 33766
imp 33767 89
+ 32680 17
= 392 33769
imp 33770 89
all 33771
imp 33772 89
imp 33773 89
imp 33768 33774
imp 33775 89
= 7 32675
imp 33777 89
all 33778
imp 33779 89
+ 32680 5
= 392 33781
imp 33782 89
all 33783
imp 33784 89
imp 33785 89
imp 33780 33786
imp 33787 89
imp 33788 119
imp 33776 33789
all 33790
* 276 392
s 33792
= 184 33793
imp 33794 89
all 33795
imp 33796 89
* 1 33793
+ 33798 17
= 550 33799
imp 33800 89
all 33801
imp 33802 89
imp 33803 89
imp 33797 33804
imp 33805 89
= 7 33793
imp 33807 89
all 33808
imp 33809 89
+ 33798 5
= 550 33811
imp 33812 89
all 33813
imp 33814 89
imp 33815 89
imp 33810 33816
imp 33817 89
imp 33818 119
imp 33806 33819
all 33820
all 33821
= 602 344
imp 33823 89
all 33824
imp 33825 89
imp 33826 89
imp 342 33827
imp 33828 89
= 602 356
imp 33830 89
all 33831
imp 33832 89
imp 33833 89
imp 355 33834
imp 33835 89
imp 33836 119
imp 33829 33837
all 33838
all 33839
all 33840
spec 369 127 4256
spec 33841 17 33842
spec 33822 0 33843
spec 33791 255 33844
spec 33764 51 33845
mp 2730 33846 4256
mp 1960 33847 4256
mp 11289 4256 33848
s 14680
= 2575 33850
imp 33851 89
all 33852
imp 33853 89
* 1 33850
+ 33855 392
= 127 33856
imp 33857 89
all 33858
imp 33859 89
imp 33860 89
imp 33854 33861
imp 33862 89
= 7 33850
imp 33864 89
all 33865
imp 33866 89
+ 33855 5
= 127 33868
imp 33869 89
all 33870
imp 33871 89
imp 33872 89
imp 33867 33873
imp 33874 89
imp 33875 18245
imp 33863 33876
= 184 1947
imp 33878 89
all 33879
imp 33880 89
+ 1952 17
= 142 33882
imp 33883 89
all 33884
imp 33885 89
imp 33886 89
imp 33881 33887
imp 33888 89
= 7 1947
imp 33890 89
all 33891
imp 33892 89
+ 1952 5
= 142 33894
imp 33895 89
all 33896
imp 33897 89
imp 33898 89
imp 33893 33899
imp 33900 89
imp 33901 119
imp 33889 33902
all 33903
= 392 344
imp 33905 89
all 33906
imp 33907 89
imp 33908 89
imp 342 33909
imp 33910 89
= 392 356
imp 33912 89
all 33913
imp 33914 89
imp 33915 89
imp 355 33916
imp 33917 89
imp 33918 119
imp 33911 33919
all 33920
all 33921
all 33922
spec 369 5 4256
spec 33923 1 33924
spec 367 0 33925
spec 33904 142 33926
spec 33877 0 33927
mp 2742 33928 4256
mp 1972 33929 4256
mp 1297 33849 33930
intro 33931
intro 33932
mp 2742 4256 4256
intro 33934
intro 33935
mp 2744 4256 33936
intro 33937
dne 33938
mp 2742 33933 33939
intro 33940
mp 2730 4256 4256
intro 33942
intro 33943
mp 2744 4256 33944
intro 33945
dne 33946
mp 2730 33941 33947
intro 33948
mp 2745 4256 4256
intro 33950
intro 33951
mp 2747 4256 33952
intro 33953
dne 33954
mp 2745 33949 33955
intro 33956
mp 2718 4256 4256
intro 33958
intro 33959
mp 2747 4256 33960
intro 33961
dne 33962
mp 2718 33957 33963
intro 33964
mp 2748 4256 4256
intro 33966
intro 33967
mp 2750 4256 33968
intro 33969
dne 33970
mp 2748 33965 33971
intro 33972
mp 2750 4256 33683
intro 33974
dne 33975
mp 1972 33973 33976
intro 33977
mp 2751 4256 4256
intro 33979
intro 33980
mp 2753 4256 33981
intro 33982
dne 33983
mp 2751 33978 33984
intro 33985
mp 2753 4256 33699
intro 33987
dne 33988
mp 1960 33986 33989
intro 33990
mp 2754 33991 4256
mp 11292 4256 33992
intro 33993
gen 33994
mp 2756 4256 33995
intro 33996
dne 33997
mp 11288 4256 33998
intro 33999
gen 34000
mp 2759 4256 34001
intro 34002
dne 34003
mp 10451 4256 34004
intro 34005
gen 34006
mp 2762 4256 34007
intro 34008
dne 34009
mp 10450 4256 34010
intro 34011
gen 34012
mp 2765 4256 34013
intro 34014
dne 34015
intro 34016
gen 34017
gen 34018
gen 34019
mp 2773 33736 34020
intro 34021
imp 2839 89
all 34023
imp 34024 89
imp 34025 89
all 34026
imp 34027 89
imp 2709 34028
all 34029
imp 2766 89
all 34031
imp 34032 89
imp 34033 89
all 34034
imp 34035 89
ind 2709
imp 2312 2276
all 34038
all 34039
all 34040
all 34041
all 34042
imp 1960 2743
imp 34044 89
imp 34045 89
imp 34043 34046
imp 34047 89
imp 34048 89
imp 1972 34049
imp 34050 89
imp 34051 89
imp 1960 34052
imp 34053 89
imp 34054 89
all 34055
imp 34056 89
imp 34057 89
all 34058
imp 34059 89
imp 34060 89
all 34061
imp 34062 89
imp 34063 89
all 34064
imp 34065 89
imp 34066 89
all 34067
imp 34068 89
spec 34034 51 4256
spec 34067 0 4256
spec 2383 1 4256
mp 2383 34071 34072
intro 34073
mp 34069 34070 34074
intro 34075
mp 34036 34037 34076
= 1973 9762
imp 34078 89
all 34079
imp 34080 89
imp 34081 4207
all 34082
all 34083
all 34084
all 34085
all 34086
* 4481 127
s 34088
= 2575 34089
imp 34090 89
all 34091
imp 34092 89
* 1 34089
+ 34094 392
= 142 34095
imp 34096 89
all 34097
imp 34098 89
imp 34099 89
imp 34093 34100
imp 34101 89
imp 34102 5257
imp 34103 89
imp 34104 89
imp 34087 34105
imp 34106 89
imp 34107 89
imp 1972 34108
imp 34109 89
imp 34110 89
imp 1960 34111
imp 34112 89
imp 34113 89
all 34114
imp 34115 89
imp 34116 89
all 34117
imp 34118 89
imp 34119 89
all 34120
imp 34121 89
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
all 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 2630 89
all 34132
imp 34133 89
imp 34134 89
all 34135
imp 34136 89
imp 2563 89
imp 2540 34138
imp 34139 89
imp 34140 89
all 34141
imp 34142 89
imp 34143 89
all 34144
+ 12356 2963
= 34146 2988
imp 34147 89
all 34148
imp 34149 89
imp 34150 89
all 34151
imp 34152 89
+ 12365 2963
= 34154 2996
imp 34155 89
all 34156
imp 34157 89
imp 34158 89
all 34159
imp 34160 89
imp 34161 89
imp 34153 34162
imp 34163 89
imp 34164 89
imp 2959 34165
imp 34166 89
imp 34167 89
all 34168
imp 34169 89
imp 34170 89
all 34171
imp 34172 89
imp 1303 34173
imp 4056 21951
imp 34175 89
+ 2055 12911
= 34177 18138
imp 34178 89
all 34179
imp 34180 89
imp 34181 89
all 34182
imp 34183 89
+ 2069 12911
= 34185 12914
imp 34186 89
all 34187
imp 34188 89
imp 34189 89
all 34190
imp 34191 89
imp 34192 89
imp 34184 34193
imp 34194 89
imp 34195 89
imp 34176 34196
imp 34197 89
imp 34198 89
all 34199
imp 34200 89
imp 34201 89
all 34202
imp 34203 89
imp 9035 34204
all 34205
spec 2420 127 4256
spec 34206 5 34207
spec 34174 1 34208
mp 1005 34209 4256
= 2575 10093
imp 34211 89
all 34212
imp 34213 89
+ 10098 392
= 142 34215
imp 34216 89
all 34217
imp 34218 89
imp 34219 89
imp 34214 34220
imp 34221 89
imp 34222 10119
imp 34223 89
imp 34224 89
imp 30967 34225
imp 34226 89
imp 34227 89
imp 1972 34228
imp 34229 89
imp 34230 89
imp 1960 34231
imp 34232 89
imp 34233 89
all 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
imp 34239 89
all 34240
imp 34241 89
imp 34242 89
all 34243
imp 34244 89
imp 34245 89
all 34246
imp 34247 89
imp 34248 89
all 34249
imp 34250 89
imp 31041 89
all 34252
imp 34253 89
imp 34254 89
all 34255
imp 34256 89
= 2494 10093
imp 34258 89
all 34259
imp 34260 89
+ 10098 550
= 142 34262
imp 34263 89
all 34264
imp 34265 89
imp 34266 89
imp 34261 34267
imp 34268 89
imp 34269 10119
imp 34270 89
imp 34271 89
imp 30967 34272
imp 34273 89
imp 34274 89
imp 1972 34275
imp 34276 89
imp 34277 89
imp 1960 34278
imp 34279 89
imp 34280 89
all 34281
imp 34282 89
imp 34283 89
all 34284
imp 34285 89
imp 34286 89
all 34287
imp 34288 89
imp 34289 89
all 34290
imp 34291 89
imp 34292 89
all 34293
imp 34294 89
spec 34255 5 4256
spec 34293 1 4256
= 2476 3497
imp 34298 89
all 34299
imp 34300 89
+ 3502 602
= 17 34302
imp 34303 89
all 34304
imp 34305 89
imp 34306 89
imp 34301 34307
imp 34308 89
imp 34309 89
imp 9565 34310
imp 34311 89
imp 34312 89
imp 3479 34313
imp 34314 89
imp 34315 89
imp 1972 34316
imp 34317 89
imp 34318 89
imp 1960 34319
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
imp 34330 89
all 34331
imp 34332 89
imp 2949 2957
imp 34334 89
+ 12240 2963
= 34336 2977
imp 34337 89
all 34338
imp 34339 89
imp 34340 89
all 34341
imp 34342 89
+ 12249 2963
= 34344 2996
imp 34345 89
all 34346
imp 34347 89
imp 34348 89
all 34349
imp 34350 89
imp 34351 89
imp 34343 34352
imp 34353 89
imp 34354 34292
imp 34335 34355
imp 34333 34356
+ 2962 12911
= 34358 18138
imp 34359 89
all 34360
imp 34361 89
imp 34362 89
all 34363
imp 34364 89
+ 2975 12911
= 34366 12914
imp 34367 89
all 34368
imp 34369 89
imp 34370 89
all 34371
imp 34372 89
imp 34373 89
imp 34365 34374
imp 34375 89
imp 34376 31041
imp 34176 34377
imp 23149 34378
all 34379
imp 23161 9701
imp 34381 89
imp 34382 89
imp 9676 34383
imp 34384 89
imp 34385 89
imp 1972 34386
imp 34387 89
imp 34388 89
imp 1960 34389
imp 34390 89
imp 34391 89
all 34392
imp 34393 89
imp 34394 89
all 34395
imp 34396 89
imp 34397 89
all 34398
imp 34399 89
imp 34400 89
all 34401
imp 34402 89
+ 33024 3374
= 34404 3377
imp 34405 89
all 34406
imp 34407 89
imp 34408 89
all 34409
imp 34410 89
+ 33033 3374
= 34412 3389
imp 34413 89
all 34414
imp 34415 89
imp 34416 89
all 34417
imp 34418 89
imp 34419 89
imp 34411 34420
imp 34421 89
= 2575 31191
imp 34423 89
all 34424
imp 34425 89
+ 31196 392
= 142 34427
imp 34428 89
all 34429
imp 34430 89
imp 34431 89
imp 34426 34432
imp 34433 89
imp 34434 31220
imp 34435 89
imp 34436 89
imp 31188 34437
imp 34438 89
imp 34439 89
imp 1972 34440
imp 34441 89
imp 34442 89
imp 1960 34443
imp 34444 89
imp 34445 89
all 34446
imp 34447 89
imp 34448 89
all 34449
imp 34450 89
imp 34451 89
all 34452
imp 34453 89
imp 34454 89
all 34455
imp 34456 89
imp 34422 34457
imp 21958 34458
imp 34403 34459
all 34460
all 34461
imp 2346 31332
imp 2323 34463
imp 9816 34464
all 34465
all 34466
all 34467
imp 2568 8420
all 34469
all 34470
all 34471
all 34472
all 34473
imp 34474 2610
imp 34475 89
imp 34476 89
imp 1972 34477
imp 34478 89
imp 34479 89
imp 1960 34480
imp 34481 89
imp 34482 89
all 34483
imp 34484 89
imp 34485 89
all 34486
imp 34487 89
imp 34488 89
all 34489
imp 34490 89
imp 34491 89
all 34492
imp 34493 89
imp 2269 34494
imp 2246 34495
imp 9895 34496
all 34497
all 34498
all 34499
all 34500
spec 2638 255 4256
spec 34501 142 34502
spec 34468 127 34503
spec 34462 17 34504
spec 34380 5 34505
spec 34357 1 34506
mp 2533 34507 4256
mp 2540 34508 4256
mp 2563 34509 4256
mp 2630 34297 34510
intro 34511
mp 34295 34296 34512
intro 34513
intro 34514
mp 2563 4256 4256
intro 34516
intro 34517
mp 34139 4256 34518
intro 34519
dne 34520
mp 2563 34515 34521
intro 34522
mp 2540 4256 4256
intro 34524
intro 34525
mp 34139 4256 34526
intro 34527
dne 34528
mp 2540 34523 34529
intro 34530
mp 34140 34531 4256
mp 34257 4256 34532
intro 34533
gen 34534
mp 34142 4256 34535
intro 34536
dne 34537
mp 34251 4256 34538
intro 34539
gen 34540
mp 34145 34210 34541
intro 34542
dne 34543
mp 34137 4256 34544
intro 34545
gen 34546
mp 2705 4256 34547
intro 34548
dne 34549
mp 34131 4256 34550
intro 34551
gen 34552
mp 2708 4256 34553
intro 34554
dne 34555
intro 34556
gen 34557
mp 34030 34077 34558
intro 34559
gen 34560
mp 2712 34022 34561
intro 34562
= 2575 5337
imp 34564 89
all 34565
imp 34566 89
+ 5342 392
= 17 34568
imp 34569 89
all 34570
imp 34571 89
imp 34572 89
imp 34567 34573
imp 34574 89
imp 34575 89
imp 34269 34576
imp 34577 89
imp 34578 89
imp 30967 34579
imp 34580 89
imp 34581 89
imp 1972 34582
imp 34583 89
imp 34584 89
imp 1960 34585
imp 34586 89
imp 34587 89
all 34588
imp 34589 89
imp 34590 89
all 34591
imp 34592 89
imp 34593 89
all 34594
imp 34595 89
imp 34596 89
all 34597
imp 34598 89
= 2476 31206
imp 34600 89
all 34601
imp 34602 89
+ 31211 602
= 17 34604
imp 34605 89
all 34606
imp 34607 89
imp 34608 89
imp 34603 34609
imp 34610 89
imp 34611 89
imp 31204 34612
imp 34613 89
imp 34614 89
imp 31188 34615
imp 34616 89
imp 34617 89
imp 1972 34618
imp 34619 89
imp 34620 89
imp 1960 34621
imp 34622 89
imp 34623 89
all 34624
imp 34625 89
imp 34626 89
all 34627
imp 34628 89
imp 34629 89
all 34630
imp 34631 89
imp 34632 89
all 34633
imp 34634 89
= 10572 31280
imp 34636 89
all 34637
imp 34638 89
+ 31285 1974
= 142 34640
imp 34641 89
all 34642
imp 34643 89
imp 34644 89
imp 34639 34645
imp 34646 89
= 9426 31295
imp 34648 89
all 34649
imp 34650 89
+ 31300 1785
= 17 34652
imp 34653 89
all 34654
imp 34655 89
imp 34656 89
imp 34651 34657
imp 34658 89
imp 34659 89
imp 34647 34660
imp 34661 89
imp 34662 89
imp 31277 34663
imp 34664 89
imp 34665 89
imp 1972 34666
imp 34667 89
imp 34668 89
imp 1960 34669
imp 34670 89
imp 34671 89
all 34672
imp 34673 89
imp 34674 89
all 34675
imp 34676 89
imp 34677 89
all 34678
imp 34679 89
imp 34680 89
all 34681
imp 34682 89
= 2476 10242
imp 34684 89
all 34685
imp 34686 89
+ 10247 602
= 17 34688
imp 34689 89
all 34690
imp 34691 89
imp 34692 89
imp 34687 34693
imp 34694 89
= 184 9762
imp 34696 89
all 34697
imp 34698 89
imp 34699 1762
all 34700
all 34701
imp 34702 89
imp 34695 34703
imp 34704 89
imp 34705 89
all 34706
imp 34707 89
imp 34708 89
all 34709
= 416 31206
imp 34711 89
all 34712
imp 34713 89
+ 31211 127
= 17 34715
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
imp 34714 34720
imp 34721 89
= 184 2564
imp 34723 89
all 34724
imp 34725 89
imp 1794 322
imp 34726 34727
all 34728
all 34729
imp 34730 89
imp 34722 34731
imp 34732 89
imp 34733 89
all 34734
imp 34735 89
imp 34736 89
all 34737
imp 34738 89
* 183 1785
s 34740
= 7 34741
imp 34742 89
all 34743
imp 34744 89
* 1 34741
+ 34746 5
= 1974 34747
imp 34748 89
all 34749
imp 34750 89
imp 34751 89
imp 34745 34752
imp 34753 89
imp 34754 322
imp 1746 34755
all 34756
all 34757
imp 34758 89
imp 1742 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
imp 34764 89
all 34765
imp 34766 89
all 34767
= 2235 1754
imp 34769 89
all 34770
imp 34771 89
imp 34772 89
imp 1752 34773
imp 34774 89
imp 34775 322
imp 1746 34776
all 34777
all 34778
imp 34779 89
imp 1742 34780
imp 34781 89
imp 34782 89
all 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
all 34788
all 34789
spec 1777 127 4256
spec 34790 17 34791
spec 34768 2475 34792
spec 34739 255 34793
imp 33131 8420
all 34795
all 34796
all 34797
all 34798
all 34799
s 2564
* 34801 127
s 34802
= 10642 34803
imp 34804 89
all 34805
imp 34806 89
* 1 34803
+ 34808 2235
= 142 34809
imp 34810 89
all 34811
imp 34812 89
imp 34813 89
imp 34807 34814
imp 34815 89
* 34801 5
s 34817
= 10572 34818
imp 34819 89
all 34820
imp 34821 89
* 1 34818
+ 34823 1974
= 17 34824
imp 34825 89
all 34826
imp 34827 89
imp 34828 89
imp 34822 34829
imp 34830 89
imp 34831 89
imp 34816 34832
imp 34833 89
imp 34834 89
imp 34800 34835
imp 34836 89
imp 34837 89
imp 1972 34838
imp 34839 89
imp 34840 89
imp 1960 34841
imp 34842 89
imp 34843 89
all 34844
imp 34845 89
imp 34846 89
all 34847
imp 34848 89
imp 34849 89
all 34850
imp 34851 89
imp 34852 89
all 34853
imp 34854 89
s 8183
= 1973 34856
imp 34857 89
all 34858
imp 34859 89
imp 34860 8661
all 34861
all 34862
all 34863
all 34864
all 34865
s 10081
* 34867 127
s 34868
= 23238 34869
imp 34870 89
all 34871
imp 34872 89
* 1 34869
+ 34874 2040
= 142 34875
imp 34876 89
all 34877
imp 34878 89
imp 34879 89
imp 34873 34880
imp 34881 89
* 34867 5
s 34883
= 10642 34884
imp 34885 89
all 34886
imp 34887 89
* 1 34884
+ 34889 2235
= 17 34890
imp 34891 89
all 34892
imp 34893 89
imp 34894 89
imp 34888 34895
imp 34896 89
imp 34897 89
imp 34882 34898
imp 34899 89
imp 34900 89
imp 34866 34901
imp 34902 89
imp 34903 89
imp 1972 34904
imp 34905 89
imp 34906 89
imp 1960 34907
imp 34908 89
imp 34909 89
all 34910
imp 34911 89
imp 34912 89
all 34913
imp 34914 89
imp 34915 89
all 34916
imp 34917 89
imp 34918 89
all 34919
imp 34920 89
= 184 10081
imp 34922 89
all 34923
imp 34924 89
imp 34925 1762
all 34926
all 34927
imp 34928 89
imp 34659 34929
imp 34930 89
imp 34931 89
all 34932
imp 34933 89
imp 34934 89
all 34935
= 416 34818
imp 34937 89
all 34938
imp 34939 89
+ 34823 127
= 17 34941
imp 34942 89
all 34943
imp 34944 89
imp 34945 89
imp 34940 34946
imp 34947 89
= 184 10214
imp 34949 89
all 34950
imp 34951 89
imp 34952 34727
all 34953
all 34954
imp 34955 89
imp 34948 34956
imp 34957 89
imp 34958 89
all 34959
imp 34960 89
imp 34961 89
all 34962
imp 34963 89
spec 34768 3480 34792
spec 34964 392 34965
s 8390
= 1973 34967
imp 34968 89
all 34969
imp 34970 89
imp 34971 8867
all 34972
all 34973
all 34974
all 34975
all 34976
s 10214
* 34978 127
s 34979
= 23294 34980
imp 34981 89
all 34982
imp 34983 89
* 1 34980
+ 34985 2056
= 142 34986
imp 34987 89
all 34988
imp 34989 89
imp 34990 89
imp 34984 34991
imp 34992 89
* 34978 5
s 34994
= 23238 34995
imp 34996 89
all 34997
imp 34998 89
* 1 34995
+ 35000 2040
= 17 35001
imp 35002 89
all 35003
imp 35004 89
imp 35005 89
imp 34999 35006
imp 35007 89
imp 35008 89
imp 34993 35009
imp 35010 89
imp 35011 89
imp 34977 35012
imp 35013 89
imp 35014 89
imp 1972 35015
imp 35016 89
imp 35017 89
imp 1960 35018
imp 35019 89
imp 35020 89
all 35021
imp 35022 89
imp 35023 89
all 35024
imp 35025 89
imp 35026 89
all 35027
imp 35028 89
imp 35029 89
all 35030
imp 35031 89
s 8631
= 1973 35033
imp 35034 89
all 35035
imp 35036 89
imp 35037 11041
all 35038
all 35039
all 35040
all 35041
all 35042
+ 2564 1
s 11896
* 35045 127
s 35046
= 35044 35047
imp 35048 89
all 35049
imp 35050 89
* 1 35047
+ 35052 2160
= 142 35053
imp 35054 89
all 35055
imp 35056 89
imp 35057 89
imp 35051 35058
imp 35059 89
* 35045 5
s 35061
= 23294 35062
imp 35063 89
all 35064
imp 35065 89
* 1 35062
+ 35067 2056
= 17 35068
imp 35069 89
all 35070
imp 35071 89
imp 35072 89
imp 35066 35073
imp 35074 89
imp 35075 89
imp 35060 35076
imp 35077 89
imp 35078 89
imp 35043 35079
imp 35080 89
imp 35081 89
imp 1972 35082
imp 35083 89
imp 35084 89
imp 1960 35085
imp 35086 89
imp 35087 89
all 35088
imp 35089 89
imp 35090 89
all 35091
imp 35092 89
imp 35093 89
all 35094
imp 35095 89
imp 35096 89
all 35097
imp 35098 89
= 550 1953
imp 35100 89
all 35101
imp 35102 89
imp 35103 89
imp 1951 35104
imp 35105 89
= 2040 1986
imp 35107 89
all 35108
imp 35109 89
imp 35110 89
imp 1984 35111
imp 35112 89
= 2040 2017
imp 35114 89
all 35115
imp 35116 89
imp 35117 89
imp 2015 35118
imp 35119 89
imp 35120 8864
imp 2008 35121
imp 35113 35122
imp 34971 35123
all 35124
all 35125
all 35126
all 35127
all 35128
= 550 34986
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
imp 34984 35134
imp 35135 89
imp 35136 35009
imp 35137 89
imp 35138 89
imp 35129 35139
imp 35140 89
imp 35141 89
imp 1972 35142
imp 35143 89
imp 35144 89
imp 35106 35145
imp 35146 89
imp 35147 89
all 35148
imp 35149 89
imp 35150 89
all 35151
imp 35152 89
imp 35153 89
all 35154
imp 35155 89
spec 35097 127 4256
imp 32742 8658
imp 2008 35158
imp 32715 35159
imp 34860 35160
all 35161
all 35162
all 35163
all 35164
all 35165
* 34867 255
s 35167
= 23238 35168
imp 35169 89
all 35170
imp 35171 89
* 1 35168
+ 35173 2040
= 392 35174
imp 35175 89
all 35176
imp 35177 89
imp 35178 89
imp 35172 35179
imp 35180 89
imp 35181 34898
imp 35182 89
imp 35183 89
imp 35166 35184
imp 35185 89
imp 35186 89
imp 1972 35187
imp 35188 89
imp 35189 89
imp 32688 35190
imp 35191 89
imp 35192 89
all 35193
imp 35194 89
imp 35195 89
all 35196
imp 35197 89
spec 35154 17 4256
= 372 33737
imp 35200 89
all 35201
imp 35202 89
+ 33742 51
= 255 35204
imp 35205 89
all 35206
imp 35207 89
imp 35208 89
imp 35203 35209
imp 35210 89
= 127 1965
imp 35212 89
all 35213
imp 35214 89
imp 35215 89
imp 1964 35216
imp 35217 89
* 256 1785
s 35219
= 254 35220
imp 35221 89
all 35222
imp 35223 89
* 1 35220
+ 35225 142
= 1974 35226
imp 35227 89
all 35228
imp 35229 89
imp 35230 89
imp 35224 35231
imp 35232 89
= 602 2001
imp 35234 89
all 35235
imp 35236 89
imp 35237 89
imp 1999 35238
imp 35239 89
* 2009 1785
s 35241
= 184 35242
imp 35243 89
all 35244
imp 35245 89
* 1 35242
+ 35247 17
= 1974 35248
imp 35249 89
all 35250
imp 35251 89
imp 35252 89
imp 35246 35253
imp 35254 89
= 602 2032
imp 35256 89
all 35257
imp 35258 89
imp 35259 89
imp 2030 35260
imp 35261 89
imp 35262 8416
imp 35255 35263
imp 35240 35264
imp 35233 35265
imp 33131 35266
all 35267
all 35268
all 35269
all 35270
all 35271
* 34801 142
s 35273
= 10642 35274
imp 35275 89
all 35276
imp 35277 89
* 1 35274
+ 35279 2235
= 255 35280
imp 35281 89
all 35282
imp 35283 89
imp 35284 89
imp 35278 35285
imp 35286 89
= 127 34824
imp 35288 89
all 35289
imp 35290 89
imp 35291 89
imp 34822 35292
imp 35293 89
imp 35294 89
imp 35287 35295
imp 35296 89
imp 35297 89
imp 35272 35298
imp 35299 89
imp 35300 89
imp 35218 35301
imp 35302 89
imp 35303 89
imp 35211 35304
imp 35305 89
imp 35306 89
all 35307
imp 35308 89
spec 35196 5 4256
spec 35307 1 4256
= 445 9762
imp 35312 89
all 35313
imp 35314 89
= 445 2564
imp 35316 89
all 35317
imp 35318 89
s 27683
= 7 35320
imp 35321 89
all 35322
imp 35323 89
* 1 35320
+ 35325 5
= 1785 35326
imp 35327 89
all 35328
imp 35329 89
imp 35330 89
imp 35324 35331
imp 35332 89
imp 35333 33762
imp 35319 35334
imp 34754 32247
imp 34925 35336
all 35337
spec 35338 0 4256
spec 35335 51 35339
spec 520 2040 4256
mp 35315 35340 35341
mp 32471 35342 4256
mp 1960 4256 35343
= 445 32675
imp 35345 89
all 35346
imp 35347 89
+ 32680 0
= 392 35349
imp 35350 89
all 35351
imp 35352 89
imp 35353 89
imp 35348 35354
imp 35355 89
= 7 32557
imp 35357 89
all 35358
imp 35359 89
+ 32562 5
= 550 35361
imp 35362 89
all 35363
imp 35364 89
imp 35365 89
imp 35360 35366
imp 35367 89
imp 35368 33875
imp 35319 35369
spec 34927 0 4256
spec 35370 0 35371
mp 35315 35372 35341
mp 35356 35373 4256
mp 1972 4256 35374
= 142 3302
imp 35376 89
= 7 32729
imp 35378 89
all 35379
imp 35380 89
+ 32734 5
= 2235 35382
imp 35383 89
all 35384
imp 35385 89
imp 35386 89
imp 35381 35387
imp 35388 89
= 416 32702
imp 35390 89
all 35391
imp 35392 89
+ 32707 127
= 2235 35394
imp 35395 89
all 35396
imp 35397 89
imp 35398 89
imp 35393 35399
imp 35400 89
= 2575 3245
imp 35402 89
all 35403
imp 35404 89
* 545 2056
s 35406
= 1973 35407
imp 35408 89
all 35409
imp 35410 89
* 1 35407
+ 35412 255
= 2160 35413
imp 35414 89
all 35415
imp 35416 89
imp 35417 89
imp 35411 35418
imp 35419 89
= 254 32799
imp 35421 89
all 35422
imp 35423 89
+ 32804 142
= 2040 35425
imp 35426 89
all 35427
imp 35428 89
imp 35429 89
imp 35424 35430
imp 35431 89
* 4355 2056
s 35433
= 416 35434
imp 35435 89
all 35436
imp 35437 89
* 1 35434
+ 35439 127
= 2160 35440
imp 35441 89
all 35442
imp 35443 89
imp 35444 89
imp 35438 35445
imp 35446 89
= 7 32829
imp 35448 89
all 35449
imp 35450 89
+ 32834 5
= 2040 35452
imp 35453 89
all 35454
imp 35455 89
imp 35456 89
imp 35451 35457
imp 35458 89
= 416 8183
imp 35460 89
all 35461
imp 35462 89
imp 35463 8387
imp 35464 89
+ 12240 8391
= 35466 25149
imp 35467 89
all 35468
imp 35469 89
imp 35470 89
all 35471
imp 35472 89
+ 12249 8391
= 35474 8403
imp 35475 89
all 35476
imp 35477 89
imp 35478 89
all 35479
imp 35480 89
imp 35481 89
imp 35473 35482
imp 35483 89
imp 35484 89
imp 35465 35485
imp 35486 89
imp 35459 35487
imp 35447 35488
imp 35432 35489
imp 35420 35490
imp 35405 35491
= 2494 8183
imp 35493 89
all 35494
imp 35495 89
* 2493 2160
s 35497
= 2575 35498
imp 35499 89
all 35500
imp 35501 89
* 1 35498
+ 35503 392
= 2426 35504
imp 35505 89
all 35506
imp 35507 89
imp 35508 89
imp 35502 35509
imp 35510 89
= 1973 32892
imp 35512 89
all 35513
imp 35514 89
+ 32897 255
= 2056 35516
imp 35517 89
all 35518
imp 35519 89
imp 35520 89
imp 35515 35521
imp 35522 89
* 2785 2160
s 35524
= 184 35525
imp 35526 89
all 35527
imp 35528 89
* 1 35525
+ 35530 17
= 2426 35531
imp 35532 89
all 35533
imp 35534 89
imp 35535 89
imp 35529 35536
imp 35537 89
= 7 32922
imp 35539 89
all 35540
imp 35541 89
+ 32927 5
= 2056 35543
imp 35544 89
all 35545
imp 35546 89
imp 35547 89
imp 35542 35548
imp 35549 89
+ 2962 8632
= 35551 8635
imp 35552 89
all 35553
imp 35554 89
imp 35555 89
all 35556
imp 35557 89
+ 2975 8632
= 35559 8644
imp 35560 89
all 35561
imp 35562 89
imp 35563 89
all 35564
imp 35565 89
imp 35566 89
imp 35558 35567
imp 35568 89
imp 35569 89
imp 8630 35570
imp 35571 89
imp 35550 35572
imp 35538 35573
imp 35523 35574
imp 35511 35575
imp 35496 35576
all 35577
= 2476 8390
imp 35579 89
all 35580
imp 35581 89
* 2475 2426
s 35583
= 2494 35584
imp 35585 89
all 35586
imp 35587 89
* 1 35584
+ 35589 550
= 2438 35590
imp 35591 89
all 35592
imp 35593 89
imp 35594 89
imp 35588 35595
imp 35596 89
= 416 32965
imp 35598 89
all 35599
imp 35600 89
+ 32970 127
= 2160 35602
imp 35603 89
all 35604
imp 35605 89
imp 35606 89
imp 35601 35607
imp 35608 89
* 4481 2426
s 35610
= 184 35611
imp 35612 89
all 35613
imp 35614 89
* 1 35611
+ 35616 17
= 2438 35617
imp 35618 89
all 35619
imp 35620 89
imp 35621 89
imp 35615 35622
imp 35623 89
= 7 32995
imp 35625 89
all 35626
imp 35627 89
+ 33000 5
= 2160 35629
imp 35630 89
all 35631
imp 35632 89
imp 35633 89
imp 35628 35634
imp 35635 89
+ 33024 8838
= 35637 8841
imp 35638 89
all 35639
imp 35640 89
imp 35641 89
all 35642
imp 35643 89
+ 33033 8838
= 35645 8850
imp 35646 89
all 35647
imp 35648 89
imp 35649 89
all 35650
imp 35651 89
imp 35652 89
imp 35644 35653
imp 35654 89
imp 35655 89
imp 8836 35656
imp 35657 89
imp 35636 35658
imp 35624 35659
imp 35609 35660
imp 35597 35661
imp 35582 35662
all 35663
all 35664
= 9426 8631
imp 35666 89
all 35667
imp 35668 89
* 2477 2438
s 35670
= 254 35671
imp 35672 89
all 35673
imp 35674 89
* 1 35671
+ 35676 142
= 3302 35677
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
imp 35675 35682
imp 35683 89
= 416 33060
imp 35685 89
all 35686
imp 35687 89
+ 33065 127
= 2426 35689
imp 35690 89
all 35691
imp 35692 89
imp 35693 89
imp 35688 35694
imp 35695 89
* 2576 2438
s 35697
= 184 35698
imp 35699 89
all 35700
imp 35701 89
* 1 35698
+ 35703 17
= 3302 35704
imp 35705 89
all 35706
imp 35707 89
imp 35708 89
imp 35702 35709
imp 35710 89
= 7 33090
imp 35712 89
all 35713
imp 35714 89
+ 33095 5
= 2426 35716
imp 35717 89
all 35718
imp 35719 89
imp 35720 89
imp 35715 35721
imp 35722 89
imp 35723 11037
imp 35711 35724
imp 35696 35725
imp 35684 35726
imp 35669 35727
all 35728
all 35729
all 35730
* 256 3302
s 35732
= 254 35733
imp 35734 89
all 35735
imp 35736 89
* 1 35733
+ 35738 142
= 3233 35739
imp 35740 89
all 35741
imp 35742 89
imp 35743 89
imp 35737 35744
imp 35745 89
= 416 33133
imp 35747 89
all 35748
imp 35749 89
+ 33138 127
= 2438 35751
imp 35752 89
all 35753
imp 35754 89
imp 35755 89
imp 35750 35756
imp 35757 89
* 2009 3302
s 35759
= 184 35760
imp 35761 89
all 35762
imp 35763 89
* 1 35760
+ 35765 17
= 3233 35766
imp 35767 89
all 35768
imp 35769 89
imp 35770 89
imp 35764 35771
imp 35772 89
= 7 33163
imp 35774 89
all 35775
imp 35776 89
+ 33168 5
= 2438 35778
imp 35779 89
all 35780
imp 35781 89
imp 35782 89
imp 35777 35783
imp 35784 89
imp 35785 11993
imp 35773 35786
imp 35758 35787
imp 35746 35788
imp 12120 35789
all 35790
all 35791
all 35792
all 35793
spec 35794 142 4256
spec 35731 127 35795
spec 35665 17 35796
spec 35578 5 35797
spec 35492 1 35798
mp 9755 35799 4256
= 184 34856
imp 35801 89
all 35802
imp 35803 89
* 183 2160
s 35805
= 7 35806
imp 35807 89
all 35808
imp 35809 89
* 1 35806
+ 35811 5
= 2426 35812
imp 35813 89
all 35814
imp 35815 89
imp 35816 89
imp 35810 35817
imp 35818 89
* 183 1974
s 35820
= 7 35821
imp 35822 89
all 35823
imp 35824 89
* 1 35821
+ 35826 5
= 2235 35827
imp 35828 89
all 35829
imp 35830 89
imp 35831 89
imp 35825 35832
imp 35833 89
imp 35819 35834
imp 35804 35835
all 35836
all 35837
= 184 34967
imp 35839 89
all 35840
imp 35841 89
* 183 2426
s 35843
= 7 35844
imp 35845 89
all 35846
imp 35847 89
* 1 35844
+ 35849 5
= 2438 35850
imp 35851 89
all 35852
imp 35853 89
imp 35854 89
imp 35848 35855
imp 35856 89
* 183 2235
s 35858
= 7 35859
imp 35860 89
all 35861
imp 35862 89
* 1 35859
+ 35864 5
= 2040 35865
imp 35866 89
all 35867
imp 35868 89
imp 35869 89
imp 35863 35870
imp 35871 89
imp 35857 35872
imp 35842 35873
all 35874
all 35875
= 2575 33127
imp 35877 89
all 35878
imp 35879 89
= 7 32814
imp 35881 89
all 35882
imp 35883 89
+ 32819 5
= 1974 35885
imp 35886 89
all 35887
imp 35888 89
imp 35889 89
imp 35884 35890
imp 35891 89
= 7 35407
imp 35893 89
all 35894
imp 35895 89
+ 35412 5
= 2160 35897
imp 35898 89
all 35899
imp 35900 89
imp 35901 89
imp 35896 35902
imp 35903 89
imp 35892 35904
imp 35880 35905
imp 35876 35906
= 184 35033
imp 35908 89
all 35909
imp 35910 89
* 183 2438
s 35912
= 7 35913
imp 35914 89
all 35915
imp 35916 89
* 1 35913
+ 35918 5
= 3302 35919
imp 35920 89
all 35921
imp 35922 89
imp 35923 89
imp 35917 35924
imp 35925 89
* 183 2040
s 35927
= 7 35928
imp 35929 89
all 35930
imp 35931 89
* 1 35928
+ 35933 5
= 2056 35934
imp 35935 89
all 35936
imp 35937 89
imp 35938 89
imp 35932 35939
imp 35940 89
imp 35926 35941
imp 35911 35942
all 35943
all 35944
imp 35834 35819
imp 35804 35946
imp 35945 35947
all 35948
* 183 3302
s 35950
= 7 35951
imp 35952 89
all 35953
imp 35954 89
* 1 35951
+ 35956 5
= 3233 35957
imp 35958 89
all 35959
imp 35960 89
imp 35961 89
imp 35955 35962
imp 35963 89
* 183 2056
s 35965
= 7 35966
imp 35967 89
all 35968
imp 35969 89
* 1 35966
+ 35971 5
= 2160 35972
imp 35973 89
all 35974
imp 35975 89
imp 35976 89
imp 35970 35977
imp 35978 89
imp 35964 35979
imp 1307 35980
all 35981
all 35982
imp 35872 35857
imp 1263 35984
imp 35983 35985
all 35986
all 35987
* 183 3233
s 35989
= 7 35990
imp 35991 89
all 35992
imp 35993 89
* 1 35990
+ 35995 5
= 3245 35996
imp 35997 89
all 35998
imp 35999 89
imp 36000 89
imp 35994 36001
imp 36002 89
= 2426 1659
imp 36004 89
all 36005
imp 36006 89
imp 36007 89
imp 1657 36008
imp 36009 89
imp 36003 36010
imp 1307 36011
all 36012
all 36013
= 2056 1707
imp 36015 89
all 36016
imp 36017 89
imp 36018 89
imp 1705 36019
imp 36020 89
imp 36021 35926
imp 1263 36022
imp 36014 36023
all 36024
all 36025
all 36026
* 183 3245
s 36028
= 7 36029
imp 36030 89
all 36031
imp 36032 89
* 1 36029
+ 36034 5
= 8183 36035
imp 36036 89
all 36037
imp 36038 89
imp 36039 89
imp 36033 36040
imp 36041 89
imp 36042 1666
imp 1307 36043
all 36044
all 36045
imp 1805 35964
imp 1263 36047
imp 36046 36048
all 36049
all 36050
all 36051
all 36052
= 8390 1787
imp 36054 89
all 36055
imp 36056 89
imp 36057 89
imp 1784 36058
imp 36059 89
imp 36060 1666
imp 1307 36061
all 36062
all 36063
= 3245 1659
imp 36065 89
all 36066
imp 36067 89
imp 36068 89
imp 1657 36069
imp 36070 89
imp 1805 36071
imp 1263 36072
imp 36064 36073
all 36074
all 36075
all 36076
all 36077
all 36078
spec 1814 2040 4256
spec 36079 2235 36080
spec 36053 602 36081
spec 36027 550 36082
spec 35988 11896 36083
spec 35949 142 36084
spec 35907 127 36085
mp 35838 36086 4256
+ 3233 1
= 36088 12127
imp 36089 89
all 36090
imp 36091 89
+ 3245 1
= 36093 5
imp 36094 89
all 36095
imp 36096 89
imp 36097 33223
imp 35405 36098
spec 33236 3302 33237
spec 36099 11896 36100
mp 9755 36101 4256
spec 117 3302 4256
mp 36092 36102 36103
mp 31271 36087 36104
mp 1993 36105 4256
mp 32486 35800 36106
imp 35941 1794
imp 35804 36108
all 36109
all 36110
imp 35979 34754
imp 35842 36112
all 36113
all 36114
* 545 550
s 36116
= 7 36117
imp 36118 89
all 36119
imp 36120 89
* 1 36117
+ 36122 5
= 602 36123
imp 36124 89
all 36125
imp 36126 89
imp 36127 89
imp 36121 36128
imp 36129 89
= 7 32799
imp 36131 89
all 36132
imp 36133 89
+ 32804 5
= 2040 36135
imp 36136 89
all 36137
imp 36138 89
imp 36139 89
imp 36134 36140
imp 36141 89
imp 36130 36142
imp 35880 36143
imp 36115 36144
imp 35911 35835
all 36146
all 36147
imp 1794 35941
imp 35804 36149
imp 36148 36150
all 36151
imp 1307 35873
all 36153
all 36154
imp 34754 35979
imp 1263 36156
imp 36155 36157
all 36158
all 36159
= 2056 1659
imp 36161 89
all 36162
imp 36163 89
imp 36164 89
imp 1657 36165
imp 36166 89
imp 35926 36167
imp 1307 36168
all 36169
all 36170
= 2235 1707
imp 36172 89
all 36173
imp 36174 89
imp 36175 89
imp 1705 36176
imp 36177 89
imp 36178 35819
imp 1263 36179
imp 36171 36180
all 36181
all 36182
all 36183
imp 35964 1666
imp 1307 36185
all 36186
all 36187
imp 1805 35857
imp 1263 36189
imp 36188 36190
all 36191
all 36192
all 36193
all 36194
= 3245 1787
imp 36196 89
all 36197
imp 36198 89
imp 36199 89
imp 1784 36200
imp 36201 89
imp 36202 1666
imp 1307 36203
all 36204
all 36205
= 3302 1659
imp 36207 89
all 36208
imp 36209 89
imp 36210 89
imp 1657 36211
imp 36212 89
imp 1805 36213
imp 1263 36214
imp 36206 36215
all 36216
all 36217
all 36218
all 36219
all 36220
spec 1814 1974 4256
spec 36221 1785 36222
spec 36195 392 36223
spec 36184 255 36224
spec 36160 11896 36225
spec 36152 142 36226
spec 36145 17 36227
mp 36111 36228 4256
mp 31271 36229 36104
mp 2008 36230 4256
mp 35401 36107 36231
+ 2009 1
= 36233 12127
imp 36234 89
all 36235
imp 36236 89
+ 4355 1
= 36238 33127
imp 36239 89
all 36240
imp 36241 89
= 7 35434
imp 36243 89
all 36244
imp 36245 89
+ 35439 5
= 2160 36247
imp 36248 89
all 36249
imp 36250 89
imp 36251 89
imp 36246 36252
imp 36253 89
imp 32857 36254
imp 36242 36255
imp 35876 36256
spec 35949 253 36084
spec 36257 5 36258
mp 35838 36259 4256
= 36238 6
imp 36261 89
all 36262
imp 36263 89
imp 33223 36264
spec 190 253 4256
spec 36265 3302 36266
mp 9755 36267 4256
mp 36237 36260 36268
mp 2024 36269 4256
mp 32501 36232 36270
* 4355 550
s 36272
= 7 36273
imp 36274 89
all 36275
imp 36276 89
* 1 36273
+ 36278 5
= 602 36279
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
imp 36277 36284
imp 36285 89
imp 36286 35459
imp 36242 36287
imp 36115 36288
spec 36152 253 36226
spec 36289 1 36290
mp 36111 36291 4256
mp 36237 36292 36268
mp 2039 36293 4256
mp 35389 36271 36294
intro 36295
= 5199 3233
imp 36297 89
all 36298
imp 36299 89
= 6587 5
imp 36301 89
all 36302
imp 36303 89
imp 23233 33223
imp 36304 36305
spec 225 142 4256
spec 36306 3302 36307
= 2575 6
imp 36309 89
all 36310
imp 36311 89
imp 36312 36304
spec 746 142 4256
spec 36313 3302 36314
mp 31271 36315 4256
mp 36300 36308 36316
mp 35377 36317 4256
mp 9755 36296 36318
mp 8209 4256 36319
intro 36320
= 35044 2026
imp 36322 89
all 36323
imp 36324 89
+ 2031 2160
= 550 36326
imp 36327 89
all 36328
imp 36329 89
imp 36330 89
imp 36325 36331
imp 36332 89
= 184 36273
imp 36334 89
all 36335
imp 36336 89
+ 36278 17
= 602 36338
imp 36339 89
all 36340
imp 36341 89
imp 36342 89
imp 36337 36343
imp 36344 89
imp 36286 119
imp 36345 36346
* 2785 602
s 36348
= 184 36349
imp 36350 89
all 36351
imp 36352 89
* 1 36349
+ 36354 17
= 1785 36355
imp 36356 89
all 36357
imp 36358 89
imp 36359 89
imp 36353 36360
imp 36361 89
= 7 36349
imp 36363 89
all 36364
imp 36365 89
+ 36354 5
= 1785 36367
imp 36368 89
all 36369
imp 36370 89
imp 36371 89
imp 36366 36372
imp 36373 89
imp 36374 119
imp 36362 36375
all 36376
* 276 1785
s 36378
= 184 36379
imp 36380 89
all 36381
imp 36382 89
* 1 36379
+ 36384 17
= 1974 36385
imp 36386 89
all 36387
imp 36388 89
imp 36389 89
imp 36383 36390
imp 36391 89
= 7 36379
imp 36393 89
all 36394
imp 36395 89
+ 36384 5
= 1974 36397
imp 36398 89
all 36399
imp 36400 89
imp 36401 89
imp 36396 36402
imp 36403 89
imp 36404 119
imp 36392 36405
all 36406
all 36407
= 2235 344
imp 36409 89
all 36410
imp 36411 89
imp 36412 89
imp 342 36413
imp 36414 89
= 2235 356
imp 36416 89
all 36417
imp 36418 89
imp 36419 89
imp 355 36420
imp 36421 89
imp 36422 119
imp 36415 36423
all 36424
all 36425
all 36426
spec 369 392 4256
spec 36427 255 36428
spec 36408 253 36429
spec 36377 1 36430
spec 36347 2056 36431
mp 2039 36432 4256
+ 10081 1
s 6
* 36435 550
s 36436
= 36434 36437
imp 36438 89
all 36439
imp 36440 89
* 1 36437
+ 36442 2426
= 602 36443
imp 36444 89
all 36445
imp 36446 89
imp 36447 89
imp 36441 36448
imp 36449 89
= 1 255
refl 142
law 36452
subst 36451 142 3302 4256 36453
subst 36450 3302 142 36454 4256
mp 36333 36433 36455
subst 1160 1 2056 36456 6243
= 36434 8183
imp 36458 89
all 36459
imp 36460 89
imp 36461 89
imp 8386 36462
imp 36463 89
= 35466 8403
imp 36465 89
all 36466
imp 36467 89
imp 36468 89
all 36469
imp 36470 89
+ 2438 8393
= 35474 36472
imp 36473 89
all 36474
imp 36475 89
imp 36476 89
all 36477
imp 36478 89
imp 36479 89
imp 36471 36480
imp 36481 89
imp 36482 89
imp 36464 36483
imp 36484 89
= 36434 2011
imp 36486 89
all 36487
imp 36488 89
+ 2016 2426
= 1785 36490
imp 36491 89
all 36492
imp 36493 89
imp 36494 89
imp 36489 36495
imp 36496 89
= 416 32844
imp 36498 89
all 36499
imp 36500 89
+ 32849 127
= 1974 36502
imp 36503 89
all 36504
imp 36505 89
imp 36506 89
imp 36501 36507
imp 36508 89
imp 32857 962
imp 36509 36510
= 184 32937
imp 36512 89
all 36513
imp 36514 89
+ 32942 17
= 2235 36516
imp 36517 89
all 36518
imp 36519 89
imp 36520 89
imp 36515 36521
imp 36522 89
imp 32950 119
imp 36523 36524
all 36525
* 276 2235
s 36527
= 184 36528
imp 36529 89
all 36530
imp 36531 89
* 1 36528
+ 36533 17
= 2040 36534
imp 36535 89
all 36536
imp 36537 89
imp 36538 89
imp 36532 36539
imp 36540 89
= 7 36528
imp 36542 89
all 36543
imp 36544 89
+ 36533 5
= 2040 36546
imp 36547 89
all 36548
imp 36549 89
imp 36550 89
imp 36545 36551
imp 36552 89
imp 36553 119
imp 36541 36554
all 36555
all 36556
= 2056 344
imp 36558 89
all 36559
imp 36560 89
imp 36561 89
imp 342 36562
imp 36563 89
= 2056 356
imp 36565 89
all 36566
imp 36567 89
imp 36568 89
imp 355 36569
imp 36570 89
imp 36571 119
imp 36564 36572
all 36573
all 36574
all 36575
spec 369 602 4256
spec 36576 550 36577
spec 36557 253 36578
spec 36526 5 36579
spec 36511 2160 36580
mp 2024 36581 4256
+ 10214 1
* 36435 1785
s 36584
= 36583 36585
imp 36586 89
all 36587
imp 36588 89
* 1 36585
+ 36590 2438
= 1974 36591
imp 36592 89
all 36593
imp 36594 89
imp 36595 89
imp 36589 36596
imp 36597 89
subst 36598 3302 142 36454 4256
mp 36497 36582 36599
subst 722 5 2160 36600 6488
= 36583 8183
imp 36602 89
all 36603
imp 36604 89
imp 36605 36462
imp 36606 89
+ 2974 2900
+ 36608 8391
+ 3302 8393
= 36609 36610
imp 36611 89
all 36612
imp 36613 89
imp 36614 89
all 36615
imp 36616 89
+ 392 2911
+ 36618 8391
= 36619 36472
imp 36620 89
all 36621
imp 36622 89
imp 36623 89
all 36624
imp 36625 89
imp 36626 89
imp 36617 36627
imp 36628 89
imp 36629 89
imp 36607 36630
imp 36631 89
= 36583 1995
imp 36633 89
all 36634
imp 36635 89
+ 2000 2438
= 550 36637
imp 36638 89
all 36639
imp 36640 89
imp 36641 89
imp 36636 36642
imp 36643 89
= 254 36117
imp 36645 89
all 36646
imp 36647 89
+ 36122 142
= 602 36649
imp 36650 89
all 36651
imp 36652 89
imp 36653 89
imp 36648 36654
imp 36655 89
imp 36130 5325
imp 36656 36657
* 2493 602
s 36659
= 184 36660
imp 36661 89
all 36662
imp 36663 89
* 1 36660
+ 36665 17
= 1785 36666
imp 36667 89
all 36668
imp 36669 89
imp 36670 89
imp 36664 36671
imp 36672 89
= 7 36660
imp 36674 89
all 36675
imp 36676 89
+ 36665 5
= 1785 36678
imp 36679 89
all 36680
imp 36681 89
imp 36682 89
imp 36677 36683
imp 36684 89
imp 36685 119
imp 36673 36686
all 36687
spec 36408 142 36429
spec 36688 17 36689
spec 36658 2426 36690
mp 2008 36691 4256
+ 11896 1
* 6 550
s 36694
= 36693 36695
imp 36696 89
all 36697
imp 36698 89
* 1 36695
+ 36700 3302
= 602 36701
imp 36702 89
all 36703
imp 36704 89
imp 36705 89
imp 36699 36706
imp 36707 89
* 12127 1974
s 36709
= 36583 36710
imp 36711 89
all 36712
imp 36713 89
* 1 36710
+ 36715 2438
= 2235 36716
imp 36717 89
all 36718
imp 36719 89
imp 36720 89
imp 36714 36721
imp 36722 89
+ 12127 1
= 36724 12127
imp 36725 89
all 36726
imp 36727 89
+ 33127 1
= 36729 33127
imp 36730 89
all 36731
imp 36732 89
* 33127 2235
s 36734
= 7 36735
imp 36736 89
all 36737
imp 36738 89
* 1 36735
+ 36740 5
= 2040 36741
imp 36742 89
all 36743
imp 36744 89
imp 36745 89
imp 36739 36746
imp 36747 89
* 33127 550
s 36749
= 7 36750
imp 36751 89
all 36752
imp 36753 89
* 1 36750
+ 36755 5
= 602 36756
imp 36757 89
all 36758
imp 36759 89
imp 36760 89
imp 36754 36761
imp 36762 89
imp 36748 36763
imp 36733 36764
spec 36110 3302 4256
spec 36765 2426 36766
spec 107 11896 4256
mp 36728 36767 36768
mp 36723 36769 4256
subst 36708 3302 142 36454 36770
mp 36644 36692 36771
subst 697 17 2426 36772 7176
* 2053 3233
+ 2911 36774
+ 36775 8391
= 36776 36610
imp 36777 89
all 36778
imp 36779 89
imp 36780 89
all 36781
imp 36782 89
* 371 3233
+ 17 36784
+ 36785 8391
= 36786 36472
imp 36787 89
all 36788
imp 36789 89
imp 36790 89
all 36791
imp 36792 89
imp 36793 89
imp 36783 36794
imp 36795 89
imp 36796 89
imp 36607 36797
imp 36798 89
= 36693 1980
imp 36800 89
all 36801
imp 36802 89
+ 1985 3302
= 1785 36804
imp 36805 89
all 36806
imp 36807 89
imp 36808 89
imp 36803 36809
imp 36810 89
= 1973 32814
imp 36812 89
all 36813
imp 36814 89
+ 32819 255
= 1974 36816
imp 36817 89
all 36818
imp 36819 89
imp 36820 89
imp 36815 36821
imp 36822 89
imp 35892 7166
imp 36823 36824
= 184 32907
imp 36826 89
all 36827
imp 36828 89
+ 32912 17
= 2235 36830
imp 36831 89
all 36832
imp 36833 89
imp 36834 89
imp 36829 36835
imp 36836 89
= 7 32907
imp 36838 89
all 36839
imp 36840 89
+ 32912 5
= 2235 36842
imp 36843 89
all 36844
imp 36845 89
imp 36846 89
imp 36841 36847
imp 36848 89
imp 36849 119
imp 36837 36850
all 36851
spec 36557 142 36578
spec 36852 127 36853
spec 36825 2438 36854
mp 1993 36855 4256
* 6 1785
s 36857
= 36724 36858
imp 36859 89
all 36860
imp 36861 89
* 1 36858
+ 36863 3233
= 1974 36864
imp 36865 89
all 36866
imp 36867 89
imp 36868 89
imp 36862 36869
imp 36870 89
* 12127 2040
s 36872
= 36693 36873
imp 36874 89
all 36875
imp 36876 89
* 1 36873
+ 36878 3302
= 2056 36879
imp 36880 89
all 36881
imp 36882 89
imp 36883 89
imp 36877 36884
imp 36885 89
* 33127 2056
s 36887
= 7 36888
imp 36889 89
all 36890
imp 36891 89
* 1 36888
+ 36893 5
= 2160 36894
imp 36895 89
all 36896
imp 36897 89
imp 36898 89
imp 36892 36899
imp 36900 89
* 33127 1785
s 36902
= 7 36903
imp 36904 89
all 36905
imp 36906 89
* 1 36903
+ 36908 5
= 1974 36909
imp 36910 89
all 36911
imp 36912 89
imp 36913 89
imp 36907 36914
imp 36915 89
imp 36901 36916
imp 36733 36917
spec 35837 3302 4256
spec 36918 2438 36919
mp 36728 36920 36768
mp 36886 36921 4256
subst 36871 3302 142 36454 36922
mp 36811 36856 36923
subst 12782 127 2438 36924 12790
* 2053 3302
+ 36784 36926
+ 36927 8184
+ 2438 8186
= 36928 36929
imp 36930 89
all 36931
imp 36932 89
imp 36933 89
all 36934
imp 36935 89
* 371 3302
+ 3233 36937
+ 36938 8184
+ 2426 8186
= 36939 36940
imp 36941 89
all 36942
imp 36943 89
imp 36944 89
all 36945
imp 36946 89
imp 36947 89
imp 36936 36948
imp 36949 89
= 36434 3245
imp 36951 89
all 36952
imp 36953 89
= 35044 3245
imp 36955 89
all 36956
imp 36957 89
imp 36958 89
imp 36954 36959
imp 36960 89
mp 36961 4256 4256
mp 36950 36962 4256
intro 36963
subst 36799 2438 127 36925 36964
subst 36632 2426 17 36773 36965
subst 36485 2160 5 36601 36966
subst 35487 2056 1 36457 36967
mp 8209 4256 36968
intro 36969
mp 35377 36321 36970
intro 36971
dne 36972
intro 36973
intro 36974
intro 36975
intro 36976
intro 36977
gen 36978
gen 36979
gen 36980
gen 36981
gen 36982
mp 31277 4256 36983
mp 34647 4256 4256
mp 34659 36985 4256
intro 36986
mp 34662 36984 36987
intro 36988
mp 34665 35375 36989
intro 36990
mp 34668 35344 36991
intro 36992
mp 34671 35311 36993
intro 36994
mp 35309 35310 36995
intro 36996
mp 35198 35199 36997
intro 36998
mp 35156 35157 36999
intro 37000
intro 37001
mp 34928 4256 4256
intro 37003
intro 37004
mp 34930 4256 37005
intro 37006
dne 37007
mp 34928 37002 37008
intro 37009
mp 34659 4256 4256
intro 37011
intro 37012
mp 34930 4256 37013
intro 37014
dne 37015
mp 34659 37010 37016
intro 37017
mp 34931 37018 4256
mp 35099 4256 37019
intro 37020
gen 37021
mp 34933 4256 37022
intro 37023
dne 37024
mp 35032 4256 37025
intro 37026
gen 37027
mp 34936 34966 37028
intro 37029
dne 37030
intro 37031
mp 34702 4256 4256
intro 37033
intro 37034
mp 34704 4256 37035
intro 37036
dne 37037
mp 34702 37032 37038
intro 37039
mp 34695 4256 4256
intro 37041
intro 37042
mp 34704 4256 37043
intro 37044
dne 37045
mp 34695 37040 37046
intro 37047
mp 34705 37048 4256
mp 34921 4256 37049
intro 37050
gen 37051
mp 34707 4256 37052
intro 37053
dne 37054
mp 34855 4256 37055
intro 37056
gen 37057
mp 34710 34794 37058
intro 37059
dne 37060
intro 37061
mp 2509 4256 4256
intro 37063
intro 37064
mp 2511 4256 37065
intro 37066
dne 37067
mp 2509 37062 37068
intro 37069
mp 2492 4256 4256
intro 37071
intro 37072
mp 2511 4256 37073
intro 37074
dne 37075
mp 2492 37070 37076
intro 37077
mp 2512 4256 4256
intro 37079
intro 37080
mp 2514 4256 37081
intro 37082
dne 37083
mp 2512 37078 37084
intro 37085
mp 2474 4256 4256
intro 37087
intro 37088
mp 2514 4256 37089
intro 37090
dne 37091
mp 2474 37086 37092
intro 37093
mp 2515 4256 4256
intro 37095
intro 37096
mp 2517 4256 37097
intro 37098
dne 37099
mp 2515 37094 37100
intro 37101
mp 2517 4256 33683
intro 37103
dne 37104
mp 1972 37102 37105
intro 37106
mp 2518 4256 4256
intro 37108
intro 37109
mp 2520 4256 37110
intro 37111
dne 37112
mp 2518 37107 37113
intro 37114
mp 2520 4256 33699
intro 37116
dne 37117
mp 1960 37115 37118
intro 37119
mp 2521 37120 4256
mp 34683 4256 37121
intro 37122
gen 37123
mp 2523 4256 37124
intro 37125
dne 37126
mp 34635 4256 37127
intro 37128
gen 37129
mp 2526 4256 37130
intro 37131
dne 37132
mp 31178 4256 37133
intro 37134
gen 37135
mp 2529 4256 37136
intro 37137
dne 37138
mp 34599 4256 37139
intro 37140
gen 37141
mp 2532 4256 37142
intro 37143
dne 37144
intro 37145
intro 37146
intro 37147
gen 37148
gen 37149
gen 37150
gen 37151
gen 37152
gen 37153
mp 2639 34563 37154
intro 37155
* 2053 5
+ 2911 37157
= 1 37158
imp 999 37159
+ 847 5
= 37161 2901
imp 37162 89
all 37163
imp 37164 89
imp 37165 89
imp 913 37166
imp 37167 89
imp 1005 37168
imp 37169 89
imp 37160 37170
imp 37171 89
imp 37172 89
all 37173
= 1 2901
imp 721 37175
= 728 12262
imp 37177 89
all 37178
imp 37179 89
imp 37180 89
imp 249 37181
imp 37182 89
imp 727 37183
imp 37184 89
imp 37176 37185
imp 37186 89
imp 37187 89
all 37188
imp 37189 89
* 2053 1
+ 1447 37191
spec 743 37192 4256
spec 37190 17 37193
+ 12240 2541
= 37195 2544
imp 37196 89
all 37197
imp 37198 89
imp 37199 89
all 37200
imp 37201 89
+ 12249 2541
= 37203 2553
imp 37204 89
all 37205
imp 37206 89
imp 37207 89
all 37208
imp 37209 89
imp 37210 89
imp 37202 37211
imp 37212 89
imp 37213 89
imp 2540 37214
imp 37215 89
imp 37216 89
all 37217
imp 37218 89
imp 37219 89
all 37220
imp 37221 89
= 1 2912
imp 1297 37223
= 1321 12271
imp 37225 89
all 37226
imp 37227 89
imp 37228 89
imp 955 37229
imp 37230 89
imp 1303 37231
imp 37232 89
imp 37224 37233
imp 37234 89
imp 37235 89
all 37236
= 1 12271
imp 721 37238
= 728 2069
imp 37240 89
all 37241
imp 37242 89
imp 37243 89
imp 249 37244
imp 37245 89
imp 727 37246
imp 37247 89
imp 37239 37248
imp 37249 89
imp 37250 89
all 37251
imp 37252 89
+ 17 1447
spec 743 37254 4256
spec 37253 127 37255
imp 3006 89
imp 2959 37257
imp 37258 89
imp 37259 89
all 37260
imp 37261 89
imp 37262 89
all 37263
imp 37264 89
imp 2895 2538
imp 37266 89
= 37195 2914
imp 37268 89
all 37269
imp 37270 89
imp 37271 89
all 37272
imp 37273 89
imp 37274 37211
imp 37275 89
imp 37276 89
imp 37267 37277
imp 37278 89
imp 37279 89
all 37280
imp 37281 89
spec 37263 5 4256
spec 37280 1 4256
= 1308 12262
imp 37285 89
all 37286
imp 37287 89
imp 37288 89
imp 1307 37289
= 5 2901
imp 1297 37291
imp 37290 89
imp 1303 37293
imp 37294 89
imp 37292 37295
mp 37294 4256 4256
intro 37297
intro 37298
mp 37296 4256 37299
intro 37300
dne 37301
mp 1303 37302 4256
mp 1307 4256 4256
intro 37304
intro 37305
mp 37290 37303 37306
intro 37307
dne 37308
mp 1307 4256 37309
mp 37232 4256 4256
intro 37311
intro 37312
mp 37234 4256 37313
intro 37314
dne 37315
mp 1303 37316 4256
mp 955 4256 4256
intro 37318
intro 37319
mp 37230 37317 37320
intro 37321
dne 37322
mp 955 37310 37323
intro 37324
mp 2387 4256 37325
+ 2055 1335
= 3069 37327
imp 37328 89
all 37329
imp 37330 89
imp 37331 89
all 37332
imp 37333 89
= 29827 2553
imp 37335 89
all 37336
imp 37337 89
imp 37338 89
all 37339
imp 37340 89
+ 17 2541
= 37342 2914
imp 37343 89
all 37344
imp 37345 89
imp 37346 89
all 37347
imp 37348 89
imp 37341 37349
= 18130 2988
imp 37351 89
all 37352
imp 37353 89
imp 37354 89
all 37355
imp 37356 89
imp 29745 37357
all 37358
spec 867 142 4256
spec 37359 5 37360
spec 37350 2901 37361
imp 37296 89
= 255 0
= 1 12262
imp 37364 37365
+ 1335 5
= 37367 2055
imp 37368 89
all 37369
imp 37370 89
imp 37371 89
imp 2537 37372
imp 37373 89
imp 9035 37374
imp 37375 89
imp 37366 37376
imp 37377 89
+ 12240 2543
= 37342 37379
imp 37380 89
all 37381
imp 37382 89
imp 37383 89
all 37384
imp 37385 89
imp 37378 37386
= 1 2055
imp 721 37388
= 728 12240
imp 37390 89
all 37391
imp 37392 89
imp 37393 89
imp 249 37394
imp 37395 89
imp 727 37396
imp 37397 89
imp 37389 37398
imp 37399 89
+ 2962 703
= 800 37401
imp 37402 89
all 37403
imp 37404 89
imp 37405 89
all 37406
imp 37407 89
imp 37400 37408
all 37409
spec 997 2901 4256
spec 37410 142 37411
spec 37387 5 37412
mp 37363 37413 4256
mp 37334 37362 37414
mp 2396 4256 37415
+ 17 1333
+ 2069 1335
= 37417 37418
imp 37419 89
all 37420
imp 37421 89
imp 37422 89
all 37423
imp 37424 89
+ 127 2541
= 37426 2553
imp 37427 89
all 37428
imp 37429 89
imp 37430 89
all 37431
imp 37432 89
= 37342 2544
imp 37434 89
all 37435
imp 37436 89
imp 37437 89
all 37438
imp 37439 89
imp 37433 37440
spec 37359 1 37360
spec 37441 2912 37442
imp 37364 37238
= 37367 2069
imp 37445 89
all 37446
imp 37447 89
imp 37448 89
imp 2537 37449
imp 37450 89
imp 9035 37451
imp 37452 89
imp 37444 37453
imp 37454 89
+ 12249 2543
= 37342 37456
imp 37457 89
all 37458
imp 37459 89
imp 37460 89
all 37461
imp 37462 89
imp 37455 37463
= 1 2069
imp 721 37465
= 728 12249
imp 37467 89
all 37468
imp 37469 89
imp 37470 89
imp 249 37471
imp 37472 89
imp 727 37473
imp 37474 89
imp 37466 37475
imp 37476 89
+ 2975 703
= 800 37478
imp 37479 89
all 37480
imp 37481 89
imp 37482 89
all 37483
imp 37484 89
imp 37477 37485
all 37486
spec 997 2912 4256
spec 37487 142 37488
spec 37464 1 37489
mp 37235 37490 4256
mp 37425 37443 37491
mp 2405 37416 37492
intro 37493
mp 2408 37326 37494
intro 37495
mp 2411 37284 37496
intro 37497
mp 37282 37283 37498
intro 37499
mp 37265 4256 37500
intro 37501
gen 37502
mp 37237 37256 37503
intro 37504
dne 37505
mp 37222 4256 37506
intro 37507
gen 37508
mp 37174 37194 37509
intro 37510
dne 37511
intro 37512
gen 37513
gen 37514
gen 37515
mp 2421 37156 37516
intro 37517
= 51 1953
imp 37519 89
all 37520
imp 37521 89
imp 37522 89
imp 1951 37523
imp 37524 89
= 51 1986
imp 37526 89
all 37527
imp 37528 89
imp 37529 89
imp 1984 37530
imp 37531 89
= 51 2017
imp 37533 89
all 37534
imp 37535 89
imp 37536 89
imp 2015 37537
imp 37538 89
+ 2055 3374
= 37540 3377
imp 37541 89
all 37542
imp 37543 89
imp 37544 89
all 37545
imp 37546 89
+ 2069 3374
= 37548 3389
imp 37549 89
all 37550
imp 37551 89
imp 37552 89
all 37553
imp 37554 89
imp 37555 89
imp 37547 37556
imp 37557 89
imp 37558 89
imp 21958 37559
imp 37560 89
imp 2039 37561
imp 37539 37562
imp 2008 37563
imp 37532 37564
imp 2312 37565
all 37566
all 37567
all 37568
all 37569
all 37570
imp 37525 2360
imp 37572 89
imp 37573 89
imp 37571 37574
imp 37575 89
imp 37576 89
imp 1972 37577
imp 37578 89
imp 37579 89
imp 37525 37580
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
spec 2381 51 4256
* 51 51
s 37593
= 372 37594
imp 37595 89
all 37596
imp 37597 89
* 1 37594
+ 37599 51
= 51 37600
imp 37601 89
all 37602
imp 37603 89
imp 37604 89
imp 37598 37605
imp 37606 89
* 256 51
s 37608
= 254 37609
imp 37610 89
all 37611
imp 37612 89
* 1 37609
+ 37614 142
= 51 37615
imp 37616 89
all 37617
imp 37618 89
imp 37619 89
imp 37613 37620
imp 37621 89
* 2009 51
s 37623
= 184 37624
imp 37625 89
all 37626
imp 37627 89
* 1 37624
+ 37629 17
= 51 37630
imp 37631 89
all 37632
imp 37633 89
imp 37634 89
imp 37628 37635
imp 37636 89
imp 2039 34198
imp 37637 37638
imp 2008 37639
imp 37622 37640
imp 2312 37641
all 37642
all 37643
all 37644
all 37645
all 37646
imp 37607 2360
imp 37648 89
imp 37649 89
imp 37647 37650
imp 37651 89
imp 37652 89
imp 1972 37653
imp 37654 89
imp 37655 89
imp 37607 37656
imp 37657 89
imp 37658 89
all 37659
imp 37660 89
imp 37661 89
all 37662
imp 37663 89
spec 37589 51 4256
= 0 1965
imp 37666 89
all 37667
imp 37668 89
imp 37669 89
imp 1964 37670
imp 37671 89
= 0 2001
imp 37673 89
all 37674
imp 37675 89
imp 37676 89
imp 1999 37677
imp 37678 89
= 0 2032
imp 37680 89
all 37681
imp 37682 89
imp 37683 89
imp 2030 37684
imp 37685 89
imp 3744 89
imp 2959 37687
imp 37688 89
imp 37686 37689
imp 37637 37690
imp 37679 37691
imp 37622 37692
imp 2312 37693
all 37694
all 37695
all 37696
all 37697
all 37698
imp 37672 89
imp 37607 37700
imp 37701 89
imp 37702 89
imp 37699 37703
imp 37704 89
imp 37705 89
imp 37672 37706
imp 37707 89
imp 37708 89
imp 37607 37709
imp 37710 89
imp 37711 89
all 37712
imp 37713 89
spec 37662 0 4256
= 445 37594
imp 37716 89
all 37717
imp 37718 89
+ 37599 0
= 0 37720
imp 37721 89
all 37722
imp 37723 89
imp 37724 89
imp 37719 37725
imp 37726 89
= 416 37609
imp 37728 89
all 37729
imp 37730 89
+ 37614 127
= 0 37732
imp 37733 89
all 37734
imp 37735 89
imp 37736 89
imp 37731 37737
imp 37738 89
= 7 37624
imp 37740 89
all 37741
imp 37742 89
+ 37629 5
= 0 37744
imp 37745 89
all 37746
imp 37747 89
imp 37748 89
imp 37743 37749
imp 37750 89
imp 37751 34140
imp 37637 37752
imp 37739 37753
imp 37622 37754
imp 2312 37755
all 37756
all 37757
all 37758
all 37759
all 37760
imp 37727 89
imp 37607 37762
imp 37763 89
imp 37764 89
imp 37761 37765
imp 37766 89
imp 37767 89
imp 37727 37768
imp 37769 89
imp 37770 89
imp 37607 37771
imp 37772 89
spec 37712 51 4256
+ 371 0
= 37775 37594
spec 37596 0 4256
= 37775 1
= 1 37594
= 37594 1
= 37594 208
spec 56 51 4256
refl 37594
law 37783
subst 37781 37593 51 37782 37784
subst 37780 371 14672 14938 37785
subst 37779 37594 14672 37786 37784
= 37775 9122
refl 37775
law 37789
subst 37788 371 14672 14938 37790
subst 37778 14908 14672 14912 37791
subst 37778 14672 37594 37787 37792
mp 37776 37777 37793
intro 37794
mp 37598 4256 37795
* 0 37594
+ 37797 51
= 51 37798
spec 37602 0 4256
= 1 37798
= 37798 1
+ 0 51
spec 3 51 4256
+ 1 51
= 37798 37805
= 37797 1
* 0 14672
spec 49 14672 4256
= 37797 48
refl 37797
law 37811
subst 37810 37594 14672 37786 37812
subst 37807 37808 0 37809 37813
refl 37798
law 37815
subst 37806 37797 0 37814 37816
subst 37802 37803 51 37804 37817
subst 37801 37798 51 37818 37816
mp 37799 37800 37819
intro 37820
mp 37604 37796 37821
intro 37822
mp 37607 4256 37823
= 14672 37594
spec 37717 51 4256
mp 37825 37826 37787
intro 37827
mp 37719 4256 37828
+ 37797 0
= 0 37830
spec 37722 0 4256
= 1 37830
= 37830 1
+ 0 0
add0 0
law 37836
= 37830 9122
refl 37830
law 37839
subst 37838 37797 0 37814 37840
subst 37834 37835 0 37837 37841
subst 37833 37830 0 37842 37840
mp 37831 37832 37843
intro 37844
mp 37724 37829 37845
intro 37846
mp 37727 4256 37847
= 1973 255
imp 37849 89
all 37850
imp 37851 89
spec 196 142 4256
= 2 255
imp 37854 89
all 37855
imp 37856 89
= 2575 0
imp 37858 89
all 37859
imp 37860 89
imp 112 33223
imp 37861 37862
spec 33236 0 33237
spec 37863 142 37864
mp 2312 37865 4256
spec 112 142 4256
mp 37857 37866 37867
mp 37852 37853 37868
intro 37869
dne 37870
intro 37871
intro 37872
intro 37873
intro 37874
intro 37875
gen 37876
gen 37877
gen 37878
gen 37879
gen 37880
mp 37761 4256 37881
mp 37727 37824 37847
intro 37883
mp 37764 37882 37884
intro 37885
mp 37767 37848 37886
intro 37887
mp 37770 37824 37888
intro 37889
mp 37773 37774 37890
intro 37891
mp 37714 37715 37892
intro 37893
mp 37664 37665 37894
intro 37895
mp 37591 37592 37896
intro 37897
gen 37898
mp 2384 37518 37899
intro 37900
imp 4271 123
all 37902
imp 37903 89
imp 2219 37904
imp 37905 89
imp 37906 89
all 37907
imp 37908 89
imp 37909 89
imp 2219 89
imp 219 37911
all 37912
imp 37910 37913
spec 2233 5 4256
spec 37914 1 37915
mp 2228 37916 4256
spec 2230 1 37917
spec 107 1 4256
mp 107 37918 37919
mp 2305 37920 4256
intro 37921
dne 37922
intro 37923
gen 37924
gen 37925
mp 2308 37901 37926
intro 37927
= 8 183
imp 37929 89
all 37930
imp 37931 89
imp 37932 2229
all 37933
imp 2228 37934
imp 2232 37935
all 37936
imp 2148 123
all 37938
imp 37939 89
imp 2305 37940
imp 37941 89
imp 37942 89
all 37943
imp 37944 89
imp 37945 89
imp 2305 89
imp 663 37947
all 37948
imp 37946 37949
ind 2232
= 445 0
imp 37952 89
all 37953
imp 37954 89
spec 196 0 4256
spec 7610 1 7611
spec 7609 0 37957
intro 5432
intro 37959
mp 2304 4256 37960
intro 37961
dne 37962
mp 449 37958 37963
mp 663 37964 4256
mp 37955 37956 37965
intro 37966
intro 37967
gen 37968
intro 37969
mp 37950 37951 37970
imp 219 89
spec 37907 1 4256
mp 2148 4256 4256
imp 1517 89
= 25 276
imp 37976 89
all 37977
imp 37978 89
= 128 253
imp 37980 89
all 37981
imp 37982 89
= 254 5
imp 37984 89
all 37985
imp 37986 89
imp 37987 136
imp 37983 37988
= 143 17
imp 37990 89
all 37991
imp 37992 89
imp 123 1699
imp 37993 37994
all 37995
spec 140 5 4256
spec 37996 183 37997
spec 37989 1 37998
mp 37979 37999 4256
spec 251 1 4256
spec 250 17 38001
mp 37975 38002 4256
mp 5213 38000 38003
mp 123 4256 38004
intro 38005
imp 4271 89
imp 1551 38007
imp 4307 89
imp 38009 89
mp 38010 4256 4256
spec 38008 1 38011
mp 1517 38012 4256
mp 2219 38013 4256
intro 38014
dne 38015
mp 123 4256 38016
intro 38017
mp 37975 38006 38018
intro 38019
dne 38020
intro 38021
gen 38022
mp 2221 37974 38023
intro 38024
mp 2224 37973 38025
intro 38026
mp 37909 4256 38027
intro 38028
spec 250 5 38001
mp 37972 38030 4256
mp 201 38029 38031
mp 89 4256 38032
intro 38033
imp 1517 37911
mp 37910 4256 4256
spec 38035 1 38036
mp 219 38037 4256
mp 2148 38038 4256
mp 89 4256 38039
intro 38040
mp 37972 38034 38041
intro 38042
dne 38043
intro 38044
intro 38045
gen 38046
intro 38047
intro 38048
gen 38049
mp 37937 37971 38050
gen 38051
mp 2234 37928 38052
intro 38053
imp 4112 6913
imp 38055 89
imp 38056 89
imp 387 38057
imp 38058 89
imp 38059 89
all 38060
imp 38061 89
imp 38062 89
all 38063
imp 38064 89
= 8 253
imp 38066 89
all 38067
imp 38068 89
imp 38069 1935
imp 38070 89
imp 38071 89
all 38072
imp 38073 89
imp 474 38074
imp 38065 38075
all 38076
all 38077
imp 1944 38078
all 38079
imp 391 1877
all 38081
all 38082
imp 38083 6957
imp 38084 89
imp 38085 89
imp 387 38086
imp 38087 89
imp 38088 89
all 38089
imp 38090 89
imp 38091 89
all 38092
imp 38093 89
imp 663 1935
imp 38095 89
imp 38096 89
all 38097
imp 38098 89
imp 474 38099
imp 38094 38100
all 38101
all 38102
ind 1944
= 2 0
imp 38105 89
all 38106
imp 38107 89
imp 38083 429
imp 38109 89
imp 38110 89
imp 387 38111
imp 38112 89
imp 38113 89
all 38114
imp 38115 89
imp 38116 89
all 38117
imp 38118 89
imp 38119 89
imp 38108 38120
imp 38121 89
spec 38097 0 4256
spec 107 0 4256
mp 38108 4256 38124
subst 1160 1 51 4256 6243
spec 515 371 4256
subst 38119 51 1 38126 38127
mp 38119 38125 38128
intro 38129
mp 38122 38123 38130
intro 38131
intro 38132
spec 483 1 4256
subst 460 5 51 4256 4256
mp 482 38134 38135
mp 441 38133 38136
intro 38137
imp 38119 441
spec 443 371 4256
spec 38139 5 38140
mp 38094 38141 4256
mp 2767 38138 38142
intro 38143
intro 38144
gen 38145
gen 38146
mp 38103 38104 38147
imp 4913 6356
imp 38149 89
imp 38150 89
imp 387 38151
imp 38152 89
imp 38153 89
all 38154
imp 38155 89
imp 38156 89
all 38157
imp 38158 89
* 1 371
= 17 38160
imp 38161 89
imp 38159 38162
imp 38163 89
imp 38164 89
all 38165
imp 4789 7044
imp 38167 89
imp 38168 89
imp 387 38169
imp 38170 89
imp 38171 89
all 38172
imp 38173 89
imp 38174 89
all 38175
imp 38176 89
= 5 38160
imp 38178 89
imp 38177 38179
imp 38180 89
imp 38181 89
all 38182
imp 38183 89
imp 4382 38184
imp 549 1877
all 38186
all 38187
imp 38188 586
imp 38189 89
imp 38190 89
imp 387 38191
imp 38192 89
imp 38193 89
all 38194
imp 38195 89
imp 38196 89
all 38197
imp 38198 89
imp 4935 38179
imp 38200 89
imp 38201 89
all 38202
imp 38203 89
imp 38199 38204
all 38205
spec 659 371 4256
spec 38206 17 38207
spec 38185 5 38208
mp 38065 38209 4256
imp 1907 6265
imp 38211 89
imp 38212 89
imp 387 38213
imp 38214 89
imp 38215 89
all 38216
imp 38217 89
imp 38218 89
all 38219
imp 38220 89
imp 38221 89
imp 4416 38222
imp 38223 89
imp 38224 89
all 38225
imp 38226 89
= 17 1187
imp 38228 89
all 38229
imp 38230 89
imp 38231 89
imp 4817 38222
imp 38233 89
imp 38234 89
all 38235
imp 4789 7191
imp 38237 89
imp 38238 89
imp 387 38239
imp 38240 89
imp 38241 89
all 38242
imp 38243 89
imp 38244 89
all 38245
imp 38246 89
= 8 392
imp 38248 89
all 38249
imp 38250 89
imp 38251 1935
imp 38252 89
imp 38253 89
all 38254
imp 38255 89
imp 474 38256
imp 38247 38257
= 254 4742
imp 38259 89
all 38260
imp 38261 89
+ 4747 142
= 17 38263
imp 38264 89
all 38265
imp 38266 89
imp 38267 89
imp 38262 38268
imp 38269 89
imp 38270 89
imp 4848 38271
imp 38272 89
imp 38273 89
imp 387 38274
imp 38275 89
imp 38276 89
all 38277
imp 38278 89
imp 38279 89
all 38280
imp 38281 89
= 8 550
imp 38283 89
all 38284
imp 38285 89
imp 38286 1935
imp 38287 89
imp 38288 89
all 38289
imp 38290 89
imp 474 38291
imp 38282 38292
all 38293
spec 38294 1 4256
spec 38258 5 38295
mp 38159 38296 4256
= 70 1862
imp 38298 89
all 38299
imp 38300 89
imp 38301 460
imp 460 38301
imp 38303 89
imp 38302 38304
imp 751 1497
all 38306
* 17 371
= 59 38308
imp 38309 89
all 38310
imp 38311 89
imp 38312 474
imp 474 38312
imp 38314 89
imp 38313 38315
imp 38316 89
imp 1499 38317
spec 1157 1 4256
spec 1156 371 38319
spec 38318 5 38320
= 17 1462
imp 38322 89
all 38323
imp 38324 89
imp 38307 38325
imp 38325 38307
imp 38327 89
imp 38326 38328
spec 1504 5 4256
mp 38327 4256 4256
intro 38331
intro 38332
mp 38329 38330 38333
intro 38334
dne 38335
imp 38232 38325
imp 38325 38232
imp 38338 89
imp 38337 38339
spec 1471 5 4256
mp 38337 4256 4256
intro 38342
intro 38343
mp 38340 38341 38344
intro 38345
dne 38346
mp 38232 38347 4256
mp 38325 38336 38348
mp 38307 38321 38349
mp 38302 4256 4256
intro 38351
intro 38352
mp 38305 38350 38353
intro 38354
dne 38355
subst 789 17 38160 4256 4256
mp 38301 38356 38357
mp 460 38297 38358
imp 5421 89
imp 4466 38360
imp 38361 89
imp 38362 89
all 38363
imp 38364 89
spec 38363 1 4256
= 5199 256
imp 38367 89
all 38368
imp 38369 89
imp 36304 123
imp 4821 38371
spec 140 1 4256
spec 139 142 38373
spec 38372 253 38374
mp 4817 38375 4256
spec 117 142 4256
mp 38370 38376 38377
mp 4416 4256 38378
mp 38221 38379 4256
intro 38380
mp 38224 38366 38381
intro 38382
intro 38383
mp 38221 4256 4256
intro 38385
intro 38386
mp 38233 4256 38387
intro 38388
dne 38389
mp 38221 38384 38390
intro 38391
mp 4817 4256 4256
intro 38393
intro 38394
mp 38233 4256 38395
intro 38396
dne 38397
mp 4817 38392 38398
intro 38399
mp 38234 38400 4256
mp 38365 4256 38401
intro 38402
gen 38403
mp 38236 38359 38404
intro 38405
dne 38406
mp 38227 4256 38407
intro 38408
imp 4848 7215
imp 38410 89
imp 38411 89
imp 387 38412
imp 38413 89
imp 38414 89
all 38415
imp 38416 89
imp 38417 89
all 38418
imp 38419 89
imp 751 38291
imp 38420 38421
imp 4882 5675
imp 38423 89
imp 38424 89
imp 387 38425
imp 38426 89
imp 38427 89
all 38428
imp 38429 89
imp 38430 89
all 38431
imp 38432 89
= 8 602
imp 38434 89
all 38435
imp 38436 89
imp 38437 1935
imp 38438 89
imp 38439 89
all 38440
imp 38441 89
imp 474 38442
imp 38433 38443
all 38444
spec 38445 5 4256
spec 38422 1 38446
mp 38247 38447 4256
* 1447 1
= 38449 2911
imp 38450 89
all 38451
imp 38452 89
imp 1159 89
* 2911 1
= 38455 1447
imp 38456 89
all 38457
imp 38458 89
imp 38459 460
imp 38454 38460
all 38461
spec 1067 371 4256
spec 38462 1 38463
spec 38461 5 38464
= 0 371
imp 449 7530
spec 204 0 4256
spec 38467 371 38468
mp 1165 38469 4401
= 1 371
refl 371
law 38472
subst 38471 371 0 4256 38473
mp 38466 38470 38474
intro 38475
mp 38454 38465 38476
= 38455 5
imp 38478 89
all 38479
imp 38480 89
= 38308 1
+ 5 5
= 1 2911
= 2911 1
* 14672 5
= 14708 1
+ 373 373
= 14717 1
+ 5 373
= 14720 25
spec 56 5 4256
refl 38490
law 38493
subst 38491 373 5 38492 38494
+ 1 14680
= 14717 38496
refl 38488
law 38498
subst 38497 373 5 38492 38499
subst 38489 38490 38483 38495 38500
spec 14735 5 14741
subst 38487 38488 38483 38501 38502
= 2911 7312
refl 1447
law 38505
subst 38504 371 14672 14938 38506
subst 38485 38486 38483 38503 38507
subst 38484 1447 38483 38508 38506
* 5 14672
* 17 14672
= 38511 1
+ 30663 30663
+ 3039 3039
= 38514 1
+ 5 30663
+ 17 3039
= 38517 25
refl 38516
law 38519
subst 38518 30663 5 6245 38520
+ 1 3039
= 38514 38522
refl 38513
law 38524
subst 38523 30663 5 6245 38525
subst 38515 38516 38483 38521 38526
* 17 445
+ 3039 70
= 38528 38529
* 127 8
+ 163 703
= 38531 38532
all 38533
spec 74 5 4256
spec 38534 51 38535
spec 38530 51 38536
subst 38512 38513 38483 38527 38537
= 38308 70
refl 1862
law 38540
subst 38539 371 14672 14938 38541
subst 38482 38510 38483 38538 38542
subst 38482 38483 1447 38509 38543
subst 7166 1862 1447 38544 4256
= 1 1447
= 1447 1
= 38486 1
= 38488 1
+ 1 55
= 38490 8
spec 56 1 4256
refl 38550
law 38553
subst 38551 55 1 38552 38554
+ 1 373
= 38488 38556
refl 14734
law 38558
subst 38557 55 1 38552 38559
subst 38549 38550 1187 38555 38560
spec 14735 1 14741
subst 38548 14734 1187 38561 38562
= 1447 64
refl 1170
law 38565
subst 38564 371 14672 14938 38566
subst 38547 14733 1187 38563 38567
subst 38546 1170 1187 38568 38566
subst 5325 1187 1170 38569 4256
subst 885 17 1170 38570 4256
subst 38481 127 1447 38545 38571
mp 38453 38477 38572
mp 474 38448 38573
= 2494 1909
imp 38575 89
all 38576
imp 38577 89
+ 1914 550
= 17 38579
imp 38580 89
all 38581
imp 38582 89
imp 38583 89
imp 38578 38584
imp 38585 89
imp 38586 89
imp 1907 38587
imp 38588 89
imp 38589 89
imp 387 38590
imp 38591 89
imp 38592 89
all 38593
imp 38594 89
imp 38595 89
all 38596
imp 38597 89
imp 38598 89
imp 4512 38599
imp 38600 89
imp 38601 89
all 38602
imp 38603 89
= 7 545
imp 38605 89
all 38606
imp 38607 89
= 184 256
imp 38609 89
all 38610
imp 38611 89
imp 38612 1877
all 38613
all 38614
s 276
* 38616 5
s 38617
= 2575 38618
imp 38619 89
all 38620
imp 38621 89
* 1 38618
+ 38623 392
= 17 38624
imp 38625 89
all 38626
imp 38627 89
imp 38628 89
imp 38622 38629
imp 38630 89
imp 38631 89
imp 38615 38632
imp 38633 89
imp 38634 89
imp 387 38635
imp 38636 89
imp 38637 89
all 38638
imp 38639 89
imp 38640 89
all 38641
imp 38642 89
imp 38643 89
imp 38608 38644
imp 38645 89
spec 38602 208 4256
spec 190 1 4256
spec 189 255 38648
mp 38251 38649 4256
mp 38608 4256 38650
subst 12782 127 38483 4256 12790
subst 38482 38483 127 38652 38543
* 127 371
s 38654
+ 38655 1
= 38656 572
imp 38657 89
all 38658
imp 38659 89
+ 577 38654
= 17 38661
imp 38662 89
all 38663
imp 38664 89
imp 38665 89
imp 38660 38666
imp 38667 89
imp 38668 89
imp 38188 38669
imp 38670 89
imp 38671 89
imp 387 38672
imp 38673 89
imp 38674 89
all 38675
imp 38676 89
imp 38677 89
all 38678
imp 38679 89
imp 4397 38680
all 38681
spec 1860 371 4256
spec 38682 1 38683
spec 38681 5 38684
mp 1934 38685 4256
subst 38199 1862 127 38653 38686
mp 38643 38651 38687
intro 38688
mp 38646 38647 38689
intro 38690
intro 38691
mp 38252 4256 5451
intro 38693
dne 38694
mp 1934 38692 38695
intro 38696
mp 38251 4256 4256
intro 38698
intro 38699
mp 38252 4256 38700
intro 38701
dne 38702
mp 38251 38697 38703
intro 38704
mp 38253 38705 4256
mp 38604 4256 38706
intro 38707
gen 38708
mp 38255 38574 38709
intro 38710
dne 38711
mp 38365 4256 38712
intro 38713
gen 38714
mp 38230 4256 38715
intro 38716
dne 38717
mp 38227 4256 38718
intro 38719
mp 38232 38409 38720
intro 38721
dne 38722
intro 38723
mp 38161 4256 4256
intro 38725
intro 38726
mp 38163 4256 38727
intro 38728
dne 38729
mp 38161 38724 38730
intro 38731
mp 38159 4256 4256
intro 38733
intro 38734
mp 38163 4256 38735
intro 38736
dne 38737
mp 38159 38732 38738
intro 38739
mp 38164 38740 4256
mp 38227 4256 38741
intro 38742
gen 38743
mp 38166 38210 38744
intro 38745
dne 38746
intro 38747
intro 38748
gen 38749
gen 38750
intro 38751
gen 38752
mp 38080 38148 38753
mp 1945 38054 38754
intro 38755
s 29893
+ 38757 1
= 38758 4114
imp 38759 89
all 38760
imp 38761 89
+ 4119 29893
= 17 38763
imp 38764 89
all 38765
imp 38766 89
imp 38767 89
imp 38762 38768
imp 38769 89
imp 38770 89
imp 6900 38771
imp 38772 89
imp 38773 89
imp 387 38774
imp 38775 89
imp 38776 89
all 38777
imp 38778 89
imp 38779 89
all 38780
imp 38781 89
* 255 550
s 38783
+ 38784 1
= 38785 4357
imp 38786 89
all 38787
imp 38788 89
+ 4362 38783
= 17 38790
imp 38791 89
all 38792
imp 38793 89
imp 38794 89
imp 38789 38795
imp 38796 89
imp 38797 89
imp 7017 38798
imp 38799 89
imp 38800 89
imp 387 38801
imp 38802 89
imp 38803 89
all 38804
imp 38805 89
imp 38806 89
all 38807
imp 38808 89
imp 32247 322
imp 4351 38810
all 38811
all 38812
imp 38813 89
imp 38797 38814
imp 38815 89
imp 38816 89
all 38817
imp 38818 89
imp 38819 89
all 38820
imp 1666 322
imp 4448 38822
all 38823
all 38824
imp 38825 89
imp 7132 38826
imp 38827 89
imp 38828 89
all 38829
imp 38830 89
imp 38831 89
all 38832
imp 38833 89
= 1785 1754
imp 38835 89
all 38836
imp 38837 89
imp 38838 89
imp 1752 38839
imp 38840 89
imp 38841 322
imp 1746 38842
all 38843
all 38844
imp 38845 89
imp 1742 38846
imp 38847 89
imp 38848 89
all 38849
imp 38850 89
imp 38851 89
all 38852
imp 38853 89
all 38854
all 38855
spec 1777 5 4256
spec 38856 1 38857
spec 1775 276 38858
spec 38834 1095 38859
s 26153
+ 38861 1
= 38862 2802
imp 38863 89
all 38864
imp 38865 89
+ 2807 26153
= 17 38867
imp 38868 89
all 38869
imp 38870 89
imp 38871 89
imp 38866 38872
imp 38873 89
imp 38874 89
imp 7120 38875
imp 38876 89
imp 38877 89
imp 387 38878
imp 38879 89
imp 38880 89
all 38881
imp 38882 89
imp 38883 89
all 38884
imp 38885 89
imp 4477 5504
all 38887
all 38888
s 26156
+ 38890 1
= 38891 4483
imp 38892 89
all 38893
imp 38894 89
+ 4488 26156
= 17 38896
imp 38897 89
all 38898
imp 38899 89
imp 38900 89
imp 38895 38901
imp 38902 89
imp 38903 89
imp 38889 38904
imp 38905 89
imp 38906 89
imp 387 38907
imp 38908 89
imp 38909 89
all 38910
imp 38911 89
imp 38912 89
all 38913
imp 38914 89
= 127 380
imp 38916 89
all 38917
imp 38918 89
imp 38919 89
imp 378 38920
imp 38921 89
= 255 315
imp 38923 89
all 38924
imp 38925 89
imp 38926 89
imp 313 38927
imp 38928 89
= 255 6297
imp 38930 89
all 38931
imp 38932 89
imp 38933 89
imp 6296 38934
imp 38935 89
imp 38929 38936
imp 4448 38937
all 38938
all 38939
= 127 38867
imp 38941 89
all 38942
imp 38943 89
imp 38944 89
imp 38866 38945
imp 38946 89
imp 38947 89
imp 38940 38948
imp 38949 89
imp 38950 89
imp 38922 38951
imp 38952 89
imp 38953 89
all 38954
imp 38955 89
spec 38913 5 4256
spec 38954 1 4256
= 445 545
imp 38959 89
all 38960
imp 38961 89
= 445 2493
imp 38963 89
all 38964
imp 38965 89
imp 33762 33875
imp 38966 38967
spec 38812 0 4256
spec 38968 51 38969
spec 520 255 4256
mp 38962 38970 38971
mp 1960 38972 4256
mp 387 4256 38973
= 5 550
imp 38975 89
* 396 255
s 38977
= 3979 38978
imp 38979 89
all 38980
imp 38981 89
* 1 38978
+ 38983 3977
= 392 38984
imp 38985 89
all 38986
imp 38987 89
imp 38988 89
imp 38982 38989
imp 38990 89
+ 396 1
= 38992 2475
imp 38993 89
all 38994
imp 38995 89
+ 38616 1
= 38997 2477
imp 38998 89
all 38999
imp 39000 89
* 38616 392
s 39002
= 7 39003
imp 39004 89
all 39005
imp 39006 89
* 1 39003
+ 39008 5
= 550 39009
imp 39010 89
all 39011
imp 39012 89
imp 39013 89
imp 39007 39014
imp 39015 89
* 38616 142
s 39017
= 7 39018
imp 39019 89
all 39020
imp 39021 89
* 1 39018
+ 39023 5
= 255 39024
imp 39025 89
all 39026
imp 39027 89
imp 39028 89
imp 39022 39029
imp 39030 89
imp 39016 39031
imp 39001 39032
imp 1761 32247
imp 4477 39034
all 39035
spec 39036 6 4256
spec 39033 27947 39037
= 38997 6
imp 39039 89
all 39040
imp 39041 89
imp 5213 39042
spec 190 6 4256
spec 39043 550 39044
mp 4056 39045 4256
mp 38996 39038 39046
= 6292 39003
imp 39048 89
all 39049
imp 39050 89
+ 39008 6290
= 550 39052
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
imp 39051 39057
imp 39058 89
imp 33818 39059
imp 22368 39060
* 396 550
s 39062
= 5491 39063
imp 39064 89
all 39065
imp 39066 89
* 1 39063
+ 39068 5489
= 602 39069
imp 39070 89
all 39071
imp 39072 89
imp 39073 89
imp 39067 39074
imp 39075 89
imp 1761 39076
imp 2316 39077
all 39078
spec 39079 5 4256
spec 39061 1 39080
mp 4056 39081 4256
all 39036
imp 5273 1795
all 39084
all 39085
= 416 2477
imp 39087 89
all 39088
imp 39089 89
imp 363 33818
imp 39090 39091
imp 39086 39092
imp 34754 1761
imp 5331 39094
all 39095
all 39096
imp 32247 1761
imp 4477 39098
imp 39097 39099
all 39100
imp 35834 1794
imp 1307 39102
all 39103
all 39104
imp 1666 1794
imp 1263 39106
imp 39105 39107
all 39108
all 39109
= 1974 1659
imp 39111 89
all 39112
imp 39113 89
imp 39114 89
imp 1657 39115
imp 39116 89
imp 35872 39117
imp 1307 39118
all 39119
all 39120
= 602 1707
imp 39122 89
all 39123
imp 39124 89
imp 39125 89
imp 1705 39126
imp 39127 89
imp 39128 34754
imp 1263 39129
imp 39121 39130
all 39131
all 39132
all 39133
imp 35941 1666
imp 1307 39135
all 39136
all 39137
imp 1805 35834
imp 1263 39139
imp 39138 39140
all 39141
all 39142
all 39143
all 39144
= 2160 1787
imp 39146 89
all 39147
imp 39148 89
imp 39149 89
imp 1784 39150
imp 39151 89
imp 39152 1666
imp 1307 39153
all 39154
all 39155
= 2040 1659
imp 39157 89
all 39158
imp 39159 89
imp 39160 89
imp 1657 39161
imp 39162 89
imp 1805 39163
imp 1263 39164
imp 39156 39165
all 39166
all 39167
all 39168
all 39169
all 39170
spec 1814 255 4256
spec 39171 142 39172
spec 39145 127 39173
spec 39134 17 39174
spec 39110 2493 39175
spec 39101 5 39176
spec 39093 1 39177
mp 39083 39178 4256
mp 4351 39179 4256
mp 322 39180 4256
mp 32247 39082 39181
mp 38991 39047 39182
intro 39183
= 25 602
imp 39185 89
all 39186
imp 39187 89
imp 963 5213
imp 136 39189
spec 225 5 4256
spec 39190 550 39191
= 416 6
imp 39193 89
all 39194
imp 39195 89
imp 39196 136
spec 746 5 4256
spec 39197 550 39198
mp 4351 39199 4256
mp 39188 39192 39200
mp 38976 39201 4256
mp 4056 39184 39202
mp 3991 4256 39203
intro 39204
* 17 1974
s 39206
+ 39207 1
* 36435 142
s 39209
= 39208 39210
imp 39211 89
all 39212
imp 39213 89
* 1 39210
+ 39215 39206
= 255 39216
imp 39217 89
all 39218
imp 39219 89
imp 39220 89
imp 39214 39221
imp 39222 89
subst 722 5 550 4256 6488
* 2576 142
s 39225
= 6292 39226
imp 39227 89
all 39228
imp 39229 89
* 1 39226
+ 39231 6290
= 255 39232
imp 39233 89
all 39234
imp 39235 89
imp 39236 89
imp 39230 39237
imp 39238 89
= 7 4727
imp 39240 89
all 39241
imp 39242 89
+ 4732 5
= 142 39244
imp 39245 89
all 39246
imp 39247 89
imp 39248 89
imp 39243 39249
imp 39250 89
* 2477 142
s 39252
= 2476 39253
imp 39254 89
all 39255
imp 39256 89
* 1 39253
+ 39258 602
= 255 39259
imp 39260 89
all 39261
imp 39262 89
imp 39263 89
imp 39257 39264
imp 39265 89
= 7 39253
imp 39267 89
all 39268
imp 39269 89
+ 39258 5
= 255 39271
imp 39272 89
all 39273
imp 39274 89
imp 39275 89
imp 39270 39276
imp 39277 89
imp 39278 31480
imp 39266 39279
* 3480 255
s 39281
= 184 39282
imp 39283 89
all 39284
imp 39285 89
* 1 39282
+ 39287 17
= 392 39288
imp 39289 89
all 39290
imp 39291 89
imp 39292 89
imp 39286 39293
imp 39294 89
= 7 39282
imp 39296 89
all 39297
imp 39298 89
+ 39287 5
= 392 39300
imp 39301 89
all 39302
imp 39303 89
imp 39304 89
imp 39299 39305
imp 39306 89
imp 39307 119
imp 39295 39308
all 39309
spec 33822 550 33843
spec 39310 392 39311
spec 39280 1 39312
* 2475 255
s 39314
= 2494 39315
imp 39316 89
all 39317
imp 39318 89
* 1 39315
+ 39320 550
= 392 39321
imp 39322 89
all 39323
imp 39324 89
imp 39325 89
imp 39319 39326
imp 39327 89
= 2476 2475
imp 39329 89
all 39330
imp 39331 89
* 2477 392
s 39333
= 7 39334
imp 39335 89
all 39336
imp 39337 89
* 1 39334
+ 39339 5
= 550 39340
imp 39341 89
all 39342
imp 39343 89
imp 39344 89
imp 39338 39345
imp 39346 89
imp 39347 39278
imp 33307 39348
spec 39036 550 4256
spec 39349 392 39350
spec 107 2493 4256
mp 39332 39351 39352
mp 39328 39353 4256
mp 7979 39313 39354
= 184 1592
imp 39356 89
all 39357
imp 39358 89
* 1 1592
+ 39360 17
= 255 39361
imp 39362 89
all 39363
imp 39364 89
imp 39365 89
imp 39359 39366
imp 39367 89
subst 39368 5 550 4256 4256
mp 39251 39355 39369
subst 39239 392 1 39370 4256
subst 39223 550 5 39224 39371
mp 3991 4256 39372
intro 39373
mp 38976 39205 39374
intro 39375
dne 39376
intro 39377
intro 39378
gen 39379
gen 39380
mp 7017 4256 39381
mp 38797 39382 4256
intro 39383
mp 38800 38974 39384
intro 39385
mp 38803 38958 39386
intro 39387
mp 38956 38957 39388
intro 39389
intro 39390
mp 38813 4256 4256
intro 39392
intro 39393
mp 38815 4256 39394
intro 39395
dne 39396
mp 38813 39391 39397
intro 39398
mp 38797 4256 4256
intro 39400
intro 39401
mp 38815 4256 39402
intro 39403
dne 39404
mp 38797 39399 39405
intro 39406
mp 38816 39407 4256
mp 38915 4256 39408
intro 39409
gen 39410
mp 38818 4256 39411
intro 39412
dne 39413
mp 38886 4256 39414
intro 39415
gen 39416
mp 38821 38860 39417
intro 39418
dne 39419
intro 39420
mp 1742 4256 4256
intro 39422
intro 39423
mp 1820 4256 39424
intro 39425
dne 39426
mp 1742 39421 39427
intro 39428
mp 1818 4256 4256
intro 39430
intro 39431
mp 1820 4256 39432
intro 39433
dne 39434
mp 1818 39429 39435
intro 39436
mp 1821 4256 4256
intro 39438
intro 39439
mp 1823 4256 39440
intro 39441
dne 39442
mp 1821 39437 39443
intro 39444
mp 387 4256 4256
intro 39446
intro 39447
mp 1823 4256 39448
intro 39449
dne 39450
mp 387 39445 39451
intro 39452
mp 1824 39453 4256
mp 38809 4256 39454
intro 39455
gen 39456
mp 1826 4256 39457
intro 39458
dne 39459
mp 38782 4256 39460
intro 39461
gen 39462
mp 1829 4256 39463
intro 39464
dne 39465
intro 39466
gen 39467
gen 39468
gen 39469
mp 1861 38756 39470
intro 39471
* 276 550
s 39473
= 7 39474
imp 39475 89
all 39476
imp 39477 89
* 1 39474
+ 39479 5
= 602 39480
imp 39481 89
all 39482
imp 39483 89
imp 39484 89
imp 39478 39485
imp 39486 89
imp 39487 89
all 39488
imp 1794 89
all 39490
imp 39491 89
= 1974 315
imp 39493 89
all 39494
imp 39495 89
imp 39496 89
imp 313 39497
imp 39498 89
imp 39499 89
all 39500
imp 39501 89
all 39502
spec 543 392 4256
spec 39503 255 39504
spec 39492 5 39505
= 184 39474
imp 39507 89
all 39508
imp 39509 89
+ 39479 17
= 602 39511
imp 39512 89
all 39513
imp 39514 89
imp 39515 89
imp 39510 39516
imp 39517 89
* 253 602
s 39519
= 7 39520
imp 39521 89
all 39522
imp 39523 89
* 1 39520
+ 39525 5
= 1785 39526
imp 39527 89
all 39528
imp 39529 89
imp 39530 89
imp 39524 39531
imp 39532 89
= 184 1559
imp 39534 89
all 39535
imp 39536 89
* 1 1559
+ 39538 17
= 392 39539
imp 39540 89
all 39541
imp 39542 89
imp 39543 89
imp 39537 39544
imp 39545 89
= 7 1559
imp 39547 89
all 39548
imp 39549 89
+ 39538 5
= 392 39551
imp 39552 89
all 39553
imp 39554 89
imp 39555 89
imp 39550 39556
imp 39557 89
* 253 392
s 39559
= 184 39560
imp 39561 89
all 39562
imp 39563 89
* 1 39560
+ 39565 17
= 550 39566
imp 39567 89
all 39568
imp 39569 89
imp 39570 89
imp 39564 39571
imp 39572 89
= 7 39560
imp 39574 89
all 39575
imp 39576 89
+ 39565 5
= 550 39578
imp 39579 89
all 39580
imp 39581 89
imp 39582 89
imp 39577 39583
imp 39584 89
imp 39585 119
imp 39573 39586
* 256 550
s 39588
= 184 39589
imp 39590 89
all 39591
imp 39592 89
* 1 39589
+ 39594 17
= 602 39595
imp 39596 89
all 39597
imp 39598 89
imp 39599 89
imp 39593 39600
imp 39601 89
= 7 39589
imp 39603 89
all 39604
imp 39605 89
+ 39594 5
= 602 39607
imp 39608 89
all 39609
imp 39610 89
imp 39611 89
imp 39606 39612
imp 39613 89
imp 39614 119
imp 39602 39615
all 39616
* 276 602
s 39618
= 184 39619
imp 39620 89
all 39621
imp 39622 89
* 1 39619
+ 39624 17
= 1785 39625
imp 39626 89
all 39627
imp 39628 89
imp 39629 89
imp 39623 39630
imp 39631 89
= 7 39619
imp 39633 89
all 39634
imp 39635 89
+ 39624 5
= 1785 39637
imp 39638 89
all 39639
imp 39640 89
imp 39641 89
imp 39636 39642
imp 39643 89
imp 39644 119
imp 39632 39645
all 39646
all 39647
= 1974 344
imp 39649 89
all 39650
imp 39651 89
imp 39652 89
imp 342 39653
imp 39654 89
= 1974 356
imp 39656 89
all 39657
imp 39658 89
imp 39659 89
imp 355 39660
imp 39661 89
imp 39662 119
imp 39655 39663
all 39664
all 39665
all 39666
spec 369 255 4256
spec 39667 142 39668
spec 39648 17 39669
spec 39617 1 39670
spec 39587 5 39671
= 416 142
imp 39673 89
all 39674
imp 39675 89
= 254 255
imp 39677 89
all 39678
imp 39679 89
imp 39533 39585
imp 39680 39681
imp 1746 39094
all 39683
spec 39684 17 4256
spec 39682 1 39685
mp 39676 39686 4256
mp 39487 39687 4256
mp 39558 39672 39688
mp 39546 39689 4256
subst 39533 1 5 39690 4256
mp 39518 4256 39691
intro 39692
gen 39693
mp 39489 39506 39694
intro 39695
dne 39696
intro 39697
intro 39698
intro 39699
gen 39700
gen 39701
gen 39702
gen 39703
gen 39704
gen 39705
gen 39706
mp 1815 39472 39707
intro 39708
imp 1551 474
imp 449 39710
all 39711
+ 18409 1
= 39713 5
imp 39714 89
all 39715
imp 39716 89
imp 39717 89
imp 39712 39718
imp 39719 89
imp 39720 89
imp 449 39721
imp 39722 89
imp 39723 89
all 39724
+ 18411 1
= 39726 5
imp 39727 89
all 39728
imp 39729 89
imp 39730 89
imp 1520 39731
imp 39732 89
imp 39733 89
imp 449 39734
imp 39735 89
imp 39736 89
all 39737
imp 39738 89
spec 1530 128 4256
spec 39739 5 39740
imp 601 34727
all 39742
all 39743
imp 39744 89
imp 1892 39745
imp 39746 89
imp 39747 89
all 39748
imp 39749 89
imp 39750 89
all 39751
imp 39752 89
imp 1761 1714
imp 1746 39754
all 39755
all 39756
imp 39757 89
all 39758
imp 4817 474
imp 449 39760
all 39761
imp 1794 1714
imp 601 39763
all 39764
all 39765
imp 39766 89
all 39767
imp 39768 89
imp 36304 39769
imp 39762 39770
imp 449 39771
imp 34754 1714
imp 1307 39773
all 39774
all 39775
imp 39776 89
all 39777
imp 39778 89
imp 9043 39779
imp 1520 39780
imp 449 39781
all 39782
= 11192 5
imp 39784 89
all 39785
imp 39786 89
= 2235 1659
imp 39788 89
all 39789
imp 39790 89
imp 39791 89
imp 1657 39792
imp 39793 89
imp 39794 1714
imp 1307 39795
all 39796
all 39797
imp 39798 89
all 39799
imp 39800 89
imp 39787 39801
imp 1520 39802
imp 449 39803
all 39804
all 39805
spec 1727 142 4256
spec 39806 127 39807
spec 39783 17 39808
spec 39772 1 39809
mp 449 39810 4256
mp 39712 39811 4256
= 5199 18409
imp 39813 89
all 39814
imp 39815 89
= 6587 18411
imp 39817 89
all 39818
imp 39819 89
imp 39730 36304
imp 39820 39821
= 9039 17
imp 39823 89
all 39824
imp 39825 89
imp 123 9043
imp 39826 39827
all 39828
spec 140 142 4256
spec 39829 6651 39830
spec 39822 1 39831
= 6651 6651
spec 39814 5 4256
refl 6651
law 39835
mp 39833 39834 39836
intro 39837
mp 39816 39832 39838
mp 39717 39839 4256
mp 5203 39812 39840
= 1973 3898
imp 39842 89
all 39843
imp 39844 89
+ 3903 255
= 17 39846
imp 39847 89
all 39848
imp 39849 89
imp 39850 89
imp 39845 39851
imp 39852 89
imp 4056 34755
all 39854
all 39855
imp 39856 89
imp 39853 39857
imp 39858 89
imp 39859 89
all 39860
imp 39861 89
imp 39862 89
all 39863
imp 39864 89
= 254 2096
imp 39866 89
all 39867
imp 39868 89
+ 2101 142
= 5 39870
imp 39871 89
all 39872
imp 39873 89
imp 39874 89
imp 39869 39875
imp 39876 89
= 142 32240
imp 39878 89
all 39879
imp 39880 89
imp 39881 89
imp 32238 39882
imp 39883 89
= 127 32240
imp 39885 89
all 39886
imp 39887 89
imp 39888 89
imp 32238 39889
imp 39890 89
imp 39884 39891
imp 601 39892
all 39893
all 39894
imp 39895 89
imp 39877 39896
imp 39897 89
imp 39898 89
all 39899
imp 4817 751
imp 449 39901
all 39902
imp 38251 755
imp 449 39904
all 39905
* 545 142
s 39907
= 184 39908
imp 39909 89
all 39910
imp 39911 89
* 1 39908
+ 39913 17
= 5 39914
imp 39915 89
all 39916
imp 39917 89
imp 39918 89
imp 39912 39919
imp 39920 89
= 255 1659
imp 39922 89
all 39923
imp 39924 89
imp 39925 89
imp 1657 39926
imp 39927 89
imp 39928 1673
imp 4056 39929
all 39930
all 39931
imp 39932 89
imp 39921 39933
imp 39934 89
imp 39935 89
all 39936
imp 39937 89
imp 1517 39938
imp 39906 39939
imp 702 39940
imp 1517 885
imp 449 39942
all 39943
= 5 39539
imp 39945 89
all 39946
imp 39947 89
imp 39948 89
imp 39537 39949
imp 39950 89
= 392 1754
imp 39952 89
all 39953
imp 39954 89
imp 39955 89
imp 1752 39956
imp 39957 89
= 127 1754
imp 39959 89
all 39960
imp 39961 89
imp 39962 89
imp 1752 39963
imp 39964 89
imp 39958 39965
imp 1307 39966
all 39967
all 39968
imp 39969 89
imp 39951 39970
imp 39971 89
imp 39972 89
all 39973
imp 39974 89
imp 1551 39975
imp 39944 39976
imp 1005 39977
all 39978
spec 1689 1 4256
spec 1688 5 39980
spec 39979 127 39981
spec 39941 17 39982
mp 727 39983 4256
mp 39903 39984 4256
= 39726 17
imp 39986 89
all 39987
imp 39988 89
= 128 18411
imp 39990 89
all 39991
imp 39992 89
+ 550 142
= 143 39994
imp 39995 89
all 39996
imp 39997 89
+ 39994 1
= 39999 5
imp 40000 89
all 40001
imp 40002 89
imp 40003 1699
imp 39998 40004
= 5199 17
imp 40006 89
all 40007
imp 40008 89
imp 123 5203
imp 40009 40010
all 40011
spec 140 17 4256
spec 40012 18409 40013
spec 40005 5 40014
= 18266 18409
spec 39991 255 4256
spec 6599 255 6600
mp 40016 40017 40018
intro 40019
mp 39993 40015 40020
mp 39989 40021 4256
mp 132 39985 40022
imp 35834 322
imp 4786 40024
all 40025
all 40026
imp 40027 89
imp 4801 40028
imp 40029 89
imp 40030 89
all 40031
imp 40032 89
imp 40033 89
all 40034
imp 40035 89
spec 40034 1 4256
imp 1794 39891
imp 601 40038
all 40039
all 40040
imp 40041 89
imp 39877 40042
imp 40043 89
spec 39860 17 4256
mp 39877 4256 4256
= 255 33811
imp 40047 89
all 40048
imp 40049 89
imp 40050 89
imp 33810 40051
imp 40052 89
= 142 33811
imp 40054 89
all 40055
imp 40056 89
imp 40057 89
imp 33810 40058
imp 40059 89
imp 40053 40060
imp 21979 40061
= 255 1754
imp 40063 89
all 40064
imp 40065 89
imp 40066 89
imp 1752 40067
imp 40068 89
imp 39958 40069
imp 4786 40070
all 40071
spec 40072 5 4256
spec 40062 1 40073
mp 601 40074 4256
imp 36404 40053
imp 21979 40076
imp 35834 39958
imp 4786 40078
all 40079
spec 40080 5 4256
spec 40077 1 40081
mp 601 40082 4256
mp 1794 40083 4256
mp 39884 40075 40084
intro 40085
intro 40086
gen 40087
gen 40088
mp 40041 40046 40089
intro 40090
mp 40044 40045 40091
intro 40092
mp 39862 40037 40093
intro 40094
intro 40095
mp 39895 4256 4256
intro 40097
intro 40098
mp 39897 4256 40099
intro 40100
dne 40101
mp 39895 40096 40102
intro 40103
intro 40046
intro 40105
mp 39897 4256 40106
intro 40107
dne 40108
mp 39877 40104 40109
intro 40110
mp 39898 40111 4256
mp 40036 4256 40112
intro 40113
gen 40114
mp 39900 40023 40115
intro 40116
dne 40117
mp 39865 4256 40118
intro 40119
gen 40120
mp 39759 39841 40121
intro 40122
dne 40123
intro 40124
mp 39717 4256 4256
intro 40126
intro 40127
mp 39719 4256 40128
intro 40129
dne 40130
mp 39717 40125 40131
intro 40132
mp 39712 4256 4256
intro 40134
intro 40135
mp 39719 4256 40136
intro 40137
dne 40138
mp 39712 40133 40139
intro 40140
mp 39720 4256 4256
intro 40142
intro 40143
mp 39722 4256 40144
intro 40145
dne 40146
mp 39720 40141 40147
intro 40148
mp 39722 4256 37960
intro 40150
dne 40151
mp 449 40149 40152
intro 40153
mp 39723 40154 4256
mp 39753 4256 40155
intro 40156
gen 40157
mp 39725 39741 40158
intro 40159
dne 40160
gen 40161
gen 40162
gen 40163
gen 40164
mp 1778 39709 40165
intro 40166
imp 1761 39891
imp 1009 40168
all 40169
all 40170
imp 40171 89
all 40172
imp 40173 89
imp 1517 40174
all 40175
= 25 17
imp 40177 89
all 40178
imp 40179 89
spec 40175 5 4256
spec 107 5 4256
mp 40180 40181 40182
intro 40183
= 184 253
imp 40185 89
all 40186
imp 40187 89
imp 40188 40168
all 40189
all 40190
imp 40191 89
all 40192
imp 40193 89
imp 681 40194
imp 40175 40195
all 40196
= 2 17
imp 40198 89
all 40199
imp 40200 89
imp 391 1715
all 40202
all 40203
imp 40204 89
all 40205
imp 40206 89
imp 40201 40207
ind 40175
= 0 315
imp 40210 89
all 40211
imp 40212 89
imp 40213 89
imp 313 40214
imp 40215 89
imp 32247 40216
imp 391 40217
all 40218
all 40219
spec 40205 0 4256
= 184 17
imp 40222 89
all 40223
imp 40224 89
spec 196 5 4256
= 416 0
imp 40227 89
all 40228
imp 40229 89
imp 112 5213
imp 40230 40231
= 254 17
imp 40233 89
all 40234
imp 40235 89
imp 123 37987
imp 40236 40237
all 40238
spec 140 6 4256
spec 40239 0 40240
spec 40232 5 40241
mp 391 40242 4256
spec 112 5 4256
mp 40201 40243 40244
mp 40225 40226 40245
intro 40246
dne 40247
intro 40248
intro 40249
gen 40250
gen 40251
mp 40220 40221 40252
intro 40253
intro 40254
mp 40208 40209 40255
mp 1517 4256 4256
imp 1794 1673
imp 38612 40258
all 40259
all 40260
imp 40261 89
all 40262
imp 40263 89
imp 33818 89
all 40265
imp 1761 89
all 40267
imp 40268 89
= 1785 315
imp 40270 89
all 40271
imp 40272 89
imp 40273 89
imp 313 40274
imp 40275 89
imp 40276 89
all 40277
imp 40278 89
all 40279
spec 543 255 4256
spec 40280 142 40281
spec 40269 5 40282
imp 34754 39965
imp 549 40284
all 40285
all 40286
imp 40287 89
all 40288
imp 40289 89
* 253 255
s 40291
= 184 40292
imp 40293 89
all 40294
imp 40295 89
* 1 40292
+ 40297 17
= 5 40298
imp 40299 89
all 40300
imp 40301 89
imp 40302 89
imp 40296 40303
imp 40304 89
imp 40069 39965
imp 1746 40306
all 40307
all 40308
imp 40309 89
imp 40305 40310
imp 40311 89
imp 40312 89
all 40313
imp 4817 1080
imp 449 40315
all 40316
= 184 1995
imp 40318 89
all 40319
imp 40320 89
+ 2000 17
= 5 40322
imp 40323 89
all 40324
imp 40325 89
imp 40326 89
imp 40321 40327
imp 40328 89
= 392 1787
imp 40330 89
all 40331
imp 40332 89
imp 40333 89
imp 1784 40334
imp 40335 89
= 127 1787
imp 40337 89
all 40338
imp 40339 89
imp 40340 89
imp 1784 40341
imp 40342 89
imp 40336 40343
imp 601 40344
all 40345
all 40346
imp 40347 89
imp 40329 40348
imp 40349 89
imp 40350 89
all 40351
imp 40352 89
imp 4817 40353
imp 40317 40354
imp 1303 40355
= 59 550
imp 40357 89
all 40358
imp 40359 89
imp 1517 40360
imp 449 40361
all 40362
= 5 39511
imp 40364 89
all 40365
imp 40366 89
imp 40367 89
imp 39510 40368
imp 40369 89
= 550 34747
imp 40371 89
all 40372
imp 40373 89
imp 40374 89
imp 34745 40375
imp 40376 89
= 127 34747
imp 40378 89
all 40379
imp 40380 89
imp 40381 89
imp 34745 40382
imp 40383 89
imp 40377 40384
imp 1307 40385
all 40386
all 40387
imp 40388 89
imp 40370 40389
imp 40390 89
imp 40391 89
all 40392
imp 40393 89
imp 38251 40394
imp 40363 40395
imp 9035 40396
all 40397
= 602 1659
imp 40399 89
all 40400
imp 40401 89
imp 40402 89
imp 1657 40403
imp 40404 89
imp 40405 1673
imp 1307 40406
all 40407
all 40408
imp 40409 89
imp 1651 40410
imp 40411 89
imp 40412 89
all 40413
imp 40414 89
imp 1517 40415
imp 1644 40416
imp 702 40417
all 40418
all 40419
spec 1689 5 4256
spec 40420 127 40421
spec 40398 17 40422
spec 40356 1 40423
mp 1005 40424 4256
imp 38286 1080
imp 449 40426
spec 40427 1 4256
mp 449 40428 4256
= 143 392
imp 40430 89
all 40431
imp 40432 89
= 25 255
imp 40434 89
all 40435
imp 40436 89
imp 5203 123
imp 40437 40438
spec 139 127 38373
spec 40439 255 40440
mp 1551 40441 4256
mp 40433 40442 4256
mp 38251 40429 40443
intro 40444
intro 40445
gen 40446
mp 1554 40425 40447
= 9039 142
imp 40449 89
all 40450
imp 40451 89
imp 39787 123
imp 39188 40453
spec 139 392 38373
spec 40454 127 40455
* 253 550
s 40457
= 7 40458
imp 40459 89
all 40460
imp 40461 89
* 1 40458
+ 40463 5
= 602 40464
imp 40465 89
all 40466
imp 40467 89
imp 40468 89
imp 40462 40469
imp 40470 89
imp 40471 38437
= 8 1785
imp 40473 89
all 40474
imp 40475 89
imp 1794 40476
all 40477
= 8 1974
imp 40479 89
all 40480
imp 40481 89
imp 39499 40482
all 40483
all 40484
spec 1694 392 4256
spec 40485 255 40486
spec 40478 17 40487
spec 40472 1 40488
mp 33818 40489 4256
mp 38286 40456 40490
mp 40452 40491 4256
mp 1551 40448 40492
imp 35834 40343
imp 4109 40494
all 40495
all 40496
imp 40497 89
all 40498
imp 40499 89
spec 40498 1 4256
= 5 255
imp 40502 89
= 392 39637
imp 40504 89
all 40505
imp 40506 89
imp 40507 89
imp 39636 40508
imp 40509 89
= 142 39637
imp 40511 89
all 40512
imp 40513 89
imp 40514 89
imp 39636 40515
imp 40516 89
imp 40510 40517
imp 2949 40518
= 255 34747
imp 40520 89
all 40521
imp 40522 89
imp 40523 89
imp 34745 40524
imp 40525 89
imp 40377 40526
imp 4056 40527
all 40528
spec 40529 5 4256
spec 40519 1 40530
mp 1746 40531 4256
* 276 1974
s 40533
= 7 40534
imp 40535 89
all 40536
imp 40537 89
* 1 40534
+ 40539 5
= 2235 40540
imp 40541 89
all 40542
imp 40543 89
imp 40544 89
imp 40538 40545
imp 40546 89
imp 40547 40510
imp 2949 40548
imp 35872 40377
imp 4056 40550
all 40551
spec 40552 5 4256
spec 40549 1 40553
mp 1746 40554 4256
mp 34754 40555 4256
mp 40069 40532 40556
intro 40557
spec 39190 255 39191
spec 39197 255 39198
mp 549 40560 4256
mp 4821 40559 40561
mp 40503 40562 4256
mp 1746 40558 40563
mp 39965 4256 40564
intro 40565
* 6 602
s 40567
= 184 40568
imp 40569 89
all 40570
imp 40571 89
* 1 40568
+ 40573 17
= 142 40574
imp 40575 89
all 40576
imp 40577 89
imp 40578 89
imp 40572 40579
imp 40580 89
subst 722 5 255 4256 6488
= 142 36678
imp 40583 89
all 40584
imp 40585 89
imp 40586 89
imp 36677 40587
imp 40588 89
imp 36849 7166
imp 32920 40590
= 184 32980
imp 40592 89
all 40593
imp 40594 89
+ 32985 17
= 2040 40596
imp 40597 89
all 40598
imp 40599 89
imp 40600 89
imp 40595 40601
imp 40602 89
= 7 32980
imp 40604 89
all 40605
imp 40606 89
+ 32985 5
= 2040 40608
imp 40609 89
all 40610
imp 40611 89
imp 40612 89
imp 40607 40613
imp 40614 89
imp 40615 119
imp 40603 40616
all 40617
* 276 2040
s 40619
= 184 40620
imp 40621 89
all 40622
imp 40623 89
* 1 40620
+ 40625 17
= 2056 40626
imp 40627 89
all 40628
imp 40629 89
imp 40630 89
imp 40624 40631
imp 40632 89
= 7 40620
imp 40634 89
all 40635
imp 40636 89
+ 40625 5
= 2056 40638
imp 40639 89
all 40640
imp 40641 89
imp 40642 89
imp 40637 40643
imp 40644 89
imp 40645 119
imp 40633 40646
all 40647
all 40648
= 2160 344
imp 40650 89
all 40651
imp 40652 89
imp 40653 89
imp 342 40654
imp 40655 89
= 2160 356
imp 40657 89
all 40658
imp 40659 89
imp 40660 89
imp 355 40661
imp 40662 89
imp 40663 119
imp 40656 40664
all 40665
all 40666
all 40667
spec 369 1785 4256
spec 40668 602 40669
spec 40649 255 40670
spec 40618 127 40671
spec 40591 1 40672
mp 32827 40673 4256
mp 35892 40674 4256
subst 40589 127 1 40675 4256
intro 40676
* 6 1974
s 40678
= 184 40679
imp 40680 89
all 40681
imp 40682 89
* 1 40679
+ 40684 17
= 2235 40685
imp 40686 89
all 40687
imp 40688 89
imp 40689 89
imp 40683 40690
imp 40691 89
= 1 392
refl 255
law 40694
subst 40693 255 5 40582 40695
subst 40692 5 255 40696 4256
mp 35892 40677 40697
subst 40581 255 5 40582 40698
mp 39965 4256 40699
intro 40700
mp 40503 40566 40701
intro 40702
dne 40703
intro 40704
intro 40705
gen 40706
gen 40707
mp 40287 40501 40708
intro 40709
intro 40710
mp 40309 4256 4256
intro 40712
intro 40713
mp 40311 4256 40714
intro 40715
dne 40716
mp 40309 40711 40717
intro 40718
mp 40305 4256 4256
intro 40720
intro 40721
mp 40311 4256 40722
intro 40723
dne 40724
mp 40305 40719 40725
intro 40726
mp 40312 40727 4256
mp 40500 4256 40728
intro 40729
gen 40730
mp 40314 40493 40731
intro 40732
dne 40733
mp 40290 4256 40734
intro 40735
gen 40736
mp 40266 40283 40737
intro 40738
dne 40739
mp 40264 4256 40740
intro 40741
gen 40742
mp 40173 40257 40743
intro 40744
dne 40745
intro 40746
= 25 183
imp 40748 89
all 40749
imp 40750 89
imp 201 123
imp 40751 40752
spec 139 208 38373
spec 40753 17 40754
spec 117 1 4256
mp 117 40755 40756
mp 681 40757 4256
mp 1517 40747 40758
intro 40759
intro 40760
gen 40761
mp 40197 40256 40762
mp 40176 40184 40763
intro 40764
intro 40765
intro 40766
gen 40767
gen 40768
gen 40769
gen 40770
mp 1728 40167 40771
intro 40772
mp 319 4256 4256
intro 40774
intro 40775
mp 321 4256 40776
intro 40777
dne 40778
+ 5 314
= 40780 142
spec 40435 314 4256
* 5 338
+ 17 40783
= 40784 1
subst 36451 142 315 4256 36453
= 25 42
spec 15 5 4256
spec 40787 314 40788
subst 40785 315 142 40786 40789
mp 40781 40782 40790
intro 40791
mp 40437 4256 40792
intro 40793
gen 40794
mp 318 40779 40795
intro 40796
dne 40797
intro 40798
gen 40799
gen 40800
gen 40801
gen 40802
mp 1695 40773 40803
intro 40804
* 6 255
s 40806
* 40807 1
* 40292 17
s 40809
= 40808 40810
imp 40811 89
all 40812
imp 40813 89
imp 913 40814
all 40815
imp 40816 89
all 40817
imp 219 885
imp 449 40819
all 40820
* 6 392
s 40822
* 40823 1
* 33793 17
s 40825
= 40824 40826
imp 40827 89
all 40828
imp 40829 89
imp 681 40830
all 40831
imp 40832 89
all 40833
imp 40834 89
imp 40821 40835
imp 1005 40836
spec 1607 17 4256
spec 40837 5 40838
mp 702 40839 4256
mp 1644 40840 4256
= 416 40292
imp 40842 89
all 40843
imp 40844 89
+ 40297 127
= 5 40846
imp 40847 89
all 40848
imp 40849 89
imp 40850 89
imp 40845 40851
imp 40852 89
imp 1761 39965
imp 1746 40854
all 40855
all 40856
imp 40857 89
imp 40853 40858
imp 40859 89
imp 40860 89
all 40861
imp 40862 89
* 338 5
s 40864
* 337 255
+ 40866 17
* 40865 40867
+ 255 40868
= 40869 344
imp 40870 89
all 40871
imp 40872 89
imp 40873 89
imp 342 40874
imp 40875 89
* 1995 127
s 40877
* 1994 550
+ 40879 142
* 40878 40880
+ 550 40881
= 40882 1659
imp 40883 89
all 40884
imp 40885 89
imp 40886 89
imp 1657 40887
imp 40888 89
imp 1666 40889
imp 1307 40890
all 40891
all 40892
imp 40893 89
imp 40876 40894
imp 40895 89
s 323
* 308 142
+ 40898 5
* 40897 40899
+ 142 40900
spec 40861 40901 4256
= 25 337
imp 40903 89
all 40904
imp 40905 89
imp 136 39196
spec 190 5 4256
spec 40907 308 40908
= 143 337
imp 40910 89
all 40911
imp 40912 89
= 25 142
imp 40914 89
all 40915
imp 40916 89
= 128 255
imp 40918 89
all 40919
imp 40920 89
imp 5203 136
imp 40921 40922
spec 37996 127 37997
spec 40923 308 40924
mp 40917 40925 4256
+ 14972 1
= 40927 337
imp 40928 89
all 40929
imp 40930 89
= 143 14972
imp 40932 89
all 40933
imp 40934 89
= 5199 14975
imp 40936 89
all 40937
imp 40938 89
+ 14975 1
= 40940 5
imp 40941 89
all 40942
imp 40943 89
imp 40944 5203
imp 40939 40945
= 6587 17
imp 40947 89
all 40948
imp 40949 89
imp 123 36304
imp 40950 40951
all 40952
spec 140 127 4256
spec 40953 1946 40954
spec 40946 308 40955
= 127 1946
imp 7166 5203
spec 125 127 4256
spec 40958 1946 40959
= 1 14972
refl 1946
law 40962
subst 40961 1946 127 15184 40963
mp 40957 40960 40964
mp 40935 40956 40965
= 143 142
imp 40967 89
all 40968
imp 40969 89
= 445 276
imp 40971 89
all 40972
imp 40973 89
= 445 253
imp 40975 89
all 40976
imp 40977 89
= 40940 261
imp 40979 89
all 40980
imp 40981 89
imp 5203 40982
imp 40978 40983
= 445 256
imp 40985 89
all 40986
imp 40987 89
+ 14680 1
= 40989 622
imp 40990 89
all 40991
imp 40992 89
imp 123 40993
imp 40988 40994
all 40995
= 40989 163
imp 40997 89
all 40998
imp 40999 89
imp 123 41000
imp 702 41001
all 41002
all 41003
spec 172 51 4256
spec 41004 183 41005
spec 40996 127 41006
spec 40984 127 41007
spec 520 17 4256
mp 40974 41008 41009
spec 107 127 4256
mp 40970 41010 41011
mp 40931 40966 41012
mp 40913 40926 41013
mp 40906 40909 41014
mp 342 4256 41015
* 1 40899
+ 41017 142
* 41018 309
+ 41019 5
= 40901 41020
spec 40871 41018 4256
s 1622
* 41023 40867
+ 255 41024
* 1 40867
+ 41026 255
* 41027 338
+ 41028 17
= 41025 41029
* 40292 1
s 41031
* 40291 392
+ 41033 5
* 41032 41034
+ 392 41035
* 1 41034
+ 41037 392
* 41038 40292
+ 41039 5
= 41036 41040
all 41041
* 1995 1
s 41043
* 1994 17
+ 41045 5
* 41044 41046
+ 17 41047
* 1 41046
+ 41049 17
* 41050 1995
+ 41051 5
= 41048 41052
all 41053
all 41054
spec 1620 308 4256
spec 41055 142 41056
spec 41042 5 41057
spec 41030 1 41058
mp 41021 41022 41059
intro 41060
mp 40873 41016 41061
intro 41062
mp 40876 4256 41063
* 1653 1
= 41065 40881
imp 41066 89
all 41067
imp 41068 89
* 39474 1
= 41070 5
imp 41071 89
all 41072
imp 41073 89
= 11214 39511
imp 41075 89
all 41076
imp 41077 89
imp 41078 89
imp 39510 41079
imp 41080 89
imp 41074 41081
imp 39518 41082
+ 41033 127
* 40810 41084
= 184 39520
imp 41086 89
all 41087
imp 41088 89
+ 39525 17
= 1785 41090
imp 41091 89
all 41092
imp 41093 89
imp 41094 89
imp 41089 41095
imp 41096 89
* 39520 1
= 41098 5
imp 41099 89
all 41100
imp 41101 89
= 27891 41090
imp 41103 89
all 41104
imp 41105 89
imp 41106 89
imp 41089 41107
imp 41108 89
imp 41102 41109
imp 41097 41110
all 41111
* 36379 1
= 41113 5
imp 41114 89
all 41115
imp 41116 89
= 27590 36385
imp 41118 89
all 41119
imp 41120 89
imp 41121 89
imp 36383 41122
imp 41123 89
imp 41117 41124
imp 36392 41125
all 41126
all 41127
+ 2235 5
= 41129 344
imp 41130 89
all 41131
imp 41132 89
imp 41133 89
imp 342 41134
imp 41135 89
imp 1626 41136
imp 36415 41137
all 41138
all 41139
all 41140
spec 1640 392 4256
spec 41141 255 41142
spec 41128 5 41143
spec 41112 1 41144
spec 41083 41085 41145
mp 1666 41146 4256
= 41065 40878
imp 41148 89
all 41149
imp 41150 89
* 36117 142
s 41152
= 41070 41153
imp 41154 89
all 41155
imp 41156 89
* 41153 5
= 41070 41158
imp 41159 89
all 41160
imp 41161 89
imp 41157 41162
= 41098 17
imp 41164 89
all 41165
imp 41166 89
= 41098 69
imp 41168 89
all 41169
imp 41170 89
imp 41167 41171
all 41172
spec 1141 40807 4256
spec 41173 40810 41174
spec 41163 41084 41175
* 36695 1
= 41177 41153
imp 41178 89
all 41179
imp 41180 89
imp 2537 41181
spec 41182 5 4256
mp 1307 41183 4256
mp 41151 41176 41184
mp 41069 41147 41185
intro 41186
intro 41187
gen 41188
gen 41189
mp 40893 41064 41190
intro 41191
mp 40896 40902 41192
intro 41193
mp 40863 4256 41194
intro 41195
gen 41196
mp 40818 40841 41197
intro 41198
dne 41199
intro 41200
intro 41201
intro 41202
gen 41203
gen 41204
gen 41205
gen 41206
mp 1690 40805 41207
intro 41208
mp 342 4256 4256
intro 41210
intro 41211
mp 350 4256 41212
intro 41213
dne 41214
mp 342 4256 41215
mp 348 4256 4256
intro 41217
intro 41218
mp 350 4256 41219
intro 41220
dne 41221
= 29588 40846
imp 41223 89
all 41224
imp 41225 89
= 41031 17
imp 41227 89
all 41228
+ 550 127
+ 2000 142
= 41230 41231
imp 41232 89
all 41233
imp 41234 89
* 8 40292
+ 41236 127
= 29588 41237
spec 41233 8 4256
* 18 1995
+ 41240 142
= 6598 41241
* 5 40292
+ 41243 127
= 1 550
refl 392
law 41246
subst 41245 392 41244 4256 41247
* 17 1995
+ 41249 142
+ 41250 1
= 41251 41241
* 1995 5
= 1 41253
refl 41031
law 41255
subst 41254 41031 17 4256 41256
subst 697 17 41031 41257 7176
+ 41250 41253
= 41259 1
* 1 29895
* 5 29895
+ 485 127
+ 41262 41263
+ 5 41264
+ 6320 41265
+ 41261 41266
+ 1 41267
= 1 41241
= 41241 1
+ 41262 485
+ 5 41271
+ 6320 41272
+ 41261 41273
+ 1 41274
+ 41275 127
* 255 392
* 5 41277
* 17 41277
+ 41279 7167
+ 17 41280
+ 393 41281
+ 41278 41282
+ 5 41283
+ 41284 142
= 41285 1
+ 41274 127
+ 1 41287
+ 41283 142
+ 5 41289
= 41290 8
= 41289 1
+ 41273 127
+ 41261 41293
+ 41282 142
+ 41278 41295
+ 41278 1
= 41296 41297
= 41295 1
+ 41272 127
+ 6320 41300
+ 41281 142
+ 393 41302
= 41303 30030
= 41302 1
+ 41271 127
+ 5 41306
+ 41280 142
+ 17 41308
= 41309 25
+ 41280 1
+ 41279 30103
= 41311 41312
* 392 550
* 127 41314
+ 41315 5
+ 41316 1
+ 41315 8
= 41317 41318
all 41319
spec 23 41262 4256
spec 41320 485 41321
spec 41313 127 41322
refl 41307
law 41324
subst 41310 41306 41264 41323 41325
+ 41281 1
+ 17 41311
= 41327 41328
+ 127 8
= 174 41330
all 41331
spec 23 5 4256
spec 41332 41271 41333
spec 41329 127 41334
subst 41305 41307 41265 41326 41335
refl 41301
law 41337
subst 41304 41300 41265 41336 41338
+ 41282 1
+ 393 41327
= 41340 41341
spec 30558 41272 30559
spec 41342 127 41343
subst 41299 41301 41266 41339 41344
refl 41294
law 41346
subst 41298 41293 41266 41345 41347
+ 41283 1
+ 41278 41340
= 41349 41350
* 17 41314
+ 41352 5
+ 41353 1
+ 41352 8
= 41354 41355
all 41356
spec 23 41261 4256
spec 41357 41273 41358
spec 41351 127 41359
subst 41292 41294 41267 41348 41360
refl 41288
law 41362
subst 41291 41287 41267 41361 41363
+ 41284 1
+ 5 41349
= 41365 41366
spec 23 1 4256
spec 22 41274 41368
spec 41367 127 41369
subst 41286 41288 41268 41364 41370
= 41241 13428
= 41240 1
+ 29895 255
+ 51 41374
* 13 41375
+ 5 17
+ 41277 392
+ 51 41378
* 41377 41379
= 41380 1
+ 41261 6320
+ 1 41382
+ 41383 41272
+ 41278 393
+ 5 41385
+ 41386 41281
= 41387 1
+ 41382 41272
+ 1 41389
+ 41385 41281
+ 5 41391
= 41392 8
+ 41385 1
+ 41278 30030
= 41394 41395
spec 41357 6320 41358
spec 41396 41272 41397
refl 41390
law 41399
subst 41393 41389 41274 41398 41400
+ 41386 1
+ 5 41394
= 41402 41403
spec 22 41382 41368
spec 41404 41272 41405
subst 41388 41390 41275 41401 41406
* 1 41375
* 5 41375
+ 41408 41409
* 5 41379
* 17 41379
+ 41411 41412
= 41413 1
+ 41383 41409
+ 41386 41412
= 41416 41402
= 41412 1
* 5 41374
+ 30663 41419
* 17 41378
+ 3039 41421
= 41422 1
+ 5 41419
+ 17 41421
= 41425 25
+ 41277 1
* 17 41427
+ 41279 70
= 41428 41429
spec 38534 29895 38535
spec 41430 255 41431
refl 41424
law 41433
subst 41426 41419 41271 41432 41434
+ 1 41421
= 41422 41436
refl 41420
law 41438
subst 41437 30663 5 6245 41439
subst 41423 41424 41272 41435 41440
spec 38530 41374 38536
subst 41418 41420 41272 41441 41442
refl 41415
law 41444
subst 41417 41409 41272 41443 41445
+ 1 41412
= 41413 41447
= 41411 1
* 1 41374
+ 52 41450
* 5 41378
+ 30663 41452
= 41453 1
+ 1 41450
+ 5 41452
= 41456 8
* 5 41427
+ 41278 59
= 41458 41459
spec 74 1 4256
spec 73 29895 41461
spec 41460 255 41462
refl 41455
law 41464
subst 41457 41450 41382 41463 41465
+ 1 41452
= 41453 41467
refl 41451
law 41469
subst 41468 52 1 30735 41470
subst 41454 41455 41383 41466 41471
* 5 445
+ 30663 59
= 41473 41474
spec 73 51 41461
spec 41475 41374 41476
subst 41449 41451 41383 41472 41477
refl 41410
law 41479
subst 41448 41408 41383 41478 41480
subst 41414 41415 41384 41446 41481
* 41377 1
+ 59 70
= 41483 41484
spec 80 1 4256
spec 79 5 41486
spec 41485 41375 41487
subst 41381 41410 41384 41482 41488
subst 41381 41384 41275 41407 41489
* 13 40292
* 41377 1995
= 41492 41483
= 1995 1
+ 41374 51
+ 41378 51
= 41496 1
+ 51 255
+ 29895 41498
+ 41277 445
+ 51 41427
= 41500 41501
+ 41314 8
+ 41314 1
+ 5 41504
= 41503 41505
all 41506
spec 34 29895 4256
spec 41507 51 41508
spec 41502 255 41509
+ 29895 6641
+ 41277 11258
= 41512 41427
spec 13249 51 13250
refl 41511
law 41515
subst 41513 6641 41498 41514 41516
+ 41378 1
+ 41277 6587
= 41518 41519
+ 41314 5
+ 41521 1
= 41522 41503
all 41523
spec 23 29895 4256
spec 41524 255 41525
spec 41520 51 41526
subst 41497 41511 41499 41517 41527
subst 41497 41499 41375 41510 41528
s 41374
= 1 41496
+ 41374 0
s 41532
+ 41378 0
s 41534
= 41535 208
add0 41374
law 41537
refl 41533
law 41539
subst 41536 41532 41374 41538 41540
addS 41374 0
law 41542
subst 41497 41533 41530 41541 41543
refl 41495
law 41545
subst 41531 41495 41530 41544 41546
= 1995 208
= 1994 1
* 6627 255
* 41498 392
= 41551 1
+ 255 29895
spec 13249 29895 13250
+ 14975 29895
+ 15220 41277
+ 1 41277
= 41556 41557
refl 41555
law 41559
subst 41558 14975 255 15231 41560
* 41498 1
+ 55 814
= 41562 41563
spec 14739 142 14740
spec 41564 255 41565
subst 41552 41555 41553 41561 41566
subst 41552 41553 41374 41554 41567
= 1994 6368
= 256 1
= 1 6641
= 6641 1
+ 142 0
s 41573
= 6154 208
add0 142
law 41576
refl 41574
law 41578
subst 41575 41573 142 41577 41579
addS 142 0
law 41581
subst 41572 41574 253 41580 41582
refl 6639
law 41584
subst 41571 6639 253 41583 41585
subst 41570 6639 6627 6644 41586
refl 40291
law 41588
subst 41569 253 6627 41587 41589
subst 41549 41550 41374 41568 41590
refl 40292
law 41592
subst 41548 40291 41374 41591 41593
subst 41494 41530 41495 41547 41594
subst 41494 41495 41375 41529 41595
refl 41491
law 41597
subst 41493 40292 41375 41596 41598
= 41240 2000
spec 40787 1 40788
refl 41236
law 41602
subst 41600 8 13 41601 41603
subst 41373 41491 41376 41599 41604
subst 41373 41376 41275 41490 41605
refl 41237
law 41607
subst 41372 41236 41275 41606 41608
subst 41270 41276 41268 41371 41609
subst 41269 41237 41268 41610 41608
+ 41265 41383
+ 7167 142
+ 41279 41613
+ 17 41614
+ 41615 41386
= 41616 1
+ 6320 41264
+ 41261 41618
+ 1 41619
+ 5 41620
+ 393 41614
+ 41278 41622
+ 5 41623
+ 17 41624
= 41625 1
+ 5 41619
+ 1 41627
+ 17 41623
+ 5 41629
= 41630 8
= 41629 1
+ 5 41618
+ 41261 41633
+ 17 41622
+ 41278 41635
= 41636 41297
+ 17 30030
+ 393 25
= 41638 41639
+ 5 128
= 41330 41641
all 41642
spec 34 5 4256
spec 41643 6320 41644
spec 41640 41264 41645
refl 41634
law 41647
subst 41637 41633 41266 41646 41648
+ 17 41297
+ 41278 25
= 41650 41651
spec 41643 41261 41644
spec 41652 41618 41653
subst 41632 41634 41267 41649 41654
refl 41628
law 41656
subst 41631 41627 41267 41655 41657
spec 41643 1 41644
spec 32 41619 41659
subst 41626 41628 41268 41658 41660
+ 41264 41383
+ 5 41662
+ 41614 41386
+ 17 41664
= 41665 25
= 41664 1
+ 6320 41263
+ 41261 41668
+ 1 41669
+ 41262 41670
+ 393 41613
+ 41278 41672
+ 5 41673
+ 41279 41674
= 41675 1
+ 41262 41669
+ 1 41677
+ 41279 41673
+ 5 41679
= 41680 8
= 41679 1
+ 41262 41668
+ 41261 41683
+ 41279 41672
+ 41278 41685
= 41686 41297
+ 41279 30030
+ 41279 1
+ 393 41689
= 41688 41690
+ 41315 1
+ 5 41692
= 41318 41693
all 41694
spec 34 41262 4256
spec 41695 6320 41696
spec 41691 41263 41697
refl 41684
law 41699
subst 41687 41683 41618 41698 41700
+ 41279 41297
+ 41278 41689
= 41702 41703
spec 41695 41261 41696
spec 41704 41668 41705
subst 41682 41684 41619 41701 41706
refl 41678
law 41708
subst 41681 41677 41619 41707 41709
+ 41279 8
+ 5 41689
= 41711 41712
spec 41695 1 41696
spec 41713 41669 41714
subst 41676 41678 41620 41710 41715
+ 41263 41383
+ 41262 41717
+ 41613 41386
+ 41279 41719
= 41720 41689
= 41719 1
+ 41261 29993
+ 1 41723
+ 485 41724
+ 41278 29995
+ 5 41726
+ 7167 41727
= 41728 1
+ 485 41723
+ 1 41730
+ 7167 41726
+ 5 41732
= 41733 8
= 41732 1
+ 485 29993
+ 41261 41736
+ 7167 29995
+ 41278 41738
= 41739 41297
+ 7167 30030
+ 393 30103
= 41741 41742
+ 7342 1
+ 5 41744
= 30589 41745
all 41746
spec 34 485 4256
spec 41747 6320 41748
spec 41743 127 41749
refl 41737
law 41751
subst 41740 41736 41668 41750 41752
+ 7167 41297
+ 41278 30103
= 41754 41755
spec 41747 41261 41748
spec 41756 29993 41757
subst 41735 41737 41669 41753 41758
refl 41731
law 41760
subst 41734 41730 41669 41759 41761
+ 7167 8
+ 5 30103
= 41763 41764
spec 41747 1 41748
spec 41765 41723 41766
subst 41729 41731 41670 41762 41767
+ 127 41383
+ 485 41769
+ 142 41386
+ 7167 41771
= 41772 30103
= 41771 1
+ 127 41382
+ 1 41775
+ 142 41385
+ 5 41777
= 41778 8
= 41777 1
+ 41261 30044
+ 41278 30521
= 41782 41297
refl 41781
law 41784
subst 41783 30044 29993 30045 41785
+ 142 41297
+ 41278 143
= 41787 41788
spec 13508 41261 13509
spec 41789 6320 41790
subst 41780 41781 41723 41786 41791
refl 41776
law 41793
subst 41779 41775 41723 41792 41794
spec 13508 1 13509
spec 6634 41382 41796
subst 41774 41776 41724 41795 41797
refl 41770
law 41799
subst 41773 41769 41724 41798 41800
+ 41613 1
+ 7167 143
= 41802 41803
spec 30591 127 30592
spec 41804 41383 41805
subst 41722 41770 41725 41801 41806
subst 41722 41725 41670 41768 41807
refl 41718
law 41809
subst 41721 41717 41670 41808 41810
+ 41614 1
+ 41279 41802
= 41812 41813
spec 41320 41263 41321
spec 41814 41383 41815
subst 41667 41718 41671 41811 41816
subst 41667 41671 41620 41716 41817
refl 41663
law 41819
subst 41666 41662 41620 41818 41820
+ 41615 1
+ 17 41812
= 41822 41823
spec 41332 41264 41333
spec 41824 41383 41825
subst 41617 41663 41621 41821 41826
subst 41617 41621 41268 41661 41827
+ 41265 41031
+ 41615 41253
= 41830 41822
= 41253 1
* 41375 1
* 41379 5
= 41834 1
* 41374 1
+ 55 41836
* 41378 5
+ 373 41838
= 41839 1
+ 1 41836
+ 5 41838
= 41842 8
= 41838 1
* 29895 1
+ 41845 814
* 41277 5
+ 41847 1333
= 41848 1
+ 41261 814
+ 41278 1333
= 41851 41297
refl 41850
law 41853
subst 41852 814 6320 29961 41854
= 41848 30535
= 41847 1
* 142 6320
* 255 393
= 41859 1
* 6505 255
* 485 1
* 5 814
= 41862 41863
spec 85 142 6501
spec 41864 255 41865
* 847 255
* 812 392
= 41868 6368
spec 30282 1 30283
refl 41867
law 41871
subst 41869 847 6505 41870 41872
= 1 41868
all 29968
spec 86 142 4256
spec 41875 1 41876
spec 6518 255 41877
subst 41874 41867 41858 41878 41872
subst 41860 41867 41861 41873 41879
subst 41860 41861 41261 41866 41880
* 142 814
* 255 1333
= 41883 814
refl 41882
law 41885
subst 41884 814 6320 29961 41886
* 41277 1
* 255 1335
= 41888 41889
spec 41875 255 41876
spec 41890 1 41891
subst 41857 41882 41858 41887 41892
subst 41857 41858 41261 41881 41893
refl 41846
law 41895
subst 41856 41845 41261 41894 41896
subst 41849 41850 41382 41855 41897
* 41378 1
+ 41888 1335
= 41899 41900
* 41521 1
* 41314 1
+ 41903 59
= 41902 41904
all 41905
spec 80 29895 4256
spec 41906 255 41907
spec 41901 1 41908
subst 41844 41846 41382 41898 41909
refl 41841
law 41911
subst 41843 41836 41382 41910 41912
+ 1 41838
= 41839 41914
refl 41837
law 41916
subst 41915 55 1 38552 41917
subst 41840 41841 41383 41913 41918
* 41379 1
+ 55 41899
= 41920 41921
spec 14739 41374 14740
spec 41922 1 41923
subst 41835 41837 41383 41919 41924
= 41253 64
subst 41926 40292 41375 41596 41256
subst 41832 41833 41383 41925 41927
refl 41829
law 41929
subst 41831 41031 41383 41928 41930
+ 1 41253
= 41259 41932
= 41250 1
= 41250 13428
= 41249 1
= 41249 70
refl 41243
law 41938
subst 41937 40292 41375 41596 41939
subst 41936 41409 41272 41443 41940
refl 41244
law 41942
subst 41935 41243 41272 41941 41943
subst 41934 41300 41265 41336 41944
+ 41244 41031
refl 41946
law 41947
subst 41933 41244 41265 41945 41948
subst 41260 41829 41612 41931 41949
subst 41260 41612 41268 41828 41950
subst 41260 41268 41237 41611 41951
subst 41252 41031 17 41258 41952
subst 41242 41244 392 41248 41953
mp 41238 41239 41954
intro 41955
mp 41235 4256 41956
intro 41957
gen 41958
mp 41229 4256 41959
intro 41960
dne 41961
mp 41226 4256 41962
intro 41963
gen 41964
mp 347 41222 41965
intro 41966
dne 41967
mp 1631 41216 41968
intro 41969
intro 41970
intro 41971
gen 41972
gen 41973
gen 41974
gen 41975
gen 41976
mp 1641 41209 41977
intro 41978
* 1729 947
+ 127 41980
= 41981 1
* 1 9114
* 1 1100
* 127 127
* 17 41985
* 1 41986
+ 17 1100
+ 5 41988
+ 41987 41989
+ 41984 41990
+ 41983 41991
+ 64 41992
* 5 947
+ 41994 127
* 41995 253
+ 41996 17
= 1 41997
= 41997 1
+ 41987 41988
+ 41984 42000
+ 41983 42001
+ 64 42002
+ 42003 5
* 5 1095
* 5 29884
* 142 142
* 127 42007
* 5 42008
+ 127 29884
+ 42009 42010
+ 42006 42011
+ 42005 42012
+ 30076 42013
+ 42014 17
= 42015 1
+ 42002 5
+ 64 42017
+ 42013 17
+ 30076 42019
+ 30076 1
= 42020 42021
= 42019 1
+ 42001 5
+ 41983 42024
+ 42012 17
+ 42005 42026
+ 42005 1
= 42027 42028
= 42026 1
+ 42000 5
+ 41984 42031
+ 42011 17
+ 42006 42033
+ 42006 1
= 42034 42035
= 42033 1
+ 41988 5
+ 41987 42038
+ 42010 17
+ 42009 42040
+ 42009 1
= 42041 42042
= 42040 1
+ 5 1100
+ 17 42045
+ 127 25
+ 17 128
= 42047 42048
spec 6635 5 6636
spec 42049 1100 42050
+ 1100 5
+ 17 42052
+ 29884 17
+ 127 42054
= 42055 128
spec 29935 5 29936
refl 42053
law 42058
subst 42056 42052 42045 42057 42059
+ 42010 1
+ 127 29933
= 42061 42062
spec 6654 1100 6655
spec 42063 5 42064
subst 42044 42053 42046 42060 42065
subst 42044 42046 41989 42051 42066
refl 42039
law 42068
subst 42043 42038 41989 42067 42069
+ 42011 1
+ 42009 42061
= 42071 42072
* 255 255
* 142 42074
* 17 42075
+ 42076 5
+ 42077 1
+ 42076 8
= 42078 42079
all 42080
spec 23 41987 4256
spec 42081 41988 42082
spec 42073 5 42083
subst 42037 42039 41990 42070 42084
refl 42032
law 42086
subst 42036 42031 41990 42085 42087
+ 42012 1
+ 42006 42071
= 42089 42090
* 17 29895
+ 42092 5
+ 42093 1
+ 42092 8
= 42094 42095
all 42096
spec 23 41984 4256
spec 42097 42000 42098
spec 42091 5 42099
subst 42030 42032 41991 42088 42100
refl 42025
law 42102
subst 42029 42024 41991 42101 42103
+ 42013 1
+ 42005 42089
= 42105 42106
* 17 1831
+ 42108 5
+ 42109 1
+ 42108 8
= 42110 42111
all 42112
spec 23 41983 4256
spec 42113 42001 42114
spec 42107 5 42115
subst 42023 42025 41992 42104 42116
refl 42018
law 42118
subst 42022 42017 41992 42117 42119
+ 42014 1
+ 30076 42105
= 42121 42122
+ 42052 1
+ 1100 8
= 42124 42125
all 42126
spec 23 64 4256
spec 42127 42002 42128
spec 42123 5 42129
subst 42016 42018 41993 42120 42130
= 41997 42
= 41996 1
+ 41984 17
+ 64 42134
* 42135 6570
+ 42006 127
+ 30076 42137
* 42138 6627
= 42139 1
+ 64 41983
+ 42141 42001
+ 30076 42005
+ 42143 1
+ 30076 42028
= 42144 42145
spec 42127 41983 42128
spec 42146 42001 42147
* 64 6570
* 42134 6570
+ 42149 42150
* 30076 6627
* 42137 6627
+ 42152 42153
= 42154 1
+ 42141 42150
+ 42143 42153
= 42157 42144
= 42153 1
+ 41984 41987
+ 42160 41988
+ 42006 42009
+ 42162 1
+ 42006 42042
= 42163 42164
spec 42097 41987 42098
spec 42165 41988 42166
* 41984 6570
* 17 6570
+ 42168 42169
* 42006 6627
* 127 6627
+ 42171 42172
= 42173 1
+ 42160 42169
+ 42162 42172
= 42176 42163
= 42172 1
+ 3039 1100
+ 3026 29884
= 42180 29934
refl 42179
law 42182
subst 42181 3039 17 22039 42183
* 127 445
+ 3026 703
= 42185 42186
spec 30037 51 30038
spec 42187 127 42188
subst 42178 42179 41988 42184 42189
refl 42175
law 42191
subst 42177 42169 41988 42190 42192
+ 1 42172
= 42173 42194
= 42171 1
* 41984 51
* 41984 127
+ 42197 42198
* 42006 51
* 42006 142
+ 42200 42201
= 42202 1
+ 41984 42198
+ 42006 42201
= 42205 42035
= 42201 1
* 1100 127
* 1 42208
* 29884 142
* 5 42210
= 42211 59
* 29884 1
* 127 847
= 42213 42214
spec 30020 127 30021
spec 42215 127 42216
refl 42209
law 42218
subst 42212 42208 41986 42217 42219
* 42006 1
* 5 42213
= 42221 42222
spec 85 1100 6501
spec 42223 127 42224
subst 42207 42209 41987 42220 42225
refl 42204
law 42227
subst 42206 42198 41987 42226 42228
+ 1 42201
= 42202 42230
spec 53 41984 4256
refl 42199
law 42233
subst 42231 42197 41984 42232 42234
subst 42203 42204 42160 42229 42235
* 42006 445
+ 42200 42221
= 42237 42238
* 42092 8
* 42092 5
* 42092 1
+ 42241 42242
= 42240 42243
all 42244
spec 74 41984 4256
spec 42245 51 42246
spec 42239 127 42247
subst 42196 42199 42160 42236 42248
refl 42170
law 42250
subst 42195 42168 42160 42249 42251
subst 42174 42175 42161 42193 42252
* 42137 1
+ 42221 703
= 42254 42255
* 42093 1
+ 42242 59
= 42257 42258
all 42259
spec 80 41984 4256
spec 42260 17 42261
spec 42256 6570 42262
subst 42159 42170 42161 42253 42263
subst 42159 42161 42001 42167 42264
refl 42156
law 42266
subst 42158 42150 42001 42265 42267
+ 1 42153
= 42154 42269
= 42152 1
* 64 51
* 64 127
+ 42272 42273
* 30076 51
* 30076 142
+ 42275 42276
= 42277 1
+ 64 42273
+ 30076 42276
= 42280 42021
* 30076 1
* 5 70
= 42282 42283
spec 85 5 6501
spec 42284 127 42285
refl 42279
law 42287
subst 42281 42273 41983 42286 42288
+ 1 42276
= 42277 42290
spec 53 64 4256
refl 42274
law 42293
subst 42291 42272 64 42292 42294
subst 42278 42279 42141 42289 42295
* 30076 445
+ 42275 42282
= 42297 42298
* 1100 8
* 1100 5
+ 42301 30078
= 42300 42302
all 42303
spec 74 64 4256
spec 42304 51 42305
spec 42299 127 42306
subst 42271 42274 42141 42296 42307
refl 42151
law 42309
subst 42270 42149 42141 42308 42310
subst 42155 42156 42142 42268 42311
* 42138 1
+ 42282 42254
= 42313 42314
* 42052 1
+ 30078 59
= 42316 42317
all 42318
spec 80 64 4256
spec 42319 42134 42320
spec 42315 6570 42321
subst 42140 42151 42142 42312 42322
subst 42140 42142 42003 42148 42323
* 42135 276
* 42138 253
= 42326 42313
= 253 1
spec 15843 51 15844
= 1 6639
= 6639 1
= 41574 208
refl 6606
law 42333
subst 42332 6278 127 21059 42334
addS 127 0
law 42336
subst 42331 6606 276 42335 42337
refl 6602
law 42339
subst 42330 6602 276 42338 42340
subst 42328 6602 6570 42329 42341
refl 42325
law 42343
subst 42327 276 6570 42342 42344
* 1 253
= 41996 42346
= 41995 1
+ 64 41984
+ 42349 17
+ 30076 42006
+ 42351 1
+ 30076 42035
= 42352 42353
spec 42127 41984 42128
spec 42354 17 42355
= 41995 6598
= 41994 1
* 1 42045
* 5 25
+ 30076 59
= 42360 42361
spec 73 5 41461
spec 42362 1100 42363
= 41994 59
= 947 1
= 947 42
refl 1610
law 42368
subst 42367 914 1100 19890 42369
subst 42366 42052 42045 42057 42370
refl 1613
law 42372
subst 42365 1610 42045 42371 42373
subst 42358 42359 42349 42364 42374
refl 1614
law 42376
subst 42357 1613 42349 42375 42377
subst 42348 42350 42135 42356 42378
refl 1615
law 42380
subst 42347 1614 42135 42379 42381
subst 42133 42325 42136 42345 42382
subst 42133 42136 42003 42324 42383
refl 1616
law 42385
subst 42132 1615 42003 42384 42386
subst 41999 42004 41993 42131 42387
subst 41998 1616 41993 42388 42386
+ 41987 42045
+ 41984 42390
+ 41983 42391
+ 64 42392
+ 17 42393
+ 17 29884
+ 42009 42395
+ 42006 42396
+ 42005 42397
+ 30076 42398
+ 127 42399
= 42400 1
+ 17 42392
+ 64 42402
+ 127 42398
+ 30076 42404
= 42405 42021
= 42404 1
+ 17 42391
+ 41983 42408
+ 127 42397
+ 42005 42410
= 42411 42028
= 42410 1
+ 17 42390
+ 41984 42414
+ 127 42396
+ 42006 42416
= 42417 42035
= 42416 1
+ 41987 42046
+ 127 42395
+ 42009 42421
= 42422 42042
refl 42420
law 42424
subst 42423 42046 41989 42051 42425
+ 127 42042
+ 42009 128
= 42427 42428
spec 6635 41987 6636
spec 42429 42045 42430
subst 42419 42420 41990 42426 42431
refl 42415
law 42433
subst 42418 42414 41990 42432 42434
+ 127 42035
+ 42006 128
= 42436 42437
spec 6635 41984 6636
spec 42438 42390 42439
subst 42413 42415 41991 42435 42440
refl 42409
law 42442
subst 42412 42408 41991 42441 42443
+ 127 42028
+ 42005 128
= 42445 42446
spec 6635 41983 6636
spec 42447 42391 42448
subst 42407 42409 41992 42444 42449
refl 42403
law 42451
subst 42406 42402 41992 42450 42452
+ 127 42021
+ 30076 128
= 42454 42455
spec 6635 64 6636
spec 42456 42392 42457
subst 42401 42403 41993 42453 42458
= 41981 128
= 41980 1
+ 1 649
+ 51 42462
* 42463 42045
+ 5 6497
+ 51 42465
* 42466 42395
= 42467 1
+ 41983 42160
+ 64 42469
+ 42045 42470
+ 42005 42162
+ 30076 42472
+ 42395 42473
= 42474 1
+ 41987 1100
+ 41984 42476
+ 41983 42477
+ 64 42478
+ 5 42479
+ 42009 29884
+ 42006 42481
+ 42005 42482
+ 30076 42483
+ 17 42484
= 42485 1
+ 5 42478
+ 64 42487
+ 17 42483
+ 30076 42489
= 42490 42021
= 42489 1
+ 5 42477
+ 41983 42493
+ 17 42482
+ 42005 42495
= 42496 42028
= 42495 1
+ 5 42476
+ 41984 42499
+ 17 42481
+ 42006 42501
= 42502 42035
+ 17 42042
+ 42009 25
= 42504 42505
spec 41643 41987 41644
spec 42506 1100 42507
refl 42500
law 42509
subst 42503 42499 42390 42508 42510
+ 17 42035
+ 42006 25
= 42512 42513
spec 41643 41984 41644
spec 42514 42476 42515
subst 42498 42500 42391 42511 42516
refl 42494
law 42518
subst 42497 42493 42391 42517 42519
+ 17 42028
+ 42005 25
= 42521 42522
spec 41643 41983 41644
spec 42523 42477 42524
subst 42492 42494 42392 42520 42525
refl 42488
law 42527
subst 42491 42487 42392 42526 42528
+ 17 42021
+ 30076 25
= 42530 42531
spec 41643 64 41644
spec 42532 42478 42533
subst 42486 42488 42393 42529 42534
+ 1100 42470
+ 5 42536
+ 29884 42473
+ 17 42538
= 42539 25
= 42538 1
+ 1100 42469
+ 64 42542
+ 29884 42472
+ 30076 42544
= 42545 42021
= 42544 1
+ 1100 42160
+ 41983 42548
+ 29884 42162
+ 42005 42550
= 42551 42028
= 42550 1
+ 1100 41987
+ 41984 42554
+ 29884 42009
+ 42006 42556
= 42557 42035
spec 29935 41987 29936
refl 42555
law 42560
subst 42558 42554 42476 42559 42561
+ 29884 42035
+ 42006 29933
= 42563 42564
+ 29895 8
+ 29895 1
+ 5 42567
= 42566 42568
all 42569
spec 34 1100 4256
spec 42570 41984 42571
spec 42565 41987 42572
subst 42553 42555 42477 42562 42573
refl 42549
law 42575
subst 42552 42548 42477 42574 42576
+ 29884 42028
+ 42005 29933
= 42578 42579
spec 42570 41983 42571
spec 42580 42160 42581
subst 42547 42549 42478 42577 42582
refl 42543
law 42584
subst 42546 42542 42478 42583 42585
+ 29884 42021
+ 30076 29933
= 42587 42588
spec 42570 64 42571
spec 42589 42469 42590
subst 42541 42543 42479 42586 42591
refl 42537
law 42593
subst 42540 42536 42479 42592 42594
+ 42395 1
+ 17 29933
= 42596 42597
spec 41332 1100 41333
spec 42598 42470 42599
subst 42475 42537 42480 42595 42600
subst 42475 42480 42393 42535 42601
* 51 42045
* 42462 42045
+ 42603 42604
* 51 42395
* 42465 42395
+ 42606 42607
= 42608 1
+ 42045 42604
+ 42395 42607
= 42611 42596
= 42607 1
+ 41983 41987
+ 42349 42614
+ 42005 42009
+ 42351 42616
= 42617 1
+ 41984 42614
+ 64 42619
+ 42006 42616
+ 30076 42621
= 42622 42021
+ 42006 42028
+ 42005 42035
= 42624 42625
+ 42092 1
+ 5 42627
= 42095 42628
all 42629
spec 34 41984 4256
spec 42630 41983 42631
spec 42626 41987 42632
refl 42620
law 42634
subst 42623 42619 42469 42633 42635
spec 42354 42614 42355
subst 42618 42620 42470 42636 42637
* 649 42045
+ 42359 42639
* 5 42395
* 6497 42395
+ 42641 42642
= 42643 1
+ 42349 42639
+ 42351 42642
= 42646 42352
= 42642 1
* 649 5
* 649 1100
+ 42649 42650
* 6497 17
* 6497 29884
+ 42652 42653
= 42654 1
+ 41983 42650
+ 42005 42653
= 42657 42028
= 42653 1
* 127 1100
* 1 42660
* 142 29884
* 5 42662
= 42663 59
= 42662 1
* 914 127
* 946 142
= 42667 6505
refl 42666
law 42669
subst 42668 914 1100 19890 42670
= 1 42667
* 946 1
* 142 703
= 42673 42674
spec 6519 17 6520
spec 42675 127 42676
subst 42672 42666 42660 42677 42670
subst 42665 42666 42208 42671 42678
subst 42665 42208 41986 42217 42679
refl 42661
law 42681
subst 42664 42660 41986 42680 42682
spec 6500 1100 6502
subst 42659 42661 41987 42683 42684
refl 42656
law 42686
subst 42658 42650 41987 42685 42687
+ 1 42653
= 42654 42689
= 42652 1
* 1 163
* 5 161
= 42693 59
refl 42692
law 42695
subst 42694 163 9114 9124 42696
spec 6500 5 6502
subst 42691 42692 41983 42697 42698
refl 42651
law 42700
subst 42690 42649 41983 42699 42701
subst 42655 42656 42614 42688 42702
* 6497 25
+ 42652 6498
= 42704 42705
* 1090 8
* 1090 5
* 1090 1
+ 42708 42709
= 42707 42710
all 42711
spec 74 649 4256
spec 42712 5 42713
spec 42706 1100 42714
subst 42648 42651 42614 42703 42715
refl 42645
law 42717
subst 42647 42639 42614 42716 42718
+ 1 42642
= 42643 42720
refl 42640
law 42722
subst 42721 42359 42349 42364 42723
subst 42644 42645 42615 42719 42724
* 42465 1
+ 59 6498
= 42726 42727
spec 79 649 41486
spec 42728 42045 42729
subst 42613 42640 42615 42725 42730
subst 42613 42615 42470 42638 42731
refl 42610
law 42733
subst 42612 42604 42470 42732 42734
+ 1 42607
= 42608 42736
= 42606 1
* 51 1100
+ 373 42739
* 51 29884
+ 14680 42741
= 42742 1
+ 5 42739
+ 17 42741
= 42745 25
spec 56 1100 4256
refl 42744
law 42748
subst 42746 42739 1100 42747 42749
+ 1 42741
= 42742 42751
refl 42740
law 42753
subst 42752 373 5 38492 42754
subst 42743 42744 42045 42750 42755
* 51 25
+ 14680 55
= 42757 42758
spec 15506 5 15507
spec 42759 1100 42760
subst 42738 42740 42045 42756 42761
refl 42605
law 42763
subst 42737 42603 42045 42762 42764
subst 42609 42610 42471 42735 42765
* 42466 1
+ 55 42726
= 42767 42768
spec 14739 42462 14740
spec 42769 42045 42770
subst 42468 42605 42471 42766 42771
subst 42468 42471 42393 42602 42772
* 42463 1610
* 42466 947
= 42775 42767
refl 42774
law 42777
subst 42776 1610 42045 42371 42778
* 1 947
= 41980 42780
= 1729 1
+ 42462 51
+ 42465 51
= 42784 1
+ 51 649
+ 1 42786
+ 5 445
= 42788 11250
spec 34 1 4256
spec 33 51 42790
spec 42789 649 42791
+ 649 51
+ 1 42793
+ 6497 51
+ 5 42795
= 42796 8
+ 6497 1
+ 1 6497
= 42798 42799
spec 15 649 4256
spec 42800 51 42801
refl 42794
law 42803
subst 42797 42793 42786 42802 42804
+ 42465 1
+ 5 42798
= 42806 42807
spec 22 649 41368
spec 42808 51 42809
subst 42785 42794 42787 42805 42810
subst 42785 42787 42463 42792 42811
s 42462
= 1 42784
+ 42462 0
s 42815
+ 42465 0
s 42817
= 42818 208
add0 42462
law 42820
refl 42816
law 42822
subst 42819 42815 42462 42821 42823
addS 42462 0
law 42825
subst 42785 42816 42813 42824 42826
refl 42783
law 42828
subst 42814 42783 42813 42827 42829
= 1729 208
= 261 1
* 6570 1
* 6627 5
= 42834 1
+ 55 703
+ 373 845
= 42837 1
+ 1 703
+ 5 845
= 42840 8
refl 42839
law 42842
subst 42841 703 649 6508 42843
+ 1 845
= 42837 42845
refl 42836
law 42847
subst 42846 55 1 38552 42848
subst 42838 42839 42462 42844 42849
* 6627 1
+ 55 847
= 42851 42852
spec 14739 127 14740
spec 42853 1 42854
subst 42835 42836 42462 42850 42855
= 261 64
refl 281
law 42858
subst 42857 276 6570 42342 42859
subst 42832 42833 42462 42856 42860
refl 1609
law 42862
subst 42831 281 42462 42861 42863
subst 42782 42813 42783 42830 42864
subst 42782 42783 42463 42812 42865
refl 1611
law 42867
subst 42781 1609 42463 42866 42868
subst 42461 42774 42464 42779 42869
subst 42461 42464 42393 42773 42870
refl 1612
law 42872
subst 42460 1611 42393 42871 42873
subst 41982 42394 41993 42459 42874
subst 41982 41993 1616 42389 42875
gen 42876
gen 42877
gen 42878
gen 42879
mp 1621 41979 42880
intro 42881
imp 681 40814
all 42883
imp 42884 89
all 42885
imp 42886 89
imp 219 42887
all 42888
spec 42888 1 4256
mp 107 42890 37919
intro 42891
imp 293 40814
all 42893
imp 42894 89
all 42895
imp 42896 89
imp 249 42897
imp 42888 42898
all 42899
= 7 0
imp 42901 89
all 42902
imp 42903 89
imp 42904 1599
all 42905
imp 42906 89
all 42907
imp 42908 89
imp 112 42909
ind 42888
* 6 127
s 42912
* 42913 1
* 309 0
s 42915
= 42914 42916
imp 42917 89
all 42918
imp 42919 89
imp 42904 42920
all 42921
spec 42907 0 4256
imp 112 201
imp 391 42924
spec 5216 0 5217
spec 42925 1 42926
mp 42904 42927 4256
mp 112 42928 7535
mp 195 5198 42929
intro 42930
dne 42931
intro 42932
gen 42933
mp 42922 42923 42934
intro 42935
intro 42936
mp 42910 42911 42937
spec 40753 5 40754
mp 117 42939 40756
mp 249 42940 4256
mp 219 4256 42941
= 7 253
imp 42943 89
all 42944
imp 42945 89
* 1995 17
s 42947
= 40824 42948
imp 42949 89
all 42950
imp 42951 89
imp 42946 42952
all 42953
imp 42954 89
all 42955
imp 42956 89
* 1559 5
= 42958 41032
imp 42959 89
all 42960
imp 42961 89
imp 42962 89
all 42963
= 128 127
imp 42965 89
all 42966
imp 42967 89
* 1653 5
= 42969 41044
imp 42970 89
all 42971
imp 42972 89
imp 42973 89
all 42974
imp 42975 89
imp 913 42976
imp 40970 42977
imp 40317 42978
imp 1303 42979
imp 38251 40360
imp 449 42981
all 42982
* 1748 5
s 41070
= 42984 42985
imp 42986 89
all 42987
imp 42988 89
imp 42989 89
all 42990
imp 42991 89
imp 249 42992
imp 40437 42993
imp 42983 42994
imp 9035 42995
all 42996
= 445 550
imp 42998 89
all 42999
imp 43000 89
= 59 602
imp 43002 89
all 43003
imp 43004 89
imp 1551 43005
imp 449 43006
all 43007
* 1780 5
* 39619 1
s 43010
= 43009 43011
imp 43012 89
all 43013
imp 43014 89
imp 43015 89
all 43016
imp 43017 89
imp 249 43018
imp 1039 43019
imp 43008 43020
imp 43001 43021
all 43022
all 43023
spec 1575 127 4256
spec 43024 17 43025
spec 42997 17 43026
spec 42980 5 43027
mp 1005 43028 4256
mp 1554 43029 4256
spec 107 17 4256
mp 42968 43030 43031
mp 1263 43032 4256
* 36117 17
s 43034
= 41177 43035
imp 43036 89
all 43037
imp 43038 89
imp 4950 43039
all 43040
imp 43041 89
all 43042
imp 43043 89
* 40568 1
* 36660 17
s 43046
= 43045 43047
imp 43048 89
all 43049
imp 43050 89
imp 38608 43051
all 43052
imp 43053 89
all 43054
imp 43055 89
* 142 43035
+ 43057 17
* 36117 43058
s 43059
= 41177 43060
imp 43061 89
all 43062
imp 43063 89
imp 4950 43064
all 43065
* 17 41032
+ 43067 1
spec 43054 43068 4256
* 1780 1
= 43070 5
imp 43071 89
all 43072
imp 43073 89
s 41253
* 40878 43075
* 127 43075
+ 43077 5
* 1995 43078
s 43079
= 1 43060
* 36117 1
s 43082
* 142 43083
+ 43084 1
* 36117 43085
s 43086
* 41153 43083
= 43087 43088
* 36660 1
s 43090
* 5 43091
+ 43092 1
* 36660 43093
s 43094
* 36660 5
s 43096
* 43097 43091
= 43095 43098
all 43099
spec 1586 1995 4256
spec 43100 127 43101
spec 43089 5 43102
refl 43080
law 43104
subst 43081 43080 43076 43103 43105
imp 12782 89
* 41153 43035
= 41177 43108
imp 43109 89
all 43110
imp 43111 89
* 36660 255
s 43113
= 43070 43114
imp 43115 89
all 43116
imp 43117 89
* 43114 5
= 43070 43119
imp 43120 89
all 43121
imp 43122 89
imp 43118 43123
= 41113 17
imp 43125 89
all 43126
imp 43127 89
= 41113 69
imp 43129 89
all 43130
imp 43131 89
imp 43128 43132
all 43133
* 208 392
s 43135
spec 1141 43136 4256
spec 43134 40878 43137
spec 43124 43075 43138
= 43045 43114
imp 43140 89
all 43141
imp 43142 89
imp 2537 43143
spec 43144 1 4256
spec 224 142 4953
mp 4950 4952 4256
mp 4817 43146 43147
mp 43107 43148 4256
mp 955 43145 43149
mp 41181 43139 43150
mp 43112 4256 43151
intro 43152
* 36660 127
s 43154
* 43114 43155
= 43045 43156
imp 43157 89
all 43158
imp 43159 89
subst 1160 1 142 4256 6243
* 545 602
s 43162
* 43163 1
= 43164 5
imp 43165 89
all 43166
imp 43167 89
* 43075 40878
= 1 43108
* 41153 1
* 1 41153
= 43171 43172
spec 66 40878 4256
spec 43173 43075 43174
refl 43076
law 43176
subst 43170 43076 43169 43175 43177
* 39589 1
= 43179 43035
imp 43180 89
all 43181
imp 43182 89
= 43164 43155
imp 43184 89
all 43185
imp 43186 89
* 43155 5
= 43164 43188
imp 43189 89
all 43190
imp 43191 89
imp 43187 43192
* 2493 1785
s 43194
* 43195 1
= 43196 17
imp 43197 89
all 43198
imp 43199 89
= 43196 69
imp 43201 89
all 43202
imp 43203 89
imp 43200 43204
all 43205
spec 1141 39560 4256
spec 43206 43075 43207
spec 43193 40878 43208
* 39560 17
= 43210 43075
spec 43181 17 4256
mp 43211 43212 4256
intro 43213
mp 43183 43209 43214
subst 43168 43169 43076 43178 43215
subst 43160 142 1 43161 43216
mp 43112 4256 43217
intro 43218
mp 43107 43153 43219
intro 43220
dne 43221
subst 43074 43076 43080 43106 43222
intro 43223
gen 43224
mp 43066 43069 43225
intro 43226
mp 43056 4256 43227
intro 43228
gen 43229
mp 42961 4256 43230
intro 43231
dne 43232
mp 43044 4256 43233
intro 43234
gen 43235
mp 42964 43033 43236
intro 43237
dne 43238
mp 42957 4256 43239
intro 43240
gen 43241
mp 42886 42942 43242
intro 43243
dne 43244
intro 43245
intro 43246
gen 43247
mp 42900 42938 43248
mp 42889 42892 43249
intro 43250
intro 43251
gen 43252
gen 43253
mp 1608 42882 43254
intro 43255
s 163
* 17 43257
+ 43258 5
* 127 43259
s 43260
= 43261 1
* 17 17
* 5 43263
* 1 43264
+ 7312 30076
+ 43265 43266
+ 51 43267
s 914
* 43269 43257
= 1 43270
= 43270 1
+ 51 30076
+ 51 7312
* 43273 43274
+ 51 1100
+ 51 9114
* 43276 43277
= 43278 1
+ 43265 30076
+ 43274 43280
* 5 41986
+ 43282 1100
+ 43277 43283
= 43284 1
+ 7312 43280
+ 51 43286
+ 9114 43283
+ 51 43288
= 43289 445
+ 43282 1
+ 9114 43291
+ 9114 1
+ 43282 43293
= 43292 43294
+ 1095 8
+ 1095 1
+ 5 43297
= 43296 43298
all 43299
spec 34 7312 4256
spec 43300 43265 43301
spec 43295 30076 43302
refl 43287
law 43304
subst 43290 43286 43267 43303 43305
+ 43277 1
+ 51 43293
= 43307 43308
spec 11252 7312 11253
spec 43309 43280 43310
subst 43285 43287 43268 43306 43311
* 51 43274
* 30076 43274
+ 43313 43314
* 51 43277
* 1100 43277
+ 43316 43317
= 43318 1
+ 43274 43314
+ 43277 43317
= 43321 43307
= 43317 1
+ 30076 43265
+ 1100 1
+ 1 1100
= 43325 43326
spec 15 30076 4256
spec 43327 43265 43328
* 30076 7312
+ 42275 43330
* 1100 51
* 1100 9114
+ 43332 43333
= 43334 1
+ 30076 43330
+ 1100 43333
= 43337 43325
= 43333 1
* 1 43263
* 5 43340
* 5 41985
* 17 43342
= 43343 1
* 64 43263
spec 42284 43263 42285
* 59 43263
* 69 41985
* 1 41985
= 43348 43349
= 70 7312
spec 66 5 4256
spec 43351 1 43352
refl 43347
law 43354
subst 43350 59 64 43353 43355
= 1 43348
spec 30081 1 30082
spec 84 43263 43358
subst 43357 43347 43341 43359 43355
subst 43344 43347 43345 43356 43360
subst 43344 43345 43265 43346 43361
* 17 7312
* 5 43363
* 127 9114
* 17 43365
= 43366 70
= 43365 1
* 7312 17
spec 30007 17 30008
* 70 17
* 163 127
= 43372 649
refl 43371
law 43374
subst 43373 70 7312 29983 43375
= 1 43372
spec 30019 17 30022
subst 43377 43371 43363 43378 43375
subst 43368 43371 43369 43376 43379
subst 43368 43369 43340 43370 43380
refl 43364
law 43382
subst 43367 43363 43340 43381 43383
spec 30080 7312 30083
subst 43339 43364 43341 43384 43385
subst 43339 43341 43265 43362 43386
refl 43336
law 43388
subst 43338 43330 43265 43387 43389
+ 1 43333
= 43334 43391
spec 53 30076 4256
refl 43331
law 43394
subst 43392 42275 30076 43393 43395
subst 43335 43336 43324 43390 43396
* 1100 445
+ 43332 30078
= 43398 43399
* 29884 8
* 29884 5
+ 43402 42213
= 43401 43403
all 43404
spec 74 30076 4256
spec 43405 51 43406
spec 43400 7312 43407
subst 43323 43331 43324 43397 43408
subst 43323 43324 43280 43329 43409
refl 43320
law 43411
subst 43322 43314 43280 43410 43412
+ 1 43317
= 43318 43414
= 43316 1
* 51 7312
+ 37593 43417
* 51 9114
+ 37593 43419
= 43420 1
+ 51 43417
+ 51 43419
= 43423 445
spec 56 7312 4256
refl 43422
law 43426
subst 43424 43417 7312 43425 43427
+ 1 43419
= 43420 43429
refl 43418
law 43431
subst 43430 37593 51 37782 43432
subst 43421 43422 43274 43428 43433
* 51 445
+ 37593 55
= 43435 43436
spec 15506 51 15507
spec 43437 7312 43438
subst 43416 43418 43274 43434 43439
refl 43315
law 43441
subst 43415 43313 43274 43440 43442
subst 43319 43320 43281 43413 43443
* 43276 1
+ 55 30078
= 43445 43446
spec 14739 30076 14740
spec 43447 43274 43448
subst 43279 43315 43281 43444 43449
subst 43279 43281 43268 43312 43450
* 43273 1577
* 43276 43257
= 43453 43445
= 43257 1
+ 7312 51
+ 1 9114
= 43293 43457
spec 15 7312 4256
spec 43458 51 43459
s 7312
+ 9114 51
= 1 43462
= 43462 1
+ 7312 0
s 43465
s 9119
= 43467 208
add0 7312
law 43469
refl 43466
law 43471
subst 43468 43465 7312 43470 43472
addS 7312 0
law 43474
subst 43464 43466 43461 43473 43475
refl 43456
law 43477
subst 43463 43456 43461 43476 43478
= 43257 208
refl 1577
law 43481
subst 43480 70 7312 29983 43482
subst 43455 43461 43456 43479 43483
subst 43455 43456 43274 43460 43484
refl 43452
law 43486
subst 43454 1577 43274 43485 43487
* 1 43257
= 43270 43489
= 43269 1
+ 30076 51
spec 43327 51 43328
s 30076
+ 1100 51
= 1 43495
= 43495 1
+ 30076 0
s 43498
+ 1100 0
s 43500
= 43501 208
add0 30076
law 43503
refl 43499
law 43505
subst 43502 43498 30076 43504 43506
addS 30076 0
law 43508
subst 43497 43499 43494 43507 43509
refl 43492
law 43511
subst 43496 43492 43494 43510 43512
= 43269 208
refl 1582
law 43515
subst 43514 69 30076 30088 43516
subst 43491 43494 43492 43513 43517
subst 43491 43492 43273 43493 43518
refl 1583
law 43520
subst 43490 1582 43273 43519 43521
subst 43272 43452 43275 43488 43522
subst 43272 43275 43268 43451 43523
subst 43271 1583 43268 43524 43521
+ 43267 51
+ 9114 1100
+ 43282 43527
+ 43528 51
= 43529 1
+ 51 43266
+ 43265 43531
+ 43282 445
+ 51 43291
= 43533 43534
* 17 42008
+ 43536 8
+ 43536 1
+ 5 43538
= 43537 43539
all 43540
spec 34 43265 4256
spec 43541 51 43542
spec 43535 43266 43543
+ 43266 51
+ 43265 43545
+ 43527 51
+ 43282 43547
= 43548 43291
= 43547 1
+ 7312 43273
+ 9114 445
= 43552 43308
spec 43300 51 43301
spec 43553 30076 43554
+ 7312 43492
+ 9114 43495
= 43557 43293
refl 43556
law 43559
subst 43558 43492 43273 43493 43560
+ 43527 1
+ 9114 43325
= 43562 43563
+ 1095 5
+ 43565 1
= 43566 43296
all 43567
spec 23 7312 4256
spec 43568 30076 43569
spec 43564 51 43570
subst 43550 43556 43551 43561 43571
subst 43550 43551 43531 43555 43572
refl 43546
law 43574
subst 43549 43545 43531 43573 43575
+ 43528 1
+ 43282 43562
= 43577 43578
+ 43536 5
+ 43580 1
= 43581 43537
all 43582
spec 23 43265 4256
spec 43583 43266 43584
spec 43579 51 43585
subst 43530 43546 43532 43576 43586
subst 43530 43532 43268 43544 43587
s 43267
= 1 43529
+ 43267 0
s 43591
+ 43528 0
s 43593
= 43594 208
add0 43267
law 43596
refl 43592
law 43598
subst 43595 43591 43267 43597 43599
addS 43267 0
law 43601
subst 43530 43592 43589 43600 43602
refl 43526
law 43604
subst 43590 43526 43589 43603 43605
= 43261 208
= 43260 1
* 1 30076
+ 43609 5
+ 1 43610
* 17 43611
* 5 1100
+ 43613 17
+ 5 43614
* 127 43615
= 43616 1
* 17 43610
+ 70 43618
* 127 43614
+ 163 43620
= 43621 1
+ 7312 43618
+ 9114 43620
= 43624 43293
= 43620 1
* 17 43609
+ 43627 69
* 127 43613
+ 43629 914
= 43630 1
+ 43265 69
+ 43282 914
= 43633 43291
refl 43632
law 43635
subst 43634 69 30076 30088 43636
+ 1 914
= 43630 43638
= 43629 1
* 17 30076
* 1 43641
* 5 42660
= 43643 59
= 42660 1
* 30076 17
spec 30080 17 30083
* 69 17
= 42666 649
refl 43648
law 43650
subst 43649 69 30076 30088 43651
= 1 42666
spec 30094 17 30095
subst 43653 43648 43641 43654 43651
subst 43645 43648 43646 43652 43655
subst 43645 43646 43264 43647 43656
refl 43642
law 43658
subst 43644 43641 43264 43657 43659
* 7312 30076
spec 30007 30076 30008
* 70 30076
* 163 1100
= 43664 41984
refl 43663
law 43666
subst 43665 70 7312 29983 43667
= 1 43664
spec 30019 30076 30022
subst 43669 43663 43627 43670 43667
subst 43640 43663 43661 43668 43671
subst 43640 43661 43642 43662 43672
subst 43640 43642 43265 43660 43673
refl 43628
law 43675
subst 43639 43627 43265 43674 43676
subst 43631 43632 43280 43637 43677
+ 43613 1
* 127 43679
+ 43629 703
= 43680 43681
spec 30037 43609 30038
spec 43682 5 43683
subst 43626 43628 43280 43678 43684
refl 43623
law 43686
subst 43625 43618 43280 43685 43687
+ 1 43620
= 43621 43689
refl 43619
law 43691
subst 43690 70 7312 29983 43692
subst 43622 43623 43286 43688 43693
spec 30037 1 30038
spec 38533 43610 43695
subst 43617 43619 43286 43694 43696
subst 43617 43286 43267 43303 43697
= 43260 703
= 43259 1
+ 43610 1
+ 43614 5
= 43702 1
+ 43609 13
+ 43613 8
+ 5 43679
= 43705 43706
* 17 29884
+ 43708 8
+ 43708 1
+ 5 43710
= 43709 43711
all 43712
spec 34 43609 4256
spec 43713 1 43714
spec 43707 5 43715
+ 43609 8
+ 43613 18
= 43718 43679
refl 43717
law 43720
subst 43719 8 13 41601 43721
+ 43614 1
+ 43613 25
= 43723 43724
+ 43708 5
+ 43726 1
= 43727 43709
all 43728
spec 23 43609 4256
spec 43729 5 43730
spec 43725 1 43731
subst 43703 43717 43704 43722 43732
subst 43703 43704 43611 43716 43733
= 43259 13
= 43258 1
* 5 43274
* 17 43277
= 43738 1
+ 5 43609
spec 40787 43609 40788
* 5 7312
+ 30663 43742
* 17 9114
+ 3039 43744
= 43745 1
+ 5 43742
+ 17 43744
= 43748 25
= 43744 1
* 64 17
spec 42284 17 42285
* 59 17
* 69 127
= 43754 649
refl 43753
law 43756
subst 43755 59 64 43353 43757
= 1 43754
spec 84 17 43358
subst 43759 43753 43742 43760 43757
subst 43750 43753 43751 43758 43761
subst 43750 43751 43609 43752 43762
refl 43747
law 43764
subst 43749 43742 43609 43763 43765
+ 1 43744
= 43745 43767
refl 43743
law 43769
subst 43768 30663 5 6245 43770
subst 43746 43747 43740 43766 43771
spec 38530 7312 38536
subst 43739 43743 43740 43772 43773
subst 43739 43740 43610 43741 43774
= 43258 70
refl 1578
law 43777
subst 43776 1577 43274 43485 43778
subst 43736 43737 43610 43775 43779
refl 1579
law 43781
subst 43735 1578 43610 43780 43782
subst 43700 43701 43611 43734 43783
refl 1580
law 43785
subst 43699 1579 43611 43784 43786
subst 43608 43612 43267 43698 43787
refl 1581
law 43789
subst 43607 1580 43267 43788 43790
subst 43262 43589 43526 43606 43791
subst 43262 43526 43268 43588 43792
subst 43262 43268 1583 43525 43793
gen 43794
gen 43795
gen 43796
mp 1587 43256 43797
intro 43798
* 33793 5
* 39560 1
s 43801
= 43800 43802
imp 43803 89
all 43804
imp 43805 89
imp 43806 89
all 43807
imp 43808 89
= 58 255
imp 43810 89
all 43811
spec 40316 208 4256
spec 520 1 4256
mp 520 43813 43814
= 128 142
imp 43816 89
all 43817
imp 43818 89
imp 1699 201
imp 1009 43820
spec 5216 17 5217
spec 43821 127 43822
+ 208 5
= 43824 17
spec 679 5 4256
+ 6 17
= 43827 1
+ 51 13
+ 183 5
= 1 43830
= 43830 1
+ 6568 5
= 43833 1
+ 51 18
= 43835 445
refl 11250
law 43837
subst 43836 8 13 41601 43838
+ 6568 1
+ 51 25
= 43840 43841
spec 11252 5 11253
spec 43842 1 43843
subst 43834 11250 43829 43839 43844
= 43830 13
= 183 1
+ 5 51
spec 40787 51 40788
= 1 6597
= 6597 1
s 30669
= 6605 208
refl 43852
law 43854
subst 43853 30669 5 30671 43855
addS 5 0
law 43857
subst 43851 43852 6 43856 43858
refl 43848
law 43860
subst 43850 43848 6 43859 43861
subst 43847 43848 11248 43849 43862
refl 7
law 43864
subst 43846 6 11248 43863 43865
subst 43832 11249 43829 43845 43866
subst 43831 7 43829 43867 43865
+ 445 5
spec 11252 1 11253
spec 11251 5 43870
= 43827 42
= 6 1
spec 15 1 4256
spec 14 51 43874
= 1 43848
= 43848 1
s 9122
= 43852 208
add0 1
law 43880
refl 43878
law 43882
subst 43879 9122 1 43881 43883
addS 1 0
law 43885
subst 43877 43878 208 43884 43886
refl 37805
law 43888
subst 43876 37805 208 43887 43889
subst 43873 37805 445 43875 43890
refl 43824
law 43892
subst 43872 208 445 43891 43893
subst 43828 43869 43829 43871 43894
subst 43828 43829 7 43868 43895
subst 43828 7 17 4256 43896
mp 43825 43826 43897
intro 43898
mp 681 43823 43899
mp 43819 43900 4256
mp 913 43815 43901
* 40458 5
s 43179
= 43903 43904
imp 43905 89
all 43906
imp 43907 89
imp 43908 89
all 43909
imp 43910 89
* 33793 1
* 33792 33792
* 33792 43913
s 43914
= 43912 43915
imp 43916 89
all 43917
= 445 33792
imp 43919 89
all 43920
imp 43921 89
spec 1539 1555 4256
= 445 261
imp 43924 89
all 43925
imp 43926 89
imp 449 43927
imp 40978 43928
spec 1512 183 4256
spec 43929 255 43930
mp 40974 43931 41009
mp 9035 43932 4256
mp 43922 43923 43933
* 1980 5
s 43164
= 43935 43936
imp 43937 89
all 43938
imp 43939 89
imp 43940 89
all 43941
imp 43942 89
* 253 17
* 253 40457
* 43944 43945
+ 43946 5
* 40458 43947
= 43948 43904
imp 43949 89
all 43950
imp 43951 89
* 276 33792
* 1908 43953
+ 43954 1
spec 43941 43955 4256
* 33793 43955
* 39560 43954
s 43958
= 43957 43959
spec 43950 43954 4256
= 43948 1
* 33793 43954
+ 43963 43912
* 40458 43946
+ 43965 43903
= 43966 1
+ 43963 43915
* 40457 40457
* 40457 43969
s 43970
+ 43965 43971
= 43972 1
* 1652 43954
s 43974
+ 43963 43975
* 39473 43946
s 43977
+ 43965 43978
= 43979 1
+ 33793 1652
* 43981 43954
s 43982
+ 40458 39473
* 43984 43946
s 43985
* 1 43946
s 43987
= 43986 43988
= 1 39589
= 39589 1
+ 276 183
* 43992 392
s 43993
+ 253 276
* 43995 550
s 43996
= 43997 1
+ 33792 1652
s 43999
= 1 43984
+ 40458 1
+ 40457 1
s 44003
= 44002 44004
spec 11 33792 4256
spec 44005 1652 44006
refl 43981
law 44008
subst 44001 43981 44000 44007 44009
= 43997 208
* 43995 1
+ 264 281
= 44012 44013
+ 256 5
* 44015 1
* 256 1
+ 44017 59
= 44016 44018
all 44019
spec 80 276 4256
spec 44020 183 44021
spec 44014 392 44022
refl 43994
law 44024
subst 44011 43993 43999 44023 44025
subst 43998 44000 43981 44010 44026
s 6391
= 39589 44028
+ 276 17
s 44030
= 1 43995
addS 276 17
law 44033
refl 43992
law 44035
subst 44032 43992 44031 44034 44036
= 256 208
+ 253 127
= 1 44039
refl 44030
law 44041
subst 44040 44030 142 4256 44042
refl 253
law 44044
subst 44038 142 44030 44043 44045
subst 41570 44031 43992 44037 44046
refl 39560
law 44048
subst 44029 253 43992 44047 44049
subst 43991 43994 43981 44027 44050
subst 43990 39560 43981 44051 44049
refl 43983
law 44053
subst 43989 43981 39560 44052 44054
+ 43963 43974
s 44056
+ 43965 43977
s 44058
= 44059 208
= 1 43985
* 43984 1
* 40458 1
* 39473 1
+ 44063 44064
= 44062 44065
+ 1980 5
* 44067 1
* 1980 1
+ 44069 59
= 44068 44070
all 44071
spec 80 33793 4256
spec 44072 1652 44073
spec 44066 43954 44074
refl 43982
law 44076
subst 44061 43982 44056 44075 44077
refl 44057
law 44079
subst 44060 44056 43982 44078 44080
addS 43963 43974
law 44082
subst 43980 44057 43983 44081 44083
subst 43980 43983 43959 44055 44084
+ 43965 208
= 43972 44086
= 1 43977
= 43977 1
* 183 1908
* 392 43953
* 44090 44091
* 550 43945
* 1 44093
= 44094 43970
* 276 43944
= 1 44096
= 44096 1
* 183 5
* 276 44099
* 276 17
* 253 44101
= 44102 264
refl 44100
law 44104
subst 44103 44099 392 4256 44105
+ 43613 9114
+ 30076 44107
+ 5 44108
= 1 44102
= 44102 1
+ 5 30076
* 6570 44112
* 6627 41988
= 44114 1
+ 44112 44107
+ 41988 1
+ 17 43325
= 44117 44118
spec 41332 30076 41333
spec 44119 44107 44120
* 51 44112
* 127 44112
+ 44122 44123
* 51 41988
* 142 41988
+ 44125 44126
= 44127 1
+ 44112 44123
+ 41988 44126
= 44130 44117
= 44126 1
+ 9114 43613
+ 1 1095
= 43297 44134
spec 15 9114 4256
spec 44135 43613 44136
* 127 30076
+ 163 44138
* 142 1100
+ 161 44140
= 44141 1
+ 9114 44138
+ 1095 44140
= 44144 43297
= 44140 1
* 5 914
* 17 946
= 44148 70
refl 44147
law 44150
subst 44149 914 1100 19890 44151
* 9114 17
* 1095 1
* 17 847
= 44154 44155
spec 30081 127 30082
spec 44156 17 44157
* 163 17
* 161 127
= 44160 649
refl 44159
law 44162
subst 44161 163 9114 9124 44163
= 1 44160
* 161 1
* 142 70
= 44166 44167
spec 6519 5 6520
spec 44168 17 44169
subst 44165 44159 44138 44170 44163
subst 44146 44159 44153 44164 44171
subst 44146 44153 44147 44158 44172
subst 44146 44147 43613 44152 44173
refl 44143
law 44175
subst 44145 44138 43613 44174 44176
+ 1 44140
= 44141 44178
refl 44139
law 44180
subst 44179 163 9114 9124 44181
subst 44142 44143 44133 44177 44182
* 142 25
+ 161 847
= 44184 44185
spec 19907 5 19908
spec 44186 30076 44187
subst 44132 44139 44133 44183 44188
subst 44132 44133 44107 44137 44189
refl 44129
law 44191
subst 44131 44123 44107 44190 44192
+ 1 44126
= 44127 44194
= 44125 1
* 51 30076
+ 373 44197
+ 14680 42739
= 44199 1
+ 5 44197
+ 17 42739
= 44202 25
spec 56 30076 4256
refl 44201
law 44205
subst 44203 44197 30076 44204 44206
+ 1 42739
= 44199 44208
refl 44198
law 44210
subst 44209 373 5 38492 44211
subst 44200 44201 44112 44207 44212
spec 42759 30076 42760
subst 44196 44198 44112 44213 44214
refl 44124
law 44216
subst 44195 44122 44112 44215 44217
subst 44128 44129 44116 44193 44218
spec 42853 44112 42854
subst 44115 44124 44116 44219 44220
subst 44115 44116 44109 44121 44221
* 6570 44099
* 6627 44101
= 44224 42851
= 44101 1
* 6568 5
* 6570 17
= 44228 1
+ 373 69
+ 14680 914
= 44231 1
+ 5 69
+ 17 914
= 44234 25
refl 44233
law 44236
subst 44235 69 30076 30088 44237
= 44231 43638
refl 44230
law 44240
subst 44239 373 5 38492 44241
subst 44232 44233 44112 44238 44242
= 42833 42836
spec 14739 17 14740
spec 44244 5 44245
subst 44229 44230 44112 44243 44246
= 44101 7312
refl 44099
law 44249
subst 44248 183 6568 6617 44250
subst 44226 44227 44112 44247 44251
refl 44223
law 44253
subst 44225 44099 44112 44252 44254
* 1 44101
= 44102 44256
subst 44257 276 6570 42342 44105
subst 44111 44223 44113 44255 44258
subst 44111 44113 44109 44222 44259
subst 44110 44100 44109 44260 44105
+ 5 9114
* 6568 44262
+ 17 1095
* 6570 44264
= 44265 1
+ 30076 43613
+ 44262 44267
+ 1100 43708
+ 44264 44269
= 44270 1
+ 9114 44267
+ 5 44272
+ 1095 44269
+ 17 44274
= 44275 25
= 44274 1
+ 30076 44133
+ 1095 43708
+ 1100 44279
= 44280 43325
refl 44278
law 44282
subst 44281 44133 44107 44137 44283
+ 1095 43325
+ 1100 43297
= 44285 44286
+ 1831 8
+ 5 30123
= 44288 44289
all 44290
spec 34 9114 4256
spec 44291 30076 44292
spec 44287 43613 44293
subst 44277 44278 44108 44284 44294
refl 44273
law 44296
subst 44276 44272 44108 44295 44297
+ 44264 1
+ 17 43297
= 44299 44300
spec 41332 9114 41333
spec 44301 44267 44302
subst 44271 44273 44109 44298 44303
* 51 44262
* 17 44262
+ 44305 44306
* 51 44264
* 127 44264
+ 44308 44309
= 44310 1
+ 44262 44306
+ 44264 44309
= 44313 44299
= 44309 1
+ 69 43744
* 127 1095
+ 914 44317
= 44318 1
+ 30076 43744
+ 1100 44317
= 44321 43325
= 44317 1
* 30076 127
spec 30080 127 30083
* 914 142
= 44326 6505
refl 43754
law 44328
subst 44327 69 30076 30088 44329
= 1 44326
spec 30094 127 30095
subst 44331 43754 43744 44332 44329
subst 44323 43754 44324 44330 44333
subst 44323 44324 43613 44325 44334
refl 44320
law 44336
subst 44322 43744 43613 44335 44337
+ 1 44317
= 44318 44339
refl 44316
law 44341
subst 44340 69 30076 30088 44342
subst 44319 44320 44267 44338 44343
* 127 25
+ 914 703
= 44345 44346
spec 30037 5 30038
spec 44347 9114 44348
subst 44315 44316 44267 44344 44349
refl 44312
law 44351
subst 44314 44306 44267 44350 44352
+ 1 44309
= 44310 44354
= 44308 1
+ 373 43419
* 51 1095
+ 14680 44358
= 44359 1
+ 5 43419
+ 17 44358
= 44362 25
spec 56 9114 4256
refl 44361
law 44365
subst 44363 43419 9114 44364 44366
+ 1 44358
= 44359 44368
refl 44357
law 44370
subst 44369 373 5 38492 44371
subst 44360 44361 44262 44367 44372
spec 42759 9114 42760
subst 44356 44357 44262 44373 44374
refl 44307
law 44376
subst 44355 44305 44262 44375 44377
subst 44311 44312 44268 44353 44378
spec 44244 44262 44245
subst 44266 44307 44268 44379 44380
subst 44266 44268 44109 44304 44381
* 6568 1908
* 6570 43944
= 44384 42833
= 43944 1
* 6570 5
* 6627 17
= 44388 1
+ 373 163
+ 14680 161
= 44391 1
+ 5 163
+ 17 161
= 44394 25
refl 44393
law 44396
subst 44395 163 9114 9124 44397
+ 1 161
= 44391 44399
refl 44390
law 44401
subst 44400 373 5 38492 44402
subst 44392 44393 44262 44398 44403
spec 42853 5 42854
subst 44389 44390 44262 44404 44405
= 43944 7312
refl 1908
law 44408
subst 44407 276 6570 42342 44409
subst 44386 44387 44262 44406 44410
refl 44383
law 44412
subst 44385 1908 44262 44411 44413
* 1 43944
= 44096 44415
refl 44090
law 44417
subst 44416 183 6568 6617 44418
subst 44098 44383 44263 44414 44419
subst 44098 44263 44109 44382 44420
subst 44098 44109 44100 44261 44421
subst 44098 44100 33792 44106 44422
subst 44097 44090 33792 44423 44418
* 40457 1
= 44425 43970
= 1 44093
= 44093 1
* 392 276
* 44429 33792
* 550 253
* 44431 40457
* 1 40457
= 44432 44433
= 2543 6391
spec 66 392 4256
spec 44435 276 44436
refl 44430
law 44438
subst 44434 44429 33792 44437 44439
= 1 44432
* 44431 1
* 550 264
= 44442 44443
* 2963 1
* 602 59
= 44445 44446
all 44447
spec 86 392 4256
spec 44448 276 44449
spec 44444 33792 44450
subst 44441 44430 44091 44451 44439
subst 44428 44430 43913 44440 44452
refl 44091
law 44454
subst 44427 44091 43913 44453 44455
refl 43914
law 44457
subst 44426 43913 44091 44456 44458
subst 44095 33792 44090 44424 44459
* 43944 1
* 39473 44461
* 44096 2543
= 44462 44463
* 39519 59
* 261 2965
= 44465 44466
all 44467
* 256 17
* 44469 59
* 622 70
= 44470 44471
all 44472
all 44473
spec 1546 183 4256
spec 44474 392 44475
spec 44468 1908 44476
spec 44464 43953 44477
subst 44089 44092 43914 44460 44478
refl 43974
law 44480
subst 44088 43974 43914 44479 44481
refl 43968
law 44483
subst 44087 43914 43974 44482 44484
subst 43973 43976 43959 44085 44485
+ 43965 1
= 43966 44487
refl 43964
law 44489
subst 44488 43912 43915 4256 44490
subst 43967 43968 43959 44486 44491
+ 43946 1
* 40458 44493
+ 43965 44063
= 44494 44495
* 1980 8
+ 43935 44069
= 44497 44498
all 44499
spec 74 33793 4256
spec 44500 43954 44501
spec 44496 1 44502
subst 43962 43964 43959 44492 44503
mp 43960 43961 44504
intro 44505
mp 43952 43956 44506
intro 44507
mp 43943 4256 44508
intro 44509
gen 44510
mp 43918 43934 44511
intro 44512
dne 44513
mp 43911 4256 44514
intro 44515
gen 44516
mp 43812 43902 44517
intro 44518
dne 44519
mp 43809 4256 44520
intro 44521
gen 44522
mp 248 4256 44523
intro 44524
dne 44525
intro 44526
intro 44527
intro 44528
intro 44529
gen 44530
gen 44531
gen 44532
gen 44533
mp 1576 43799 44534
intro 44535
* 946 69
= 44537 1
* 127 83
* 127 69
* 142 44540
= 44541 1
* 127 42283
* 161 163
= 1 44544
spec 44168 70 44169
refl 1542
law 44547
subst 44545 1542 44543 44546 44548
= 44541 847
= 44540 1
* 17 163
= 1 44552
= 44552 1
= 44552 70
refl 42283
law 44556
subst 44555 70 7312 29983 44557
subst 44554 43742 43609 43763 44558
subst 44553 42283 43609 44559 44557
* 17 64
= 44138 1
* 1 69
= 44147 59
refl 44563
law 44565
subst 44564 69 30076 30088 44566
* 7312 5
spec 30007 5 30008
* 70 5
= 44159 7312
refl 44570
law 44572
subst 44571 70 7312 29983 44573
= 1 44159
spec 30019 5 30022
subst 44575 44570 44561 44576 44573
subst 44562 44570 44568 44574 44577
subst 44562 44568 44563 44569 44578
subst 44562 44563 43609 44567 44579
= 44540 703
refl 83
law 44582
subst 44581 59 64 43353 44583
subst 44551 44561 43609 44580 44584
subst 44551 43609 42283 44560 44585
refl 44539
law 44587
subst 44550 83 42283 44586 44588
subst 44542 44543 1542 44549 44589
spec 42675 59 42676
subst 44538 44539 1542 44590 44591
gen 44592
gen 44593
gen 44594
gen 44595
mp 1547 44536 44596
intro 44597
spec 676 1 4256
mp 449 44599 4256
* 183 1
* 17 43263
s 44602
= 44601 44603
imp 44604 89
all 44605
imp 44606 89
s 59
* 6 44608
= 44609 1534
spec 44605 44608 4256
s 64
* 208 44612
* 1 1
* 1 44614
s 44615
= 44613 44616
subst 722 5 208 4256 6488
* 6 5
s 44619
* 36435 44620
= 44621 1
+ 44614 44615
+ 44614 44623
+ 44614 44624
+ 1 44625
+ 1 44626
+ 1 44627
+ 51 44628
+ 51 44629
* 208 208
* 208 44631
s 44632
* 6 6
* 6 44634
s 44635
= 1 44636
= 44636 1
+ 44629 51
+ 1532 1533
+ 1532 44640
+ 1532 44641
+ 5 44642
+ 5 44643
+ 5 44644
+ 51 44645
+ 44646 51
= 44647 1
+ 44628 51
+ 51 44649
+ 44645 51
+ 51 44651
= 44652 445
= 44651 1
+ 51 44627
+ 1 44655
spec 42789 44627 42791
+ 44627 51
+ 1 44658
+ 44644 51
+ 5 44660
= 44661 8
= 44660 1
+ 51 44626
+ 1 44664
spec 42789 44626 42791
+ 44626 51
+ 1 44667
+ 44643 51
+ 5 44669
= 44670 8
= 44669 1
+ 51 44625
+ 1 44673
spec 42789 44625 42791
+ 44625 51
+ 1 44676
+ 44642 51
+ 5 44678
= 44679 8
= 44678 1
+ 51 44624
+ 44614 44682
+ 1532 445
+ 1532 1
+ 51 44685
= 44684 44686
+ 43263 8
+ 43263 1
+ 5 44689
= 44688 44690
all 44691
spec 34 44614 4256
spec 44692 51 44693
spec 44687 44624 44694
+ 44624 51
+ 44614 44696
+ 44641 51
+ 1532 44698
= 44699 44685
= 44698 1
+ 51 44623
+ 44614 44702
spec 44687 44623 44694
+ 44623 51
+ 44614 44705
+ 44640 51
+ 1532 44707
= 44708 44685
= 44707 1
+ 51 44615
+ 44614 44711
spec 44687 44615 44694
+ 44615 51
+ 44614 44714
+ 1533 51
+ 1532 44716
= 44717 44685
+ 1533 1
+ 1 1533
= 44719 44720
spec 15 44615 4256
spec 44721 51 44722
refl 44715
law 44724
subst 44718 44714 44711 44723 44725
+ 44640 1
+ 1532 44719
= 44727 44728
+ 43263 5
+ 44730 1
= 44731 44688
all 44732
spec 23 44614 4256
spec 44733 44615 44734
spec 44729 51 44735
subst 44710 44715 44712 44726 44736
subst 44710 44712 44702 44713 44737
refl 44706
law 44739
subst 44709 44705 44702 44738 44740
+ 44641 1
+ 1532 44727
= 44742 44743
spec 44733 44623 44734
spec 44744 51 44745
subst 44701 44706 44703 44741 44746
subst 44701 44703 44682 44704 44747
refl 44697
law 44749
subst 44700 44696 44682 44748 44750
+ 44642 1
+ 1532 44742
= 44752 44753
spec 44733 44624 44734
spec 44754 51 44755
subst 44681 44697 44683 44751 44756
subst 44681 44683 44673 44695 44757
refl 44677
law 44759
subst 44680 44676 44673 44758 44760
+ 44643 1
+ 5 44752
= 44762 44763
spec 22 44625 41368
spec 44764 51 44765
subst 44672 44677 44674 44761 44766
subst 44672 44674 44664 44675 44767
refl 44668
law 44769
subst 44671 44667 44664 44768 44770
+ 44644 1
+ 5 44762
= 44772 44773
spec 22 44626 41368
spec 44774 51 44775
subst 44663 44668 44665 44771 44776
subst 44663 44665 44655 44666 44777
refl 44659
law 44779
subst 44662 44658 44655 44778 44780
+ 44645 1
+ 5 44772
= 44782 44783
spec 22 44627 41368
spec 44784 51 44785
subst 44654 44659 44656 44781 44786
subst 44654 44656 44629 44657 44787
refl 44650
law 44789
subst 44653 44649 44629 44788 44790
+ 44646 1
+ 51 44782
= 44792 44793
spec 11252 44628 11253
spec 44794 51 44795
subst 44648 44650 44630 44791 44796
s 44629
= 1 44647
+ 44629 0
s 44800
+ 44646 0
s 44802
= 44803 208
add0 44629
law 44805
refl 44801
law 44807
subst 44804 44800 44629 44806 44808
addS 44629 0
law 44810
subst 44648 44801 44798 44809 44811
refl 44639
law 44813
subst 44799 44639 44798 44812 44814
= 44636 208
= 44635 1
+ 1 44614
+ 1 44818
+ 51 44819
* 445 44820
+ 5 1532
+ 5 44822
+ 51 44823
* 11248 44824
= 44825 1
+ 1 44624
+ 44820 44827
+ 5 44641
+ 44824 44829
= 44830 1
+ 44819 44827
+ 51 44832
+ 44823 44829
+ 51 44834
= 44835 445
= 44834 1
+ 44818 44827
+ 1 44838
+ 44822 44829
+ 5 44840
= 44841 8
= 44840 1
+ 44614 44827
+ 1 44844
+ 1532 44829
+ 5 44846
= 44847 8
+ 1532 8
+ 5 44685
= 44849 44850
spec 44692 1 44693
spec 44851 44624 44852
refl 44845
law 44854
subst 44848 44844 44626 44853 44855
+ 44822 1
= 44857 44850
spec 22 44614 41368
spec 44858 44827 44859
subst 44843 44845 44627 44856 44860
refl 44839
law 44862
subst 44842 44838 44627 44861 44863
+ 44823 1
+ 5 44857
= 44865 44866
spec 22 44818 41368
spec 44867 44827 44868
subst 44837 44839 44628 44864 44869
refl 44833
law 44871
subst 44836 44832 44628 44870 44872
+ 44824 1
+ 51 44865
= 44874 44875
spec 11252 44819 11253
spec 44876 44827 44877
subst 44831 44833 44629 44873 44878
* 51 44820
* 1 44820
+ 44880 44881
* 51 44824
* 5 44824
+ 44883 44884
= 44885 1
+ 44820 44881
+ 44824 44884
= 44888 44874
= 44884 1
* 1 44819
+ 52 44891
* 5 44823
+ 30663 44893
= 44894 1
+ 1 44891
+ 5 44893
= 44897 8
= 44893 1
* 1 44818
+ 44614 44900
* 5 44822
+ 1532 44902
= 44903 44685
* 5 8
+ 1532 59
= 44905 44906
spec 73 1 41461
spec 44907 44614 44908
refl 44901
law 44910
subst 44904 44900 44623 44909 44911
spec 44907 44818 44908
subst 44899 44901 44624 44912 44913
refl 44896
law 44915
subst 44898 44891 44624 44914 44916
+ 1 44893
= 44894 44918
refl 44892
law 44920
subst 44919 52 1 30735 44921
subst 44895 44896 44827 44917 44922
spec 41475 44819 41476
subst 44890 44892 44827 44923 44924
refl 44887
law 44926
subst 44889 44881 44827 44925 44927
+ 1 44884
= 44885 44929
= 44883 1
* 51 44819
+ 37593 44932
* 51 44823
+ 37593 44934
= 44935 1
+ 51 44932
+ 51 44934
= 44938 445
= 44934 1
* 51 44818
+ 55 44941
* 51 44822
+ 373 44943
= 44944 1
+ 1 44941
+ 5 44943
= 44947 8
= 44943 1
* 51 44614
+ 55 44950
* 51 1532
+ 373 44952
= 44953 1
+ 1 44950
+ 5 44952
= 44956 8
spec 56 44614 4256
refl 44955
law 44959
subst 44957 44950 44614 44958 44960
+ 1 44952
= 44953 44962
refl 44951
law 44964
subst 44963 55 1 38552 44965
subst 44954 44955 44818 44961 44966
spec 15506 1 15507
spec 15505 44614 44968
subst 44949 44951 44818 44967 44969
refl 44946
law 44971
subst 44948 44941 44818 44970 44972
+ 1 44943
= 44944 44974
refl 44942
law 44976
subst 44975 55 1 38552 44977
subst 44945 44946 44819 44973 44978
spec 15505 44818 44968
subst 44940 44942 44819 44979 44980
refl 44937
law 44982
subst 44939 44932 44819 44981 44983
+ 1 44934
= 44935 44985
refl 44933
law 44987
subst 44986 37593 51 37782 44988
subst 44936 44937 44820 44984 44989
spec 43437 44819 43438
subst 44931 44933 44820 44990 44991
refl 44882
law 44993
subst 44930 44880 44820 44992 44994
subst 44886 44887 44828 44928 44995
spec 14739 1 14740
spec 14738 44820 44997
subst 44826 44882 44828 44996 44998
subst 44826 44828 44629 44879 44999
* 445 44631
* 11248 44634
= 45002 14736
= 44634 1
* 445 445
* 11248 11248
= 45006 1
+ 445 44818
spec 11251 44818 43870
* 1 445
+ 43435 45010
* 51 11248
* 5 11248
+ 45012 45013
= 45014 1
+ 445 45010
+ 11248 45013
= 45017 11249
= 45013 1
+ 52 44614
+ 30663 1532
+ 1 1532
= 45021 45022
refl 45020
law 45024
subst 45023 52 1 30735 45025
spec 41475 1 41476
subst 45019 45020 44818 45026 45027
refl 45016
law 45029
subst 45018 45010 44818 45028 45030
+ 1 45013
= 45014 45032
= 45012 1
+ 37593 373
= 45035 1
+ 51 55
+ 51 373
= 45038 445
refl 45037
law 45040
subst 45039 55 1 38552 45041
= 45035 38556
refl 43436
law 45044
subst 45043 37593 51 37782 45045
subst 45036 45037 445 45042 45046
spec 43437 1 43438
subst 45034 43436 445 45047 45048
refl 45011
law 45050
subst 45033 43435 445 45049 45051
subst 45015 45016 45008 45031 45052
spec 14738 445 44997
subst 45007 45011 45008 45053 45054
subst 45007 45008 44820 45009 45055
* 445 208
* 11248 6
= 45058 14736
refl 45057
law 45060
subst 45059 208 445 43891 45061
* 1 6
= 44634 45063
refl 44631
law 45065
subst 45064 208 445 43891 45066
subst 45004 45057 45005 45062 45067
subst 45004 45005 44820 45056 45068
refl 45001
law 45070
subst 45003 44631 44820 45069 45071
* 1 44634
= 44635 45073
refl 44632
law 45075
subst 45074 208 445 43891 45076
subst 44817 45001 44821 45072 45077
subst 44817 44821 44629 45000 45078
refl 44633
law 45080
subst 44816 44632 44629 45079 45081
subst 44638 44798 44639 44815 45082
subst 44638 44639 44630 44797 45083
subst 44637 44633 44630 45084 45081
+ 51 44818
* 14820 45086
+ 51 11248
+ 51 44822
* 45088 45089
= 45090 1
+ 1 44827
+ 51 45092
+ 45086 45093
+ 5 44829
+ 51 45095
+ 45089 45096
= 45097 1
+ 44818 45093
+ 51 45099
+ 44822 45096
+ 51 45101
= 45102 445
= 45101 1
+ 44614 45093
+ 1 45105
+ 1532 45096
+ 5 45107
= 45108 8
= 45107 1
+ 44614 45092
+ 51 45111
+ 1532 45095
+ 51 45113
= 45114 445
= 45113 1
spec 44851 44827 44852
subst 45116 44845 44627 44856 45117
refl 45112
law 45119
subst 45115 45111 44627 45118 45120
spec 44687 45092 44694
subst 45110 45112 44655 45121 45122
refl 45106
law 45124
subst 45109 45105 44655 45123 45125
spec 44858 45093 44859
subst 45104 45106 44656 45126 45127
subst 45104 44656 44629 44657 45128
refl 45100
law 45130
subst 45103 45099 44629 45129 45131
+ 45089 1
+ 51 44857
= 45133 45134
spec 11252 44818 11253
spec 45135 45093 45136
subst 45098 45100 44630 45132 45137
* 51 45086
* 445 45086
+ 45139 45140
* 51 45089
* 11248 45089
+ 45142 45143
= 45144 1
+ 45086 45140
+ 45089 45143
= 45147 45133
= 45143 1
+ 1 44623
+ 45086 45150
+ 5 44640
+ 45089 45152
= 45153 1
+ 44818 45150
+ 51 45155
+ 44822 45152
+ 51 45157
= 45158 445
= 45157 1
+ 44614 45150
+ 1 45161
+ 1532 45152
+ 5 45163
= 45164 8
spec 44851 44623 44852
refl 45162
law 45167
subst 45165 45161 44827 45166 45168
spec 44858 45150 44859
subst 45160 45162 45092 45169 45170
refl 45156
law 45172
subst 45159 45155 45092 45171 45173
spec 45135 45150 45136
subst 45154 45156 45093 45174 45175
* 1 45086
+ 45139 45177
* 5 45089
+ 45142 45179
= 45180 1
+ 45086 45177
+ 45089 45179
= 45183 45133
= 45179 1
+ 52 44900
+ 30663 44902
= 45187 1
+ 1 44900
+ 5 44902
= 45190 8
refl 45189
law 45192
subst 45191 44900 44623 44909 45193
+ 1 44902
= 45187 45195
refl 45186
law 45197
subst 45196 52 1 30735 45198
subst 45188 45189 45150 45194 45199
spec 41475 44818 41476
subst 45185 45186 45150 45200 45201
refl 45182
law 45203
subst 45184 45177 45150 45202 45204
+ 1 45179
= 45180 45206
= 45142 1
+ 37593 44941
+ 37593 44943
= 45210 1
+ 51 44941
+ 51 44943
= 45213 445
refl 45212
law 45215
subst 45214 44941 44818 44970 45216
= 45210 44974
refl 45209
law 45219
subst 45218 37593 51 37782 45220
subst 45211 45212 45086 45217 45221
spec 43437 44818 43438
subst 45208 45209 45086 45222 45223
refl 45178
law 45225
subst 45207 45139 45086 45224 45226
subst 45181 45182 45151 45205 45227
spec 14738 45086 44997
subst 45149 45178 45151 45228 45229
subst 45149 45151 45093 45176 45230
refl 45146
law 45232
subst 45148 45140 45093 45231 45233
+ 1 45143
= 45144 45235
refl 45141
law 45237
subst 45236 45139 45086 45224 45238
subst 45145 45146 45094 45234 45239
* 45088 1
+ 55 14736
= 45241 45242
spec 14739 445 14740
spec 45243 45086 45244
subst 45091 45141 45094 45240 45245
subst 45091 45094 44630 45138 45246
* 208 1
s 45248
* 14820 45249
* 45088 44620
= 45251 45241
= 44620 1
+ 44818 51
+ 44822 51
= 45255 1
+ 51 44614
+ 1 45257
spec 42789 44614 42791
+ 44614 51
+ 1 45260
+ 1532 51
+ 5 45262
= 45263 8
= 44685 45022
spec 15 44614 4256
spec 45265 51 45266
refl 45261
law 45268
subst 45264 45260 45257 45267 45269
spec 44858 51 44859
subst 45256 45261 45258 45270 45271
subst 45256 45258 45086 45259 45272
s 44818
= 1 45255
+ 44818 0
s 45276
+ 44822 0
s 45278
= 45279 208
add0 44818
law 45281
refl 45277
law 45283
subst 45280 45276 44818 45282 45284
addS 44818 0
law 45286
subst 45256 45277 45274 45285 45287
refl 45254
law 45289
subst 45275 45254 45274 45288 45290
= 44620 208
= 44619 1
* 445 1
* 11248 5
= 45295 1
+ 55 44614
+ 373 1532
= 45298 45022
refl 45297
law 45300
subst 45299 55 1 38552 45301
spec 14738 1 44997
subst 45296 45297 44818 45302 45303
= 44619 64
refl 45248
law 45306
subst 45305 208 445 43891 45307
subst 45293 45294 44818 45304 45308
refl 45249
law 45310
subst 45292 45248 44818 45309 45311
subst 45253 45274 45254 45291 45312
subst 45253 45254 45086 45273 45313
refl 45250
law 45315
subst 45252 45249 45086 45314 45316
* 1 44620
= 44621 45318
s 208
= 36435 1
+ 445 51
+ 11248 51
= 45323 1
+ 51 37805
+ 51 43848
= 45326 445
refl 45325
law 45328
subst 45327 37805 445 43875 45329
spec 11251 51 43870
subst 45324 45325 14820 45330 45331
s 445
= 1 45323
+ 445 0
s 45335
+ 11248 0
s 45337
= 45338 208
add0 445
law 45340
refl 45336
law 45342
subst 45339 45335 445 45341 45343
addS 445 0
law 45345
subst 45324 45336 45333 45344 45346
refl 45322
law 45348
subst 45334 45322 45333 45347 45349
= 36435 208
refl 45320
law 45352
subst 45351 208 445 43891 45353
subst 45321 45333 45322 45350 45354
subst 45321 45322 14820 45332 45355
* 45320 45249
refl 45357
law 45358
subst 45319 45320 14820 45356 45359
subst 44622 45250 45087 45317 45360
subst 44622 45087 44630 45247 45361
subst 44622 44630 44633 45085 45362
subst 44617 208 5 44618 45363
mp 44610 44611 45364
intro 45365
mp 44607 4256 45366
intro 45367
gen 45368
mp 211 44600 45369
intro 45370
dne 45371
intro 45372
gen 45373
mp 1540 44598 45374
intro 45375
= 8 276
imp 45377 89
all 45378
imp 45379 89
imp 45380 474
imp 449 45381
all 45382
imp 45383 1521
imp 45384 89
imp 45385 89
imp 449 45386
imp 45387 89
imp 45388 89
all 45389
imp 45390 89
imp 1529 45391
all 45392
imp 663 474
imp 449 45394
all 45395
imp 45396 215
imp 45397 89
imp 45398 89
imp 449 45399
imp 45400 89
imp 45401 89
all 45402
imp 45403 89
ind 1529
= 59 183
imp 45406 89
all 45407
imp 45408 89
imp 663 45409
imp 449 45410
all 45411
imp 117 89
imp 45412 45413
imp 45414 89
imp 45415 89
imp 520 45416
imp 45417 89
spec 45402 208 4256
mp 520 4256 43814
mp 449 37958 4256
mp 663 45421 4256
mp 37955 37956 45422
intro 45423
dne 45424
intro 45425
intro 45426
gen 45427
mp 45412 4256 45428
mp 117 45429 40756
intro 45430
mp 45415 45420 45431
intro 45432
mp 45418 45419 45433
intro 45434
mp 45404 45405 45435
imp 38069 474
imp 449 45437
all 45438
imp 1699 89
imp 45439 45440
imp 45441 89
imp 45442 89
imp 449 45443
imp 45444 89
imp 45445 89
all 45446
imp 45447 89
* 5 183
= 445 45449
imp 45450 89
all 45451
imp 45452 89
* 17 276
= 59 45454
imp 45455 89
all 45456
imp 45457 89
imp 45380 45458
imp 449 45459
all 45460
= 128 45449
imp 45462 89
all 45463
imp 45464 89
imp 45465 89
imp 45461 45466
imp 45467 89
imp 45468 89
imp 45453 45469
imp 45470 89
spec 45446 45063 4256
= 445 183
imp 45473 89
all 45474
imp 45475 89
spec 1511 6 7428
mp 449 45477 4256
spec 520 5 4256
mp 45476 45478 45479
mp 45453 4256 45480
= 1 183
imp 45482 89
= 70 163
imp 45484 89
all 45485
imp 45486 89
imp 1392 45487
spec 1141 1 4256
spec 1140 5 45489
spec 45488 183 45490
imp 1551 751
imp 449 45492
spec 45493 1 4256
mp 449 45494 4256
spec 745 17 4951
spec 224 183 4953
mp 45380 45497 4256
mp 45483 45498 4256
mp 293 45496 45499
mp 1517 45495 45500
mp 474 45491 45501
mp 45458 4256 45502
intro 45503
= 64 45449
spec 45456 5 4256
= 7312 45454
subst 1160 1 183 4256 6243
* 1 276
= 281 45509
spec 66 183 4256
spec 45510 5 45511
subst 45507 183 1 45508 45512
mp 45505 45506 45513
intro 45514
mp 45458 4256 45515
intro 45516
mp 45483 45504 45517
intro 45518
dne 45519
intro 45520
intro 45521
gen 45522
mp 45461 4256 45523
= 8 45449
imp 45525 89
all 45526
imp 45527 89
spec 40012 1 40013
spec 37995 45063 45529
mp 136 45530 4256
spec 455 1 4256
spec 454 6 45532
mp 45476 45533 45479
mp 45528 45531 45534
mp 45465 45524 45535
intro 45536
mp 45468 45481 45537
intro 45538
mp 45471 45472 45539
intro 45540
intro 45541
mp 136 4256 4256
intro 45543
intro 45544
mp 1522 4256 45545
intro 45546
dne 45547
mp 136 45542 45548
intro 45549
mp 1520 4256 4256
intro 45551
intro 45552
mp 1522 4256 45553
intro 45554
dne 45555
mp 1520 45550 45556
intro 45557
mp 1523 4256 4256
intro 45559
intro 45560
mp 1525 4256 45561
intro 45562
dne 45563
mp 1523 45558 45564
intro 45565
mp 1525 4256 37960
intro 45567
dne 45568
mp 449 45566 45569
intro 45570
mp 1526 45571 4256
mp 45448 4256 45572
intro 45573
gen 45574
mp 1528 4256 45575
intro 45576
dne 45577
intro 45578
gen 45579
mp 45393 45436 45580
gen 45581
mp 1531 45376 45582
intro 45583
+ 37593 1
= 45585 69
imp 45586 89
all 45587
imp 45588 89
= 445 37593
imp 45590 89
all 45591
imp 45592 89
= 45585 5
imp 45594 89
all 45595
imp 45596 89
imp 45597 449
imp 45593 45598
spec 7610 37593 7611
spec 45599 59 45600
= 51 37593
= 51 1
imp 45603 449
spec 125 51 4256
spec 45604 37593 45605
= 1 37593
refl 37593
law 45608
subst 45607 37593 51 37782 45609
mp 45602 45606 45610
mp 45593 45601 45611
= 45585 163
imp 45613 89
all 45614
imp 45615 89
imp 449 45616
imp 702 45617
= 40989 845
imp 45619 89
all 45620
imp 45621 89
imp 123 45622
imp 1005 45623
all 45624
spec 41004 5 41005
spec 45625 51 45626
spec 45618 1 45627
mp 727 45628 4256
mp 449 45629 4256
mp 45589 45612 45630
intro 45631
intro 45632
gen 45633
gen 45634
mp 1513 45584 45635
intro 45636
spec 1495 1 4256
mp 1491 4256 4256
intro 45639
intro 45640
mp 1494 45638 45641
intro 45642
dne 45643
spec 1474 1 4256
spec 1473 371 45645
mp 1499 45646 4256
mp 1490 45644 45647
intro 45648
mp 1500 4256 45649
imp 1490 1499
spec 1474 371 4256
spec 45651 1 45652
mp 1492 4256 4256
intro 45654
intro 45655
mp 1494 45638 45656
intro 45657
dne 45658
mp 1466 45659 4256
mp 1490 45653 45660
intro 45661
mp 1501 45650 45662
intro 45663
gen 45664
mp 1505 45637 45665
intro 45666
spec 1471 1 4256
mp 1467 4256 4256
intro 45669
intro 45670
mp 1470 45668 45671
intro 45672
dne 45673
= 51 371
= 372 371
imp 45676 89
all 45677
imp 45678 89
imp 45603 89
imp 7605 45680
spec 204 51 4256
spec 45681 371 45682
= 37775 371
spec 45677 0 4256
subst 38471 371 14672 14938 38473
subst 37778 14672 371 45686 37792
mp 45684 45685 45687
intro 45688
mp 45679 45683 45689
= 1170 371
imp 45691 89
all 45692
imp 45693 89
spec 1489 371 4256
spec 92 371 4256
mp 45694 45695 45696
spec 1200 1 4256
mp 1196 4256 4256
intro 45699
intro 45700
mp 1199 45698 45701
intro 45702
dne 45703
mp 1191 45704 4256
mp 1195 45697 45705
subst 38471 371 51 45706 38473
mp 45675 45690 45707
intro 45708
mp 1438 45674 45709
intro 45710
mp 1491 4256 45711
imp 1488 1143
all 45713
+ 38160 51
+ 1862 51
= 45716 1
subst 722 5 1462 4256 6488
+ 51 1187
= 1 1448
= 1448 1
+ 1187 51
+ 38483 51
= 45723 1
+ 1 445
spec 42789 1 42791
+ 1 37805
+ 5 43848
= 45728 8
refl 45727
law 45730
subst 45729 37805 445 43875 45731
+ 38483 1
+ 5 8
= 45733 45734
spec 22 1 41368
spec 45735 51 45736
subst 45724 45727 45725 45732 45737
subst 45724 45725 45719 45726 45738
= 1448 37805
refl 1462
law 45741
subst 45740 1170 1187 38568 45742
subst 45721 45722 45719 45739 45743
subst 45720 1462 45719 45744 45742
= 45716 37805
= 1862 1
* 1 14672
= 38510 1
+ 52 52
= 38513 1
+ 1 52
= 38516 8
refl 45752
law 45754
subst 45753 52 1 30735 45755
= 38513 30739
refl 45750
law 45758
subst 45757 52 1 30735 45759
subst 45751 45752 1187 45756 45760
spec 41475 51 41476
subst 45749 45750 1187 45761 45762
= 1862 59
refl 38160
law 45765
subst 45764 371 14672 14938 45766
subst 45747 45748 1187 45763 45767
refl 45715
law 45769
subst 45746 38160 1187 45768 45770
subst 45717 45722 45719 45739 45771
subst 45717 45719 1462 45745 45772
subst 45717 1462 5 45718 45773
+ 38308 51
= 59 45775
imp 45776 89
all 45777
imp 45778 89
imp 45779 1497
all 45780
+ 38654 51
= 59 45782
imp 45783 89
all 45784
imp 45785 89
imp 45786 1116
all 45787
imp 45786 441
imp 474 45789
all 45790
imp 45788 45791
spec 1474 45715 4256
spec 45792 371 45793
spec 1483 1 4256
spec 1482 371 45795
mp 45781 45794 45796
subst 1490 45715 5 45774 45797
mp 45714 4256 45798
intro 45799
gen 45800
mp 1465 4256 45801
intro 45802
dne 45803
intro 45804
mp 1492 45712 45805
intro 45806
gen 45807
mp 1496 45667 45808
intro 45809
= 70 946
imp 45811 89
all 45812
imp 45813 89
+ 946 5
= 70 45815
imp 45816 89
all 45817
imp 45818 89
imp 45819 460
imp 45814 45820
spec 793 1 4256
spec 792 69 45822
spec 45821 51 45823
= 1 914
refl 69
law 45826
subst 45825 69 30076 30088 45827
spec 45488 17 45490
mp 474 45829 4256
subst 460 30076 69 45828 45830
mp 1149 45824 45831
mp 1480 45832 4256
mp 482 38134 45833
intro 45834
intro 45835
gen 45836
gen 45837
gen 45838
mp 1484 45810 45839
intro 45840
imp 755 1143
spec 45842 1 4256
mp 751 45843 4256
mp 474 45844 4256
intro 45845
intro 45846
gen 45847
intro 45848
gen 45849
gen 45850
mp 1475 45841 45851
intro 45852
imp 1159 206
+ 1447 1
= 45855 17
imp 45856 89
imp 1169 45857
imp 45858 89
imp 45859 89
all 45860
imp 45861 89
imp 1165 45862
imp 45863 89
imp 45854 45864
imp 45865 89
imp 45866 89
all 45867
spec 940 1 4256
spec 939 371 45869
imp 1159 722
= 1171 127
imp 45872 89
all 45873
imp 45874 89
imp 45875 89
imp 1169 45876
imp 45877 89
imp 1165 45878
imp 45879 89
imp 45871 45880
imp 45881 89
imp 45882 89
all 45883
imp 1422 89
all 45885
imp 45886 89
spec 743 5 4256
spec 45887 371 45888
= 127 1462
imp 45890 89
all 45891
imp 45892 89
= 17 1448
spec 45891 5 4256
+ 2911 51
= 1 45896
= 45896 1
imp 1159 721
+ 2911 1
= 45900 127
imp 45901 89
imp 1169 45902
imp 45903 89
imp 45904 89
all 45905
imp 45906 89
imp 1165 45907
imp 45908 89
imp 45899 45909
imp 45910 89
imp 1159 696
+ 2899 1
= 45913 142
imp 45914 89
imp 1169 45915
imp 45916 89
imp 45917 89
all 45918
imp 45919 89
imp 1165 45920
imp 45921 89
imp 45912 45922
imp 45923 89
imp 1159 697
= 1171 142
imp 45926 89
all 45927
imp 45928 89
imp 45929 89
imp 1169 45930
imp 45931 89
imp 1165 45932
imp 45933 89
imp 45925 45934
imp 45935 89
imp 45936 45901
imp 45924 45937
= 45900 255
imp 45939 89
imp 1169 45940
imp 45941 89
imp 45942 89
all 45943
imp 45944 89
imp 1165 45945
imp 45946 89
imp 45899 45947
imp 45948 89
imp 1159 12782
= 1171 255
imp 45951 89
all 45952
imp 45953 89
imp 45954 89
imp 1169 45955
imp 45956 89
imp 1165 45957
imp 45958 89
imp 45950 45959
imp 45960 89
= 45855 142
imp 45961 45962
imp 45949 45963
all 45964
= 915 392
imp 45966 89
imp 913 45967
imp 45968 89
imp 45969 89
all 45970
imp 45971 89
imp 702 45972
imp 45973 89
imp 909 45974
imp 45975 89
imp 696 36451
= 704 392
imp 45978 89
all 45979
imp 45980 89
imp 45981 89
imp 681 45982
imp 45983 89
imp 702 45984
imp 45985 89
imp 45977 45986
imp 45987 89
= 682 255
imp 45988 45989
imp 45976 45990
all 45991
all 45992
spec 985 17 4256
spec 45993 371 45994
spec 45965 5 45995
spec 45938 1 45996
mp 45911 45997 4256
mp 45882 45998 4256
= 45896 45900
imp 45936 441
= 127 1187
imp 46002 89
all 46003
imp 46004 89
imp 46005 89
all 46001
imp 46006 46007
imp 46007 46006
imp 46009 89
imp 46008 46010
spec 1445 17 4256
mp 46008 4256 4256
intro 46013
intro 46014
mp 46011 46012 46015
intro 46016
dne 46017
mp 46006 46018 4256
spec 46001 1 46019
mp 45882 46020 4256
subst 1160 1 51 46021 6243
refl 1448
law 46023
subst 46000 51 1 46022 46024
subst 45898 45855 17 45999 46025
subst 45897 1448 17 46026 46024
mp 45894 45895 46027
intro 46028
mp 45893 4256 46029
intro 46030
gen 46031
mp 45884 45889 46032
intro 46033
dne 46034
mp 38325 4256 46035
intro 46036
gen 46037
mp 45868 45870 46038
intro 46039
dne 46040
intro 46041
mp 1467 4256 46042
spec 1460 1 4256
subst 1438 1462 5 45718 46044
mp 38232 4256 46045
intro 46046
gen 46047
mp 1465 4256 46048
intro 46049
dne 46050
intro 46051
mp 1468 46043 46052
intro 46053
gen 46054
mp 1472 45853 46055
intro 46056
spec 1454 1 4256
imp 1459 1453
imp 1453 1459
imp 46060 89
imp 46059 46061
spec 1200 1462 4256
mp 46059 4256 4256
intro 46064
intro 46065
mp 46062 46063 46066
intro 46067
dne 46068
mp 1459 46069 4256
mp 1453 46058 46070
intro 46071
gen 46072
mp 1461 46057 46073
intro 46074
= 1170 45896
imp 46076 89
spec 1451 5 4256
spec 46077 1 46078
mp 1449 46079 4256
mp 89 4256 46080
intro 46081
gen 46082
mp 1451 4256 46083
intro 46084
dne 46085
intro 46086
gen 46087
mp 1455 46075 46088
intro 46089
s 45896
+ 46091 1
= 46092 45896
imp 46093 89
all 46094
imp 46095 89
spec 196 1448 4256
+ 45896 1
= 46098 45896
imp 46099 89
all 46100
imp 46101 89
+ 2899 51
s 46103
+ 46104 1
= 46105 46103
imp 46106 89
all 46107
imp 46108 89
+ 46103 1
= 46110 5
imp 46111 89
all 46112
imp 46113 89
= 46105 5
imp 46115 89
all 46116
imp 46117 89
imp 46114 46118
imp 46109 46119
+ 2068 51
s 46121
+ 46122 1
= 46123 17
imp 46124 89
all 46125
imp 46126 89
= 46123 5
imp 46128 89
all 46129
imp 46130 89
imp 123 46131
imp 46127 46132
all 46133
s 1448
spec 140 46135 4256
spec 46134 1448 46136
spec 46120 1448 46137
* 371 183
+ 46139 1
= 46140 45896
imp 46141 89
all 46142
imp 46143 89
= 46092 46139
imp 46145 89
all 46146
imp 46147 89
* 371 276
= 46105 46149
imp 46150 89
all 46151
imp 46152 89
+ 46149 1
= 46154 5
imp 46155 89
all 46156
imp 46157 89
imp 46158 46118
imp 46153 46159
* 371 6
spec 46134 46161 46136
spec 46160 1448 46162
= 46135 46161
= 46091 1
imp 46165 46118
spec 125 46135 4256
spec 46166 46161 46167
+ 51 38483
+ 51 46169
= 1 46139
= 46139 1
* 14672 11248
* 14672 6568
= 46174 1
+ 11248 11248
+ 6568 6568
= 46177 1
+ 5 11248
+ 51 46179
+ 17 6568
+ 51 46181
= 46182 445
+ 17 445
= 46184 43841
spec 41643 51 41644
spec 46185 5 46186
refl 46180
law 46188
subst 46183 46179 46169 46187 46189
spec 43842 11248 43843
subst 46178 46180 46170 46190 46191
+ 45012 45012
* 51 6568
+ 46194 46194
= 46195 1
+ 11248 45012
+ 6568 46194
= 46198 43840
= 46194 1
+ 37593 14680
= 46201 1
+ 51 14680
= 46203 445
refl 45038
law 46205
subst 46204 373 5 38492 46206
= 46201 38496
refl 45035
law 46209
subst 46208 37593 51 37782 46210
subst 46202 45038 11248 46207 46211
spec 43437 5 43438
subst 46200 45035 11248 46212 46213
refl 46197
law 46215
subst 46199 45012 11248 46214 46216
+ 1 46194
= 46195 46218
refl 46193
law 46220
subst 46219 45012 11248 46214 46221
subst 46196 46197 46176 46217 46222
spec 14735 11248 14741
subst 46175 46193 46176 46223 46224
subst 46175 46176 46170 46192 46225
* 14672 6
* 14672 183
= 46228 14733
refl 46227
law 46230
subst 46229 6 11248 43863 46231
* 1 183
= 46139 46233
refl 46161
law 46235
subst 46234 371 14672 14938 46236
subst 46172 46227 46173 46232 46237
subst 46172 46173 46170 46226 46238
subst 46171 46161 46170 46239 46236
+ 46169 51
+ 51 14178
+ 46242 51
= 46243 1
+ 51 45723
+ 14178 51
+ 51 46246
= 46247 445
= 46246 1
+ 17 6597
= 46250 25
refl 45728
law 46252
subst 46251 43848 11248 43849 46253
+ 14178 1
+ 17 25
= 46255 46256
spec 41332 5 41333
spec 46257 51 46258
subst 46249 45728 46179 46254 46259
subst 46249 46179 46169 46187 46260
refl 46245
law 46262
subst 46248 45723 46169 46261 46263
+ 46242 1
+ 51 46255
= 46265 46266
spec 11252 38483 11253
spec 46267 51 46268
subst 46244 46245 46170 46264 46269
s 46169
= 1 46243
+ 46169 0
s 46273
+ 46242 0
s 46275
= 46276 208
add0 46169
law 46278
refl 46274
law 46280
subst 46277 46273 46169 46279 46281
addS 46169 0
law 46283
subst 46244 46274 46271 46282 46284
refl 46241
law 46286
subst 46272 46241 46271 46285 46287
= 46091 208
= 45896 37805
subst 46290 1447 38483 38508 46024
subst 45898 45723 46169 46261 46291
refl 46135
law 46293
subst 46289 1448 46169 46292 46294
subst 46165 46271 46241 46288 46295
subst 46165 46241 46170 46270 46296
subst 46165 46170 46161 46240 46297
mp 46164 46168 46298
mp 46148 46163 46299
= 45855 45896
imp 46301 89
all 46302
imp 46303 89
= 46140 1447
imp 46305 89
all 46306
imp 46307 89
= 46154 2911
imp 46309 89
all 46310
imp 46311 89
= 45900 5
imp 46313 89
all 46314
imp 46315 89
imp 46316 46158
imp 46312 46317
* 371 253
+ 46319 1
= 46320 17
imp 46321 89
all 46322
imp 46323 89
= 46320 5
imp 46325 89
all 46326
imp 46327 89
imp 123 46328
imp 46324 46329
all 46330
spec 140 46161 4256
spec 46331 1170 46332
spec 46318 1448 46333
= 46154 1447
imp 46335 89
all 46336
imp 46337 89
imp 5213 46338
imp 45679 46339
= 45900 1447
imp 46341 89
all 46342
imp 46343 89
imp 123 46344
imp 45679 46345
all 46346
= 45900 163
imp 46348 89
all 46349
imp 46350 89
imp 123 46351
imp 3871 46352
all 46353
all 46354
spec 172 371 4256
spec 46355 371 46356
spec 46347 6 46357
spec 46340 1 46358
spec 107 371 4256
mp 45679 46359 46360
mp 201 46361 38031
mp 46308 46334 46362
imp 38547 46316
spec 125 1170 4256
spec 46364 1448 46365
mp 1449 46366 4256
mp 46304 46363 46367
mp 46144 46300 46368
mp 46096 46138 46369
spec 107 1448 4256
mp 46102 46370 46371
mp 46096 46097 46372
mp 89 4256 46373
intro 46374
s 2911
+ 46376 1
= 46377 2911
imp 46378 89
all 46379
imp 46380 89
spec 196 1447 4256
= 45900 2911
imp 46383 89
all 46384
imp 46385 89
s 2899
+ 46387 1
= 46388 2899
imp 46389 89
all 46390
imp 46391 89
= 45913 5
imp 46393 89
all 46394
imp 46395 89
= 46388 5
imp 46397 89
all 46398
imp 46399 89
imp 46396 46400
imp 46392 46401
s 2068
+ 46403 1
= 46404 17
imp 46405 89
all 46406
imp 46407 89
= 46404 5
imp 46409 89
all 46410
imp 46411 89
imp 123 46412
imp 46408 46413
all 46414
s 1447
spec 140 46416 4256
spec 46415 1447 46417
spec 46402 1447 46418
= 45855 2911
imp 46420 89
all 46421
imp 46422 89
= 46377 1447
imp 46424 89
all 46425
imp 46426 89
= 46388 2911
imp 46428 89
all 46429
imp 46430 89
imp 46316 46400
imp 46431 46432
spec 46415 1170 46417
spec 46433 1447 46434
= 46416 1170
= 46376 1
imp 46437 46400
spec 125 46416 4256
spec 46438 1170 46439
subst 38546 1170 1448 4256 38566
subst 45897 1448 46169 46292 46024
s 38483
= 1 46246
+ 38483 0
s 46445
+ 14178 0
s 46447
= 46448 208
add0 38483
law 46450
refl 46446
law 46452
subst 46449 46445 38483 46451 46453
addS 38483 0
law 46455
subst 46249 46446 46443 46454 46456
refl 45723
law 46458
subst 46444 45723 46443 46457 46459
= 46376 208
refl 46416
law 46462
subst 46461 1447 38483 38508 46463
subst 46437 46443 45723 46460 46464
subst 46437 45723 46169 46261 46465
subst 46437 46169 1448 46442 46466
subst 46437 1448 1170 46441 46467
mp 46436 46440 46468
mp 46427 46435 46469
spec 46347 1 46357
spec 46346 5 46471
mp 45679 46472 46360
mp 219 46473 4256
mp 46423 46470 46474
mp 46381 46419 46475
spec 107 1447 4256
mp 46386 46476 46477
mp 46381 46382 46478
mp 89 4256 46479
intro 46480
mp 37972 46375 46481
intro 46482
dne 46483
intro 46484
gen 46485
gen 46486
mp 1452 46090 46487
intro 46488
imp 45882 1183
spec 1185 5 4256
spec 46490 1 46491
mp 1182 46492 4256
= 1170 17
imp 46494 89
all 46495
imp 46496 89
imp 38231 46497
imp 46497 38231
imp 46499 89
imp 46498 46500
spec 1200 5 4256
mp 46499 4256 4256
intro 46503
intro 46504
mp 46501 46502 46505
intro 46506
dne 46507
imp 206 46497
imp 46497 206
imp 46510 89
imp 46509 46511
= 1170 127
imp 46513 89
all 46514
imp 46515 89
imp 206 46516
imp 46516 206
imp 46518 89
imp 46517 46519
imp 46520 89
imp 45882 46521
imp 4782 89
imp 206 46523
imp 46523 206
imp 46525 89
imp 46524 46526
imp 46527 89
imp 1422 46528
all 46529
spec 1400 5 4256
spec 46530 371 46531
spec 46522 1 46532
mp 1182 46533 4256
mp 46509 4256 4256
intro 46535
intro 46536
mp 46512 46534 46537
intro 46538
dne 46539
mp 206 46540 4256
mp 46497 46508 46541
mp 38231 4256 46542
intro 46543
mp 207 46493 46544
intro 46545
gen 46546
intro 46547
mp 1441 4256 46548
imp 1182 89
all 46550
spec 743 1 4256
spec 742 371 46552
= 0 51
= 445 51
imp 46555 89
all 46556
imp 46557 89
spec 38467 51 38468
spec 520 0 4256
mp 46558 46559 46560
imp 45882 441
spec 46562 1 4256
mp 1182 46563 4256
imp 45882 206
all 46565
imp 38231 46566
imp 46566 38231
imp 46568 89
imp 46567 46569
spec 1436 5 4256
mp 46567 4256 4256
intro 46572
intro 46573
mp 46570 46571 46574
intro 46575
dne 46576
mp 38231 46577 4256
spec 46565 1 46578
mp 1182 46579 4256
subst 1160 1 0 46580 6243
subst 7529 1 51 46564 46581
mp 46554 46561 46582
mp 89 4256 46583
intro 46584
gen 46585
mp 46551 46553 46586
intro 46587
dne 46588
intro 46589
intro 46590
mp 1442 46549 46591
intro 46592
gen 46593
mp 1446 46489 46594
intro 46595
+ 0 1170
= 37254 46597
imp 46598 89
all 46599
imp 46600 89
imp 46601 89
all 46602
imp 46603 89
+ 127 69
+ 0 70
= 46605 46606
imp 46607 89
all 46608
imp 46609 89
imp 46610 89
all 46611
imp 46612 89
imp 739 206
all 46614
imp 449 46615
imp 46613 46616
spec 1428 1 4256
spec 1427 0 46618
spec 46617 371 46619
imp 1195 46604
spec 880 371 4256
spec 46621 1 46622
mp 1195 46623 45705
mp 46604 46620 46624
= 14672 371
spec 1163 51 4256
mp 46626 46627 45686
intro 46628
mp 1165 46625 46629
intro 46630
mp 1432 4256 46631
mp 1197 4256 4256
intro 46633
intro 46634
mp 1199 45698 46635
intro 46636
dne 46637
imp 46604 1195
spec 810 371 4256
spec 46639 1 46640
+ 127 1447
= 46642 46597
imp 46643 89
all 46644
imp 46645 89
imp 46646 89
all 46647
imp 46648 89
+ 142 1447
+ 17 1170
= 46650 46651
imp 46652 89
all 46653
imp 46654 89
imp 46655 89
all 46656
imp 46657 89
spec 46565 1 4256
mp 1182 46659 4256
+ 127 1170
= 37254 46661
imp 46662 89
all 46663
imp 46664 89
imp 46665 89
all 46666
imp 46667 89
= 46642 46651
imp 46669 89
all 46670
imp 46671 89
imp 46672 89
all 46673
imp 46674 89
imp 46675 46668
all 46676
spec 867 371 4256
spec 46677 1 46678
spec 46676 5 46679
+ 142 1170
= 37254 46681
imp 46682 89
all 46683
imp 46684 89
imp 46685 89
all 46686
imp 46687 89
imp 45882 46688
+ 255 703
= 800 46690
imp 46691 89
all 46692
imp 46693 89
imp 46694 89
all 46695
imp 46696 89
imp 1422 46697
all 46698
spec 997 5 4256
spec 46699 371 46700
spec 46689 1 46701
mp 1182 46702 4256
mp 46668 46680 46703
subst 46658 1 0 46660 46704
mp 46649 4256 46705
intro 46706
gen 46707
mp 46551 46553 46708
intro 46709
dne 46710
mp 46604 46641 46711
mp 1195 46638 46712
intro 46713
mp 1433 46632 46714
intro 46715
gen 46716
mp 1437 46596 46717
intro 46718
imp 913 119
imp 1009 46720
imp 831 46721
all 46722
spec 1268 5 4256
spec 46723 1 46724
spec 1266 17 46725
+ 255 163
= 46727 987
imp 46728 89
all 46729
imp 46730 89
imp 46731 89
all 46732
imp 46733 89
+ 392 847
= 846 46735
imp 46736 89
all 46737
imp 46738 89
imp 46739 89
all 46740
imp 46741 89
+ 392 845
= 46743 848
imp 46744 89
all 46745
imp 46746 89
imp 46747 89
all 46748
imp 46749 89
imp 46750 855
imp 46742 46751
= 29923 2389
imp 46753 89
all 46754
imp 46755 89
imp 46756 89
all 46757
imp 46758 89
= 29923 2398
imp 46760 89
all 46761
imp 46762 89
imp 46763 89
all 46764
imp 46765 89
imp 3076 46766
imp 46759 46767
all 46768
all 46769
spec 843 5 4256
spec 46770 1 46771
spec 841 127 46772
spec 46752 17 46773
imp 696 12782
= 704 255
imp 46776 89
all 46777
imp 46778 89
imp 46779 89
imp 681 46780
imp 46781 89
imp 702 46782
imp 46783 89
imp 46775 46784
imp 46785 89
= 856 46735
imp 46787 89
all 46788
imp 46789 89
imp 46790 89
all 46791
imp 46792 89
imp 46786 46793
imp 721 36451
= 728 392
imp 46796 89
all 46797
imp 46798 89
imp 46799 89
imp 249 46800
imp 46801 89
imp 727 46802
imp 46803 89
imp 46795 46804
imp 46805 89
+ 550 703
= 800 46807
imp 46808 89
all 46809
imp 46810 89
imp 46811 89
all 46812
imp 46813 89
imp 46806 46814
all 46815
spec 997 127 4256
spec 46816 5 46817
spec 46794 1 46818
mp 1422 46819 4256
mp 46697 46774 46820
mp 46734 46821 4256
mp 994 46726 46822
mp 1419 4256 4256
intro 46824
intro 46825
mp 1421 4256 46826
intro 46827
dne 46828
imp 37987 449
imp 40978 46830
spec 7610 183 7611
spec 46831 5 46832
imp 112 520
spec 190 0 4256
spec 46834 17 46835
mp 22096 46836 22098
mp 40974 46833 46837
mp 5209 46838 4256
mp 727 46829 46839
mp 249 4256 4256
intro 46841
intro 46842
mp 1417 46840 46843
intro 46844
dne 46845
mp 249 46823 46846
mp 5209 46847 4256
intro 46848
gen 46849
intro 46850
intro 46851
gen 46852
gen 46853
gen 46854
mp 1429 46719 46855
intro 46856
+ 142 163
= 46858 801
imp 46859 89
all 46860
imp 46861 89
imp 46862 89
all 46863
imp 46864 89
+ 0 847
= 856 46866
imp 46867 89
all 46868
imp 46869 89
imp 46870 89
all 46871
imp 46872 89
imp 46873 789
spec 810 5 4256
spec 46874 17 46875
+ 255 845
= 46877 848
imp 46878 89
all 46879
imp 46880 89
imp 46881 89
all 46882
imp 46883 89
= 30699 815
imp 46885 89
all 46886
imp 46887 89
imp 46888 89
all 46889
imp 46890 89
imp 831 46891
all 46892
spec 867 5 4256
spec 46893 1 46894
spec 865 17 46895
+ 255 847
= 856 46897
imp 46898 89
all 46899
imp 46900 89
imp 46901 89
all 46902
imp 46903 89
imp 715 46904
imp 721 12782
= 728 255
imp 46907 89
all 46908
imp 46909 89
imp 46910 89
imp 249 46911
imp 46912 89
imp 727 46913
imp 46914 89
imp 46906 46915
imp 46916 89
+ 392 703
= 800 46918
imp 46919 89
all 46920
imp 46921 89
imp 46922 89
all 46923
imp 46924 89
imp 46917 46925
all 46926
spec 997 17 4256
spec 46927 5 46928
spec 46905 1 46929
mp 739 46930 4256
mp 994 46896 46931
subst 46884 1 0 4256 46932
mp 46865 46876 46933
intro 46934
mp 1393 4256 46935
imp 696 206
= 704 0
imp 46938 89
all 46939
imp 46940 89
imp 46941 89
imp 681 46942
imp 46943 89
imp 702 46944
imp 46945 89
imp 46937 46946
imp 46947 89
imp 46948 89
all 46949
imp 1385 89
all 46951
imp 46952 89
spec 743 0 4256
spec 46953 5 46954
imp 999 206
= 37161 0
imp 46957 89
all 46958
imp 46959 89
imp 46960 89
imp 913 46961
imp 46962 89
imp 1005 46963
imp 46964 89
imp 46956 46965
imp 46966 89
imp 46967 206
spec 1387 17 4256
spec 46968 1 46969
mp 46948 46970 4256
= 46877 46866
imp 46972 89
all 46973
imp 46974 89
imp 46975 89
all 46976
imp 46977 89
imp 46978 119
imp 119 46978
imp 46980 89
imp 46979 46981
imp 999 9589
+ 847 127
= 46984 255
imp 46985 89
all 46986
imp 46987 89
imp 46988 89
imp 39676 46989
imp 46990 89
imp 1005 46991
imp 46992 89
imp 46983 46993
imp 46994 89
+ 392 812
+ 0 814
= 46996 46997
imp 46998 89
all 46999
imp 47000 89
imp 47001 89
all 47002
imp 47003 89
imp 47004 962
imp 962 47004
imp 47006 89
imp 47005 47007
imp 47008 89
imp 46967 47009
imp 46995 47010
imp 1297 40502
= 1308 392
imp 47013 89
all 47014
imp 47015 89
imp 47016 89
imp 1307 47017
imp 47018 89
imp 1303 47019
imp 47020 89
imp 47012 47021
imp 47022 89
imp 1297 206
= 1321 0
imp 47025 89
all 47026
imp 47027 89
imp 47028 89
imp 955 47029
imp 47030 89
imp 1303 47031
imp 47032 89
imp 47024 47033
imp 47034 89
+ 550 1333
+ 0 1335
= 47036 47037
imp 47038 89
all 47039
imp 47040 89
imp 47041 89
all 47042
imp 47043 89
imp 47044 119
imp 119 47044
imp 47046 89
imp 47045 47047
imp 47048 89
imp 47035 47049
imp 47023 47050
all 47051
= 5 392
imp 37364 47053
+ 1335 17
= 47055 550
imp 47056 89
all 47057
imp 47058 89
imp 47059 89
imp 1746 47060
imp 47061 89
imp 9035 47062
imp 47063 89
imp 47054 47064
imp 47065 89
imp 37364 722
= 37367 127
imp 47068 89
all 47069
imp 47070 89
imp 47071 89
imp 2537 47072
imp 47073 89
imp 9035 47074
imp 47075 89
imp 47067 47076
imp 47077 89
+ 602 2541
= 47079 2914
imp 47080 89
all 47081
imp 47082 89
imp 47083 89
all 47084
imp 47085 89
imp 47086 119
imp 119 47086
imp 47088 89
imp 47087 47089
imp 47090 89
imp 47078 47091
imp 47066 47092
all 47093
all 47094
= 392 0
imp 47096 1298
+ 2543 17
= 47098 142
imp 47099 89
all 47100
imp 47101 89
imp 47102 89
imp 601 47103
imp 47104 89
imp 43001 47105
imp 47106 89
imp 47097 47107
imp 47108 89
imp 47096 722
+ 2543 5
= 47111 127
imp 47112 89
all 47113
imp 47114 89
imp 47115 89
imp 2956 47116
imp 47117 89
imp 43001 47118
imp 47119 89
imp 47110 47120
imp 47121 89
= 21023 2977
imp 47123 89
all 47124
imp 47125 89
imp 47126 89
all 47127
imp 47128 89
imp 47129 119
imp 119 47129
imp 47131 89
imp 47130 47132
imp 47133 89
imp 47122 47134
imp 47109 47135
all 47136
all 47137
all 47138
spec 1354 17 4256
spec 47139 127 47140
spec 47095 0 47141
spec 47052 5 47142
spec 47011 1 47143
mp 1368 47144 4256
mp 46948 47145 4256
mp 46979 4256 4256
intro 47147
intro 47148
mp 46982 47146 47149
intro 47150
dne 47151
= 847 5
imp 47153 89
all 47154
imp 47155 89
= 30699 46997
imp 47157 89
all 47158
imp 47159 89
imp 47160 89
all 47161
imp 47162 89
imp 47156 47163
spec 880 17 4256
spec 47164 127 47165
mp 1076 47166 4256
mp 46978 47152 47167
subst 962 1 0 46971 47168
mp 721 4256 47169
intro 47170
gen 47171
mp 46950 46955 47172
intro 47173
dne 47174
intro 47175
mp 1394 46936 47176
intro 47177
intro 47178
gen 47179
gen 47180
gen 47181
mp 1401 46857 47182
intro 47183
= 0 0
imp 721 47185
+ 70 0
= 47187 0
imp 47188 89
all 47189
imp 47190 89
imp 47191 89
imp 727 47192
imp 47193 89
imp 727 47194
imp 47195 89
imp 47186 47196
imp 47197 89
= 1357 0
imp 47199 89
all 47200
imp 47201 89
imp 47202 89
imp 1263 47203
imp 47204 89
imp 702 47205
imp 47206 89
imp 909 47207
imp 47208 89
imp 46948 119
imp 47209 47210
imp 999 721
= 1010 0
imp 47213 89
all 47214
imp 47215 89
imp 47216 89
imp 1009 47217
imp 47218 89
imp 1005 47219
imp 47220 89
imp 47212 47221
imp 47222 89
imp 46967 119
imp 47223 47224
all 47225
all 47211
all 47227
spec 1373 0 4256
spec 47228 5 47229
spec 47226 1 47230
spec 47211 0 47231
mp 1385 47232 4256
intro 7538
mp 47186 4256 47234
+ 19610 0
= 47236 0
spec 47189 0 4256
+ 3027 0
= 47239 1
= 47239 9122
refl 47236
law 47242
subst 47241 19610 0 30742 47243
subst 47240 37835 0 37837 47244
mp 47237 47238 47245
intro 47246
mp 47191 7475 47247
intro 47248
intro 47249
mp 47195 47235 47250
intro 47251
mp 47198 47233 47252
intro 47253
gen 47254
gen 47255
mp 1388 47184 47256
intro 47257
imp 39676 1359
imp 47259 89
= 1010 255
imp 47261 89
all 47262
imp 47263 89
imp 47264 89
imp 1009 47265
imp 47266 89
imp 945 47262
imp 47268 89
imp 7165 89
imp 119 47270
+ 845 127
= 47272 255
imp 47273 89
imp 39680 47274
imp 47275 89
= 1973 392
imp 47277 89
all 47278
imp 47279 89
+ 29781 142
= 47281 392
imp 47282 89
imp 47280 47283
imp 47284 89
+ 812 1
= 47286 392
imp 47287 89
imp 2537 47288
imp 47289 89
imp 37 23100
imp 47291 89
imp 47290 47292
imp 47285 47293
+ 5574 255
= 47295 550
imp 47296 89
imp 3718 47297
imp 47298 89
+ 1333 1
= 47300 550
imp 47301 89
imp 2956 47302
imp 47303 89
imp 961 23233
imp 47305 89
imp 47304 47306
imp 47299 47307
all 47308
+ 3371 17
= 47310 602
imp 47311 89
imp 21979 47312
imp 47313 89
+ 2541 1
= 47315 602
imp 47316 89
imp 12929 47317
imp 47318 89
imp 47319 9747
imp 47314 47320
all 47321
all 47322
+ 5854 17
= 47324 1785
imp 47325 89
imp 22368 47326
imp 47327 89
+ 2963 1
= 47329 1785
imp 47330 89
imp 12945 47331
imp 47332 89
imp 47333 965
imp 47328 47334
all 47335
all 47336
all 47337
= 947 1974
imp 47339 89
imp 945 47340
imp 47341 89
= 956 1974
imp 47343 89
imp 955 47344
imp 47345 89
imp 47346 965
imp 47342 47347
all 47348
all 47349
all 47350
all 47351
spec 972 255 4256
spec 47352 142 47353
spec 47338 5 47354
spec 47323 127 47355
spec 47309 1 47356
spec 47294 17 47357
mp 47276 47358 4256
mp 47269 47359 4256
mp 7165 4256 4256
intro 47361
intro 47362
mp 47271 47360 47363
intro 47364
dne 47365
intro 47366
mp 945 4256 4256
mp 47261 47368 4256
intro 47369
mp 47269 47367 47370
mp 7165 4256 47371
intro 47372
gen 47373
mp 47263 4256 47374
intro 47375
dne 47376
intro 47377
mp 47264 4256 4256
intro 47379
intro 47380
mp 47266 4256 47381
intro 47382
dne 47383
mp 47264 47378 47384
intro 47385
mp 1009 4256 4256
intro 47387
intro 47388
mp 47266 4256 47389
intro 47390
dne 47391
mp 1009 47386 47392
intro 47393
= 5 142
imp 999 47395
imp 1005 47267
imp 47397 89
imp 47396 47398
mp 47397 4256 4256
intro 47400
intro 47401
mp 47399 4256 47402
intro 47403
dne 47404
= 0 127
imp 47406 89
= 2 142
imp 47408 89
all 47409
imp 47410 89
spec 7532 127 7533
spec 112 127 4256
mp 47411 47412 47413
subst 206 0 127 4256 7538
mp 999 4256 47415
intro 47416
mp 47407 47414 47417
mp 1005 47405 47418
mp 47267 47394 47419
intro 47420
mp 39676 4256 4256
mp 1358 47422 4256
intro 47423
mp 47260 47421 47424
mp 37 4256 47425
intro 47426
gen 47427
mp 1360 4256 47428
intro 47429
dne 47430
intro 47431
mp 1361 4256 4256
intro 47433
intro 47434
mp 1363 4256 47435
intro 47436
dne 47437
mp 1361 47432 47438
intro 47439
mp 1263 4256 4256
intro 47441
intro 47442
mp 1363 4256 47443
intro 47444
dne 47445
mp 1263 47440 47446
intro 47447
mp 1365 4256 4256
intro 47449
intro 47450
mp 1367 4256 47451
intro 47452
dne 47453
mp 702 47454 22103
mp 1364 47448 47455
mp 119 4256 47456
intro 47457
mp 698 4256 4256
intro 47459
intro 47460
mp 714 4256 47461
intro 47462
dne 47463
mp 696 47464 4256
subst 1160 1 127 47465 6243
mp 1356 4256 4256
intro 47467
intro 47468
mp 1367 4256 47469
intro 47470
dne 47471
mp 696 47472 4256
subst 962 127 1 47466 47473
mp 119 4256 47474
intro 47475
mp 1063 47458 47476
intro 47477
dne 47478
intro 47479
intro 47480
gen 47481
gen 47482
gen 47483
gen 47484
mp 1374 47258 47485
intro 47486
imp 2537 962
imp 2895 47488
imp 37341 47489
imp 2956 119
imp 601 47491
imp 29745 47492
all 47493
spec 1268 142 4256
spec 47494 5 47495
spec 47490 1 47496
= 1334 2398
imp 47498 89
all 47499
imp 47500 89
imp 47501 89
all 47502
imp 47503 89
+ 255 1335
= 3069 47505
imp 47506 89
all 47507
imp 47508 89
imp 47509 89
all 47510
imp 47511 89
+ 392 2543
= 29827 47513
imp 47514 89
all 47515
imp 47516 89
imp 47517 89
all 47518
imp 47519 89
= 29771 2553
imp 47521 89
all 47522
imp 47523 89
imp 47524 89
all 47525
imp 47526 89
imp 47527 37341
imp 47520 47528
= 21023 2996
imp 47530 89
all 47531
imp 47532 89
imp 47533 89
all 47534
imp 47535 89
imp 29745 47536
imp 21030 47537
all 47538
spec 29766 5 29767
spec 47539 127 47540
spec 47529 1 47541
imp 37364 12782
= 37367 255
imp 47544 89
all 47545
imp 47546 89
imp 47547 89
imp 2537 47548
imp 47549 89
imp 9035 47550
imp 47551 89
imp 47543 47552
imp 47553 89
= 37342 47513
imp 47555 89
all 47556
imp 47557 89
imp 47558 89
all 47559
imp 47560 89
imp 47554 47561
spec 46816 142 46817
spec 47562 5 47563
mp 1319 47564 4256
mp 47512 47542 47565
+ 255 2541
= 47567 2553
imp 47568 89
all 47569
imp 47570 89
imp 47571 89
all 47572
imp 47573 89
imp 47574 47527
imp 29778 47575
= 12903 2996
imp 47577 89
all 47578
imp 47579 89
imp 47580 89
all 47581
imp 47582 89
imp 29745 47583
imp 29797 47584
all 47585
spec 29766 127 29767
spec 47586 17 47587
spec 47576 1 47588
mp 1343 47589 4256
= 37417 1336
imp 47591 89
all 47592
imp 47593 89
imp 47594 89
all 47595
imp 47596 89
spec 37441 17 37442
imp 37364 697
= 37367 142
imp 47600 89
all 47601
imp 47602 89
imp 47603 89
imp 2537 47604
imp 47605 89
imp 9035 47606
imp 47607 89
imp 47599 47608
imp 47609 89
= 37342 2903
imp 47611 89
all 47612
imp 47613 89
imp 47614 89
all 47615
imp 47616 89
imp 47610 47617
spec 46927 142 46928
spec 47618 1 47619
mp 1332 47620 4256
mp 47597 47598 47621
mp 46766 47590 47622
mp 47504 47566 47623
mp 3076 47497 47624
mp 1316 4256 4256
intro 47626
intro 47627
mp 1318 4256 47628
intro 47629
dne 47630
= 0 142
imp 47632 89
spec 7532 142 7533
mp 37857 47634 37867
subst 206 0 142 4256 7538
mp 1297 4256 47636
intro 47637
mp 47633 47635 47638
mp 1303 47631 47639
mp 1314 47640 37306
intro 47641
dne 47642
mp 1307 47625 47643
mp 1329 4256 4256
intro 47645
intro 47646
mp 1331 4256 47647
intro 47648
dne 47649
mp 1303 47650 47639
mp 1327 47651 37320
intro 47652
dne 47653
mp 955 47644 47654
mp 119 4256 47655
intro 47656
mp 1320 4256 4256
intro 47658
intro 47659
mp 1331 4256 47660
intro 47661
dne 47662
mp 1297 47663 4256
subst 1160 1 17 47664 6243
+ 255 1280
+ 142 48
= 47666 47667
imp 47668 89
all 47669
imp 47670 89
imp 47671 89
all 47672
imp 47673 89
imp 47674 7165
imp 7165 47674
imp 47676 89
imp 47675 47677
+ 392 1280
= 47679 1282
imp 47680 89
all 47681
imp 47682 89
imp 47683 89
all 47684
imp 47685 89
imp 47686 7166
imp 7166 47686
imp 47688 89
imp 47687 47689
imp 47690 89
spec 1295 127 4256
spec 47691 17 47692
mp 47675 4256 4256
intro 47694
intro 47695
mp 47678 47693 47696
intro 47697
dne 47698
+ 392 69
+ 255 70
= 47700 47701
imp 47702 89
all 47703
imp 47704 89
imp 47705 89
all 47706
imp 47707 89
subst 47708 142 0 4256 4256
mp 47674 47699 47709
subst 7166 17 1 47665 47710
mp 1299 4256 4256
intro 47712
intro 47713
mp 1318 4256 47714
intro 47715
dne 47716
mp 1297 47717 4256
subst 962 127 1 47711 47718
mp 119 4256 47719
intro 47720
mp 11290 47657 47721
intro 47722
dne 47723
intro 47724
mp 1344 4256 47725
= 3069 1336
imp 47727 89
all 47728
imp 47729 89
imp 47730 89
all 47731
imp 47732 89
= 1334 2389
imp 47734 89
all 47735
imp 47736 89
imp 47737 89
all 47738
imp 47739 89
= 29771 2914
imp 47741 89
all 47742
imp 47743 89
imp 47744 89
all 47745
imp 47746 89
imp 37341 47527
imp 47747 47748
spec 47586 5 47587
spec 47749 17 47750
spec 37350 127 37361
mp 47512 47752 47565
mp 47740 47751 47753
subst 722 5 1 4256 6488
subst 47617 1 5 47755 47621
mp 47733 47754 47756
intro 47757
mp 1345 47726 47758
intro 47759
intro 47760
intro 47761
gen 47762
gen 47763
gen 47764
gen 47765
gen 47766
mp 1355 47487 47767
intro 47768
* 0 17
+ 142 47770
= 47771 1
= 1281 1
= 1281 128
spec 49 1 4256
refl 1282
law 47776
subst 47774 48 0 47775 47777
subst 47773 6277 17 6281 47778
subst 47772 1282 17 47779 4256
= 1 47771
= 47771 143
spec 49 5 4256
refl 1281
law 47784
subst 47782 1280 0 47783 47785
subst 47772 6278 127 21059 47786
subst 47781 1281 127 47787 47785
subst 7166 1281 17 47780 47788
mp 7165 4256 47789
intro 47790
gen 47791
mp 1285 4256 47792
intro 47793
dne 47794
mp 37 4256 47795
intro 47796
gen 47797
mp 1288 4256 47798
intro 47799
dne 47800
intro 47801
mp 1290 4256 47802
+ 142 1280
= 47804 1282
imp 47805 89
all 47806
imp 47807 89
imp 47808 89
all 47809
imp 47810 89
+ 17 1280
= 47812 1282
imp 47813 89
all 47814
imp 47815 89
imp 47816 89
all 47817
imp 47818 89
spec 1278 0 4256
spec 47819 5 47820
subst 47811 5 1 4256 47821
intro 47822
mp 1291 47803 47823
intro 47824
gen 47825
gen 47826
mp 1296 47769 47827
intro 47828
+ 5 3027
+ 5 70
= 47830 47831
imp 47832 89
all 47833
imp 47834 89
spec 1275 0 4256
+ 1 19610
= 47837 47837
spec 47833 0 4256
refl 47837
law 47840
mp 47838 47839 47841
intro 47842
mp 47835 47836 47843
intro 47844
gen 47845
gen 47846
mp 1279 47829 47847
intro 47848
imp 1517 962
imp 136 47850
spec 229 5 4256
spec 47851 1 47852
+ 5 142
= 416 47854
imp 47855 89
all 47856
imp 47857 89
imp 47858 136
imp 838 47859
+ 5 255
= 184 47861
imp 47862 89
all 47863
imp 47864 89
imp 47865 123
imp 3076 47866
all 47867
spec 1258 17 4256
spec 47868 5 47869
spec 47860 1 47870
mp 855 47871 4256
= 128 1250
imp 47873 89
all 47874
imp 47875 89
imp 1699 5213
imp 39676 47877
spec 40239 17 40240
spec 47878 42 47879
mp 1263 47880 4256
spec 47874 1 4256
spec 6599 1 6600
mp 40787 47882 47883
intro 47884
mp 47876 47881 47885
mp 1254 47872 47886
mp 123 47853 47887
= 7 1204
imp 47889 89
all 47890
imp 47891 89
= 184 47854
imp 47893 89
all 47894
imp 47895 89
imp 47896 123
imp 831 47897
spec 47868 1 47869
spec 47898 5 47899
+ 142 814
= 30699 47901
imp 47902 89
all 47903
imp 47904 89
imp 47905 89
all 47906
imp 47907 89
imp 838 47908
= 37417 2389
imp 47910 89
all 47911
imp 47912 89
imp 47913 89
all 47914
imp 47915 89
imp 3076 47916
all 47917
spec 867 17 4256
spec 47918 5 47919
spec 47909 1 47920
mp 855 47921 4256
mp 864 47900 47922
= 128 1204
imp 47924 89
all 47925
imp 47926 89
spec 43821 41377 43822
mp 681 47928 4256
= 18 41377
spec 47925 5 4256
spec 6599 5 6600
mp 47930 47931 47932
intro 47933
mp 47927 47929 47934
mp 47892 47923 47935
mp 219 47888 47936
intro 47937
intro 47938
intro 47939
gen 47940
gen 47941
gen 47942
mp 1269 47849 47943
intro 47944
+ 1250 1
= 47946 17
imp 47947 89
all 47948
imp 47949 89
= 416 1202
imp 47951 89
all 47952
imp 47953 89
+ 1202 1
= 47955 5
imp 47956 89
all 47957
imp 47958 89
imp 47959 5213
imp 47954 47960
spec 40239 42 40240
spec 47961 5 47962
mp 1254 47963 4256
imp 201 47959
imp 831 47965
+ 18266 1
= 47967 5
imp 47968 89
all 47969
imp 47970 89
imp 201 47971
imp 3076 47972
all 47973
spec 1248 17 4256
spec 47974 1 47975
spec 47966 5 47976
mp 864 47977 47922
imp 1521 681
spec 251 5 4256
spec 47979 1 47980
mp 215 47981 4256
mp 249 47978 47982
mp 47950 47964 47983
mp 40225 40226 47984
intro 47985
dne 47986
intro 47987
intro 47988
gen 47989
gen 47990
gen 47991
mp 1259 47945 47992
intro 47993
= 128 276
imp 47995 89
all 47996
imp 47997 89
imp 5213 136
imp 47998 47999
spec 37996 6 37997
spec 48000 1 48001
spec 117 5 4256
mp 40751 48002 48003
mp 201 48004 4256
= 17280 17
imp 48006 89
all 48007
imp 48008 89
= 174 17
imp 48010 89
all 48011
imp 48012 89
= 17280 150
imp 48014 89
all 48015
imp 48016 89
+ 13857 1
= 48018 148
imp 48019 89
all 48020
imp 48021 89
= 149 5
imp 48023 89
all 48024
imp 48025 89
= 48018 5
imp 48027 89
all 48028
imp 48029 89
imp 48026 48030
imp 48022 48031
= 15429 17
imp 48033 89
all 48034
imp 48035 89
= 15429 5
imp 48037 89
all 48038
imp 48039 89
imp 123 48040
imp 48036 48041
all 48042
spec 140 1204 4256
spec 48043 25 48044
spec 48032 5 48045
= 48018 6651
imp 48047 89
all 48048
imp 48049 89
imp 5203 48050
imp 40970 48051
= 5199 255
imp 48053 89
all 48054
imp 48055 89
= 39713 1627
imp 48057 89
all 48058
imp 48059 89
imp 123 48060
imp 48056 48061
all 48062
= 6587 127
imp 48064 89
all 48065
imp 48066 89
+ 29588 1
= 48068 150
imp 48069 89
all 48070
imp 48071 89
imp 123 48072
imp 48067 48073
all 48074
all 48075
spec 159 17 4256
spec 48076 17 48077
spec 48063 127 48078
spec 48052 1 48079
mp 42968 48080 43031
imp 207 5203
imp 5559 48082
spec 463 127 4256
spec 48083 1 48084
+ 148 814
= 813 48086
imp 48087 89
all 48088
imp 48089 89
imp 48090 89
all 48091
imp 48092 89
imp 48093 47156
imp 47156 48093
imp 48095 89
imp 48094 48096
+ 18409 1335
= 1334 48098
imp 48099 89
all 48100
imp 48101 89
imp 48102 89
all 48103
imp 48104 89
imp 48105 5559
imp 5559 48105
imp 48107 89
imp 48106 48108
imp 48109 89
+ 1223 2543
= 37426 48111
imp 48112 89
all 48113
imp 48114 89
imp 48115 89
all 48116
imp 48117 89
= 1335 5
imp 48119 89
all 48120
imp 48121 89
imp 48118 48122
imp 48122 48118
imp 48124 89
imp 48123 48125
imp 48126 89
all 48127
spec 1238 127 4256
spec 48128 17 48129
spec 48110 1 48130
mp 48094 4256 4256
intro 48132
intro 48133
mp 48097 48131 48134
intro 48135
dne 48136
= 1 150
refl 25
law 48139
subst 48138 25 5 4256 48140
subst 47504 5 25 48141 4256
mp 48093 48137 48142
mp 47156 48085 48143
mp 207 48144 4256
mp 1699 48081 48145
mp 48017 48046 48146
= 150 1
imp 48148 48026
spec 125 25 4256
spec 48149 5 48150
mp 120 48151 4256
mp 48013 48147 48152
intro 48153
imp 37987 31810
spec 204 17 4256
spec 48155 5 48156
mp 5209 48157 4256
= 6278 1
= 6278 128
subst 48160 0 1 9113 6283
subst 48159 25 5 4256 48161
subst 5325 6277 5 48162 6284
mp 37 48158 48163
intro 48164
mp 207 48154 48165
mp 48009 4256 48166
intro 48167
gen 48168
mp 122 48005 48169
intro 48170
dne 48171
intro 48172
intro 48173
gen 48174
gen 48175
gen 48176
mp 1249 47994 48177
intro 48178
imp 47163 47156
spec 810 17 4256
spec 48180 1 48181
+ 1223 845
+ 6278 847
= 48183 48184
imp 48185 89
all 48186
imp 48187 89
imp 48188 89
all 48189
imp 48190 89
+ 1204 812
+ 6277 814
= 48192 48193
imp 48194 89
all 48195
imp 48196 89
imp 48197 89
all 48198
imp 48199 89
= 823 46997
imp 48201 89
all 48202
imp 48203 89
imp 48204 89
all 48205
imp 48206 89
imp 48200 48207
+ 1202 1333
+ 1204 1335
= 48209 48210
imp 48211 89
all 48212
imp 48213 89
imp 48214 89
all 48215
imp 48216 89
imp 48217 46759
all 48218
imp 30454 29834
all 48220
all 48221
spec 1216 17 4256
spec 48222 1 48223
spec 48219 0 48224
spec 48208 5 48225
+ 15840 812
= 48227 824
imp 48228 89
all 48229
imp 48230 89
imp 48231 89
all 48232
imp 48233 89
= 1 6277
refl 30669
law 48236
subst 48235 30669 5 30671 48237
refl 8
law 48239
spec 47909 8 47920
mp 1231 48241 4256
subst 47908 8 8 48240 48242
subst 48234 5 30669 48238 48243
mp 48191 48226 48244
mp 46873 48182 48245
intro 48246
mp 1232 4256 48247
= 48183 857
imp 48249 89
all 48250
imp 48251 89
imp 48252 89
all 48253
imp 48254 89
+ 15840 814
= 30699 48256
imp 48257 89
all 48258
imp 48259 89
imp 48260 89
all 48261
imp 48262 89
imp 48234 48263
spec 47918 8 47919
spec 48264 5 48265
+ 41573 814
= 30699 48267
imp 48268 89
all 48269
imp 48270 89
imp 48271 89
all 48272
imp 48273 89
imp 48207 48200
imp 46759 48217
all 48276
all 30455
all 48278
spec 1221 17 4256
spec 48279 1 48280
spec 48277 0 48281
spec 48275 5 48282
spec 47164 1 47165
mp 789 48284 4256
mp 46873 48283 48285
subst 48274 8 8 48240 48286
subst 48234 30669 5 30671 48287
mp 48255 48266 48288
intro 48289
mp 1233 48248 48290
intro 48291
gen 48292
gen 48293
gen 48294
mp 1239 48179 48295
intro 48296
+ 6624 1333
+ 15800 1335
= 48298 48299
imp 48300 89
all 48301
imp 48302 89
imp 48303 89
all 48304
imp 48305 89
+ 15119 2541
+ 13857 2543
= 48307 48308
imp 48309 89
all 48310
imp 48311 89
imp 48312 89
all 48313
imp 48314 89
= 30618 48299
imp 48316 89
all 48317
imp 48318 89
spec 48313 5 4256
spec 48317 1 4256
= 30618 1
+ 17 813
+ 127 29919
= 48324 1
+ 17 815
+ 127 29923
= 48327 1
= 1 30530
= 30530 1
subst 48330 30511 30508 30529 30534
subst 48329 1205 30508 48331 30533
= 48327 128
refl 48326
law 48334
subst 48333 815 29993 30050 48335
subst 48328 30514 30508 30519 48336
subst 48328 30508 1205 48332 48337
= 48324 128
refl 48323
law 48340
subst 48339 813 815 4256 48341
subst 48325 48326 1205 48338 48342
= 1 48324
subst 48339 813 30064 30118 48341
subst 48325 30602 30574 30607 48345
subst 48344 48323 30574 48346 48341
subst 48322 30599 30574 30617 30622
subst 48322 30574 48323 48347 48348
subst 48322 48323 1205 48343 48349
mp 1206 48321 48350
intro 48351
mp 48319 48320 48352
intro 48353
mp 48315 4256 48354
intro 48355
gen 48356
mp 818 4256 48357
intro 48358
dne 48359
mp 48306 4256 48360
intro 48361
gen 48362
mp 821 4256 48363
intro 48364
dne 48365
intro 48366
gen 48367
gen 48368
gen 48369
gen 48370
mp 1222 48297 48371
intro 48372
= 29919 1336
imp 48374 89
all 48375
imp 48376 89
spec 29776 5 4256
spec 48375 1 4256
= 48323 48326
+ 1 29919
+ 1 29923
= 48381 48382
= 29919 29923
imp 48383 48384
+ 392 5799
+ 1 48386
= 48387 13
= 48386 5
imp 48388 48389
all 48390
spec 46 813 4256
spec 48391 815 48392
spec 48385 17 48393
= 1 48327
subst 48395 48326 30508 48337 48335
subst 48330 30508 48326 48396 48331
subst 48322 1205 48326 48397 4256
= 1 30618
subst 48399 1203 30574 48348 30621
subst 48325 30574 1203 48400 48346
subst 48325 1203 48326 48398 48401
mp 48380 48394 48402
mp 816 48379 48403
intro 48404
mp 48377 48378 48405
intro 48406
mp 29778 4256 48407
intro 48408
gen 48409
mp 1208 4256 48410
intro 48411
dne 48412
mp 1343 4256 48413
intro 48414
gen 48415
mp 1211 4256 48416
intro 48417
dne 48418
intro 48419
gen 48420
gen 48421
gen 48422
gen 48423
mp 1217 48373 48424
intro 48425
spec 46495 1 4256
subst 722 5 1187 4256 6488
subst 38547 1187 5 48428 38568
mp 1192 48427 48429
intro 48430
mp 46497 4256 48431
intro 48432
gen 48433
mp 1190 4256 48434
intro 48435
dne 48436
intro 48437
mp 1196 4256 48438
spec 38229 1 4256
subst 38546 1170 5 4256 38566
subst 962 1170 1187 38568 48441
mp 1188 48440 48442
intro 48443
mp 38231 4256 48444
intro 48445
gen 48446
mp 1194 4256 48447
intro 48448
dne 48449
intro 48450
mp 1197 48439 48451
intro 48452
gen 48453
mp 1201 48426 48454
intro 48455
= 8 51
imp 48457 89
all 48458
imp 48459 89
spec 229 1 4256
spec 228 51 48461
spec 745 51 4951
mp 1179 4256 4256
intro 48464
intro 48465
mp 1181 4256 48466
intro 48467
dne 48468
mp 1165 48469 4401
mp 1169 4256 4256
intro 48471
intro 48472
mp 1177 48470 48473
intro 48474
dne 48475
mp 1169 48463 48476
mp 48460 48462 48477
mp 449 48478 7542
intro 48479
intro 48480
gen 48481
gen 48482
mp 1186 48456 48483
intro 48484
= 59 163
imp 48486 89
all 48487
imp 48488 89
imp 751 482
imp 474 48490
all 48491
imp 48492 89
imp 1122 48493
imp 48494 89
imp 48495 89
imp 97 48496
imp 48497 89
= 55 127
imp 48499 89
all 48500
imp 48501 89
imp 755 482
imp 751 48503
all 48504
imp 48505 89
imp 48502 48506
imp 48507 89
imp 48508 89
imp 1122 48509
imp 48510 89
= 59 161
imp 48512 89
all 48513
imp 48514 89
= 59 946
imp 48516 89
all 48517
imp 48518 89
= 59 19884
imp 48520 89
all 48521
imp 48522 89
imp 48519 48523
imp 48515 48524
imp 48511 48525
= 55 142
imp 48527 89
all 48528
imp 48529 89
imp 885 482
imp 755 48531
all 48532
imp 48533 89
imp 48530 48534
imp 48535 89
imp 48536 89
imp 48502 48537
imp 48538 89
= 59 3039
imp 48540 89
all 48541
imp 48542 89
imp 1099 48543
imp 1104 48544
imp 48539 48545
all 48546
imp 1080 755
imp 885 48548
all 48549
imp 48550 89
imp 1072 48551
imp 48552 89
imp 48553 89
imp 1076 48554
imp 48555 89
imp 1094 1104
imp 1099 48557
imp 48556 48558
all 48559
all 48560
spec 1111 1 4256
spec 1110 5 48562
spec 48561 51 48563
spec 48547 17 48564
spec 48526 1 48565
spec 1133 1 4256
spec 1132 5 48567
mp 1145 48568 4256
mp 48498 48566 48569
= 7312 70
spec 48487 17 4256
= 1 163
refl 70
law 48574
subst 48573 70 7312 29983 48575
mp 48571 48572 48576
intro 48577
mp 48489 48570 48578
mp 1149 48579 4256
subst 460 3039 17 22039 48580
intro 48581
mp 1150 4256 48582
= 70 845
imp 48584 89
all 48585
imp 48586 89
imp 46523 48587
spec 1140 17 45489
spec 48588 5 48589
mp 751 48590 4256
intro 48591
mp 1151 48583 48592
intro 48593
intro 48594
gen 48595
gen 48596
gen 48597
mp 1158 48485 48598
intro 48599
= 847 914
imp 48601 89
all 48602
imp 48603 89
* 127 64
= 48605 69
spec 48602 64 4256
* 142 30076
= 48608 1
* 703 5
* 845 17
= 48611 7312
refl 48610
law 48613
subst 48612 703 17 4256 48614
= 1 48611
spec 6515 5 6521
subst 48616 48610 48605 48617 48614
subst 48609 48610 69 48615 48618
mp 48606 48607 48619
intro 48620
mp 48604 4256 48621
intro 48622
gen 48623
mp 780 4256 48624
intro 48625
dne 48626
intro 48627
gen 48628
gen 48629
gen 48630
mp 1142 48600 48631
intro 48632
spec 97 5 4256
mp 1122 4256 48634
spec 97 1 4256
mp 97 4256 48636
spec 1114 1 4256
spec 1113 51 48638
mp 441 48639 45845
intro 48640
intro 48641
gen 48642
mp 1125 48637 48643
intro 48644
mp 1128 48635 48645
intro 48646
intro 48647
gen 48648
gen 48649
mp 1134 48633 48650
intro 48651
spec 92 5 4256
subst 789 5 1 4256 48653
intro 48654
gen 48655
gen 48656
mp 1115 48652 48657
intro 48658
= 59 7314
imp 48660 89
all 48661
imp 48662 89
= 59 1831
imp 48664 89
all 48665
imp 48666 89
* 142 550
= 59 48668
imp 48669 89
all 48670
imp 48671 89
= 59 29893
imp 48673 89
all 48674
imp 48675 89
imp 48676 474
imp 48672 48677
all 48678
imp 48679 89
imp 48667 48680
imp 48681 89
imp 48682 89
imp 48663 48683
imp 48684 89
imp 48685 89
all 48686
* 255 602
= 59 48688
imp 48689 89
all 48690
imp 48691 89
imp 48692 756
all 48693
imp 48694 89
imp 474 48695
imp 48696 89
imp 48697 89
imp 48672 48698
imp 48699 89
imp 48700 89
all 48701
imp 48702 89
spec 1047 6497 4256
spec 48703 9114 48704
= 70 29884
imp 48706 89
all 48707
imp 48708 89
= 703 1831
imp 48710 89
all 48711
imp 48712 89
= 703 7314
imp 48714 89
all 48715
imp 48716 89
mp 48682 4256 4256
intro 48718
intro 48719
mp 48684 4256 48720
intro 48721
dne 48722
mp 48679 4256 4256
intro 48724
intro 48725
mp 48681 48723 48726
intro 48727
dne 48728
spec 48678 17 48729
= 1090 1090
spec 48715 255 4256
refl 1090
law 48733
mp 48731 48732 48734
intro 48735
mp 48717 48730 48736
= 1095 1095
spec 48711 142 4256
refl 1095
law 48740
mp 48738 48739 48741
intro 48742
mp 48713 48737 48743
= 703 29895
imp 48745 89
all 48746
imp 48747 89
= 70 29895
imp 48749 89
all 48750
imp 48751 89
imp 789 47156
imp 872 48753
= 814 17
imp 48755 89
all 48756
imp 48757 89
imp 460 5559
imp 48758 48759
all 48760
spec 1052 17 4256
spec 48761 5 48762
spec 48754 29884 48763
= 703 29893
imp 48765 89
all 48766
imp 48767 89
= 703 48668
imp 48769 89
all 48770
imp 48771 89
= 59 38783
imp 48773 89
all 48774
imp 48775 89
imp 48776 751
imp 48692 48777
= 70 29893
imp 48779 89
all 48780
imp 48781 89
all 48778
imp 48783 89
imp 48782 48784
= 70 48668
imp 48786 89
all 48787
imp 48788 89
imp 48785 89
imp 48790 89
imp 48789 48791
mp 48790 4256 4256
intro 48793
intro 48794
mp 48792 4256 48795
intro 48796
dne 48797
mp 48783 4256 4256
intro 48799
intro 48800
mp 48785 48798 48801
intro 48802
dne 48803
spec 48778 17 48804
mp 48772 48805 4256
mp 48768 48806 4256
mp 781 48764 48807
= 59 41277
imp 48809 89
all 48810
imp 48811 89
* 29781 1
= 48813 812
imp 48814 89
all 48815
imp 48816 89
imp 460 48817
= 30151 1333
imp 48819 89
all 48820
imp 48821 89
imp 460 48822
all 48823
spec 1061 127 4256
spec 48824 1 48825
spec 48818 142 48826
imp 40360 1080
imp 43005 48828
= 814 392
imp 48830 89
all 48831
imp 48832 89
all 48829
imp 48834 89
imp 48833 48835
= 814 550
imp 48837 89
all 48838
imp 48839 89
imp 48836 89
imp 48841 89
imp 48840 48842
mp 48841 4256 4256
intro 48844
intro 48845
mp 48843 4256 48846
intro 48847
dne 48848
mp 48834 4256 4256
intro 48850
intro 48851
mp 48836 48849 48852
intro 48853
dne 48854
spec 48829 1 48855
= 6513 48668
imp 48857 89
all 48858
imp 48859 89
imp 48817 460
imp 11290 48861
imp 37364 89
imp 48822 460
imp 48863 48864
all 48865
spec 1067 127 4256
spec 48866 1 48867
spec 48862 392 48868
mp 11286 48869 4256
= 1 845
subst 48871 703 5 4256 6048
mp 48789 4256 4256
intro 48873
intro 48874
mp 48792 4256 48875
intro 48876
dne 48877
subst 48692 5 703 48872 48878
mp 48860 48870 48879
mp 40360 48856 48880
= 6513 29893
imp 48882 89
all 48883
imp 48884 89
spec 48862 255 48868
mp 11286 48886 4256
mp 48782 4256 4256
intro 48888
intro 48889
mp 48785 48798 48890
intro 48891
dne 48892
subst 48776 5 703 48872 48893
mp 48885 48887 48894
mp 1080 48881 48895
mp 885 48827 48896
subst 48812 703 5 4256 48897
mp 48752 48808 48898
mp 48748 4256 48899
intro 48900
gen 48901
mp 788 48744 48902
intro 48903
dne 48904
mp 48709 4256 48905
intro 48906
gen 48907
mp 48687 48705 48908
intro 48909
dne 48910
mp 1104 4256 48911
intro 48912
= 1 1100
= 649 0
subst 722 5 0 4256 6488
spec 49 17 4256
subst 48915 0 5 48916 48917
refl 30076
law 48919
subst 48914 30076 0 48918 48920
spec 102 1 4256
subst 460 0 30076 48921 48922
mp 1104 4256 48923
intro 48924
mp 10448 48913 48925
intro 48926
dne 48927
intro 48928
intro 48929
intro 48930
gen 48931
gen 48932
gen 48933
gen 48934
gen 48935
mp 1112 48659 48936
intro 48937
spec 779 1 4256
= 142 208
imp 48940 89
all 48941
spec 213 127 4256
mp 11286 48943 4256
* 163 208
= 48945 235
* 161 208
* 127 208
= 48947 48948
= 161 127
imp 48949 48950
* 3122 208
= 48952 236
= 3122 5
imp 48953 48954
all 48955
spec 244 163 4256
spec 48956 17 48957
spec 48951 1 48958
= 44166 703
* 161 255
= 48961 1
* 946 5
* 29705 17
= 48964 1
subst 48965 161 1095 30284 4256
= 1 48964
* 29895 17
= 48968 1
* 127 6497
* 142 1090
= 48971 1
* 9114 142
spec 44156 142 44157
* 163 142
= 48961 6320
refl 48975
law 48977
subst 48976 163 9114 9124 48978
= 1 48961
spec 44168 142 44169
subst 48980 48975 48970 48981 48978
subst 48972 48975 48973 48979 48982
subst 48972 48973 42006 48974 48983
* 127 845
* 142 29781
= 48986 847
spec 30282 5 30283
refl 48985
law 48989
subst 48987 845 6497 48988 48990
= 41845 41882
spec 6519 142 6520
spec 48992 5 48993
subst 48969 48985 48970 48991 48994
subst 48969 48970 42006 48984 48995
= 48964 7312
spec 30282 127 30283
refl 48963
law 48999
subst 48997 946 29884 48998 49000
subst 48965 43402 42006 48996 49001
subst 48967 48963 42006 49002 49000
subst 48962 48973 42006 48974 48979
subst 48962 42006 48963 49003 49004
subst 48962 48963 1095 48966 49005
subst 48960 142 208 4256 49006
mp 48946 48959 49007
mp 9103 4256 49008
intro 49009
gen 49010
mp 48942 48944 49011
intro 49012
dne 49013
mp 457 48939 49014
intro 49015
mp 781 4256 49016
intro 49017
gen 49018
mp 1057 4256 49019
intro 49020
dne 49021
intro 49022
intro 49023
gen 49024
gen 49025
gen 49026
mp 1068 48938 49027
intro 49028
= 42673 161
imp 49030 89
all 49031
imp 49032 89
spec 49031 1 4256
= 48963 1
* 142 163
= 49036 847
refl 30093
law 49038
subst 49037 70 5 4256 49039
= 1 49036
= 49036 1
* 127 7312
* 142 9114
= 49044 1
* 1 914
* 5 946
= 49047 59
refl 49046
law 49049
subst 49048 914 1100 19890 49050
* 649 17
spec 6500 17 6502
* 703 17
* 845 127
= 49055 649
refl 49054
law 49057
subst 49056 703 649 6508 49058
= 1 49055
spec 6515 17 6521
subst 49060 49054 49043 49061 49058
subst 49045 49054 49052 49059 49062
subst 49045 49052 49046 49053 49063
subst 49045 49046 41984 49051 49064
subst 49037 70 7312 29983 49039
subst 49042 49043 41984 49065 49066
subst 49041 30093 41984 49067 49039
= 43402 1
* 17 649
= 48970 1
* 7312 127
spec 30007 127 30008
* 70 127
= 48975 6505
refl 49074
law 49076
subst 49075 70 7312 29983 49077
= 1 48975
spec 30019 127 30022
subst 49079 49074 49070 49080 49077
subst 49071 49074 49072 49078 49081
subst 49071 49072 41984 49073 49082
= 48985 703
refl 30079
law 49085
subst 49084 703 649 6508 49086
spec 42215 1 42216
subst 49069 30079 49070 49087 49088
subst 49069 49070 41984 49083 49089
= 48963 64
refl 1054
law 49092
subst 49091 914 1100 19890 49093
subst 49035 30078 41984 49090 49094
subst 49035 41984 30093 49068 49095
subst 49035 30093 163 49040 49096
mp 1055 49034 49097
intro 49098
mp 49033 4256 49099
intro 49100
gen 49101
mp 459 4256 49102
intro 49103
dne 49104
intro 49105
gen 49106
gen 49107
gen 49108
mp 1062 49029 49109
intro 49110
= 847 17
imp 49112 89
all 49113
imp 49114 89
= 814 127
imp 49116 89
all 49117
imp 49118 89
= 6514 17
spec 49117 59 4256
= 29911 1
* 29781 5
= 49123 1
= 49123 64
refl 6513
law 49126
subst 49125 845 127 4256 49127
subst 49124 703 17 4256 49128
= 1 49123
= 48813 29913
spec 41875 5 41876
spec 49131 1 49132
subst 49130 6513 6514 49133 49127
subst 49122 6513 17 49129 49134
mp 49120 49121 49135
intro 49136
mp 49119 4256 49137
intro 49138
gen 49139
mp 780 4256 49140
intro 49141
dne 49142
mp 49115 4256 49143
intro 49144
gen 49145
mp 780 4256 49146
intro 49147
dne 49148
intro 49149
intro 49150
gen 49151
gen 49152
gen 49153
mp 1053 49111 49154
intro 49155
imp 885 756
all 49157
imp 49158 89
imp 474 49159
imp 49160 89
imp 49161 89
imp 755 49162
imp 49163 89
imp 49164 89
all 49165
imp 49166 89
imp 42968 49167
imp 40917 1042
all 49169
spec 1045 5 4256
spec 49170 5 49171
spec 49168 1 49172
mp 40180 49173 40182
gen 49174
gen 49175
mp 1048 49156 49176
intro 49177
imp 37979 1042
all 49179
all 49180
imp 1045 49181
all 49182
= 25 0
imp 49184 89
all 49185
imp 49186 89
imp 49187 1042
all 49188
all 49189
ind 1045
imp 751 666
all 49192
imp 49193 89
imp 92 49194
imp 49195 89
imp 49196 89
imp 474 49197
imp 49198 89
spec 1040 1 4256
imp 6223 89
all 49201
imp 49202 89
imp 751 751
imp 474 49204
all 49205
imp 49206 89
imp 49203 49207
imp 49208 89
imp 49209 89
imp 460 49210
imp 49211 89
spec 664 5 4256
mp 49187 49213 4256
subst 722 5 0 49214 6488
spec 674 1 4256
subst 49212 0 5 49215 49216
mp 49199 49200 49217
intro 49218
intro 49219
gen 49220
gen 49221
mp 49190 49191 49222
imp 696 1160
= 704 17
imp 49225 89
all 49226
imp 49227 89
imp 49228 89
imp 681 49229
imp 49230 89
imp 702 49231
imp 49232 89
imp 49224 49233
imp 49234 89
imp 49235 89
all 49236
spec 742 5 46552
imp 1029 89
all 49239
imp 49240 89
imp 902 89
all 49242
imp 40437 1042
imp 4821 1042
all 49245
spec 49246 1 4256
spec 49244 17 49247
spec 745 127 4951
spec 43821 276 43822
mp 49232 4256 4256
intro 49251
intro 49252
mp 49234 4256 49253
intro 49254
dne 49255
mp 702 49256 22103
mp 681 4256 4256
intro 49258
intro 49259
mp 49230 49257 49260
intro 49261
dne 49262
mp 681 49250 49263
mp 37983 49264 4256
mp 42946 49249 49265
mp 1551 49248 49266
imp 1080 886
all 49268
imp 49269 89
imp 755 49270
imp 49271 89
imp 49272 89
imp 885 49273
imp 49274 89
imp 49275 89
all 49276
imp 49277 89
spec 49276 1 4256
= 17 127
imp 1297 49280
+ 814 127
= 49282 142
imp 49283 89
all 49284
imp 49285 89
imp 49286 89
imp 945 49287
imp 49288 89
imp 1303 49289
imp 49290 89
imp 49281 49291
imp 49292 89
imp 1080 474
imp 755 49294
all 49295
imp 49296 89
imp 885 49297
imp 49298 89
imp 49299 89
imp 751 49300
imp 49301 89
imp 49302 49275
imp 49293 49303
imp 37364 47395
= 47055 255
imp 49306 89
all 49307
imp 49308 89
imp 49309 89
imp 1746 49310
imp 49311 89
imp 9035 49312
imp 49313 89
imp 49305 49314
imp 49315 89
imp 40360 474
imp 751 49317
all 49318
imp 49319 89
imp 1080 49320
imp 49321 89
imp 49322 89
imp 474 49323
imp 49324 89
imp 40360 49294
all 49326
imp 49327 89
imp 885 49328
imp 49329 89
imp 49330 89
imp 1080 49331
imp 49332 89
imp 49325 49333
imp 49316 49334
all 49335
imp 47096 1000
= 47098 127
imp 49338 89
all 49339
imp 49340 89
imp 49341 89
imp 601 49342
imp 49343 89
imp 43001 49344
imp 49345 89
imp 49337 49346
imp 49347 89
imp 43005 474
imp 751 49349
all 49350
imp 49351 89
imp 40360 49352
imp 49353 89
imp 49354 89
imp 474 49355
imp 49356 89
imp 43005 765
all 49358
imp 49359 89
imp 751 49360
imp 49361 89
imp 49362 89
imp 40360 49363
imp 49364 89
imp 49357 49365
imp 49348 49366
all 49367
all 49368
spec 1034 127 4256
spec 49369 17 49370
spec 49336 5 49371
spec 49304 1 49372
mp 1021 49373 4256
mp 902 49374 4256
mp 1029 49279 49375
intro 49376
mp 49278 4256 49377
intro 49378
gen 49379
mp 49243 49267 49380
intro 49381
dne 49382
mp 49241 4256 49383
intro 49384
gen 49385
mp 49237 49238 49386
intro 49387
dne 49388
mp 1042 4256 49389
intro 49390
subst 49212 0 5 48916 49216
mp 49199 49200 49392
intro 49393
mp 1042 4256 49394
intro 49395
mp 10448 49391 49396
intro 49397
dne 49398
intro 49399
gen 49400
gen 49401
intro 49402
gen 49403
mp 49183 49223 49404
mp 1046 49178 49405
intro 49406
imp 885 49294
all 49408
imp 49409 89
imp 885 49410
imp 49411 89
imp 49412 89
imp 755 49413
imp 49414 89
imp 49415 49275
imp 1080 756
all 49417
imp 49418 89
imp 474 49419
imp 49420 89
imp 49421 89
imp 885 49422
imp 49423 89
imp 751 49294
all 49425
imp 49426 89
imp 885 49427
imp 49428 89
imp 49429 89
imp 474 49430
imp 49431 89
imp 49424 49432
all 49433
spec 776 17 4256
spec 49434 127 49435
spec 49416 1 49436
= 823 47901
imp 49438 89
all 49439
imp 49440 89
imp 49441 89
all 49442
imp 49443 89
= 29923 47505
imp 49445 89
all 49446
imp 49447 89
imp 49448 89
all 49449
imp 49450 89
imp 49302 49415
imp 49451 49452
= 47567 2544
imp 49454 89
all 49455
imp 49456 89
imp 49457 89
all 49458
imp 49459 89
imp 885 49317
all 49461
imp 49462 89
imp 1080 49463
imp 49464 89
imp 49465 89
imp 755 49466
imp 49467 89
imp 49468 49325
imp 49460 49469
all 49470
= 22000 2988
imp 49472 89
all 49473
imp 49474 89
imp 49475 89
all 49476
imp 49477 89
imp 755 49349
all 49479
imp 49480 89
imp 40360 49481
imp 49482 89
imp 49483 89
imp 751 49484
imp 49485 89
imp 49486 49357
imp 49478 49487
all 49488
all 49489
spec 907 127 4256
spec 49490 5 49491
spec 49471 17 49492
spec 49453 1 49493
imp 1297 697
= 1321 142
imp 49496 89
all 49497
imp 49498 89
imp 49499 89
imp 955 49500
imp 49501 89
imp 1303 49502
imp 49503 89
imp 49495 49504
imp 49505 89
= 37417 47505
imp 49507 89
all 49508
imp 49509 89
imp 49510 89
all 49511
imp 49512 89
imp 49506 49513
spec 46927 127 46928
spec 49514 5 49515
mp 1021 49516 4256
mp 49444 49494 49517
mp 902 49518 4256
mp 894 49437 49519
intro 49520
intro 49521
gen 49522
gen 49523
gen 49524
gen 49525
mp 1035 49407 49526
intro 49527
= 7457 142
imp 49529 89
imp 913 49530
imp 49531 89
imp 49532 89
all 49533
imp 49534 89
imp 702 49535
imp 49536 89
imp 46937 49537
imp 49538 89
imp 49539 89
all 49540
imp 45989 89
imp 681 49542
imp 49543 89
imp 49544 89
all 49545
imp 49546 89
imp 727 49547
imp 49548 89
imp 932 49549
imp 49550 89
imp 49551 89
all 49552
imp 49553 89
spec 940 17 4256
spec 49554 5 49555
= 846 46897
imp 49557 89
all 49558
imp 49559 89
imp 49560 89
all 49561
imp 49562 89
spec 49561 1 4256
+ 127 3027
= 47831 49565
spec 989 0 4256
= 800 1
+ 163 17
= 49569 1
+ 142 3038
= 1 49571
= 49571 1
= 49571 143
refl 49565
law 49575
subst 49574 3027 0 21071 49576
subst 49573 6278 127 21059 49577
subst 49572 49565 127 49578 49576
= 162 255
imp 49580 89
imp 955 49581
imp 49582 89
imp 49583 89
all 49584
imp 49585 89
imp 1005 49586
imp 49587 89
imp 47212 49588
imp 49589 89
imp 999 12782
= 37161 255
imp 49592 89
all 49593
imp 49594 89
imp 49595 89
imp 913 49596
imp 49597 89
imp 1005 49598
imp 49599 89
imp 49591 49600
imp 49601 89
imp 49602 49529
imp 49590 49603
imp 1297 721
+ 29781 1
= 49606 392
imp 49607 89
imp 2537 49608
imp 49609 89
imp 49610 89
all 49611
imp 49612 89
imp 1303 49613
imp 49614 89
imp 49605 49615
imp 49616 89
imp 1297 36451
= 1321 392
imp 49619 89
all 49620
imp 49621 89
imp 49622 89
imp 955 49623
imp 49624 89
imp 1303 49625
imp 49626 89
imp 49618 49627
imp 49628 89
imp 49629 957
imp 49617 49630
all 49631
= 915 550
imp 49633 89
imp 913 49634
imp 49635 89
imp 49636 89
all 49637
imp 49638 89
imp 702 49639
imp 49640 89
imp 909 49641
imp 49642 89
imp 696 40693
= 704 550
imp 49645 89
all 49646
imp 49647 89
imp 49648 89
imp 681 49649
imp 49650 89
imp 702 49651
imp 49652 89
imp 49644 49653
imp 49654 89
= 682 392
imp 49655 49656
imp 49643 49657
all 49658
all 49659
spec 985 127 4256
spec 49660 17 49661
spec 49632 1 49662
spec 49604 5 49663
mp 49539 49664 4256
mp 1368 49665 4256
subst 49570 127 49565 49579 49666
+ 7312 5
= 1 49569
= 49569 42
refl 728
law 49671
subst 49670 70 7312 29983 49672
subst 49669 728 49668 49673 49672
+ 5 7312
spec 40787 7312 40788
= 800 25
refl 47831
law 49678
subst 49677 70 7312 29983 49679
subst 49568 49675 49668 49676 49680
subst 49568 49668 728 49674 49681
subst 49568 728 49565 49667 49682
mp 49566 49567 49683
intro 49684
mp 991 49564 49685
intro 49686
mp 49563 4256 49687
intro 49688
gen 49689
mp 49541 49556 49690
intro 49691
dne 49692
intro 49693
gen 49694
gen 49695
gen 49696
mp 998 49528 49697
intro 49698
imp 999 696
+ 946 1
= 49701 255
imp 49702 89
imp 955 49703
imp 49704 89
imp 49705 89
all 49706
imp 49707 89
imp 1005 49708
imp 49709 89
imp 49700 49710
imp 49711 89
imp 49602 919
imp 49712 49713
imp 1005 49714
imp 49629 960
imp 49617 49716
imp 1303 49717
all 49718
imp 49656 89
imp 681 49720
imp 49721 89
imp 49655 49722
imp 49643 49723
imp 702 49724
all 49725
all 49726
spec 979 127 4256
spec 49727 17 49728
spec 49719 5 49729
spec 49715 1 49730
mp 702 49731 22103
mp 926 49732 4256
mp 715 49733 4256
mp 683 4256 4256
intro 49735
intro 49736
mp 685 49734 49737
intro 49738
dne 49739
mp 683 4256 49740
intro 49741
= 1610 1
= 1610 13
= 914 1
= 914 7312
subst 49746 17 0 4256 45827
subst 49745 1280 0 47783 49747
refl 682
law 49749
subst 49744 69 0 49748 49750
subst 49743 2 1 30731 49751
subst 49743 1 127 47465 49752
mp 683 4256 49753
intro 49754
mp 1063 49742 49755
intro 49756
dne 49757
intro 49758
intro 49759
gen 49760
gen 49761
gen 49762
gen 49763
mp 986 49699 49764
intro 49765
mp 923 4256 4256
intro 49767
intro 49768
mp 925 4256 49769
intro 49770
dne 49771
mp 702 49772 4256
= 1610 142
imp 49774 89
imp 1009 49775
imp 49776 89
+ 29705 1
= 49778 392
imp 49779 89
imp 2537 49780
imp 49781 89
imp 1000 89
imp 5325 49783
= 45815 255
imp 49785 89
imp 1307 49786
imp 49787 89
+ 29705 17
= 49789 392
imp 49790 89
imp 2895 49791
imp 49792 89
imp 47290 9747
imp 49793 49794
+ 3654 127
= 49796 550
imp 49797 89
imp 2945 49798
imp 49799 89
imp 23099 31810
imp 49801 89
imp 47304 49802
imp 49800 49803
all 49804
+ 22975 17
= 49806 602
imp 49807 89
imp 21979 49808
imp 49809 89
imp 47319 31861
imp 49810 49811
all 49812
all 49813
spec 47338 127 47354
spec 49814 5 49815
spec 49805 1 49816
spec 49795 17 49817
mp 49788 49818 4256
mp 47269 49819 4256
mp 1000 4256 4256
intro 49821
intro 49822
mp 49784 49820 49823
intro 49824
dne 49825
subst 49782 5 17 49826 4256
intro 49827
mp 47269 49828 47370
mp 951 4256 49829
intro 49830
gen 49831
mp 47263 4256 49832
intro 49833
dne 49834
intro 49835
mp 47264 49836 47384
intro 49837
mp 1009 49838 47392
intro 49839
mp 1005 47405 4256
mp 47267 49840 49841
intro 49842
mp 916 4256 4256
intro 49844
intro 49845
mp 918 4256 49846
intro 49847
dne 49848
mp 916 49843 49849
intro 49850
mp 918 4256 7484
intro 49852
dne 49853
mp 913 49851 49854
intro 49855
mp 919 49856 4256
mp 49777 4256 49857
intro 49858
gen 49859
mp 921 49773 49860
intro 49861
dne 49862
intro 49863
intro 49864
intro 49865
gen 49866
gen 49867
gen 49868
gen 49869
mp 980 49766 49870
intro 49871
= 255 208
imp 49873 89
all 49874
spec 676 142 4256
spec 46831 142 46832
mp 40974 49877 46837
intro 47368
intro 49879
mp 950 4256 49880
intro 49881
dne 49882
mp 945 49878 49883
mp 1303 49876 49884
= 254 6
imp 49886 89
all 49887
imp 49888 89
* 208 142
+ 49890 127
= 49891 392
imp 49892 89
imp 49889 49893
imp 49894 89
* 208 17
+ 49896 5
= 49897 392
imp 49898 89
imp 188 49899
imp 49900 89
= 5199 127
imp 49902 89
all 49903
imp 49904 89
imp 38251 18245
imp 36304 49906
spec 229 142 4256
spec 49907 17 49908
= 416 183
imp 49910 89
all 49911
imp 49912 89
+ 42912 17
= 49914 550
+ 58 142
= 49916 550
imp 49917 1551
imp 49915 49918
imp 49913 49919
= 254 276
imp 49921 89
all 49922
imp 49923 89
+ 44099 127
= 49925 602
+ 44601 255
= 49927 602
imp 49928 219
imp 49926 49929
imp 49924 49930
all 49931
= 1973 253
imp 49933 89
all 49934
imp 49935 89
+ 1908 142
= 49937 1785
= 282 1785
imp 49939 219
imp 49938 49940
imp 49936 49941
all 49942
all 49943
= 262 1974
= 265 1974
imp 49946 219
imp 49945 49947
imp 260 49948
all 49949
all 49950
all 49951
= 262 2235
= 265 2235
imp 49954 219
imp 49953 49955
imp 260 49956
all 49957
all 49958
all 49959
all 49960
spec 274 392 4256
spec 49961 1 49962
spec 49952 5 49963
spec 49944 127 49964
spec 49932 17 49965
spec 49920 142 49966
mp 188 49967 4256
mp 49898 49968 4256
mp 49892 49969 4256
mp 49905 49909 49970
= 1973 183
imp 49972 89
all 49973
imp 49974 89
+ 40806 142
= 49976 550
+ 58 17
= 49978 550
imp 49979 38251
imp 49977 49980
imp 49975 49981
= 2575 276
imp 49983 89
all 49984
imp 49985 89
+ 44099 255
= 49987 602
+ 44601 127
= 49989 602
imp 49990 219
imp 49988 49991
imp 49986 49992
all 49993
= 2494 253
imp 49995 89
all 49996
imp 49997 89
+ 1908 392
= 49999 1785
imp 50000 49940
imp 49998 50001
all 50002
all 50003
spec 49952 127 49963
spec 50004 5 50005
spec 49994 142 50006
spec 49982 17 50007
mp 49889 50008 4256
mp 49892 50009 4256
mp 49898 50010 4256
mp 40921 49971 50011
mp 3746 4256 50012
+ 49890 5
= 49891 50014
= 13428 42
imp 50016 3746
= 6576 13
imp 50018 23099
all 50019
spec 46 127 4256
spec 50020 5 50021
spec 50017 49890 50022
= 49976 1
= 49914 49978
subst 36451 142 17 50012 36453
refl 49897
law 50027
subst 50025 17 142 50026 50028
= 1 49914
subst 50030 49897 392 4256 50028
subst 31480 49897 50014 50029 50031
subst 50024 392 50014 50032 4256
mp 50015 50023 50033
mp 961 50013 50034
intro 50035
intro 50036
mp 49898 4256 4256
intro 50038
intro 50039
mp 49900 4256 50040
intro 50041
dne 50042
mp 49898 50037 50043
intro 50044
mp 188 4256 4256
intro 50046
intro 50047
mp 49900 4256 50048
intro 50049
dne 50050
mp 188 50045 50051
intro 50052
+ 649 17
= 50054 550
imp 50055 89
imp 5213 50056
imp 50057 89
subst 50058 255 208 4256 4256
mp 49901 50053 50059
intro 50060
mp 49892 4256 4256
intro 50062
intro 50063
mp 49894 4256 50064
intro 50065
dne 50066
mp 49892 50061 50067
intro 50068
mp 49889 4256 4256
intro 50070
intro 50071
mp 49894 4256 50072
intro 50073
dne 50074
mp 49889 50069 50075
intro 50076
= 1973 5
imp 50078 89
all 50079
imp 50080 89
+ 6320 142
= 50082 550
imp 50083 89
imp 50081 50084
imp 50085 89
subst 50086 255 208 4256 4256
mp 49895 50077 50087
mp 12285 4256 50088
intro 50089
gen 50090
mp 49875 49885 50091
intro 50092
dne 50093
intro 50094
intro 50095
gen 50096
gen 50097
gen 50098
gen 50099
gen 50100
gen 50101
mp 973 49872 50102
intro 50103
= 682 142
imp 50105 89
imp 681 50106
imp 50107 89
imp 50108 89
all 50109
imp 50110 89
imp 50111 89
all 50112
imp 50113 89
imp 449 50114
spec 694 5 4256
spec 50115 1 50116
mp 449 50117 7542
imp 49541 89
imp 960 89
all 50120
imp 50121 89
imp 1005 50122
imp 50123 89
imp 46956 50124
imp 50125 89
imp 50126 89
all 50127
imp 50128 89
spec 50127 5 4256
imp 919 49712
imp 960 49617
all 50132
imp 49722 49643
all 50134
all 50135
spec 930 127 4256
spec 50136 17 50137
spec 50133 5 50138
spec 50131 1 50139
mp 686 50140 4256
mp 926 50130 50141
intro 50142
mp 50129 4256 50143
intro 50144
gen 50145
mp 688 4256 50146
intro 50147
dne 50148
mp 50119 4256 50149
intro 50150
gen 50151
mp 691 50118 50152
intro 50153
dne 50154
mp 939 4256 50155
intro 50156
imp 206 47185
+ 19610 1
= 50159 17
imp 50160 89
imp 249 50161
imp 50162 89
imp 50163 89
all 50164
imp 50165 89
imp 449 50166
imp 50167 89
imp 50158 50168
imp 50169 89
spec 937 0 4256
mp 50158 4256 47234
spec 38467 1 38468
mp 449 50173 4256
mp 7529 50174 9113
intro 50175
dne 50176
intro 50177
mp 50167 50172 50178
intro 50179
mp 50170 50171 50180
intro 50181
mp 939 4256 50182
intro 50183
mp 207 50157 50184
intro 50185
dne 50186
gen 50187
gen 50188
mp 941 50104 50189
intro 50190
spec 38467 17 38468
imp 201 449
imp 45476 50193
spec 7610 208 7611
spec 50194 17 50195
spec 46834 1 46835
mp 112 50197 7535
mp 520 50196 50198
mp 685 4256 49260
intro 50200
dne 50201
mp 681 50199 50202
mp 702 50192 50203
subst 697 17 0 4256 7176
mp 22091 50204 50205
intro 50206
dne 50207
intro 50208
mp 909 4256 50209
spec 920 1 4256
mp 686 50211 4256
intro 50212
intro 50213
mp 923 50210 50214
intro 50215
intro 50216
gen 50217
gen 50218
gen 50219
gen 50220
mp 931 50191 50221
intro 50222
spec 810 1 4256
spec 809 5 50224
= 1402 46606
imp 50226 89
all 50227
imp 50228 89
imp 50229 89
all 50230
imp 50231 89
+ 142 70
= 46605 50233
imp 50234 89
all 50235
imp 50236 89
imp 50237 89
all 50238
imp 50239 89
= 46858 46690
imp 50241 89
all 50242
imp 50243 89
imp 50244 89
all 50245
imp 50246 89
= 46727 1270
imp 50248 89
all 50249
imp 50250 89
imp 50251 89
all 50252
imp 50253 89
= 46858 1270
imp 50255 89
all 50256
imp 50257 89
imp 50258 89
all 50259
imp 50260 89
imp 50254 50261
imp 50247 50262
= 46877 857
imp 50264 89
all 50265
imp 50266 89
imp 50267 89
all 50268
imp 50269 89
imp 855 46884
imp 50270 50271
all 50272
spec 843 1 4256
spec 842 5 50274
spec 50273 17 50275
spec 50263 0 50276
imp 50254 46697
spec 867 1 4256
spec 866 17 50279
spec 50278 5 50280
= 70 255
imp 50282 89
all 50283
imp 50284 89
imp 47504 50254
imp 50285 50286
= 703 392
imp 50288 89
all 50289
imp 50290 89
imp 37433 855
imp 50291 50292
all 50293
spec 877 1 4256
spec 876 127 50295
spec 50294 17 50296
spec 50287 5 50297
mp 891 4256 4256
intro 50299
intro 50300
mp 893 4256 50301
intro 50302
dne 50303
mp 755 4256 4256
intro 50305
intro 50306
mp 890 50304 50307
intro 50308
dne 50309
mp 755 50298 50310
mp 822 50311 4256
mp 1410 50281 50312
mp 50240 50277 50313
spec 880 1 4256
spec 879 17 50315
mp 751 4256 4256
intro 50317
intro 50318
mp 893 4256 50319
intro 50320
dne 50321
mp 751 50316 50322
mp 50232 50314 50323
mp 46613 50225 50324
mp 474 4256 50325
mp 755 4256 50310
imp 1080 751
imp 885 50328
all 50329
imp 50330 89
imp 50285 50331
imp 50332 89
imp 50333 89
imp 46523 50334
mp 50333 4256 4256
intro 50336
intro 50337
mp 50335 4256 50338
intro 50339
dne 50340
mp 50330 4256 4256
intro 50342
intro 50343
mp 50332 50341 50344
intro 50345
dne 50346
spec 50329 1 50347
+ 255 69
= 50349 46606
imp 50350 89
all 50351
imp 50352 89
imp 50353 89
all 50354
imp 50355 89
spec 809 127 50224
= 50349 50233
imp 50358 89
all 50359
imp 50360 89
imp 50361 89
all 50362
imp 50363 89
+ 392 163
= 50365 46690
imp 50366 89
all 50367
imp 50368 89
imp 50369 89
all 50370
imp 50371 89
= 50365 1270
imp 50373 89
all 50374
imp 50375 89
imp 50376 89
all 50377
imp 50378 89
imp 50254 50379
imp 50372 50380
+ 550 845
= 50382 857
imp 50383 89
all 50384
imp 50385 89
imp 50386 89
all 50387
imp 50388 89
= 50382 848
imp 50390 89
all 50391
imp 50392 89
imp 50393 89
all 50394
imp 50395 89
imp 855 50396
imp 50389 50397
all 50398
spec 842 127 50274
spec 50399 17 50400
spec 50381 0 50401
= 1402 47701
imp 50403 89
all 50404
imp 50405 89
imp 50406 89
all 50407
imp 50408 89
spec 50278 127 50280
= 70 392
imp 50411 89
all 50412
imp 50413 89
imp 47574 50254
imp 50414 50415
= 703 550
imp 50417 89
all 50418
imp 50419 89
imp 29745 855
imp 50420 50421
all 50422
spec 876 142 50295
spec 50423 17 50424
spec 50416 127 50425
mp 885 50426 4256
imp 47527 47561
spec 37359 127 37360
spec 50428 17 50429
mp 1343 50430 4256
mp 49451 50427 50431
mp 50409 50410 50432
mp 50364 50402 50433
mp 751 50316 4256
mp 50232 50434 50435
mp 50356 50357 50436
mp 755 50348 50437
mp 885 50438 4256
intro 50439
intro 50440
gen 50441
mp 896 50327 50442
intro 50443
mp 899 50326 50444
intro 50445
intro 50446
intro 50447
gen 50448
gen 50449
gen 50450
gen 50451
mp 908 50223 50452
intro 50453
= 846 46866
imp 50455 89
all 50456
imp 50457 89
imp 50458 89
all 50459
imp 50460 89
+ 17 3038
= 50462 801
imp 50463 89
all 50464
imp 50465 89
spec 50459 0 4256
= 47830 46606
spec 50464 1 4256
= 50462 1
= 163 1
+ 0 163
= 1 50472
= 50472 1
+ 0 7312
spec 3 7312 4256
= 50472 2
refl 46606
law 50478
subst 50477 70 7312 29983 50479
subst 50474 50475 7312 50476 50480
subst 50473 46606 7312 50481 50479
subst 50471 7312 46606 50482 29983
subst 48573 70 5 4256 48575
subst 962 70 46606 50483 50484
= 50462 25
refl 47830
law 50487
subst 50486 3027 0 21071 50488
subst 50470 30669 5 30671 50489
subst 50470 5 46606 50485 50490
mp 50468 50469 50491
intro 50492
mp 50466 50467 50493
intro 50494
mp 50461 4256 50495
intro 50496
gen 50497
mp 459 4256 50498
intro 50499
dne 50500
intro 50501
gen 50502
gen 50503
mp 881 50454 50504
intro 50505
= 47567 2914
imp 50507 89
all 50508
imp 50509 89
imp 50510 89
all 50511
imp 50512 89
= 18225 2966
imp 50514 89
all 50515
imp 50516 89
imp 50517 89
all 50518
imp 50519 89
* 550 914
+ 255 50521
= 50522 2914
imp 50523 89
all 50524
imp 50525 89
spec 50518 69 4256
* 392 69
+ 142 50528
+ 127 30152
= 50529 50530
spec 50524 70 4256
= 50522 1
* 29779 5
+ 142 50534
* 5799 17
+ 255 50536
= 50537 1
+ 127 30151
* 5799 5
+ 142 50540
= 50541 1
* 1 7167
+ 50543 127
* 550 163
+ 142 50545
= 1 50546
= 50546 1
+ 127 50543
spec 15843 50543 15844
= 50546 143
= 50545 1
* 392 7312
* 550 9114
= 50554 1
* 1 29779
* 5 5799
= 50557 59
spec 44435 17 44436
refl 50556
law 50560
subst 50558 29779 7167 50559 50561
* 6368 17
* 551 1
* 5 2543
= 50564 50565
spec 85 392 6501
spec 50566 17 50567
* 1335 17
* 2541 127
= 50570 649
spec 44435 1 44436
refl 50569
law 50573
subst 50571 1335 6368 50572 50574
= 1 50570
spec 44448 1 44449
spec 29971 17 50577
subst 50576 50569 50553 50578 50574
subst 50555 50569 50563 50575 50579
subst 50555 50563 50556 50568 50580
subst 50555 50556 50543 50562 50581
= 50545 2543
refl 30152
law 50584
subst 50583 70 7312 29983 50585
subst 50552 50553 50543 50582 50586
refl 50530
law 50588
subst 50551 30152 50543 50587 50589
subst 50548 50549 50544 50550 50590
subst 50547 50530 50544 50591 50589
= 50541 143
= 50540 1
* 7342 5
= 50595 1
* 17 6368
* 127 551
= 50598 1
* 7312 392
spec 30007 392 30008
* 70 392
* 163 550
= 50603 6391
refl 50602
law 50605
subst 50604 70 7312 29983 50606
= 1 50603
spec 30019 392 30022
subst 50608 50602 50597 50609 50606
subst 50599 50602 50600 50607 50610
subst 50599 50600 50543 50601 50611
* 127 2541
= 50613 703
refl 30140
law 50615
subst 50614 1335 6368 50572 50616
* 127 2543
= 30301 50618
spec 30020 392 30021
spec 50619 1 50620
subst 50596 30140 50597 50617 50621
subst 50596 50597 50543 50612 50622
= 50540 64
refl 30151
law 50625
subst 50624 29779 7167 50559 50626
subst 50594 30139 50543 50623 50627
refl 50539
law 50629
subst 50593 30151 50543 50628 50630
subst 50542 50549 50544 50550 50631
subst 50542 50544 50530 50592 50632
+ 142 64
= 29923 50634
= 1 5799
refl 29779
law 50637
subst 50636 29779 255 4256 50638
subst 50635 255 29779 50639 30048
subst 30043 50539 50530 50633 50640
subst 30110 815 50530 50641 4256
+ 255 7312
= 50537 50643
refl 50535
law 50645
subst 50644 29779 255 4256 50646
subst 50538 813 50530 50642 50647
* 5 7167
+ 50649 142
= 1 50537
+ 142 50649
spec 6577 50649 6578
= 50537 5199
= 50536 1
* 7167 5
* 7342 17
= 50657 1
* 17 393
* 127 30247
= 50660 1
* 30076 392
spec 30080 392 30083
* 69 392
* 914 550
= 50665 6391
refl 50664
law 50667
subst 50666 69 30076 30088 50668
= 1 50665
spec 30094 392 30095
subst 50670 50664 50659 50671 50668
subst 50661 50664 50662 50669 50672
subst 50661 50662 50649 50663 50673
* 17 1333
* 127 22963
= 50676 703
spec 44435 5 44436
refl 50675
law 50679
subst 50677 1333 393 50678 50680
spec 50619 5 50620
subst 50658 50675 50659 50681 50682
subst 50658 50659 50649 50674 50683
= 50536 7312
refl 50534
law 50686
subst 50685 29779 7167 50559 50687
subst 50655 50656 50649 50684 50688
subst 50654 50534 50649 50689 50646
subst 50538 50652 50650 50653 50690
subst 50651 50535 50650 50691 50646
= 50522 5199
= 50521 1
* 392 30076
* 550 1100
= 50696 1
* 5 29779
* 17 5799
= 50699 70
refl 50698
law 50701
subst 50700 29779 7167 50559 50702
* 393 17
* 17 2543
= 30250 50705
spec 30081 392 30082
spec 50706 17 50707
* 1333 17
* 22963 127
= 50710 649
refl 50709
law 50712
subst 50711 1333 393 50678 50713
= 1 50710
* 22963 1
* 550 70
= 50716 50717
spec 44448 5 44449
spec 50718 17 50719
subst 50715 50709 50695 50720 50713
subst 50697 50709 50704 50714 50721
subst 50697 50704 50698 50708 50722
subst 50697 50698 50649 50703 50723
= 50521 2543
refl 50528
law 50726
subst 50725 69 30076 30088 50727
subst 50694 50695 50649 50724 50728
refl 50529
law 50730
subst 50693 50528 50649 50729 50731
subst 50533 50652 50650 50653 50732
subst 50533 50650 50535 50692 50733
subst 50533 50535 50530 50648 50734
mp 50531 50532 50735
intro 50736
mp 50526 50527 50737
intro 50738
mp 50520 4256 50739
intro 50740
gen 50741
mp 818 4256 50742
intro 50743
dne 50744
mp 50513 4256 50745
intro 50746
gen 50747
mp 821 4256 50748
intro 50749
dne 50750
mp 46759 4256 50751
intro 50752
gen 50753
mp 871 4256 50754
intro 50755
dne 50756
intro 50757
intro 50758
gen 50759
gen 50760
gen 50761
gen 50762
mp 878 50506 50763
intro 50764
spec 49449 1 4256
= 848 846
spec 49439 5 4256
+ 142 29781
= 1 50769
refl 846
law 50771
subst 50770 846 848 4256 50772
mp 50767 50768 50773
intro 50774
mp 49441 50766 50775
intro 50776
mp 49451 4256 50777
intro 50778
gen 50779
mp 851 4256 50780
intro 50781
dne 50782
mp 49444 4256 50783
intro 50784
gen 50785
mp 854 4256 50786
intro 50787
dne 50788
intro 50789
gen 50790
gen 50791
gen 50792
mp 868 50765 50793
intro 50794
* 602 148
+ 550 50796
= 50797 2966
imp 50798 89
all 50799
imp 50800 89
spec 12988 150 4256
* 550 150
+ 392 50803
* 550 25
+ 142 50805
= 50804 50806
spec 50799 25 4256
= 50797 1
+ 48386 2541
+ 550 3385
+ 50811 22974
= 50812 1
+ 255 22963
+ 50814 2541
+ 392 5854
+ 50816 22974
= 50817 1
+ 47567 22963
+ 392 22974
+ 50820 5854
= 50821 1
+ 2914 22963
+ 21023 5854
= 50824 1
+ 30247 142
+ 6391 50826
* 602 150
+ 255 50828
= 1 50829
= 50829 1
+ 6391 30247
+ 142 50832
* 127 602
+ 603 50834
+ 255 50835
= 50836 1
+ 142 30247
+ 6391 50838
+ 255 50834
+ 603 50840
+ 603 1
= 50841 50842
spec 6577 30247 6578
refl 50839
law 50845
subst 50843 50838 50826 50844 50846
+ 255 50842
+ 603 5199
= 50848 50849
spec 6590 6391 6591
spec 50850 30247 50851
subst 50837 50839 50827 50847 50852
= 50829 5199
= 50828 1
* 550 42
* 602 1250
= 50857 1
+ 2543 22963
+ 2963 5854
= 50860 1
+ 6391 22963
+ 603 5854
= 50863 50842
= 2965 27947
spec 66 550 4256
spec 50865 17 50866
refl 50862
law 50868
subst 50864 22963 30247 50867 50869
+ 1 5854
= 50860 50871
spec 50865 1 50866
refl 50859
law 50874
subst 50872 2543 6391 50873 50875
subst 50861 50862 50832 50870 50876
* 602 8
+ 2963 2965
= 50878 50879
* 1785 8
+ 12911 12913
= 50881 50882
all 50883
spec 74 550 4256
spec 50884 1 50885
spec 50880 17 50886
subst 50858 50859 50832 50877 50887
= 50828 2965
refl 50805
law 50890
subst 50889 25 42 47883 50891
subst 50855 50856 50832 50888 50892
refl 50806
law 50894
subst 50854 50805 50832 50893 50895
subst 50831 50833 50827 50853 50896
subst 50830 50806 50827 50897 50895
+ 6391 142
+ 50899 30247
+ 603 255
+ 50901 50834
= 50902 1
+ 50901 1
= 50904 50849
* 17 1785
+ 50906 5
+ 50907 1
+ 50906 8
= 50908 50909
all 50910
spec 23 6391 4256
spec 50911 142 50912
spec 50905 30247 50913
subst 50903 50839 50827 50847 50914
+ 50899 22963
+ 50901 5854
= 50917 50904
refl 50916
law 50919
subst 50918 22963 30247 50867 50920
= 50824 50871
= 21023 1
+ 142 6391
spec 6577 6391 6578
= 21023 5199
refl 2914
law 50927
subst 50926 2543 6391 50873 50928
subst 50923 50924 50899 50925 50929
refl 50823
law 50931
subst 50922 2914 50899 50930 50932
subst 50825 50916 50900 50921 50933
subst 50825 50900 50827 50915 50934
subst 50825 50827 50806 50898 50935
= 50821 50871
refl 50819
law 50938
subst 50937 47567 2914 4256 50939
subst 50822 50823 50806 50936 50940
+ 30247 255
+ 551 50942
= 1 50821
+ 551 255
+ 50945 30247
* 17 602
+ 50947 392
+ 50948 50834
= 50949 1
+ 255 30247
+ 551 50951
+ 392 50834
+ 50947 50953
+ 50947 1
= 50954 50955
spec 13249 30247 13250
refl 50952
law 50958
subst 50956 50951 50942 50957 50959
+ 50948 1
+ 50947 6587
= 50961 50962
+ 6766 5
+ 50964 1
+ 6766 8
= 50965 50966
all 50967
spec 23 551 4256
spec 50968 255 50969
spec 50963 30247 50970
subst 50950 50952 50943 50960 50971
+ 50945 22963
+ 50948 5854
= 50974 50961
refl 50973
law 50976
subst 50975 22963 30247 50867 50977
= 50820 1
+ 255 551
spec 13249 551 13250
= 50820 6587
spec 50865 5 50866
refl 47567
law 50984
subst 50982 2541 551 50983 50985
subst 50979 50980 50945 50981 50986
subst 50937 47567 50945 50987 50939
subst 50822 50973 50946 50978 50988
subst 50822 50946 50943 50972 50989
subst 50944 50819 50943 50990 50939
+ 50942 551
+ 50834 392
+ 50993 50947
= 50994 1
+ 30247 50945
+ 50834 50955
+ 50834 1
+ 50947 50998
= 50997 50999
* 142 1785
+ 51001 8
+ 51001 1
+ 5 51003
= 51002 51004
all 51005
spec 34 30247 4256
spec 51006 551 51007
spec 51000 255 51008
+ 30247 50980
+ 392 50947
+ 50834 51011
= 51012 50998
refl 51010
law 51014
subst 51013 50980 50945 50981 51015
+ 50993 1
+ 50834 6587
= 51017 51018
+ 51001 5
+ 51020 1
= 51021 51002
all 51022
spec 23 30247 4256
spec 51023 255 51024
spec 51019 551 51025
subst 50995 51010 50996 51016 51026
subst 50995 50996 50943 51009 51027
+ 50942 2541
+ 50993 22974
= 51030 51017
refl 51029
law 51032
subst 51031 2541 551 50983 51033
+ 1 22974
= 50817 51035
= 50816 1
= 50816 6587
refl 50814
law 51039
subst 51038 22963 30247 50867 51040
subst 51037 50951 50942 50957 51041
refl 50815
law 51043
subst 51036 50814 50942 51042 51044
subst 50818 51029 50992 51034 51045
subst 50818 50992 50943 51028 51046
subst 50818 50943 50819 50991 51047
subst 50818 50819 50806 50941 51048
= 50812 51035
refl 50810
law 51051
subst 51050 48386 50814 4256 51052
subst 50813 50815 50806 51049 51053
+ 7342 392
+ 551 51055
= 1 50812
+ 51055 551
+ 27986 550
+ 51059 50947
= 51060 1
+ 551 392
+ 7342 51062
+ 27986 50955
+ 27986 1
+ 50947 51065
= 51064 51066
+ 27987 8
+ 5 28007
= 51068 51069
all 51070
spec 34 7342 4256
spec 51071 551 51072
spec 51067 392 51073
+ 392 551
+ 7342 51075
+ 550 50947
+ 27986 51077
= 51078 51065
spec 11260 551 11261
refl 51076
law 51081
subst 51079 51075 51062 51080 51082
+ 51059 1
+ 27986 9039
= 51084 51085
+ 27987 5
+ 51087 1
= 51088 51068
all 51089
spec 23 7342 4256
spec 51090 392 51091
spec 51086 551 51092
subst 51061 51076 51063 51083 51093
subst 51061 51063 51056 51074 51094
+ 51055 2541
+ 51059 22974
= 51097 51084
refl 51096
law 51099
subst 51098 2541 551 50983 51100
= 50811 1
+ 392 7342
spec 11260 7342 11261
= 50811 9039
spec 50865 127 50866
refl 48386
law 51107
subst 51105 5799 7342 51106 51108
subst 51102 51103 51055 51104 51109
subst 51050 48386 51055 51110 51052
subst 50813 51096 51058 51101 51111
subst 50813 51058 51056 51095 51112
subst 51057 50810 51056 51113 51052
+ 551 7342
+ 392 51115
+ 50947 27986
+ 550 51117
= 51118 1
+ 551 51103
+ 550 27986
+ 50947 51121
= 51122 50955
refl 51120
law 51124
subst 51123 51103 51055 51104 51125
+ 550 50955
+ 50947 9039
= 51127 51128
spec 11195 551 11196
spec 51129 7342 51130
subst 51119 51120 51056 51126 51131
= 50797 9039
= 50796 1
* 550 1250
* 602 1202
= 51136 1
+ 2541 5799
+ 22974 3385
= 51139 1
+ 551 5799
+ 50947 3385
= 51142 50955
refl 51141
law 51144
subst 51143 5799 7342 51106 51145
+ 1 3385
= 51139 51147
refl 51138
law 51149
subst 51148 2541 551 50983 51150
subst 51140 51141 51115 51146 51151
* 602 25
+ 22974 2965
= 51153 51154
spec 50884 5 50885
spec 51155 127 51156
subst 51137 51138 51115 51152 51157
= 50796 2965
spec 15843 5 15844
refl 50803
law 51161
subst 51159 150 1250 51160 51162
subst 51134 51135 51115 51158 51163
refl 50804
law 51165
subst 51133 50803 51115 51164 51166
subst 50809 51116 51056 51132 51167
subst 50809 51056 50810 51114 51168
subst 50809 50810 50806 51054 51169
mp 50807 50808 51170
intro 51171
mp 50801 50802 51172
intro 51173
mp 12990 4256 51174
intro 51175
gen 51176
mp 50509 4256 51177
intro 51178
dne 51179
mp 12910 4256 51180
intro 51181
gen 51182
mp 50512 4256 51183
intro 51184
dne 51185
mp 47747 4256 51186
intro 51187
gen 51188
mp 818 4256 51189
intro 51190
dne 51191
mp 47740 4256 51192
intro 51193
gen 51194
mp 821 4256 51195
intro 51196
dne 51197
intro 51198
intro 51199
gen 51200
gen 51201
gen 51202
gen 51203
mp 844 50795 51204
intro 51205
+ 127 161
= 847 51207
imp 51208 89
all 51209
imp 51210 89
= 847 161
imp 51212 89
all 51213
imp 51214 89
= 814 6651
imp 51216 89
all 51217
imp 51218 89
= 814 142
imp 51220 89
all 51221
imp 51222 89
imp 51219 51223
imp 5559 51224
= 1335 18
imp 51226 89
all 51227
imp 51228 89
= 1335 17
imp 51230 89
all 51231
imp 51232 89
imp 51229 51233
imp 48122 51234
all 51235
spec 798 127 4256
spec 51236 17 51237
spec 51225 163 51238
= 163 163
spec 51213 5 4256
refl 163
law 51242
mp 51240 51241 51243
intro 51244
mp 51215 51239 51245
= 703 800
spec 51209 1 4256
= 1 51207
refl 800
law 51250
subst 51249 800 801 4256 51251
+ 0 845
= 1 51253
= 51253 1
+ 0 649
spec 3 649 4256
= 51253 2
refl 801
law 51259
subst 51258 703 649 6508 51260
subst 51255 51256 649 51257 51261
subst 51254 801 649 51262 51260
subst 5641 649 801 51263 6508
subst 5641 801 800 51252 51264
mp 51247 51248 51265
intro 51266
mp 51211 51246 51267
mp 872 4256 51268
intro 51269
gen 51270
mp 804 4256 51271
intro 51272
dne 51273
mp 781 4256 51274
intro 51275
gen 51276
mp 807 4256 51277
intro 51278
dne 51279
intro 51280
gen 51281
gen 51282
mp 811 51206 51283
intro 51284
= 703 41377
imp 51286 89
all 51287
imp 51288 89
= 847 18
imp 51290 89
all 51291
imp 51292 89
imp 51293 47156
imp 49115 51294
= 814 18
imp 51296 89
all 51297
imp 51298 89
imp 51299 5559
imp 48758 51300
all 51301
spec 793 17 4256
spec 51302 1 51303
spec 51295 5 51304
mp 789 51305 4256
subst 47156 8 13 41601 4256
mp 51289 51306 51307
intro 51308
intro 51309
gen 51310
gen 51311
gen 51312
mp 799 51285 51313
intro 51314
= 847 1223
imp 51316 89
all 51317
+ 15840 1
= 51319 142
imp 51320 89
all 51321
imp 51322 89
spec 102 142 4256
subst 48122 0 17 50205 51324
intro 51325
= 128 0
imp 51327 89
all 51328
imp 51329 89
spec 664 17 4256
= 17280 9977
imp 51332 89
all 51333
imp 51334 89
+ 0 5
= 6652 51336
imp 51337 89
all 51338
imp 51339 89
= 143 0
imp 51341 89
all 51342
imp 51343 89
imp 51340 51344
= 13348 18
imp 51346 89
all 51347
imp 51348 89
imp 51349 40009
all 51350
spec 181 17 4256
spec 51351 0 51352
spec 51345 127 51353
= 51319 9977
imp 51355 89
all 51356
imp 51357 89
= 17280 15840
imp 51359 89
all 51360
imp 51361 89
= 48018 14071
imp 51363 89
all 51364
imp 51365 89
+ 14071 1
= 51367 5
imp 51368 89
all 51369
imp 51370 89
imp 51371 48030
imp 51366 51372
+ 0 127
spec 48043 1223 48044
spec 51373 51374 51375
= 1204 1223
= 15800 1
imp 51378 48030
spec 125 1204 4256
spec 51379 1223 51380
= 1 15840
refl 1223
law 51383
subst 51382 1223 1204 15845 51384
mp 51377 51381 51385
mp 51362 51376 51386
= 143 9977
imp 51388 89
all 51389
imp 51390 89
= 51367 255
imp 51392 89
all 51393
imp 51394 89
imp 5203 51371
imp 51395 51396
+ 14073 1
= 51398 17
imp 51399 89
all 51400
imp 51401 89
= 51398 5
imp 51403 89
all 51404
imp 51405 89
imp 123 51406
imp 51402 51407
all 51408
spec 140 1223 4256
spec 51409 127 51410
spec 51397 51374 51411
mp 51323 51412 4256
= 127 51374
spec 40958 51374 40959
= 1 9977
spec 3 127 4256
refl 51374
law 51418
subst 51416 51374 127 51417 51419
mp 51414 51415 51420
mp 51391 51413 51421
mp 51358 51387 51422
mp 51335 51354 51423
mp 51330 51331 51424
mp 696 51326 51425
intro 51426
= 47286 142
imp 51428 89
all 51429
imp 51430 89
= 51319 812
imp 51432 89
all 51433
imp 51434 89
= 51367 29779
imp 51436 89
all 51437
imp 51438 89
+ 29779 1
= 51440 5
imp 51441 89
all 51442
imp 51443 89
imp 51444 51371
imp 51439 51445
spec 51409 847 51410
spec 51446 127 51447
= 1223 847
= 15840 1
imp 51450 51371
spec 125 1223 4256
spec 51451 847 51452
= 1 812
refl 847
law 51455
subst 51454 847 1223 4256 51456
mp 51449 51453 51457
mp 51435 51448 51458
= 49606 142
imp 51460 89
all 51461
imp 51462 89
= 47286 29781
imp 51464 89
all 51465
imp 51466 89
= 51440 5574
imp 51468 89
all 51469
imp 51470 89
+ 5574 1
= 51472 5
imp 51473 89
all 51474
imp 51475 89
imp 51476 51444
imp 51471 51477
+ 5799 1
= 51479 17
imp 51480 89
all 51481
imp 51482 89
= 51479 5
imp 51484 89
all 51485
imp 51486 89
imp 123 51487
imp 51483 51488
all 51489
spec 140 847 4256
spec 51490 845 51491
spec 51478 127 51492
= 6587 392
imp 51494 89
all 51495
imp 51496 89
= 51440 1333
imp 51498 89
all 51499
imp 51500 89
imp 123 51501
imp 51497 51502
= 9039 550
imp 51504 89
all 51505
imp 51506 89
+ 22963 1
= 51508 2541
imp 51509 89
all 51510
imp 51511 89
imp 123 51512
imp 51507 51513
all 51514
= 11192 127
imp 51516 89
all 51517
imp 51518 89
+ 22974 1
= 51520 163
imp 51521 89
all 51522
imp 51523 89
imp 123 51524
imp 51519 51525
all 51526
all 51527
spec 172 142 4256
spec 51528 142 51529
spec 51515 1 51530
spec 51503 5 51531
spec 107 142 4256
mp 48056 51532 51533
imp 1521 1517
spec 221 5 4256
spec 51535 1 51536
mp 215 51537 4256
mp 219 51534 51538
mp 51467 51493 51539
= 845 127
= 29781 1
imp 51542 51476
spec 125 845 4256
spec 51543 127 51544
mp 51541 51545 4256
mp 51463 51540 51546
mp 51431 51459 51547
mp 51323 51427 51548
mp 49119 4256 51549
intro 51550
= 1335 142
imp 51552 89
all 51553
imp 51554 89
spec 51553 1 4256
= 47901 15840
= 30535 13428
= 1333 142
imp 51558 51559
+ 1 22963
= 51561 13
= 22963 5
imp 51562 51563
all 51564
spec 46 814 4256
spec 51565 127 51566
spec 51560 142 51567
= 1334 1
+ 29781 814
+ 5574 1333
= 51571 1
* 255 25
* 392 150
= 51574 1
= 51574 1335
refl 51573
law 51577
subst 51576 25 5 4256 51578
subst 51575 812 15840 4256 51579
= 1 51574
* 392 128
+ 5574 1335
= 51582 51583
* 550 8
+ 2541 2543
= 51585 51586
all 51587
spec 74 255 4256
spec 51588 17 51589
spec 51584 1 51590
subst 51581 51573 51570 51591 51578
subst 51572 51573 15840 51580 51592
= 1334 30535
= 1 5574
refl 29781
law 51596
subst 51595 29781 142 4256 51597
refl 47901
law 51599
subst 51594 142 29781 51598 51600
subst 51569 51570 15840 51593 51601
mp 51557 51568 51602
mp 49116 51556 51603
intro 51604
mp 51555 4256 51605
intro 51606
gen 51607
mp 122 4256 51608
intro 51609
dne 51610
mp 49119 4256 51611
intro 51612
mp 215 51551 51613
intro 51614
dne 51615
mp 49119 4256 51616
intro 51617
gen 51618
mp 51318 4256 51619
intro 51620
dne 51621
mp 49115 4256 51622
intro 51623
gen 51624
mp 780 4256 51625
intro 51626
dne 51627
intro 51628
intro 51629
gen 51630
gen 51631
gen 51632
mp 794 51315 51633
intro 51634
mp 761 4256 4256
intro 51636
intro 51637
mp 763 4256 51638
intro 51639
dne 51640
mp 474 4256 4256
intro 51642
intro 51643
mp 760 51641 51644
intro 51645
dne 51646
mp 474 4256 51647
mp 763 4256 50319
intro 51649
dne 51650
mp 751 4256 51651
imp 755 751
imp 885 51653
all 51654
imp 51655 89
imp 1392 51656
imp 51657 89
imp 51658 89
imp 46523 51659
mp 51658 4256 4256
intro 51661
intro 51662
mp 51660 4256 51663
intro 51664
dne 51665
mp 51655 4256 4256
intro 51667
intro 51668
mp 51657 51666 51669
intro 51670
dne 51671
spec 51654 1 51672
mp 755 51673 4256
mp 751 51674 4256
intro 51675
intro 51676
gen 51677
mp 767 51652 51678
intro 51679
mp 770 51648 51680
intro 51681
intro 51682
gen 51683
gen 51684
gen 51685
mp 777 51635 51686
intro 51687
+ 6597 1
= 51689 43848
imp 51690 89
all 51691
imp 51692 89
= 6652 18
imp 51694 89
all 51695
imp 51696 89
imp 51697 37993
all 51698
spec 181 5 4256
spec 51699 1 51700
spec 179 51 51701
= 184 43848
imp 51703 89
all 51704
imp 51705 89
= 51689 183
imp 51707 89
all 51708
imp 51709 89
+ 6602 1
= 51711 276
imp 51712 89
all 51713
imp 51714 89
= 51711 5
imp 51716 89
all 51717
imp 51718 89
imp 5213 51719
imp 51715 51720
+ 6639 1
= 51722 17
imp 51723 89
all 51724
imp 51725 89
= 51722 5
imp 51727 89
all 51728
imp 51729 89
imp 123 51730
imp 51726 51731
all 51732
spec 140 43848 4256
spec 51733 6 51734
spec 51721 37805 51735
= 43848 6
imp 43851 51719
spec 125 43848 4256
spec 51738 6 51739
refl 6
law 51741
subst 45482 6 11248 43863 51742
subst 43851 11248 6 51743 43849
mp 51737 51740 51744
mp 51710 51736 51745
= 7 43848
imp 51747 89
all 51748
imp 51749 89
imp 201 5213
imp 49913 51751
spec 40239 208 40240
spec 51752 37805 51753
mp 188 51754 4256
= 208 37805
imp 43873 201
spec 125 208 4256
spec 51757 37805 51758
subst 43876 37805 445 43875 43889
subst 43873 445 37805 51760 43891
mp 51756 51759 51761
mp 51750 51755 51762
mp 51706 51746 51763
mp 51693 51702 51764
intro 51765
gen 51766
gen 51767
mp 747 51688 51768
intro 51769
imp 715 89
all 51771
imp 51772 89
imp 49602 89
all 51774
imp 51775 89
spec 51774 1 4256
imp 919 49602
imp 960 49629
all 51779
imp 49722 49655
all 51781
all 51782
spec 719 127 4256
spec 51783 17 51784
spec 51780 5 51785
spec 51778 1 51786
mp 686 51787 4256
mp 715 51777 51788
intro 51789
mp 51776 4256 51790
intro 51791
gen 51792
mp 688 4256 51793
intro 51794
dne 51795
mp 51773 4256 51796
intro 51797
gen 51798
mp 691 50118 51799
intro 51800
dne 51801
mp 742 4256 51802
intro 51803
= 5 5
imp 206 51805
+ 59 17
= 51807 17
imp 51808 89
all 51809
imp 51810 89
imp 51811 89
imp 201 51812
imp 51813 89
imp 449 51814
imp 51815 89
imp 51806 51816
imp 51817 89
spec 740 5 4256
intro 6488
mp 51806 4256 51820
mp 51815 51821 50178
intro 51822
mp 51818 51819 51823
intro 51824
mp 742 4256 51825
intro 51826
mp 207 51804 51827
intro 51828
dne 51829
gen 51830
gen 51831
mp 744 51770 51832
intro 51833
mp 698 4256 50209
mp 681 4256 50202
spec 706 5 4256
mp 685 4256 49737
intro 51838
dne 51839
mp 683 51837 51840
intro 51841
mp 708 51836 51842
intro 51843
intro 51844
mp 712 51835 51845
intro 51846
intro 51847
gen 51848
gen 51849
gen 51850
gen 51851
mp 720 51834 51852
intro 51853
imp 49535 89
all 51855
imp 51856 89
imp 49547 89
all 51858
imp 51859 89
= 7 183
imp 51861 89
all 51862
imp 51863 89
+ 44601 5
= 51865 142
imp 51866 89
all 51867
imp 51868 89
imp 51869 89
imp 51864 51870
imp 51871 89
imp 51872 89
all 51873
spec 532 1 4256
spec 531 17 51875
+ 1908 1
= 51877 255
imp 51878 89
imp 42946 51879
imp 51880 89
imp 51881 89
all 51882
imp 51883 89
imp 51884 89
all 51885
imp 51886 89
+ 261 1
= 51888 392
imp 51889 89
imp 4950 51890
imp 51891 89
imp 51892 89
all 51893
imp 51894 89
imp 51895 89
all 51896
imp 51897 89
spec 51896 1 4256
imp 280 51867
imp 51900 89
spec 51882 5 4256
mp 280 4256 4256
mp 51866 51903 4256
intro 51904
mp 51901 51902 51905
intro 51906
mp 51884 51899 51907
intro 51908
mp 51898 4256 51909
intro 51910
gen 51911
mp 51868 4256 51912
intro 51913
dne 51914
intro 51915
mp 51869 4256 4256
intro 51917
intro 51918
mp 51871 4256 51919
intro 51920
dne 51921
mp 51869 51916 51922
intro 51923
mp 51864 4256 4256
intro 51925
intro 51926
mp 51871 4256 51927
intro 51928
dne 51929
mp 51864 51924 51930
intro 51931
mp 51872 51932 4256
mp 51887 4256 51933
intro 51934
gen 51935
mp 51874 51876 51936
intro 51937
dne 51938
subst 51860 208 5 44618 51939
mp 51857 4256 51940
intro 51941
gen 51942
mp 211 44600 51943
intro 51944
dne 51945
intro 51946
gen 51947
gen 51948
mp 695 51854 51949
intro 51950
spec 213 1 4256
mp 207 51952 50176
intro 51953
gen 51954
mp 677 51951 51955
intro 51956
mp 102 4256 48922
spec 92 1 4256
mp 92 4256 51959
intro 4256
intro 51961
gen 51962
mp 668 51960 51963
intro 51964
mp 671 51958 51965
intro 51966
gen 51967
mp 675 51957 51968
intro 51969
spec 228 0 48461
mp 663 51971 4256
mp 112 51972 7535
intro 51973
gen 51974
mp 665 51970 51975
intro 51976
imp 7014 89
= 127 6320
imp 51979 89
imp 7055 51980
imp 51981 89
imp 51982 89
all 51983
imp 51984 89
s 44469
= 7 51986
imp 51987 89
all 51988
imp 51989 89
* 1 51986
+ 51991 5
= 127 51992
imp 51993 89
all 51994
imp 51995 89
imp 51996 89
imp 51990 51997
imp 51998 89
imp 51999 89
all 52000
imp 38929 89
all 52002
imp 52003 89
all 52004
spec 543 5 4256
spec 52005 1 52006
spec 541 127 52007
= 142 6368
imp 52009 89
imp 7155 52010
imp 52011 89
imp 52012 89
all 52013
imp 52014 89
spec 52013 1 4256
= 142 380
imp 52017 89
all 52018
imp 52019 89
imp 52020 89
imp 378 52021
imp 52022 89
= 392 3984
imp 52024 89
all 52025
imp 52026 89
imp 52027 89
imp 3983 52028
imp 52029 89
imp 32317 52030
imp 4056 52031
all 52032
all 52033
= 184 3898
imp 52035 89
all 52036
imp 52037 89
+ 3903 17
= 142 52039
imp 52040 89
all 52041
imp 52042 89
imp 52043 89
imp 52038 52044
imp 52045 89
imp 52046 89
imp 52034 52047
imp 52048 89
imp 52049 89
imp 52023 52050
imp 52051 89
imp 52052 89
all 52053
imp 52054 89
spec 7053 17 4256
= 372 33850
imp 52057 89
all 52058
imp 52059 89
+ 33855 51
= 127 52061
imp 52062 89
all 52063
imp 52064 89
imp 52065 89
imp 52060 52066
imp 52067 89
* 396 142
s 52069
= 605 52070
imp 52071 89
all 52072
imp 52073 89
* 1 52070
+ 52075 603
= 255 52076
imp 52077 89
all 52078
imp 52079 89
imp 52080 89
imp 52074 52081
imp 52082 89
imp 1805 52083
imp 601 52084
all 52085
all 52086
imp 52087 52000
imp 52088 89
imp 52089 89
imp 52068 52090
imp 52091 89
spec 52053 5 4256
mp 52068 4256 4256
= 416 2475
imp 52095 89
all 52096
imp 52097 89
* 38616 255
s 52099
= 3979 52100
imp 52101 89
all 52102
imp 52103 89
* 1 52100
+ 52105 3977
= 392 52106
imp 52107 89
all 52108
imp 52109 89
imp 52110 89
imp 52104 52111
imp 52112 89
imp 39558 52113
imp 52098 52114
* 396 392
s 52116
= 6292 52117
imp 52118 89
all 52119
imp 52120 89
* 1 52117
+ 52122 6290
= 550 52123
imp 52124 89
all 52125
imp 52126 89
imp 52127 89
imp 52121 52128
imp 52129 89
imp 1666 52130
imp 4448 52131
all 52132
spec 52133 5 4256
spec 52115 1 52134
= 9039 2493
imp 52136 89
all 52137
imp 52138 89
imp 39787 5213
imp 21979 52140
spec 40239 392 40240
spec 52141 545 52142
mp 601 52143 4256
spec 117 392 4256
mp 52139 52144 52145
mp 4109 52135 52146
mp 1805 52147 4256
intro 52148
intro 52149
gen 52150
gen 52151
mp 52087 4256 52152
mp 51999 52153 4256
intro 52154
mp 52089 52094 52155
intro 52156
mp 52092 52093 52157
intro 52158
mp 52055 52056 52159
intro 52160
mp 7055 4256 52161
* 2009 17
s 52163
= 395 52164
imp 52165 89
all 52166
imp 52167 89
* 1 52164
+ 52169 393
= 127 52170
imp 52171 89
all 52172
imp 52173 89
imp 52174 89
imp 52168 52175
imp 52176 89
= 254 52164
imp 52178 89
all 52179
imp 52180 89
+ 52169 142
= 127 52182
imp 52183 89
all 52184
imp 52185 89
imp 52186 89
imp 52181 52187
imp 52188 89
= 1973 22214
imp 52190 89
all 52191
imp 52192 89
+ 22219 255
= 142 52194
imp 52195 89
all 52196
imp 52197 89
imp 52198 89
imp 52193 52199
imp 52200 89
= 7 22214
imp 52202 89
all 52203
imp 52204 89
+ 22219 5
= 142 52206
imp 52207 89
all 52208
imp 52209 89
imp 52210 89
imp 52205 52211
imp 52212 89
imp 52213 7166
imp 52201 52214
* 2785 142
s 52216
= 184 52217
imp 52218 89
all 52219
imp 52220 89
* 1 52217
+ 52222 17
= 255 52223
imp 52224 89
all 52225
imp 52226 89
imp 52227 89
imp 52221 52228
imp 52229 89
= 7 52217
imp 52231 89
all 52232
imp 52233 89
+ 52222 5
= 255 52235
imp 52236 89
all 52237
imp 52238 89
imp 52239 89
imp 52234 52240
imp 52241 89
imp 52242 119
imp 52230 52243
all 52244
imp 39558 119
imp 39546 52246
all 52247
all 52248
= 550 344
imp 52250 89
all 52251
imp 52252 89
imp 52253 89
imp 342 52254
imp 52255 89
= 550 356
imp 52257 89
all 52258
imp 52259 89
imp 52260 89
imp 355 52261
imp 52262 89
imp 52263 119
imp 52256 52264
all 52265
all 52266
all 52267
spec 369 17 4256
spec 52268 5 52269
spec 52249 253 52270
spec 52245 127 52271
spec 52215 6320 52272
mp 52189 52273 4256
= 1973 256
imp 52275 89
all 52276
imp 52277 89
= 2575 545
imp 52279 89
all 52280
imp 52281 89
= 7 3883
imp 52283 89
all 52284
imp 52285 89
+ 3888 5
= 142 52287
imp 52288 89
all 52289
imp 52290 89
imp 52291 89
imp 52286 52292
imp 52293 89
= 553 22214
imp 52295 89
all 52296
imp 52297 89
+ 22219 551
= 142 52299
imp 52300 89
all 52301
imp 52302 89
imp 52303 89
imp 52298 52304
imp 52305 89
imp 52294 52306
imp 52282 52307
imp 4109 52084
all 52309
spec 52310 142 4256
spec 52308 1 52311
spec 107 253 4256
mp 52278 52312 52313
mp 51999 52314 4256
mp 52177 52274 52315
mp 51979 52162 52316
intro 52317
mp 51982 52016 52318
intro 52319
mp 52015 4256 52320
intro 52321
gen 52322
mp 52001 52008 52323
intro 52324
dne 52325
intro 52326
mp 585 4256 4256
intro 52328
intro 52329
mp 587 4256 52330
intro 52331
dne 52332
mp 585 52327 52333
intro 52334
mp 569 4256 4256
intro 52336
intro 52337
mp 587 4256 52338
intro 52339
dne 52340
mp 569 52335 52341
intro 52342
mp 588 4256 4256
intro 52344
intro 52345
mp 590 4256 52346
intro 52347
dne 52348
mp 588 52343 52349
intro 52350
mp 590 4256 39448
intro 52352
dne 52353
mp 387 52351 52354
intro 52355
mp 591 52356 4256
mp 51985 4256 52357
intro 52358
gen 52359
mp 593 4256 52360
intro 52361
dne 52362
mp 51978 4256 52363
intro 52364
gen 52365
mp 596 4256 52366
intro 52367
dne 52368
intro 52369
gen 52370
gen 52371
gen 52372
mp 660 51977 52373
intro 52374
imp 331 89
all 52376
+ 1622 5
= 52378 17
imp 52379 89
all 52380
imp 52381 89
imp 52382 89
imp 355 52383
imp 52384 89
imp 52385 89
all 52386
imp 52387 89
* 208 5
spec 532 52389 4256
spec 52388 17 52390
imp 363 89
all 52392
imp 52393 89
spec 52392 1 4256
= 52378 255
imp 52396 89
all 52397
imp 52398 89
imp 52399 89
imp 355 52400
imp 52401 89
imp 52402 363
* 1556 1
+ 52404 5
= 52405 392
imp 52406 89
all 52407
imp 52408 89
imp 52409 89
imp 32238 52410
imp 52411 89
imp 52412 32247
all 52413
= 324 550
imp 52415 89
all 52416
imp 52417 89
imp 52418 89
imp 313 52419
imp 52420 89
imp 52421 32257
all 52422
all 52423
spec 537 127 4256
spec 52424 17 52425
spec 52414 5 52426
spec 52403 1 52427
mp 331 52428 4256
mp 322 52395 52429
intro 52430
mp 52394 4256 52431
intro 52432
gen 52433
mp 52377 52391 52434
intro 52435
dne 52436
gen 52437
gen 52438
gen 52439
mp 544 52375 52440
intro 52441
mp 313 4256 4256
intro 52443
intro 52444
mp 330 4256 52445
intro 52446
dne 52447
mp 313 4256 52448
mp 328 4256 4256
intro 52450
intro 52451
mp 330 4256 52452
intro 52453
dne 52454
spec 346 1 4256
+ 40864 17
= 52457 42
= 1622 343
spec 66 309 4256
spec 52459 1 52460
refl 324
law 52462
subst 52458 323 314 52461 52463
= 1 52457
subst 52465 324 142 4256 52463
subst 18245 324 315 52464 52466
mp 316 52456 52467
intro 52468
mp 348 4256 52469
intro 52470
gen 52471
mp 327 52455 52472
intro 52473
dne 52474
mp 319 52449 52475
intro 52476
intro 52477
gen 52478
gen 52479
gen 52480
gen 52481
mp 538 52442 52482
intro 52483
= 294 183
imp 52485 89
all 52486
imp 52487 89
imp 52488 89
imp 293 52489
imp 52490 89
imp 52491 89
all 52492
imp 52493 89
imp 531 52494
all 52495
= 51865 0
imp 52497 89
all 52498
imp 52499 89
imp 52500 89
imp 51864 52501
imp 52502 89
imp 52503 89
all 52504
imp 52505 89
ind 531
+ 58 0
= 52508 0
imp 52509 89
all 52510
imp 52511 89
imp 52512 89
imp 520 52513
imp 52514 89
spec 52504 0 4256
* 208 0
+ 52517 0
= 52518 0
spec 52510 0 4256
* 6 0
+ 52521 0
= 52522 1
mul0 208
law 52524
add0 52517
law 52526
subst 52523 52517 0 52525 52527
mp 52519 52520 52528
intro 52529
mp 52512 45420 52530
intro 52531
mp 52515 52516 52532
intro 52533
mp 52506 52507 52534
+ 264 5
= 52536 276
imp 52537 89
all 52538
imp 52539 89
imp 52540 89
imp 42946 52541
imp 52542 89
imp 52543 89
all 52544
imp 52545 89
mp 525 4256 4256
intro 52547
intro 52548
mp 527 4256 52549
intro 52550
dne 52551
+ 44017 5
= 52553 253
imp 52554 89
all 52555
imp 52556 89
imp 52557 89
imp 4950 52558
imp 52559 89
imp 52560 89
all 52561
imp 52562 89
= 6 276
imp 52564 89
= 38992 253
imp 52566 89
all 52567
imp 52568 89
+ 264 183
= 52570 276
imp 52571 89
all 52572
imp 52573 89
imp 52574 89
imp 52569 52575
imp 52576 89
spec 52561 6 4256
imp 43847 89
= 38997 5
imp 52580 89
all 52581
imp 52582 89
imp 52579 52583
imp 5213 52584
spec 225 6 4256
spec 52585 276 52586
mp 40188 52587 4256
mp 52565 52588 4256
mp 52569 4256 52589
+ 281 6
= 52591 183
spec 52572 1 4256
+ 261 183
= 52594 1
s 294
+ 261 17
s 52597
= 52598 208
refl 52596
law 52600
subst 52599 294 17 4256 52601
addS 281 5
law 52603
subst 52595 52596 183 52602 52604
mp 52592 52593 52605
intro 52606
mp 52574 52590 52607
intro 52608
mp 52577 52578 52609
intro 52610
mp 52563 4256 52611
intro 52612
+ 264 0
= 52614 276
imp 52615 89
all 52616
imp 52617 89
imp 52618 89
imp 40978 52619
imp 52620 89
spec 52561 0 4256
spec 520 127 4256
mp 40978 4256 52623
* 276 208
+ 52625 0
= 52626 183
spec 52616 208 4256
* 253 6
+ 52629 0
= 52630 1
+ 281 276
+ 261 253
= 52633 1
+ 64 1
+ 64 183
= 52635 52636
subst 45482 6 276 4256 51742
refl 276
law 52639
subst 4714 276 6 52638 52640
+ 58 6
refl 52642
law 52643
subst 52637 6 276 52641 52644
subst 52634 52591 183 52605 52645
mulS 276 1
law 52647
add0 52625
law 52649
subst 52631 52625 52632 52648 52650
subst 52631 52632 183 52646 52651
mp 52627 52628 52652
intro 52653
mp 52618 52624 52654
intro 52655
mp 52621 52622 52656
intro 52657
mp 52563 4256 52658
intro 52659
mp 52565 52613 52660
intro 52661
dne 52662
mp 52563 4256 52663
intro 52664
gen 52665
mp 524 52552 52666
intro 52667
dne 52668
intro 52669
mp 293 4256 4256
intro 52671
intro 52672
mp 527 4256 52673
intro 52674
dne 52675
mp 293 52670 52676
mp 52546 4256 52677
intro 52678
gen 52679
mp 530 4256 52680
intro 52681
dne 52682
intro 52683
gen 52684
mp 52496 52535 52685
gen 52686
mp 533 52484 52687
intro 52688
gen 50198
mp 521 52689 52690
intro 52691
= 51 380
imp 52693 89
all 52694
imp 52695 89
imp 52696 89
imp 378 52697
imp 52698 89
= 51 315
imp 52700 89
all 52701
imp 52702 89
imp 52703 89
imp 313 52704
imp 52705 89
s 6497
+ 52707 1
= 52708 398
imp 52709 89
all 52710
imp 52711 89
+ 403 6497
= 51 52713
imp 52714 89
all 52715
imp 52716 89
imp 52717 89
imp 52712 52718
imp 52719 89
imp 52706 52720
imp 391 52721
all 52722
all 52723
imp 52699 89
imp 52724 52725
imp 52726 89
imp 52727 89
imp 52699 52728
imp 52729 89
imp 52730 89
all 52731
imp 52732 89
spec 513 51 4256
* 183 51
s 52735
= 7 52736
imp 52737 89
all 52738
imp 52739 89
* 1 52736
+ 52741 5
= 51 52742
imp 52743 89
all 52744
imp 52745 89
imp 52746 89
imp 52740 52747
imp 52748 89
s 9114
+ 52750 1
* 396 51
s 52752
= 52751 52753
imp 52754 89
all 52755
imp 52756 89
* 1 52753
+ 52758 9114
= 51 52759
imp 52760 89
all 52761
imp 52762 89
imp 52763 89
imp 52757 52764
imp 52765 89
imp 52749 52766
imp 391 52767
all 52768
all 52769
imp 37607 89
imp 52770 52771
imp 52772 89
imp 52773 89
imp 37607 52774
imp 52775 89
spec 52731 51 4256
mp 52770 4256 40252
mp 37607 52778 37823
intro 52779
mp 52773 37824 52780
intro 52781
mp 52776 52777 52782
intro 52783
mp 52733 52734 52784
intro 52785
gen 52786
mp 516 52692 52787
intro 52788
spec 477 1 4256
spec 476 51 52790
mp 482 52791 4256
mp 97 52792 48636
intro 52793
gen 52794
mp 484 52789 52795
intro 52796
imp 207 136
imp 789 52798
spec 463 5 4256
spec 52799 1 52800
mp 460 52801 4256
mp 207 52802 4256
mp 123 47853 52803
spec 463 1 4256
spec 462 5 52805
mp 474 52806 4256
mp 10448 52807 4256
mp 219 52804 52808
mp 119 4256 52809
intro 52810
subst 119 0 5 48916 4256
intro 52812
= 48 17
imp 52814 89
all 52815
imp 52816 89
spec 469 5 4256
subst 751 1 0 4256 4256
mp 52817 52818 52819
mp 721 52813 52820
subst 1160 1 5 52821 6243
mp 119 4256 52822
intro 52823
mp 207 52811 52824
intro 52825
dne 52826
mp 119 4256 52827
intro 52828
subst 962 0 1 9113 4256
intro 52830
spec 469 1 4256
subst 474 5 0 4256 4256
mp 468 52832 52833
mp 206 52831 52834
mp 119 4256 52835
intro 52836
mp 10448 52829 52837
intro 52838
dne 52839
intro 52840
intro 52841
gen 52842
gen 52843
mp 478 52797 52844
intro 52845
= 1 1280
refl 48
law 52848
subst 52847 48 5 4256 52849
subst 962 48 0 47775 52850
mp 721 4256 52851
intro 52852
gen 52853
mp 467 4256 52854
intro 52855
dne 52856
intro 52857
gen 52858
mp 470 52846 52859
intro 52860
all 7459
imp 52862 89
= 128 163
imp 52864 89
all 52865
imp 52866 89
= 143 161
imp 52868 89
all 52869
imp 52870 89
= 162 5
imp 52872 89
all 52873
imp 52874 89
imp 52875 1699
imp 52871 52876
spec 40012 70 40013
spec 52877 5 52878
= 143 845
imp 52880 89
all 52881
imp 52882 89
imp 449 52883
spec 455 17 4256
spec 52884 1 52885
mp 449 52886 7542
mp 52867 52879 52887
imp 50471 52875
spec 125 70 4256
spec 52889 5 52890
mp 457 52891 4256
mp 52863 52888 52892
intro 52893
= 163 703
subst 52895 1 0 4256 48575
subst 50471 3027 0 21071 52896
subst 962 70 0 52897 50484
mp 721 4256 52898
intro 52899
mp 207 52894 52900
mp 132 4256 52901
intro 52902
gen 52903
mp 459 4256 52904
intro 52905
dne 52906
intro 52907
intro 52908
gen 52909
gen 52910
mp 464 52861 52911
intro 52912
+ 3039 1
= 52914 69
imp 52915 89
all 52916
imp 52917 89
= 25 3039
imp 52919 89
all 52920
imp 52921 89
= 128 3026
imp 52923 89
all 52924
imp 52925 89
+ 3026 1
= 52927 5
imp 52928 89
all 52929
imp 52930 89
imp 52931 136
imp 52926 52932
spec 37996 30663 37997
spec 52933 59 52934
= 5 30663
imp 962 136
spec 125 5 4256
spec 52937 30663 52938
= 1 3039
refl 30663
law 52941
subst 52940 30663 5 6245 52942
mp 52936 52939 52943
mp 52922 52935 52944
= 52927 163
imp 52946 89
all 52947
imp 52948 89
imp 449 52949
imp 42968 52950
= 162 845
imp 52952 89
all 52953
imp 52954 89
imp 123 52955
imp 40970 52956
all 52957
= 49606 163
imp 52959 89
all 52960
imp 52961 89
imp 123 52962
imp 49905 52963
all 52964
all 52965
spec 172 5 4256
spec 52966 5 52967
spec 52958 51 52968
spec 52951 1 52969
mp 40180 52970 40182
mp 449 52971 4256
mp 52918 52945 52972
intro 52973
gen 52974
gen 52975
mp 456 52913 52976
intro 52977
= 254 33850
imp 52979 89
all 52980
imp 52981 89
+ 33855 142
= 127 52983
imp 52984 89
all 52985
imp 52986 89
imp 52987 89
imp 52982 52988
imp 52989 89
imp 33875 5325
imp 52990 52991
spec 33904 17 33926
spec 52992 51 52993
mp 428 52994 4256
mp 387 52995 4256
intro 52996
mp 428 4256 4256
intro 52998
intro 52999
mp 430 4256 53000
intro 53001
dne 53002
mp 428 52997 53003
intro 53004
mp 415 4256 4256
intro 53006
intro 53007
mp 430 4256 53008
intro 53009
dne 53010
mp 415 53005 53011
intro 53012
mp 431 4256 4256
intro 53014
intro 53015
mp 433 4256 53016
intro 53017
dne 53018
mp 431 53013 53019
intro 53020
mp 433 4256 39448
intro 53022
dne 53023
mp 387 53021 53024
intro 53025
mp 434 53026 4256
mp 8003 4256 53027
intro 53028
gen 53029
mp 436 4256 53030
intro 53031
dne 53032
mp 2767 4256 53033
intro 53034
gen 53035
mp 439 4256 53036
intro 53037
dne 53038
intro 53039
gen 53040
gen 53041
mp 444 52978 53042
intro 53043
+ 1622 17
= 53045 255
imp 53046 89
all 53047
imp 53048 89
imp 53049 89
imp 342 53050
imp 53051 89
+ 41031 127
= 53053 392
imp 53054 89
all 53055
imp 53056 89
imp 53057 89
imp 40845 53058
imp 53059 89
= 7 40292
imp 53061 89
all 53062
imp 53063 89
+ 41031 5
= 53065 392
imp 53066 89
all 53067
imp 53068 89
imp 53069 89
imp 53064 53070
imp 53071 89
imp 53072 962
imp 53060 53073
+ 41043 17
= 53075 550
imp 53076 89
all 53077
imp 53078 89
imp 53079 89
imp 40321 53080
imp 53081 89
= 7 1995
imp 53083 89
all 53084
imp 53085 89
+ 41043 5
= 53087 550
imp 53088 89
all 53089
imp 53090 89
imp 53091 89
imp 53086 53092
imp 53093 89
imp 53094 119
imp 53082 53095
all 53096
= 282 602
imp 53098 89
all 53099
imp 53100 89
imp 53101 89
imp 280 53102
imp 53103 89
= 294 602
imp 53105 89
all 53106
imp 53107 89
imp 53108 89
imp 293 53109
imp 53110 89
imp 53111 119
imp 53104 53112
all 53113
all 53114
spec 306 142 4256
spec 53115 308 53116
spec 53097 5 53117
spec 53074 1 53118
+ 40297 5
= 392 53120
imp 53121 89
all 53122
imp 53123 89
imp 53124 89
imp 53064 53125
imp 53126 89
imp 53127 53072
+ 41065 5
= 53129 550
imp 53130 89
all 53131
imp 53132 89
imp 53133 89
imp 1657 53134
imp 53135 89
imp 1666 53136
all 53137
= 602 315
imp 53139 89
all 53140
imp 53141 89
imp 53142 89
imp 313 53143
imp 53144 89
= 324 602
imp 53146 89
all 53147
imp 53148 89
imp 53149 89
imp 313 53150
imp 53151 89
imp 53145 53152
all 53153
all 53154
spec 335 142 4256
spec 53155 127 53156
spec 53138 17 53157
spec 53128 5 53158
mp 351 53159 4256
mp 53052 53119 53160
spec 53128 1 53158
mp 363 53162 4256
mp 52402 53161 53163
intro 53164
intro 53165
gen 53166
gen 53167
gen 53168
gen 53169
gen 53170
mp 370 53044 53171
intro 53172
mp 321 4256 52445
intro 53174
dne 53175
mp 313 4256 53176
spec 53047 1 4256
= 52457 1
subst 53179 315 142 40786 52464
mp 325 53178 53180
intro 53181
mp 53049 4256 53182
intro 53183
gen 53184
mp 318 40779 53185
intro 53186
dne 53187
mp 328 53177 53188
intro 53189
intro 53190
gen 53191
gen 53192
gen 53193
gen 53194
mp 336 53173 53195
intro 53196
imp 266 89
all 53198
= 262 52597
= 13428 6598
= 142 127
imp 53201 53202
spec 50020 17 50021
spec 53203 261 53204
+ 44469 142
= 53206 1
+ 44017 127
+ 44469 127
= 53208 53209
= 416 256
imp 53211 89
all 53212
imp 53213 89
= 254 545
imp 53215 89
all 53216
imp 53217 89
+ 622 127
= 53219 392
+ 44017 142
= 53221 392
imp 53222 219
imp 53220 53223
imp 53218 53224
= 1973 2493
imp 53226 89
all 53227
imp 53228 89
+ 3897 142
= 53230 550
* 545 1
+ 53232 255
= 53233 550
imp 53234 219
imp 53231 53235
imp 53229 53236
all 53237
= 2575 2475
imp 53239 89
all 53240
imp 53241 89
+ 2665 255
= 53243 602
* 2493 1
+ 53245 17
= 53246 602
imp 53247 219
imp 53244 53248
imp 53242 53249
all 53250
all 53251
= 254 2477
imp 53253 89
all 53254
imp 53255 89
+ 4741 127
= 53257 1785
* 2475 1
+ 53259 17
= 53260 1785
imp 53261 219
imp 53258 53262
imp 53256 53263
all 53264
all 53265
all 53266
all 49952
spec 274 255 4256
spec 53268 142 53269
spec 53267 17 53270
spec 53252 127 53271
spec 53238 1 53272
spec 53225 5 53273
mp 53214 53274 4256
mp 266 53275 4256
mp 263 53276 4256
mp 123 47853 53277
= 1973 545
imp 53279 89
all 53280
imp 53281 89
= 53206 392
= 53208 392
imp 53284 1517
imp 53283 53285
imp 53282 53286
= 2575 2493
imp 53288 89
all 53289
imp 53290 89
+ 3897 255
= 53292 550
+ 53232 142
= 53294 550
imp 53295 219
imp 53293 53296
imp 53291 53297
all 53298
= 2494 2475
imp 53300 89
all 53301
imp 53302 89
+ 2665 392
= 53304 602
imp 53305 53248
imp 53303 53306
all 53307
all 53308
spec 53267 127 53270
spec 53309 17 53310
spec 53299 5 53311
spec 53287 1 53312
mp 260 53313 4256
mp 263 53314 4256
mp 266 53315 4256
mp 219 53278 53316
subst 722 5 1 53317 6488
subst 1160 1 5 53318 6243
refl 52597
law 53320
subst 53210 5 1 53319 53321
= 1 53219
refl 265
law 53324
subst 53323 265 255 4256 53325
subst 12930 265 52597 53322 53326
subst 53207 255 52597 53327 4256
mp 53200 53205 53328
mp 7165 4256 53329
intro 53330
gen 53331
mp 53199 4256 53332
intro 53333
dne 53334
mp 37 4256 53335
intro 53336
gen 53337
mp 285 4256 53338
intro 53339
dne 53340
intro 53341
mp 298 4256 4256
intro 53343
intro 53344
mp 300 4256 53345
intro 53346
dne 53347
mp 298 53342 53348
intro 53349
mp 300 4256 52673
intro 53351
dne 53352
mp 293 53350 53353
intro 53354
mp 301 53355 4256
intro 53356
mp 286 4256 4256
intro 53358
intro 53359
mp 288 4256 53360
intro 53361
dne 53362
mp 286 53357 53363
intro 53364
intro 51903
intro 53366
mp 288 4256 53367
intro 53368
dne 53369
mp 280 53365 53370
intro 53371
mp 289 53372 4256
intro 53373
intro 53374
gen 53375
gen 53376
gen 53377
gen 53378
mp 307 53197 53379
intro 53380
s 53206
+ 53382 1
= 53383 53206
imp 53384 89
all 53385
imp 53386 89
spec 196 262 4256
+ 53219 1
= 53389 53206
imp 53390 89
all 53391
imp 53392 89
= 53383 53219
imp 53394 89
all 53395
imp 53396 89
+ 3882 255
s 53398
+ 53399 1
* 545 17
+ 53401 142
= 53400 53402
imp 53403 89
all 53404
imp 53405 89
+ 53402 1
= 53407 5
imp 53408 89
all 53409
imp 53410 89
= 53400 5
imp 53412 89
all 53413
imp 53414 89
imp 53411 53415
imp 53406 53416
* 2493 142
+ 53418 392
s 53419
+ 53420 1
= 53421 17
imp 53422 89
all 53423
imp 53424 89
= 53421 5
imp 53426 89
all 53427
imp 53428 89
imp 123 53429
imp 53425 53430
all 53431
s 262
spec 140 53433 4256
spec 53432 265 53434
spec 53417 262 53435
+ 44469 256
+ 53437 1
= 53438 53219
imp 53439 89
all 53440
imp 53441 89
= 53383 53437
imp 53443 89
all 53444
imp 53445 89
+ 3882 545
= 53400 53447
imp 53448 89
all 53449
imp 53450 89
+ 53447 1
= 53452 5
imp 53453 89
all 53454
imp 53455 89
imp 53456 53415
imp 53451 53457
spec 53432 52633 53434
spec 53458 265 53459
+ 44469 253
+ 53461 1
= 53462 53437
imp 53463 89
all 53464
imp 53465 89
= 53383 53461
imp 53467 89
all 53468
imp 53469 89
+ 3882 256
= 53400 53471
imp 53472 89
all 53473
imp 53474 89
+ 53471 1
= 53476 5
imp 53477 89
all 53478
imp 53479 89
imp 53480 53415
imp 53475 53481
+ 261 276
spec 53432 53483 53434
spec 53482 52633 53484
= 53433 53483
= 53382 1
imp 53487 53415
spec 125 53433 4256
spec 53488 53483 53489
= 1 53461
addS 261 127
law 53492
refl 53483
law 53494
subst 53491 53483 53433 53493 53495
mp 53486 53490 53496
mp 53470 53485 53497
+ 44469 1
= 53499 44469
imp 53500 89
all 53501
imp 53502 89
+ 3882 1
= 53504 3882
imp 53505 89
all 53506
imp 53507 89
+ 3882 5
= 53476 53509
imp 53510 89
all 53511
imp 53512 89
imp 50081 53513
imp 53508 53514
+ 53418 1
= 53516 53418
imp 53517 89
all 53518
imp 53519 89
+ 53418 17
+ 53521 1
+ 53418 5
= 53522 53523
imp 53524 89
all 53525
imp 53526 89
imp 123 53527
imp 53520 53528
all 53529
+ 39314 1
= 53531 127
imp 53532 89
all 53533
imp 53534 89
+ 39314 17
+ 53536 1
= 53537 150
imp 53538 89
all 53539
imp 53540 89
imp 123 53541
imp 53535 53542
all 53543
all 53544
spec 159 261 4256
spec 53545 261 53546
spec 53530 276 53547
spec 53515 253 53548
spec 107 261 4256
mp 53503 53549 53550
mp 260 53551 4256
mp 53466 53498 53552
mp 53446 53460 53553
+ 622 1
= 53555 53219
imp 53556 89
all 53557
imp 53558 89
= 53438 622
imp 53560 89
all 53561
imp 53562 89
= 53452 53401
imp 53564 89
all 53565
imp 53566 89
+ 53401 1
= 53568 5
imp 53569 89
all 53570
imp 53571 89
imp 53572 53456
imp 53567 53573
+ 53418 2493
+ 53575 1
= 53576 17
imp 53577 89
all 53578
imp 53579 89
= 53576 5
imp 53581 89
all 53582
imp 53583 89
imp 123 53584
imp 53580 53585
all 53586
spec 140 52633 4256
spec 53587 264 53588
spec 53574 265 53589
* 256 183
+ 53591 1
= 53592 622
imp 53593 89
all 53594
imp 53595 89
= 53438 53591
imp 53597 89
all 53598
imp 53599 89
* 545 276
= 53452 53601
imp 53602 89
all 53603
imp 53604 89
+ 53601 1
= 53606 5
imp 53607 89
all 53608
imp 53609 89
imp 53610 53456
imp 53605 53611
spec 53587 52629 53588
spec 53612 264 53613
= 52633 52629
= 53437 1
imp 53616 53456
spec 125 52633 4256
spec 53617 52629 53618
= 1 53591
mulS 253 5
law 53621
refl 52629
law 53623
subst 53620 52629 52633 53622 53624
mp 53615 53619 53625
mp 53600 53614 53626
= 53606 3897
imp 53628 89
all 53629
imp 53630 89
imp 5213 53631
imp 52282 53632
= 2494 2493
imp 53634 89
all 53635
imp 53636 89
* 2493 17
+ 53638 1
= 53639 2665
imp 53640 89
all 53641
imp 53642 89
imp 123 53643
imp 53637 53644
all 53645
= 2476 127
imp 53647 89
all 53648
imp 53649 89
* 2475 17
+ 53651 1
= 53652 163
imp 53653 89
all 53654
imp 53655 89
imp 123 53656
imp 53650 53657
all 53658
all 53659
spec 172 253 4256
spec 53660 253 53661
spec 53646 6 53662
spec 53633 1 53663
mp 52278 53664 52313
mp 201 53665 4256
mp 53596 53627 53666
mp 53563 53590 53667
= 265 265
spec 53557 17 4256
mp 53669 53670 53325
intro 53671
mp 53559 53668 53672
mp 53442 53554 53673
mp 53397 53436 53674
= 265 262
= 53219 1
imp 53677 53411
spec 125 265 4256
spec 53678 262 53679
= 1 53206
refl 262
law 53682
subst 53681 262 255 4256 53683
subst 53677 255 262 53684 4256
mp 53676 53680 53685
mp 53393 53675 53686
mp 53387 53388 53687
intro 53688
mp 201 53689 38031
intro 53690
dne 53691
intro 53692
intro 53693
intro 53694
gen 53695
gen 53696
gen 53697
gen 53698
gen 53699
gen 53700
mp 275 53381 53701
intro 53702
imp 1160 89
spec 224 5 4953
mp 219 53705 51538
spec 52937 1 52938
subst 1160 1 5 4256 6243
mp 119 53707 53708
mp 123 4256 53709
intro 53710
mp 53704 53706 53711
intro 53712
gen 53713
gen 53714
mp 252 53703 53715
intro 53716
imp 132 89
= 236 235
= 235 48948
imp 53720 49280
imp 43819 53721
= 48948 236
imp 53723 961
imp 37993 53724
all 53725
spec 241 5 4256
spec 53726 17 53727
spec 53722 1 53728
imp 45440 1551
spec 221 17 4256
spec 53730 5 53731
mp 53718 53732 4256
mp 1039 53729 53733
* 127 6
= 1 53735
refl 235
law 53737
subst 53736 235 236 4256 53738
mp 53719 53734 53739
subst 722 5 17 53740 6488
mp 37 4256 53741
intro 53742
= 48948 235
imp 53744 7165
imp 147 53745
* 142 208
= 53747 236
imp 53748 9745
imp 40009 53749
all 53750
spec 241 17 4256
spec 53751 5 53752
spec 53746 1 53753
mp 132 53754 4256
mp 237 53755 4256
mp 37 4256 53756
intro 53757
mp 53718 53743 53758
intro 53759
dne 53760
intro 53761
gen 53762
gen 53763
gen 53764
mp 245 53717 53765
intro 53766
= 45063 0
= 142 143
= 1 41573
refl 6278
law 53771
subst 53770 6278 127 21059 53772
subst 53769 0 1 9113 53773
subst 7166 128 17 4256 53774
intro 53775
= 52635 0
= 42021 0
imp 53778 206
spec 233 64 4256
spec 53779 1 53780
+ 30076 5
= 53782 1
= 1 45449
mulS 1 5
law 53785
refl 45063
law 53787
subst 53784 45063 52635 53786 53788
subst 53783 45063 0 4256 53789
mp 53777 53781 53790
mp 206 53776 53791
intro 53792
+ 53735 45063
+ 53735 0
= 53794 53795
+ 1 45449
= 53797 9122
= 45449 0
imp 53798 53799
+ 1 45454
= 53801 13
= 45454 5
imp 53802 53803
all 53804
spec 46 45063 4256
spec 53805 0 53806
spec 53800 53735 53807
* 142 183
+ 53809 45449
= 53810 1
* 128 6
* 6651 183
= 53813 1
* 17 6
= 19871 1
+ 53809 0
= 1 53817
add0 53735
law 53819
refl 53795
law 53821
subst 53818 53795 53735 53820 53822
= 1 53809
refl 53735
law 53825
subst 53824 53735 53815 4256 53826
subst 53816 53735 53795 53823 53827
= 53813 46233
refl 53812
law 53830
subst 53829 128 17 4256 53831
subst 53814 53815 53795 53828 53832
+ 9114 127
+ 64 53834
+ 1 53835
= 1 53813
* 6598 11248
* 47854 6568
= 53839 1
+ 1 64
+ 53841 53834
+ 44112 1
+ 5 42021
= 53843 53844
spec 22 64 41368
spec 53845 53834 53846
* 1 11248
* 127 11248
+ 53848 53849
* 5 6568
* 142 6568
+ 53851 53852
= 53853 1
+ 53841 53849
+ 44112 53852
= 53856 53843
= 53852 1
+ 127 9114
spec 15843 9114 15844
+ 3026 163
+ 19884 161
= 53862 1
+ 127 163
+ 142 161
= 53865 143
refl 53864
law 53867
subst 53866 163 9114 9124 53868
= 53862 44399
refl 53861
law 53871
subst 53870 3026 127 19896 53872
subst 53863 53864 53859 53869 53873
spec 19903 5 19909
subst 53858 53861 53859 53874 53875
subst 53858 53859 53834 53860 53876
refl 53855
law 53878
subst 53857 53849 53834 53877 53879
+ 1 53852
= 53853 53881
= 53851 1
+ 52 64
+ 30663 30076
+ 1 30076
= 53885 53886
refl 53884
law 53888
subst 53887 52 1 30735 53889
spec 41475 5 41476
subst 53883 53884 53841 53890 53891
refl 53850
law 53893
subst 53882 53848 53841 53892 53894
subst 53854 53855 53842 53880 53895
* 47854 1
+ 59 847
= 53897 53898
spec 79 127 41486
spec 53899 11248 53900
subst 53840 53850 53842 53896 53901
subst 53840 53842 53836 53847 53902
* 6598 6
* 47854 183
= 53905 53897
refl 53904
law 53907
subst 53906 6 11248 43863 53908
spec 15843 1 15844
subst 53829 128 6598 53910 53831
subst 53814 53904 53838 53909 53911
subst 53814 53838 53836 53903 53912
subst 53837 53812 53836 53913 53831
+ 53834 53841
+ 1095 142
+ 53916 44112
= 53917 1
+ 64 127
+ 1 53919
+ 9114 53920
+ 30076 142
+ 5 53922
+ 1095 53923
= 53924 1
+ 9114 53919
+ 1 53926
+ 1095 53922
+ 5 53928
= 53929 8
+ 1095 42021
+ 30076 43297
= 53931 53932
spec 44291 64 44292
spec 53933 127 53934
refl 53927
law 53936
subst 53930 53926 53835 53935 53937
spec 44291 1 44292
spec 43299 53919 53939
subst 53925 53927 53836 53938 53940
+ 127 53841
+ 9114 53942
+ 142 44112
+ 1095 53944
= 53945 43297
= 53944 1
+ 127 64
+ 1 53948
+ 142 30076
+ 5 53950
= 53951 8
spec 15843 64 15844
refl 53949
law 53954
subst 53952 53948 53919 53953 53955
spec 6634 64 41796
subst 53947 53949 53920 53956 53957
refl 53943
law 53959
subst 53946 53942 53920 53958 53960
+ 53916 1
+ 1095 143
= 53962 53963
+ 1831 5
+ 53965 1
= 53966 44288
all 53967
spec 23 9114 4256
spec 53968 127 53969
spec 53964 53841 53970
subst 53918 53943 53921 53961 53971
subst 53918 53921 53836 53941 53972
+ 53834 45063
+ 53916 45449
= 53975 53962
= 45449 1
= 45449 59
subst 53978 6 11248 43863 53788
subst 53977 53848 53841 53892 53979
refl 53974
law 53981
subst 53976 45063 53841 53980 53982
= 53810 53797
= 53809 1
= 53809 847
subst 53986 6 11248 43863 53826
subst 53985 53849 53834 53877 53987
refl 53794
law 53989
subst 53984 53735 53834 53988 53990
subst 53811 53974 53915 53983 53991
subst 53811 53915 53836 53973 53992
subst 53811 53836 53812 53914 53993
subst 53811 53812 53795 53833 53994
mp 53796 53808 53995
mp 53768 53793 53996
mp 7165 4256 53997
intro 53998
gen 53999
mp 131 4256 54000
intro 54001
dne 54002
intro 54003
intro 54004
gen 54005
gen 54006
gen 54007
mp 242 53767 54008
intro 54009
+ 5 208
= 54011 0
= 208 0
imp 54012 54013
imp 232 54014
all 54015
= 9122 0
imp 54017 47185
ind 232
mp 54018 54019 47234
= 9 0
nz 8
law 54022
s 18
= 54024 1
+ 17 6
= 1 54026
addS 5 1
law 54028
refl 54011
law 54030
subst 54027 54011 9 54029 54031
subst 54025 54011 0 4256 54032
mp 54021 54023 54033
intro 54034
dne 54035
intro 54036
intro 54037
gen 54038
mp 54016 54020 54039
gen 54040
mp 234 54010 54041
intro 54042
spec 40239 1 40240
spec 5215 5 54044
spec 39190 1 39191
mp 123 54046 4256
mp 202 54047 4256
mp 201 54045 54048
mp 219 54049 4256
mp 40225 40226 54050
intro 54051
dne 54052
intro 54053
intro 54054
gen 54055
gen 54056
mp 230 54043 54057
intro 54058
mp 207 51952 4256
= 254 127
imp 54061 89
all 54062
imp 54063 89
spec 54062 1 4256
+ 253 5
= 54066 1
= 1 148
refl 150
law 54069
subst 54068 150 17 4256 54070
subst 697 17 150 54071 7176
= 54066 143
+ 51 6598
+ 127 208
+ 142 6
= 1 54076
= 54076 1
+ 142 11248
= 54079 1
+ 51 6651
= 54081 445
refl 6630
law 54083
subst 54082 128 6598 53910 54084
+ 142 445
+ 51 143
= 54086 54087
spec 13508 51 13509
spec 54088 1 54089
subst 54080 6630 54074 54085 54090
= 54076 143
refl 54075
law 54093
subst 54092 208 445 43891 54094
subst 54078 6629 54074 54091 54095
subst 54077 54075 54074 54096 54094
+ 6570 1
+ 6627 5
= 54099 1
+ 6627 1
= 54101 54087
spec 11252 127 11253
spec 54102 1 54103
subst 54100 6630 54074 54085 54104
= 54066 13
refl 416
law 54107
subst 54106 276 6570 42342 54108
subst 54067 54098 54074 54105 54109
subst 54067 54074 54075 54097 54110
subst 54073 208 5 44618 54111
subst 54067 150 17 54072 54112
mp 5206 54065 54113
intro 54114
mp 54064 4256 54115
intro 54116
gen 54117
mp 211 54060 54118
intro 54119
dne 54120
mp 5209 4256 54121
intro 54122
= 127 128
subst 54124 0 1 9113 6284
subst 5325 25 5 4256 54125
mp 37 4256 54126
intro 54127
dne 54128
mp 5209 4256 54129
intro 54130
mp 207 54123 54131
intro 54132
dne 54133
mp 5209 4256 54134
intro 54135
gen 54136
mp 122 4256 54137
intro 54138
dne 54139
intro 54140
intro 54141
gen 54142
gen 54143
mp 226 54059 54144
intro 54145
imp 201 89
imp 54147 37932
all 54148
imp 221 54149
all 54150
imp 112 89
imp 54152 663
all 54153
ind 221
mp 112 4256 7535
intro 54156
dne 54157
intro 54158
gen 54159
mp 54154 54155 54160
spec 189 17 38648
spec 53730 1 4256
imp 1699 49889
spec 190 17 4256
spec 54164 1 54165
mp 136 54166 4256
subst 37987 208 5 44618 54167
mp 5209 4256 54168
intro 54169
mp 1521 54163 54170
mp 1517 54162 54171
subst 38069 208 5 44618 54172
mp 37979 4256 54173
intro 54174
gen 54175
mp 211 54060 54176
intro 54177
dne 54178
mp 37932 4256 54179
intro 54180
spec 112 6 4256
subst 45380 0 1 9113 54182
mp 37932 4256 54183
intro 54184
mp 207 54181 54185
intro 54186
dne 54187
intro 54188
gen 54189
intro 54190
gen 54191
mp 54151 54161 54192
mp 222 54146 54193
intro 54194
imp 54013 89
= 6 208
imp 54197 89
all 54198
imp 54199 89
imp 54196 54200
imp 213 54201
all 54202
imp 47185 89
= 0 208
imp 54205 89
all 54206
imp 54207 89
imp 54204 54208
ind 213
mp 47185 4256 7538
intro 54211
dne 54212
intro 54213
mp 54209 54210 54214
= 208 208
spec 54198 1 4256
refl 208
law 54218
mp 54216 54217 54219
intro 54220
intro 54221
intro 54222
gen 54223
mp 54203 54215 54224
mp 214 54195 54225
intro 54226
mp 201 54045 4256
spec 125 1 4256
spec 124 5 54229
mp 1160 54230 47755
mp 219 54228 54231
mp 40225 40226 54232
intro 54233
intro 54234
gen 54235
gen 54236
mp 205 54227 54237
intro 54238
nz 1
law 54240
= 54011 30669
+ 1 6
= 54243 9122
= 6 0
imp 54244 54245
+ 1 183
= 54247 13
= 183 5
imp 54248 54249
all 54250
spec 46 208 4256
spec 54251 0 54252
spec 54246 5 54253
= 54026 1
subst 43832 5 30669 48238 4256
+ 17 11248
= 54257 1
spec 46185 1 46186
subst 54258 11250 43829 43839 54259
= 54026 25
subst 54261 208 445 43891 54031
subst 54255 42788 43829 54260 54262
subst 54255 43829 7 43868 54263
subst 54255 7 30669 54256 54264
mp 54242 54254 54265
mp 54013 54241 54266
mp 89 4256 54267
intro 54268
gen 54269
mp 194 4256 54270
intro 54271
dne 54272
intro 54273
gen 54274
mp 197 54239 54275
intro 54276
spec 49911 1 4256
+ 276 5
= 54279 208
subst 722 5 25 48141 6488
= 54279 1
+ 51 42
s 25
s 150
= 1 54285
= 54285 1
+ 42 51
+ 1250 51
= 54289 1
+ 1 6568
spec 42789 17 42791
+ 1 6597
+ 5 6602
= 54294 8
refl 54293
law 54296
subst 54295 6597 6568 6601 54297
= 47946 41641
spec 22 17 41368
spec 54299 51 54300
subst 54290 54293 54291 54298 54301
subst 54290 54291 54283 54292 54302
s 42
= 1 54289
+ 42 0
s 54306
+ 1250 0
s 54308
= 54309 208
add0 42
law 54311
refl 54307
law 54313
subst 54310 54306 42 54312 54314
addS 42 0
law 54316
subst 54290 54307 54304 54315 54317
refl 54288
law 54319
subst 54305 54288 54304 54318 54320
= 54285 208
refl 54284
law 54323
subst 54322 25 42 47883 54324
subst 54287 54304 54288 54321 54325
subst 54287 54288 54283 54303 54326
subst 54286 54284 54283 54327 54324
+ 6570 5
= 54329 1
+ 51 150
= 54331 445
refl 43841
law 54333
subst 54332 25 42 47883 54334
= 54098 6630
spec 11252 17 11253
spec 54336 1 54337
subst 54330 43841 54283 54335 54338
= 54279 13
refl 184
law 54341
subst 54340 183 6568 6617 54342
subst 54282 43840 54283 54339 54343
subst 54282 54283 54284 54328 54344
subst 54280 25 5 54281 54345
mp 185 54278 54346
intro 54347
mp 49913 4256 54348
intro 54349
gen 54350
mp 122 4256 54351
intro 54352
dne 54353
intro 54354
gen 54355
gen 54356
mp 191 54277 54357
intro 54358
spec 145 1 4256
+ 128 5
= 54361 18
= 6652 128
= 6651 127
imp 54363 54364
= 39713 8
= 18409 5
imp 54366 54367
all 54368
spec 40 128 4256
spec 54369 17 54370
spec 54365 5 54371
+ 6651 17
= 54373 1
+ 1 1250
+ 148 5
= 1 54376
= 54376 1
+ 1202 5
= 54379 1
+ 5 6598
spec 32 127 41659
+ 17 6651
= 54383 25
refl 41641
law 54385
subst 54384 128 6598 53910 54386
+ 17 143
= 47955 54388
spec 41332 127 41333
spec 54389 1 54390
subst 54380 41641 54381 54387 54391
subst 54380 54381 54375 54382 54392
= 54376 13
refl 174
law 54395
subst 54394 150 1250 51160 54396
subst 54378 47946 54375 54393 54397
subst 54377 174 54375 54398 54396
+ 6598 5
+ 47854 17
= 54401 1
+ 1 150
+ 5 148
= 54404 8
refl 54403
law 54406
subst 54405 150 1250 51160 54407
+ 47854 1
= 54409 6633
spec 22 127 41368
spec 54410 5 54411
subst 54402 54403 54375 54408 54412
= 54373 42
refl 54361
law 54415
subst 54414 128 6598 53910 54416
subst 54374 54400 54375 54413 54417
subst 54374 54375 174 54399 54418
subst 54374 174 18 4256 54419
mp 54362 54372 54420
mp 129 54360 54421
intro 54422
mp 147 4256 54423
intro 54424
gen 54425
mp 177 4256 54426
intro 54427
dne 54428
intro 54429
gen 54430
gen 54431
gen 54432
mp 182 54359 54433
intro 54434
+ 3122 1
= 54436 161
imp 54437 89
all 54438
imp 54439 89
+ 6413 1
= 54441 3122
imp 54442 89
all 54443
imp 54444 89
+ 9114 847
+ 3122 54446
= 54447 161
spec 54443 54446 4256
+ 1095 64
+ 6413 54450
= 54451 649
= 1 29588
refl 1627
law 54454
subst 54453 1627 142 4256 54455
subst 36451 142 1627 54456 36453
* 29588 5
+ 1095 54458
+ 6413 54459
* 29588 1
= 54460 54461
= 1 6651
refl 128
law 54464
subst 54463 128 17 4256 54465
subst 697 17 128 54466 7176
= 54460 1
+ 9114 1831
+ 6320 54469
+ 64 54470
* 1627 128
* 29588 6651
= 1 54473
= 54473 1
* 47861 6598
* 12974 47854
= 54477 1
+ 64 9114
+ 6320 1831
+ 54479 54480
+ 30076 1095
+ 393 29893
+ 54482 54483
= 54484 1
+ 9114 54480
+ 64 54486
+ 1095 54483
+ 30076 54488
= 54489 42021
+ 1095 30030
+ 393 43297
= 54491 54492
spec 44291 6320 44292
spec 54493 1831 54494
refl 54487
law 54496
subst 54490 54486 54470 54495 54497
+ 54482 1
= 54499 53932
spec 42127 9114 42128
spec 54500 54480 54501
subst 54485 54487 54471 54498 54502
* 5 6598
* 255 6598
+ 54504 54505
* 17 47854
* 392 47854
+ 54507 54508
= 54509 1
+ 54479 54505
+ 54482 54508
= 54512 54499
= 54508 1
+ 814 3122
+ 1333 6413
= 54516 1
+ 6320 3122
+ 393 6413
= 54519 30030
spec 29946 127 29947
refl 54518
law 54522
subst 54520 3122 1831 54521 54523
+ 1 6413
= 54516 54525
refl 54515
law 54527
subst 54526 814 6320 29961 54528
subst 54517 54518 54480 54524 54529
* 392 8
+ 1333 1335
= 54531 54532
spec 51588 1 51589
spec 54533 127 54534
subst 54514 54515 54480 54530 54535
refl 54511
law 54537
subst 54513 54505 54480 54536 54538
+ 1 54508
= 54509 54540
= 54507 1
+ 59 9114
+ 69 1095
= 54544 44134
refl 54543
law 54546
subst 54545 59 64 43353 54547
spec 38534 1 38535
spec 72 127 54549
subst 54542 54543 54479 54548 54550
refl 54506
law 54552
subst 54541 54504 54479 54551 54553
subst 54510 54511 54481 54539 54554
* 12974 1
+ 70 1335
= 54556 54557
* 150 1
+ 703 59
= 54559 54560
all 54561
spec 80 5 4256
spec 54562 255 54563
spec 54558 6598 54564
subst 54478 54506 54481 54555 54565
subst 54478 54481 54471 54503 54566
* 47861 128
* 12974 6651
= 54569 54556
refl 54568
law 54571
subst 54570 128 6598 53910 54572
* 1 6651
= 54473 54574
spec 13249 5 13250
refl 54472
law 54577
subst 54575 1627 47861 54576 54578
subst 54475 54568 54476 54573 54579
subst 54475 54476 54471 54567 54580
subst 54474 54472 54471 54581 54578
+ 6320 9114
+ 64 54583
+ 1831 54584
+ 393 1095
+ 30076 54586
+ 29893 54587
= 54588 1
+ 1831 54583
+ 64 54590
+ 29893 54586
+ 30076 54592
= 54593 42021
= 54592 1
+ 1831 9114
+ 6320 54596
+ 29893 1095
+ 393 54598
= 54599 30030
+ 29893 1
+ 1 29893
= 54601 54602
spec 15 1831 4256
spec 54603 9114 54604
refl 54597
law 54606
subst 54600 54596 54469 54605 54607
+ 29893 30030
+ 393 54601
= 54609 54610
+ 38783 8
+ 38783 1
+ 5 54613
= 54612 54614
all 54615
spec 34 1831 4256
spec 54616 6320 54617
spec 54611 9114 54618
subst 54595 54597 54470 54608 54619
refl 54591
law 54621
subst 54594 54590 54470 54620 54622
+ 29893 42021
+ 30076 54601
= 54624 54625
spec 54616 64 54617
spec 54626 54583 54627
subst 54589 54591 54471 54623 54628
* 1627 1
+ 9114 54630
+ 1831 54631
+ 29893 54459
= 54633 54601
= 54459 1
+ 64 6320
+ 9114 54636
+ 30076 393
+ 1095 54638
= 54639 1
+ 9114 6320
+ 64 54641
+ 1095 393
+ 30076 54643
= 54644 42021
spec 44135 6320 44136
refl 54642
law 54647
subst 54645 54641 54583 54646 54648
spec 53933 6320 53934
subst 54640 54642 54584 54649 54650
= 54459 43297
= 54458 1
* 47861 1
* 12974 5
= 54655 1
+ 59 814
+ 69 1333
= 54658 1
+ 64 814
+ 30076 1333
= 54661 42021
refl 54660
law 54663
subst 54662 814 6320 29961 54664
= 54658 30535
refl 54657
law 54667
subst 54666 59 64 43353 54668
subst 54659 54660 54636 54665 54669
spec 54558 1 54564
subst 54656 54657 54636 54670 54671
= 54458 64
refl 54630
law 54674
subst 54673 1627 47861 54576 54675
subst 54653 54654 54636 54672 54676
refl 54631
law 54678
subst 54652 54630 54636 54677 54679
subst 54635 54637 54584 54651 54680
refl 54632
law 54682
subst 54634 54631 54584 54681 54683
+ 1 54459
= 54460 54685
+ 3122 54631
refl 54687
law 54688
subst 54686 3122 1831 54521 54689
subst 54468 54632 54585 54684 54690
subst 54468 54585 54471 54629 54691
subst 54468 54471 54472 54582 54692
subst 54462 128 17 54467 54693
subst 54452 1627 142 54457 54694
mp 54448 54449 54695
intro 54696
mp 54445 4256 54697
intro 54698
gen 54699
mp 131 4256 54700
intro 54701
dne 54702
mp 54440 4256 54703
intro 54704
gen 54705
mp 146 4256 54706
intro 54707
dne 54708
intro 54709
intro 54710
gen 54711
gen 54712
gen 54713
gen 54714
mp 173 54435 54715
intro 54716
+ 3077 1
= 54718 148
imp 54719 89
all 54720
imp 54721 89
+ 4017 1
= 54723 3077
imp 54724 89
all 54725
imp 54726 89
+ 3077 8
= 54728 148
spec 54725 8 4256
+ 4017 18
= 54731 6598
= 54731 48068
= 54731 1
+ 5 6624
+ 1 54735
+ 1627 128
+ 29588 6651
= 1 54738
= 54738 1
+ 47861 6598
+ 12974 47854
= 54742 1
+ 1 6624
+ 5 54744
spec 32 6624 41659
+ 255 6598
+ 5 54747
+ 392 47854
+ 17 54749
= 54750 25
= 54749 1
+ 1 3077
+ 5 4017
= 54754 8
refl 54753
law 54756
subst 54755 3077 6624 13251 54757
spec 13233 1 13234
spec 6589 127 54759
subst 54752 54753 54744 54758 54760
refl 54748
law 54762
subst 54751 54747 54744 54761 54763
+ 12974 1
+ 17 6587
= 54765 54766
spec 41332 255 41333
spec 54767 6598 54768
subst 54743 54748 54745 54764 54769
subst 54743 54745 54736 54746 54770
+ 47861 128
+ 12974 6651
= 54773 54765
refl 54772
law 54775
subst 54774 128 6598 53910 54776
+ 1 6651
= 54738 54778
refl 54737
law 54780
subst 54779 1627 47861 54576 54781
subst 54740 54772 54741 54777 54782
subst 54740 54741 54736 54771 54783
subst 54739 54737 54736 54784 54781
+ 6624 13
+ 15119 41377
= 54787 1
+ 1 47861
+ 127 54789
+ 5 12974
+ 142 54791
= 54792 1
+ 127 47861
+ 1 54794
+ 142 12974
+ 5 54796
= 54797 8
+ 142 25
= 54799 54388
spec 13508 5 13509
spec 54800 255 54801
refl 54795
law 54803
subst 54798 54794 54735 54802 54804
spec 6634 47861 41796
subst 54793 54795 54736 54805 54806
+ 255 13
+ 127 54808
+ 392 41377
+ 142 54810
= 54811 143
= 54810 1
+ 1 1627
+ 5 29588
= 54815 8
refl 54814
law 54817
subst 54816 1627 47861 54576 54818
spec 6589 5 54759
subst 54813 54814 54789 54819 54820
refl 54809
law 54822
subst 54812 54808 54789 54821 54823
+ 15119 1
= 54825 13228
spec 13351 255 13352
spec 54826 13 54827
subst 54788 54809 54790 54824 54828
subst 54788 54790 54736 54807 54829
+ 6624 8
+ 15119 18
= 54832 54825
refl 54831
law 54834
subst 54833 8 13 41601 54835
+ 1 18
= 54731 54837
refl 54728
law 54839
subst 54838 3077 6624 13251 54840
subst 54734 54831 54786 54836 54841
subst 54734 54786 54736 54830 54842
subst 54734 54736 54737 54785 54843
subst 54733 128 17 54467 54844
subst 54732 1627 142 54457 54845
mp 54729 54730 54846
intro 54847
mp 54727 4256 54848
intro 54849
gen 54850
mp 131 4256 54851
intro 54852
dne 54853
mp 54722 4256 54854
intro 54855
gen 54856
mp 146 4256 54857
intro 54858
dne 54859
intro 54860
intro 54861
gen 54862
gen 54863
gen 54864
gen 54865
mp 160 54717 54866
intro 54867
= 6632 17
spec 49903 8 4256
+ 255 18
= 54871 1
= 54871 13
= 1 18409
subst 54874 6651 127 4256 39836
subst 12782 127 6651 54875 12790
+ 1 47854
+ 18409 5
= 1 54878
= 54878 1
+ 18266 5
= 54881 1
+ 5 13428
spec 32 142 41659
+ 17 1627
= 54885 25
spec 6577 1 6578
refl 6633
law 54888
subst 54886 143 13428 54887 54889
+ 17 5199
= 47967 54891
spec 41332 142 41333
spec 54892 1 54893
subst 54882 6633 54883 54890 54894
subst 54882 54883 54877 54884 54895
= 54878 13
spec 6577 5 6578
refl 6652
law 54899
subst 54897 6651 47854 54898 54900
subst 54880 54409 54877 54896 54901
subst 54879 6652 54877 54902 54900
+ 142 13
+ 255 41377
= 54905 1
+ 5 18409
= 54907 8
refl 54778
law 54909
subst 54908 6651 47854 54898 54910
spec 6590 1 6591
spec 13507 5 54912
subst 54906 54778 54877 54911 54913
= 54871 5199
refl 6632
law 54916
subst 54915 8 13 41601 54917
subst 54872 54904 54877 54914 54918
subst 54872 54877 6652 54903 54919
subst 54873 6651 127 54876 54920
subst 54872 128 17 54467 54921
mp 54869 54870 54922
intro 54923
mp 49905 4256 54924
intro 54925
gen 54926
mp 131 4256 54927
intro 54928
dne 54929
mp 37993 4256 54930
intro 54931
gen 54932
mp 131 4256 54933
intro 54934
dne 54935
intro 54936
intro 54937
gen 54938
gen 54939
gen 54940
mp 141 54868 54941
intro 54942
= 30669 1
spec 121 0 4256
= 6277 1
subst 54946 5 1 4256 30671
mp 54944 54945 54947
intro 54948
intro 54949
gen 54950
gen 54951
mp 126 54943 54952
intro 54953
= 37805 208
spec 115 51 4256
= 1 6
subst 54957 208 445 43891 54219
subst 43877 445 208 54958 43875
mp 54955 54956 54959
intro 54960
gen 54961
mp 118 54954 54962
intro 54963
spec 110 1 4256
mp 3 54965 30731
intro 54966
gen 54967
mp 113 54964 54968
intro 54969
= 9122 1
spec 105 0 4256
mp 54971 54972 43881
intro 54973
gen 54974
mp 108 54970 54975
intro 54976
= 19609 0
spec 100 0 4256
mp 54978 54979 19613
intro 54980
gen 54981
mp 103 54977 54982
intro 54983
spec 95 1 4256
mp 56 54985 38552
intro 54986
gen 54987
mp 98 54984 54988
intro 54989
spec 90 51 4256
mp 53 54991 30735
intro 54992
gen 54993
mp 93 54990 54994
intro 54995
* 69 208
* 17 236
= 54997 54998
imp 84 54999
all 55000
* 59 0
* 5 19609
= 55002 55003
ind 84
* 69 0
= 55006 1
= 3027 70
refl 19610
law 55009
subst 55008 0 19609 19616 55010
= 1 3027
subst 55012 19610 0 30742 55010
subst 7529 19610 55003 55011 55013
mul0 59
law 55015
subst 55007 0 55003 55014 55016
mp 55004 55005 55017
* 914 6
= 55019 1
+ 82 69
* 914 5
+ 55022 914
= 55023 1
+ 83 69
+ 44540 914
= 55026 1
* 17 19726
+ 69 17
* 127 55029
= 55030 703
= 1 53815
mulS 5 1
law 55033
refl 236
law 55035
subst 55032 236 19726 55034 55036
refl 55028
law 55038
subst 55031 19726 236 55037 55039
= 1 55030
* 127 682
+ 44540 703
= 55042 55043
spec 30037 59 30038
spec 55044 5 55045
subst 55041 55028 55025 55046 55039
subst 55027 55028 54998 55040 55047
= 55023 43638
refl 55021
law 55050
subst 55049 82 83 4256 55051
subst 55024 55025 54998 55048 55052
mulS 69 1
law 55054
subst 55020 55021 54998 55053 55055
intro 55056
gen 55057
mp 55001 55018 55058
gen 55059
gen 55060
mp 87 54996 55061
intro 55062
* 1223 5
= 55064 1
* 1 18
* 5 1223
= 55067 1
+ 7312 64
+ 9114 30076
= 55070 1
+ 70 64
+ 163 30076
= 55073 7457
spec 66 1 4256
spec 65 5 55075
refl 55072
law 55077
subst 55074 64 59 55076 55078
= 55070 53886
spec 65 17 55075
refl 55069
law 55082
subst 55080 7312 70 55081 55083
subst 55071 55072 77 55079 55084
* 5 128
+ 9114 59
= 55086 55087
spec 73 17 41461
spec 55088 5 55089
subst 55068 55069 77 55085 55090
* 1223 1
* 1 1223
= 55092 55093
spec 66 18 4256
spec 55094 1 55095
subst 55065 55066 77 55091 55096
gen 55097
gen 55098
gen 55099
mp 81 55063 55100
intro 55101
* 17 54011
+ 69 235
= 55103 55104
imp 72 55105
all 55106
* 5 9122
+ 59 19610
= 55108 55109
ind 72
* 17 30669
= 55112 1
= 69 1
+ 59 0
+ 69 0
= 55116 682
refl 55115
law 55118
subst 55117 0 19610 55013 55119
= 1 55116
add0 59
law 55122
subst 55121 55115 59 55123 55119
subst 55114 55115 55109 55120 55124
= 55112 70
refl 55108
law 55127
subst 55126 9122 1 43881 55128
subst 55113 59 55109 55125 55129
mp 55110 55111 55130
* 127 54026
= 55132 1
* 17 9
* 127 54024
= 55135 1
+ 68 17
* 127 18
+ 55138 127
= 55139 1
+ 71 17
+ 914 163
+ 55142 127
= 55143 1
+ 70 17
+ 69 55145
+ 163 127
+ 914 55147
= 55148 915
mulS 17 1
law 55150
subst 53736 235 55145 55151 53738
refl 55146
law 55153
subst 55149 55145 235 55152 55154
+ 55142 1
+ 914 7457
= 55156 55157
+ 45815 1
+ 946 8
= 55159 55160
all 55161
spec 23 69 4256
spec 55162 70 55163
spec 55158 17 55164
subst 55144 55146 55104 55155 55165
= 55139 6598
refl 55137
law 55168
subst 55167 68 71 4256 55169
subst 55140 55141 55104 55166 55170
mulS 17 8
law 55172
subst 55136 55137 55104 55171 55173
= 55132 703
refl 55103
law 55176
subst 55175 54011 9 54029 55177
subst 55133 55134 55104 55174 55178
intro 55179
gen 55180
mp 55107 55131 55181
gen 55182
gen 55183
mp 75 55102 55184
intro 55185
= 236 52389
imp 65 55187
all 55188
= 19609 48
ind 65
= 19610 1
subst 52847 48 0 47775 52849
subst 55192 0 48 55193 19613
mp 55190 55191 55194
= 53815 1
= 55029 1
+ 64 5
* 6 17
= 1 55199
spec 62 1 4256
spec 61 5 55201
refl 52389
law 55203
subst 55200 52389 55198 55202 55204
= 55029 42
refl 19726
law 55207
subst 55206 59 64 4256 55208
subst 55197 55198 52389 55205 55209
subst 55196 19726 52389 55210 55034
intro 55211
gen 55212
mp 55189 55195 55213
gen 55214
mp 67 55186 55215
intro 55216
* 6 208
+ 236 208
= 55218 55219
imp 61 55220
all 55221
+ 19609 0
= 52517 55223
ind 61
= 52521 1
= 1 47236
add0 19609
law 55228
refl 55223
law 55230
subst 55227 55223 19609 55229 55231
subst 7529 19609 55223 55232 19616
subst 55226 0 55223 55233 52525
mp 55224 55225 55234
* 183 6
= 55236 1
+ 44099 183
= 55238 1
+ 60 6
+ 69 5
+ 55241 183
= 55242 1
+ 60 5
s 55244
+ 55241 17
s 55246
= 55247 1
+ 19726 1
s 55249
+ 55029 5
s 55251
= 55252 1
+ 19726 208
+ 55029 6
= 55255 54243
refl 55254
law 55257
subst 55256 19726 236 55037 55258
= 1 55255
addS 19726 1
law 55261
subst 55260 55254 55250 55262 55258
subst 55253 55254 55219 55259 55263
= 55247 208
+ 55241 1
+ 682 5
= 55266 55267
+ 1610 1
+ 915 5
= 55269 55270
all 55271
spec 29 59 4256
spec 55272 1 55273
spec 55268 5 55274
refl 55245
law 55276
subst 55265 55244 55249 55275 55277
subst 55248 55250 55219 55264 55278
addS 60 5
law 55280
subst 55243 55245 55219 55279 55281
= 55238 54247
subst 55283 58 60 4256 52644
subst 55239 55240 55219 55282 55284
mulS 6 1
law 55286
subst 55237 52642 55219 55285 55287
intro 55288
gen 55289
mp 55222 55235 55290
gen 55291
mp 63 55217 55292
intro 55293
* 51 208
= 55295 208
imp 56 55296
all 55297
* 51 0
= 55299 0
ind 56
mul0 51
law 55302
mp 55300 55301 55303
* 51 6
= 55305 1
+ 55 51
+ 373 51
= 55308 1
+ 55 0
s 55310
+ 373 0
s 55312
= 55313 1
s 55
= 374 208
refl 55315
law 55317
subst 55316 55 1 4256 55318
= 55313 208
add0 55
law 55321
refl 55311
law 55323
subst 55320 55310 55 55322 55324
subst 55314 55315 208 55319 55325
addS 55 0
law 55327
subst 55309 55311 208 55326 55328
mulS 51 1
law 55330
subst 55306 55307 208 55329 55331
intro 55332
gen 55333
mp 55298 55304 55334
mp 57 55294 55335
intro 55336
= 30663 1
+ 19609 1
+ 19610 5
= 55340 1
= 55340 13
refl 55339
law 55343
subst 55342 19609 0 19613 55344
subst 55341 2 1 30731 55345
mulS 1 0
law 55347
subst 55338 55339 1 55346 55348
gen 55349
mp 54 55337 55350
intro 55351
* 0 208
= 55353 0
imp 49 55354
all 55355
* 0 0
= 55357 0
ind 49
mul0 0
law 55360
mp 55358 55359 55361
* 0 6
= 55363 1
+ 48 0
+ 1280 0
= 55366 1
add0 48
law 55368
subst 55367 48 0 4256 55369
mulS 0 1
law 55371
subst 55364 55365 0 55370 55372
intro 55373
gen 55374
mp 55356 55362 55375
mp 50 55352 55376
intro 55377
= 128 25
imp 55379 7165
= 143 8
imp 55381 9745
all 55382
spec 40 17 4256
spec 55383 5 55384
spec 55380 1 55385
= 1250 1
spec 14 5 43874
subst 55387 13 8 55388 4256
subst 48148 42 8 55389 47883
mp 36 55386 55390
intro 55391
gen 55392
gen 55393
gen 55394
mp 47 55378 55395
intro 55396
+ 17 208
= 55398 54011
imp 55399 37
imp 38 55400
all 55401
= 30669 9122
imp 55403 119
ind 38
subst 54946 9122 1 43881 4256
subst 962 30669 1 55406 48238
intro 55407
mp 55404 55405 55408
= 54284 9
inj 25 8
law 55411
+ 127 6
= 55413 1
subst 55414 54011 9 54029 4256
= 1 55413
addS 17 1
law 55417
refl 55398
law 55419
subst 55416 55398 54284 55418 55420
subst 54287 55398 9 55415 55421
mp 55410 55412 55422
mp 36 4256 55423
intro 55424
intro 55425
gen 55426
mp 55402 55409 55427
gen 55428
gen 55429
mp 41 55397 55430
intro 55431
+ 127 18
= 55433 1
+ 1223 5
= 55435 1
+ 41377 1
= 1240 42048
spec 41332 17 41333
spec 55438 1 55439
= 55435 13
refl 19
law 55442
subst 55441 18 41377 47932 55443
subst 55436 55437 31 55440 55444
= 1 55435
+ 1223 1
= 55447 42047
spec 6654 5 6655
spec 55448 1 55449
subst 55446 19 20 55450 55443
subst 55434 19 31 55445 55451
gen 55452
gen 55453
gen 55454
mp 35 55432 55455
intro 55456
+ 17 13
+ 150 17
= 1 55459
spec 6654 1 6655
spec 41331 5 55461
refl 26
law 55463
subst 55460 26 55458 55462 55464
= 55433 128
refl 20
law 55467
subst 55466 8 13 41601 55468
subst 55434 55458 26 55465 55469
subst 55436 20 26 55470 55450
gen 55471
gen 55472
gen 55473
mp 30 55457 55474
intro 55475
+ 18 208
+ 17 54011
= 55477 55478
imp 21 55479
all 55480
+ 8 0
+ 5 9122
= 55482 55483
ind 21
+ 18 0
= 55486 1
= 18 25
= 1 30669
refl 9122
law 55490
subst 55489 9122 1 43881 55491
subst 55488 1 9122 55492 48240
add0 8
law 55494
subst 55487 8 55483 55493 55495
mp 55484 55485 55496
+ 1223 6
= 55498 1
s 19
s 55435
= 55501 1
s 20
s 55433
= 55504 1
+ 17 9
+ 127 54024
= 55507 128
refl 55506
law 55509
subst 55508 9 54011 54032 55510
= 1 55507
addS 17 8
law 55513
subst 55512 55506 55503 55514 55510
subst 55505 55506 55478 55511 55515
= 55501 208
refl 55500
law 55518
subst 55517 19 20 4256 55519
subst 55502 55503 55478 55516 55520
addS 18 1
law 55522
subst 55499 55500 55478 55521 55523
intro 55524
gen 55525
mp 55481 55497 55526
gen 55527
gen 55528
mp 24 55476 55529
intro 55530
= 54011 43824
imp 14 55532
all 55533
= 9122 2
ind 14
= 1 51336
refl 2
law 55538
subst 55537 2 1 30731 55539
subst 54944 1 2 55540 43881
mp 55535 55536 55541
s 13
= 1 43827
spec 11 1 4256
spec 10 5 55545
subst 55544 43824 55543 55546 43893
= 54024 208
refl 9
law 55549
subst 55548 8 13 4256 55550
subst 54025 55543 43824 55547 55551
subst 54255 9 43824 55552 54029
intro 55553
gen 55554
mp 55534 55542 55555
gen 55556
mp 16 55531 55557
intro 55558
+ 6 208
s 54011
= 55560 55561
imp 10 55562
all 55563
+ 208 0
= 55565 43878
ind 10
+ 6 0
= 55568 1
subst 54197 1 9122 55492 54219
add0 208
law 55571
subst 55569 208 43878 55570 55572
mp 55566 55567 55573
+ 183 6
= 55575 1
s 7
s 43830
= 55578 1
s 9
s 54024
= 55581 208
refl 55580
law 55583
subst 55582 9 54011 54032 55584
= 55578 208
refl 55577
law 55587
subst 55586 7 9 4256 55588
subst 55579 55580 55561 55585 55589
addS 6 1
law 55591
subst 55576 55577 55561 55590 55592
intro 55593
gen 55594
mp 55564 55574 55595
gen 55596
mp 12 55559 55597
intro 55598
+ 0 208
= 55600 208
imp 3 55601
all 55602
= 37835 0
ind 3
mp 55604 55605 37837
+ 0 6
= 55607 1
s 2
s 51336
= 55610 208
refl 55609
law 55612
subst 55611 2 1 4256 55613
addS 0 1
law 55615
subst 55608 55609 208 55614 55616
intro 55617
gen 55618
mp 55603 55606 55619
mp 4 55599 55620"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 13
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 11
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 13
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 3
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 3
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 5
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 4
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 4
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 4
theorem result24 : part24.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part24.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 13 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 11 result6
    (link Peanis.Theory.pa target part6.rest 13 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 3 result16
    (link Peanis.Theory.pa target part16.rest 3 result17
    (link Peanis.Theory.pa target part17.rest 5 result18
    (link Peanis.Theory.pa target part18.rest 2 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 4 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 4 result23
    (link Peanis.Theory.pa target part23.rest 4 result24 bodyOk)))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n0) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (n1 * n2)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n1) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)) → False)) → False) → False)) → False) → ((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n14 : Nat, ((n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n0) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, ((((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n0))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))))))))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0))))))))))))) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0))))))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0))))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n6) * n5))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n10)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n0))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n7) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n8)) + (n0 * n11)) = (n9 + (n0 * n12))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 + ((Nat.succ (Nat.succ 0)) * n8)) + (n0 * n11)) = (n10 + (n0 * n12))))))))))))))))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ n1) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n1) * n3))) + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + 0)))))))))))) → (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (n1 * n2))) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (n1 * n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n2)) * n6))) + 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n1) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + 0))))))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0))))))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))))))))))) → (∃ n3 : Nat, ((n1 * n3) = n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + 0)))))))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n12)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((Nat.succ n12) + n13) = n0))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n9) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n10)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n9 + ((Nat.succ (Nat.succ 0)) * n10)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n2) * n5))) + (Nat.succ 0))))) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + 0)))))))))))) → False) → (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n14 : Nat, (n5 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n0))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n10) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n11)) + (n0 * n14)) = (n12 + (n0 * n15))))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 + ((Nat.succ (Nat.succ 0)) * n11)) + (n0 * n14)) = (n13 + (n0 * n15))))))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + (Nat.succ 0))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + 0)))))))))))) → False))))))))))))))))) :=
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
