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
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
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
v n5
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n3
+ 2 43
v n4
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
v n2
* 3 59
+ 65 1
= 64 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 63 71
imp 72 7
s 64
+ 74 3
= 75 13
imp 76 7
all 77
imp 78 7
s 11
+ 80 3
* 74 43
s 82
= 81 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 11
= 45 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
* 11 2
s 97
+ 98 3
s 74
* 100 43
s 101
= 99 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 97
= 45 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 96 115
imp 79 116
all 117
all 118
s 45
+ 120 3
s 34
* 122 11
s 123
= 121 124
imp 125 7
all 126
imp 127 7
* 3 124
+ 129 45
= 64 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 128 135
imp 136 7
imp 137 7
imp 119 138
imp 139 7
imp 140 7
imp 73 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 13 0
s 27
= 64 151
imp 150 152
+ 1 3
v n8
= 154 155
imp 156 7
all 157
imp 158 7
s 43
+ 160 3
= 161 155
imp 162 7
all 163
imp 164 7
* 155 3
+ 166 43
= 167 151
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 159 174
imp 175 7
imp 153 176
imp 177 7
= 161 59
imp 179 7
all 180
imp 181 7
+ 65 43
= 64 183
imp 184 7
all 185
imp 186 7
imp 187 7
imp 182 188
imp 189 7
= 75 155
imp 191 7
all 192
imp 193 7
v n10
= 195 0
* 11 11
v n9
+ 197 198
= 3 199
imp 196 200
v n11
= 154 202
imp 203 7
all 204
imp 205 7
= 81 202
imp 207 7
all 208
imp 209 7
* 202 3
+ 211 11
* 64 64
+ 213 195
= 212 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 210 219
imp 220 7
imp 206 221
imp 222 7
imp 201 223
imp 224 7
s 160
* 226 45
s 227
= 81 228
imp 229 7
all 230
imp 231 7
* 3 228
+ 233 11
= 34 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 241 7
imp 225 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 96 247
imp 194 248
all 249
all 250
s 5
* 252 11
s 253
= 154 254
imp 255 7
all 256
imp 257 7
* 3 254
+ 259 0
= 64 260
imp 261 7
all 262
imp 263 7
imp 264 7
imp 258 265
imp 266 7
imp 267 7
imp 251 268
imp 269 7
imp 270 7
imp 190 271
imp 272 7
imp 273 7
imp 178 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
imp 282 7
all 283
imp 284 7
s 3
= 34 286
* 1 43
s 288
= 4 289
imp 290 7
all 291
imp 292 7
* 3 289
+ 294 1
= 45 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 293 300
imp 301 7
= 154 59
imp 303 7
all 304
imp 305 7
+ 65 0
= 64 307
imp 308 7
all 309
imp 310 7
imp 311 7
imp 306 312
imp 313 7
+ 122 3
* 151 202
= 315 316
imp 317 7
all 318
imp 319 7
* 122 155
s 321
= 121 322
imp 323 7
all 324
imp 325 7
* 3 322
+ 327 45
= 198 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
* 122 5
s 336
= 161 337
imp 338 7
all 339
imp 340 7
* 3 337
+ 342 43
= 13 343
imp 344 7
all 345
imp 346 7
imp 347 7
imp 341 348
imp 349 7
s 122
* 351 155
s 352
= 75 353
imp 354 7
all 355
imp 356 7
* 3 353
+ 358 64
= 198 359
imp 360 7
all 361
imp 362 7
imp 363 7
imp 357 364
imp 365 7
* 351 5
s 367
= 81 368
imp 369 7
all 370
imp 371 7
* 3 368
+ 373 11
= 13 374
imp 375 7
all 376
imp 377 7
imp 378 7
imp 372 379
imp 380 7
v n15
= 75 382
imp 383 7
all 384
imp 385 7
= 81 382
imp 387 7
all 388
imp 389 7
imp 390 7
imp 386 391
imp 392 7
* 2 34
* 27 45
+ 394 395
v n16
* 397 11
+ 396 398
* 397 3
+ 43 400
= 399 401
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
* 2 45
+ 34 409
+ 410 398
+ 64 400
= 411 412
imp 413 7
all 414
imp 415 7
imp 416 7
all 417
imp 418 7
imp 419 7
imp 408 420
imp 421 7
imp 422 7
imp 393 423
imp 424 7
imp 381 425
imp 366 426
imp 350 427
imp 335 428
imp 320 429
all 430
all 431
all 432
all 433
all 434
* 151 5
s 436
* 437 43
s 438
= 4 439
imp 440 7
all 441
imp 442 7
* 3 439
+ 444 1
= 45 445
imp 446 7
all 447
imp 448 7
imp 449 7
imp 443 450
imp 451 7
* 437 11
s 453
= 154 454
imp 455 7
all 456
imp 457 7
* 3 454
+ 459 0
= 64 460
imp 461 7
all 462
imp 463 7
imp 464 7
imp 458 465
imp 466 7
imp 467 7
imp 452 468
imp 469 7
imp 470 7
imp 435 471
imp 472 7
imp 473 7
imp 314 474
imp 475 7
imp 476 7
imp 302 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
* 2 202
= 315 492
imp 493 7
all 494
imp 495 7
imp 496 429
all 497
all 498
all 499
all 500
all 501
* 2 5
s 503
* 504 43
s 505
= 315 506
imp 507 7
all 508
imp 509 7
* 3 506
+ 511 34
= 45 512
imp 513 7
all 514
imp 515 7
imp 516 7
imp 510 517
imp 518 7
* 504 11
s 520
= 154 521
imp 522 7
all 523
imp 524 7
* 3 521
+ 526 0
= 64 527
imp 528 7
all 529
imp 530 7
imp 531 7
imp 525 532
imp 533 7
imp 534 7
imp 519 535
imp 536 7
imp 537 7
imp 502 538
imp 539 7
imp 540 7
imp 314 541
imp 542 7
imp 543 7
imp 302 544
imp 545 7
imp 546 7
all 547
imp 548 7
imp 549 7
all 550
imp 551 7
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 558 7
imp 491 559
imp 560 7
imp 287 561
imp 285 562
imp 149 563
imp 57 564
imp 42 565
imp 38 566
imp 32 567
imp 26 568
all 569
all 570
all 571
all 572
all 573
all 574"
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
s 51
+ 246 1
* 51 127
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 142 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
+ 51 1
* 51 5
s 264
= 263 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 0
= 17 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n5
s 279
+ 280 1
= 281 0
imp 282 89
all 283
imp 284 89
s 142
+ 286 1
v n8
* 280 288
s 289
= 287 290
imp 291 89
all 292
imp 293 89
v n9
* 1 290
+ 296 142
= 295 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 294 302
imp 303 89
s 127
+ 305 1
v n6
* 280 307
s 308
= 306 309
imp 310 89
all 311
imp 312 89
v n7
* 1 309
+ 315 127
= 314 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 313 321
imp 322 89
s 280
* 324 288
s 325
= 184 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 17
= 295 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
* 324 307
s 340
= 7 341
imp 342 89
all 343
imp 344 89
* 1 341
+ 346 5
= 314 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 345 352
imp 353 89
v n10
= 184 355
imp 356 89
all 357
imp 358 89
= 7 355
imp 360 89
all 361
imp 362 89
imp 363 89
imp 359 364
imp 365 89
* 246 279
s 246
* 368 142
+ 367 369
v n11
* 371 5
+ 370 372
* 371 1
+ 127 374
= 373 375
imp 376 89
all 377
imp 378 89
imp 379 89
all 380
imp 381 89
* 246 142
+ 279 383
+ 384 372
+ 17 374
= 385 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 393 89
imp 382 394
imp 395 89
imp 396 89
imp 366 397
imp 398 89
imp 354 399
imp 339 400
imp 323 401
imp 304 402
imp 285 403
all 404
all 405
all 406
all 407
all 408
imp 278 89
imp 262 410
imp 411 89
imp 412 89
imp 409 413
imp 414 89
imp 415 89
imp 278 416
imp 417 89
imp 418 89
imp 262 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
all 433
= 263 5
imp 435 89
all 436
imp 437 89
imp 438 212
all 439
= 263 6
imp 441 89
all 442
imp 443 89
all 444
= 7 305
imp 446 89
all 447
imp 448 89
* 305 1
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
imp 438 478
all 479
all 480
= 17 0
= 1 127
imp 482 483
= 263 127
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
= 263 17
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
= 287 280
imp 595 89
all 596
imp 597 89
* 286 5
+ 599 127
= 600 279
* 286 1
+ 602 17
= 603 279
imp 604 219
imp 601 605
imp 598 606
all 607
all 608
all 609
all 610
all 611
all 612
= 306 279
imp 614 89
all 615
imp 616 89
* 142 127
+ 618 17
= 619 279
imp 620 89
imp 617 621
imp 622 89
= 7 279
imp 624 89
all 625
imp 626 89
+ 535 1
= 628 279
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
= 184 279
imp 672 89
all 673
imp 674 89
imp 627 89
imp 675 676
imp 677 89
* 307 5
+ 370 679
* 307 1
+ 127 681
= 680 682
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
+ 384 679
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
= 263 69
imp 715 89
all 716
imp 717 89
imp 438 718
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
imp 438 741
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
imp 438 753
all 754
imp 136 89
imp 755 756
imp 757 89
imp 758 89
imp 438 759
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
imp 438 808
all 809
* 564 59
* 163 70
= 811 812
all 813
all 814
all 815
all 816
= 263 142
imp 818 89
all 819
imp 820 89
= 8 142
imp 822 89
all 823
imp 824 89
= 59 279
imp 826 89
all 827
imp 828 89
imp 825 829
imp 438 830
all 831
= 25 127
imp 833 89
all 834
imp 835 89
* 183 279
s 837
* 838 5
* 305 279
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
imp 438 874
all 875
* 6 142
s 877
* 878 1
* 305 142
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
* 902 305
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
= 279 915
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
+ 279 5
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
imp 438 947
all 948
= 5 915
imp 950 89
all 951
imp 952 89
imp 953 89
imp 913 954
imp 955 89
* 183 307
s 957
= 7 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 5
= 314 964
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
= 184 305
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
= 279 1035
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
imp 438 1077
all 1078
all 1079
all 1080
all 1081
s 599
= 306 1083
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
= 184 307
imp 1097 89
all 1098
imp 1099 89
* 183 314
s 1101
= 7 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 5
= 288 1108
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
* 183 288
s 1133
= 7 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 5
= 295 1140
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
= 279 1061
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
= 281 1173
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
+ 370 1191
* 1190 1
+ 127 1193
= 1192 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
+ 384 1191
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
imp 354 1216
imp 339 1217
imp 323 1218
imp 304 1219
imp 1177 1220
all 1221
all 1222
all 1223
all 1224
all 1225
s 288
+ 1227 1
s 295
* 1229 127
s 1230
= 1228 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 288
= 142 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
s 314
+ 1245 1
* 1229 5
s 1247
= 1246 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 314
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
imp 278 1268
imp 1269 89
imp 1270 89
imp 262 1271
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
= 7 307
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1100 1290
imp 1291 89
* 314 5
+ 370 1293
* 314 1
+ 127 1295
= 1294 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
+ 384 1293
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
= 281 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 1220
all 1321
all 1322
all 1323
all 1324
all 1325
s 307
+ 1327 1
s 1229
* 1329 127
s 1330
= 1328 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 307
= 142 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
* 1329 5
s 1345
= 281 1346
imp 1347 89
all 1348
imp 1349 89
* 1 1346
+ 1351 279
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
imp 278 1366
imp 1367 89
imp 1368 89
imp 262 1369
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
= 281 1393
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
+ 370 1410
* 1173 1
+ 127 1412
= 1411 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
+ 384 1410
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
imp 354 1435
imp 339 1436
imp 323 1437
imp 304 1438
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
+ 1452 307
= 142 1453
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1451 1458
imp 1459 89
* 1245 5
s 1461
= 281 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 279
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
imp 278 1482
imp 1483 89
imp 1484 89
imp 262 1485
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
imp 438 1506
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
* 279 5
+ 1551 1552
+ 17 127
* 279 1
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
= 489 279
imp 1778 89
all 1779
imp 1780 89
= 489 142
imp 1782 89
all 1783
imp 1784 89
= 59 307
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
* 17 279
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
= 247 17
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
= 279 0
s 368
= 17 1886
imp 1885 1887
= 263 307
imp 1889 89
all 1890
imp 1891 89
= 306 307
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
= 306 265
imp 1909 89
all 1910
imp 1911 89
+ 270 127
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
= 288 0
+ 802 314
= 1 1926
imp 1925 1927
= 263 295
imp 1929 89
all 1930
imp 1931 89
= 7 295
imp 1933 89
all 1934
imp 1935 89
* 295 1
+ 1937 5
* 17 17
+ 1939 288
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
s 305
* 1952 142
s 1953
= 7 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 5
= 279 1960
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
= 287 265
imp 1978 89
all 1979
imp 1980 89
+ 270 142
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
+ 279 679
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
* 279 127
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
= 281 2097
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
+ 2115 307
= 142 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2114 2121
imp 2122 89
* 2108 5
s 2124
= 281 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 279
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
imp 278 2145
imp 2146 89
imp 2147 89
imp 262 2148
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
+ 1236 307
= 142 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 2166 2172
imp 2173 89
= 281 1248
imp 2175 89
all 2176
imp 2177 89
+ 1253 279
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
imp 278 2193
imp 2194 89
imp 2195 89
imp 262 2196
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
= 287 307
imp 2211 89
all 2212
imp 2213 89
imp 1896 89
imp 2214 2215
imp 2216 89
* 246 127
* 368 17
+ 2218 2219
+ 2220 1293
+ 279 1295
= 2221 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
* 246 17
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
+ 370 2272
* 1398 1
+ 127 2274
= 2273 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 384 2272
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
imp 354 2297
imp 339 2298
imp 323 2299
imp 304 2300
imp 285 2301
all 2302
all 2303
all 2304
all 2305
all 2306
= 1328 249
imp 2308 89
all 2309
imp 2310 89
+ 254 307
= 142 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
= 281 265
imp 2320 89
all 2321
imp 2322 89
+ 270 279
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
imp 278 2338
imp 2339 89
imp 2340 89
imp 262 2341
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
= 287 314
imp 2363 89
all 2364
imp 2365 89
= 306 314
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2366 2371
imp 2372 89
= 184 314
imp 2374 89
all 2375
imp 2376 89
= 7 314
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2377 2382
imp 2383 89
* 246 314
* 368 307
+ 2385 2386
* 288 5
+ 2387 2388
* 288 1
+ 279 2390
= 2389 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
* 246 307
+ 314 2399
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
= 247 265
imp 2462 89
all 2463
imp 2464 89
+ 270 51
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
* 5 307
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
* 5 314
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
s 286
* 2535 5
s 2536
= 306 2537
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
* 5 288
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
* 280 5
s 2582
= 306 2583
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
= 307 0
imp 2621 1887
= 263 314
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
= 295 0
+ 802 288
= 1 2644
imp 2643 2645
= 263 355
imp 2647 89
all 2648
imp 2649 89
* 355 1
+ 2651 5
+ 1939 295
= 2652 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 363 2658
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
* 324 5
s 2674
= 287 2675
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
= 314 0
imp 2707 1887
= 263 288
imp 2709 89
all 2710
imp 2711 89
= 306 288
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
= 184 288
imp 2729 89
all 2730
imp 2731 89
= 355 0
+ 802 295
= 1 2734
imp 2733 2735
= 263 371
imp 2737 89
all 2738
imp 2739 89
= 7 371
imp 2741 89
all 2742
imp 2743 89
+ 374 5
+ 1939 355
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
= 287 2768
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
= 263 279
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
+ 279 127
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
= 247 142
imp 2877 89
all 2878
imp 2879 89
+ 246 17
= 2881 127
imp 2880 2882
= 143 246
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
+ 17 246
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
* 279 279
+ 2928 679
* 142 142
* 368 2930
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
* 279 142
* 142 279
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
+ 2218 246
+ 2964 679
* 367 367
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
* 368 1939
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
* 368 3015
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
* 371 295
* 355 288
* 368 3044
+ 3043 3045
* 1393 5
+ 3046 3047
* 1393 1
+ 279 3049
= 3048 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
* 371 288
* 355 295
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
* 246 295
* 368 288
+ 3073 3074
+ 3075 3047
+ 314 3049
= 3076 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
* 246 288
+ 295 3085
+ 3086 3047
+ 307 3049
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
+ 370 3047
+ 127 3049
= 3099 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
+ 384 3047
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
* 371 314
* 355 307
* 368 3121
+ 3120 3122
+ 3123 3047
= 3124 3100
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
* 371 307
* 355 314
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
+ 370 3173
* 3172 1
+ 127 3175
= 3174 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
+ 384 3173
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
imp 354 3198
imp 339 3199
imp 323 3200
imp 304 3201
imp 1177 3202
all 3203
all 3204
all 3205
all 3206
all 3207
imp 3208 1265
imp 3209 89
imp 3210 89
imp 278 3211
imp 3212 89
imp 3213 89
imp 262 3214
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
= 281 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 3202
all 3235
all 3236
all 3237
all 3238
all 3239
+ 1393 295
s 3241
* 3242 127
s 3243
= 1328 3244
imp 3245 89
all 3246
imp 3247 89
* 1 3244
+ 3249 307
= 142 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3248 3255
imp 3256 89
* 3242 5
s 3258
= 281 3259
imp 3260 89
all 3261
imp 3262 89
* 1 3259
+ 3264 279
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
imp 278 3279
imp 3280 89
imp 3281 89
imp 262 3282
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
* 288 279
* 314 142
* 368 3298
+ 3297 3299
* 355 5
+ 3300 3301
+ 127 2651
= 3302 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
* 288 142
* 314 279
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
= 247 127
imp 3338 89
all 3339
imp 3340 89
= 247 5
imp 1868 3342
= 25 246
imp 3344 89
all 3345
imp 3346 89
imp 3347 206
imp 3348 89
imp 3343 3349
imp 3350 89
= 184 295
imp 3352 89
all 3353
imp 3354 89
* 5 246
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
+ 1467 307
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
= 306 355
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
+ 802 371
= 1 3417
imp 3416 3418
= 263 1398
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
imp 359 3442
all 3443
all 3444
* 1227 5
s 3446
= 1328 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 307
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
= 281 1398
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
+ 370 3494
* 3160 1
+ 127 3496
= 3495 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
+ 384 3494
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
imp 354 3519
imp 339 3520
imp 323 3521
imp 304 3522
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
+ 3536 307
= 142 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
= 281 3447
imp 3545 89
all 3546
imp 3547 89
+ 3452 279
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
imp 278 3563
imp 3564 89
imp 3565 89
imp 262 3566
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
* 295 5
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
imp 3580 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 1397 3202
all 3620
all 3621
all 3622
all 3623
all 3624
imp 3625 1479
imp 3626 89
imp 3627 89
imp 278 3628
imp 3629 89
imp 3630 89
imp 262 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
hyp
spec 1507 279 3652
+ 368 1
= 3654 307
imp 3655 89
all 3656
imp 3657 89
= 263 368
imp 3659 89
all 3660
imp 3661 89
= 3654 5
imp 3663 89
all 3664
imp 3665 89
imp 3666 438
imp 3662 3667
imp 123 438
imp 513 3669
all 3670
spec 140 51 3652
spec 3671 368 3672
spec 3668 279 3673
= 2 246
imp 3675 89
all 3676
imp 3677 89
imp 112 444
spec 190 0 3652
spec 3679 246 3680
spec 112 246 3652
mp 3678 3681 3682
mp 3662 3674 3683
mp 3658 3684 3652
mp 1892 3653 3685
spec 3651 5 3686
* 1886 1393
= 281 3688
imp 3689 89
all 3690
imp 3691 89
= 184 1190
imp 3693 89
all 3694
imp 3695 89
= 7 1190
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3696 3701
imp 3702 89
* 3229 5
+ 370 3704
* 3229 1
+ 127 3706
= 3705 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
+ 384 3704
+ 17 3706
= 3715 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3714 3724
imp 3725 89
imp 3726 89
imp 3703 3727
imp 3728 89
imp 354 3729
imp 339 3730
imp 323 3731
imp 304 3732
imp 3692 3733
all 3734
all 3735
all 3736
all 3737
all 3738
* 1886 314
s 3740
* 3741 127
s 3742
= 247 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 51
= 142 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
* 3741 5
s 3757
= 263 3758
imp 3759 89
all 3760
imp 3761 89
* 1 3758
+ 3763 0
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3762 3769
imp 3770 89
imp 3771 89
imp 3756 3772
imp 3773 89
imp 3774 89
imp 3739 3775
imp 3776 89
imp 3777 89
imp 278 3778
imp 3779 89
imp 3780 89
imp 262 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
* 246 1393
= 281 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 3733
all 3801
all 3802
all 3803
all 3804
all 3805
s 2385
* 3807 127
s 3808
= 1328 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 307
= 142 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
* 3807 5
s 3823
= 263 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 0
= 17 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3837 89
imp 3822 3838
imp 3839 89
imp 3840 89
imp 3806 3841
imp 3842 89
imp 3843 89
imp 278 3844
imp 3845 89
imp 3846 89
imp 262 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3795 3862
imp 3863 89
* 1886 1398
= 281 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 3523
all 3870
all 3871
all 3872
all 3873
all 3874
* 1886 288
s 3876
* 3877 127
s 3878
= 247 3879
imp 3880 89
all 3881
imp 3882 89
* 1 3879
+ 3884 51
= 142 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3883 3890
imp 3891 89
* 3877 5
s 3893
= 263 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 0
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 89
imp 3892 3908
imp 3909 89
imp 3910 89
imp 3875 3911
imp 3912 89
imp 3913 89
imp 278 3914
imp 3915 89
imp 3916 89
imp 262 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
* 246 1398
= 281 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 3523
all 3937
all 3938
all 3939
all 3940
all 3941
s 3085
* 3943 127
s 3944
= 1246 3945
imp 3946 89
all 3947
imp 3948 89
* 1 3945
+ 3950 314
= 142 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
* 3943 5
s 3959
= 263 3960
imp 3961 89
all 3962
imp 3963 89
* 1 3960
+ 3965 0
= 17 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3964 3971
imp 3972 89
imp 3973 89
imp 3958 3974
imp 3975 89
imp 3976 89
imp 3942 3977
imp 3978 89
imp 3979 89
imp 278 3980
imp 3981 89
imp 3982 89
imp 262 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3931 3998
imp 3999 89
* 246 1178
= 281 4001
imp 4002 89
all 4003
imp 4004 89
= 184 3172
imp 4006 89
all 4007
imp 4008 89
= 7 3172
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4009 4014
imp 4015 89
v n20
* 4017 5
+ 370 4018
* 4017 1
+ 127 4020
= 4019 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
+ 384 4018
+ 17 4020
= 4029 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4028 4038
imp 4039 89
imp 4040 89
imp 4016 4041
imp 4042 89
imp 354 4043
imp 339 4044
imp 323 4045
imp 304 4046
imp 4005 4047
all 4048
all 4049
all 4050
all 4051
all 4052
* 246 355
s 4054
* 4055 127
s 4056
= 1328 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 307
= 142 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
* 4055 5
s 4071
= 281 4072
imp 4073 89
all 4074
imp 4075 89
* 1 4072
+ 4077 279
= 17 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4076 4083
imp 4084 89
imp 4085 89
imp 4070 4086
imp 4087 89
imp 4088 89
imp 4053 4089
imp 4090 89
imp 4091 89
imp 278 4092
imp 4093 89
imp 4094 89
imp 262 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
= 184 4017
imp 4115 89
all 4116
imp 4117 89
= 7 4017
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4118 4123
imp 4124 89
v n21
* 4126 5
+ 370 4127
* 4126 1
+ 127 4129
= 4128 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
+ 384 4127
+ 17 4129
= 4138 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4137 4147
imp 4148 89
imp 4149 89
imp 4125 4150
imp 4151 89
imp 354 4152
imp 339 4153
imp 323 4154
imp 304 4155
imp 1397 4156
all 4157
all 4158
all 4159
all 4160
all 4161
imp 4162 1479
imp 4163 89
imp 4164 89
imp 278 4165
imp 4166 89
imp 4167 89
imp 262 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
spec 1507 314 3652
= 3654 288
imp 4190 89
all 4191
imp 4192 89
spec 3668 314 3673
mp 3662 4194 3683
mp 4193 4195 3652
mp 2712 4189 4196
spec 4188 2218 4197
* 1886 1173
= 281 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 3202
all 4204
all 4205
all 4206
all 4207
all 4208
* 1886 295
s 4210
* 4211 127
s 4212
= 247 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 51
= 142 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
* 4211 5
s 4227
= 263 4228
imp 4229 89
all 4230
imp 4231 89
* 1 4228
+ 4233 0
= 17 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
imp 4232 4239
imp 4240 89
imp 4241 89
imp 4226 4242
imp 4243 89
imp 4244 89
imp 4209 4245
imp 4246 89
imp 4247 89
imp 278 4248
imp 4249 89
imp 4250 89
imp 262 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
* 246 1173
= 281 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 3202
all 4271
all 4272
all 4273
all 4274
all 4275
s 3073
* 4277 127
s 4278
= 1228 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 288
= 142 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
* 4277 5
s 4293
= 263 4294
imp 4295 89
all 4296
imp 4297 89
* 1 4294
+ 4299 0
= 17 4300
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4298 4305
imp 4306 89
imp 4307 89
imp 4292 4308
imp 4309 89
imp 4310 89
imp 4276 4311
imp 4312 89
imp 4313 89
imp 278 4314
imp 4315 89
imp 4316 89
imp 262 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4265 4332
imp 4333 89
* 1886 1178
= 281 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 4047
all 4340
all 4341
all 4342
all 4343
all 4344
* 1886 355
s 4346
* 4347 127
s 4348
= 247 4349
imp 4350 89
all 4351
imp 4352 89
* 1 4349
+ 4354 51
= 142 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4353 4360
imp 4361 89
* 4347 5
s 4363
= 263 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 0
= 17 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
imp 4377 89
imp 4362 4378
imp 4379 89
imp 4380 89
imp 4345 4381
imp 4382 89
imp 4383 89
imp 278 4384
imp 4385 89
imp 4386 89
imp 262 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
+ 1229 1
= 4402 4057
imp 4403 89
all 4404
imp 4405 89
+ 4062 295
= 142 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
= 263 4072
imp 4415 89
all 4416
imp 4417 89
+ 4077 0
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4418 4424
imp 4425 89
imp 4426 89
imp 4414 4427
imp 4428 89
imp 4429 89
imp 4053 4430
imp 4431 89
imp 4432 89
imp 278 4433
imp 4434 89
imp 4435 89
imp 262 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4401 4451
imp 4452 89
* 1886 3229
= 281 4454
imp 4455 89
all 4456
imp 4457 89
= 184 4126
imp 4459 89
all 4460
imp 4461 89
= 7 4126
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4462 4467
imp 4468 89
v n22
* 4470 5
+ 370 4471
* 4470 1
+ 127 4473
= 4472 4474
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
+ 384 4471
+ 17 4473
= 4482 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4481 4491
imp 4492 89
imp 4493 89
imp 4469 4494
imp 4495 89
imp 354 4496
imp 339 4497
imp 323 4498
imp 304 4499
imp 4458 4500
all 4501
all 4502
all 4503
all 4504
all 4505
s 3688
* 4507 127
s 4508
= 1328 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 307
= 142 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
* 4507 5
s 4523
= 281 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 279
= 17 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
imp 4537 89
imp 4522 4538
imp 4539 89
imp 4540 89
imp 4506 4541
imp 4542 89
imp 4543 89
imp 278 4544
imp 4545 89
imp 4546 89
imp 262 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
= 184 4470
imp 4567 89
all 4568
imp 4569 89
= 7 4470
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4570 4575
imp 4576 89
v n23
* 4578 5
+ 370 4579
* 4578 1
+ 127 4581
= 4580 4582
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
+ 384 4579
+ 17 4581
= 4590 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4589 4599
imp 4600 89
imp 4601 89
imp 4577 4602
imp 4603 89
imp 354 4604
imp 339 4605
imp 323 4606
imp 304 4607
imp 1397 4608
all 4609
all 4610
all 4611
all 4612
all 4613
imp 4614 1479
imp 4615 89
imp 4616 89
imp 278 4617
imp 4618 89
imp 4619 89
imp 262 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
* 1886 279
spec 1507 295 3652
= 3654 355
imp 4643 89
all 4644
imp 4645 89
spec 3668 295 3673
mp 3662 4647 3683
mp 4646 4648 3652
mp 2650 4642 4649
spec 4640 4641 4650
* 1886 1190
= 281 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 4156
all 4657
all 4658
all 4659
all 4660
all 4661
* 1886 371
s 4663
* 4664 127
s 4665
= 247 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 51
= 142 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
* 4664 5
s 4680
= 263 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 0
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 89
imp 4679 4695
imp 4696 89
imp 4697 89
imp 4662 4698
imp 4699 89
imp 4700 89
imp 278 4701
imp 4702 89
imp 4703 89
imp 262 4704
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
imp 4715 89
all 4716
imp 4717 89
= 247 4509
imp 4719 89
all 4720
imp 4721 89
+ 4514 51
= 142 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
= 263 4524
imp 4731 89
all 4732
imp 4733 89
+ 4529 0
= 17 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 4734 4740
imp 4741 89
imp 4742 89
imp 4730 4743
imp 4744 89
imp 4745 89
imp 4506 4746
imp 4747 89
imp 4748 89
imp 278 4749
imp 4750 89
imp 4751 89
imp 262 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
* 1886 3160
= 281 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 4608
all 4772
all 4773
all 4774
all 4775
all 4776
s 3865
* 4778 127
s 4779
= 247 4780
imp 4781 89
all 4782
imp 4783 89
* 1 4780
+ 4785 51
= 142 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4784 4791
imp 4792 89
* 4778 5
s 4794
= 281 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 279
= 17 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
imp 4808 89
imp 4793 4809
imp 4810 89
imp 4811 89
imp 4777 4812
imp 4813 89
imp 4814 89
imp 278 4815
imp 4816 89
imp 4817 89
imp 262 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
= 263 1393
imp 4833 89
all 4834
imp 4835 89
+ 17 2272
+ 0 2274
= 4837 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
+ 127 1410
= 4846 1422
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 1406 119
imp 1402 4854
imp 4853 4855
* 1178 5
+ 127 4857
* 1178 1
+ 17 4859
= 4858 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
= 184 1173
imp 4868 89
all 4869
imp 4870 89
= 7 1173
imp 4872 89
all 4873
imp 4874 89
imp 4875 119
imp 4871 4876
imp 4867 4877
all 4878
spec 1627 371 3652
spec 4879 1 4880
spec 4856 0 4881
+ 0 2272
= 4883 2284
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
+ 0 1410
= 4891 1422
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
+ 17 1410
+ 0 1412
= 4899 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4898 4907
+ 17 4857
+ 127 4859
= 4909 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4867 4917
all 4918
spec 557 371 3652
spec 4919 0 4920
spec 4908 1 4921
refl 1
law 4923
= 4899 1413
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
* 307 0
* 0 307
+ 4932 4933
* 314 0
* 0 314
+ 4935 4936
= 4937 1
+ 0 0
add0 0
law 4940
+ 0 4933
+ 0 4936
= 4943 2
spec 49 307 3652
refl 4942
law 4946
subst 4944 4933 0 4945 4947
+ 1 4936
= 4937 4949
mul0 307
law 4951
refl 4934
law 4953
subst 4950 4932 0 4952 4954
subst 4938 4942 4939 4948 4955
subst 4938 4939 0 4941 4956
* 288 288
* 0 0
* 368 4959
+ 4958 4960
+ 4961 2272
= 4962 2275
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
* 288 0
* 0 288
+ 4970 4971
+ 4972 2272
= 4973 2284
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4969 4981
* 246 3229
+ 4983 4983
= 281 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 4500
all 4989
all 4990
all 4991
all 4992
all 4993
+ 3796 3796
s 4995
* 4996 127
s 4997
= 1328 4998
imp 4999 89
all 5000
imp 5001 89
* 1 4998
+ 5003 307
= 142 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
* 4996 5
s 5012
= 281 5013
imp 5014 89
all 5015
imp 5016 89
* 1 5013
+ 5018 279
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5017 5024
imp 5025 89
imp 5026 89
imp 5011 5027
imp 5028 89
imp 5029 89
imp 4994 5030
imp 5031 89
imp 5032 89
imp 278 5033
imp 5034 89
imp 5035 89
imp 262 5036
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
imp 5047 89
all 5048
imp 5049 89
= 281 4983
imp 5051 89
all 5052
imp 5053 89
imp 5054 4500
all 5055
all 5056
all 5057
all 5058
all 5059
s 371
+ 5061 1
s 3796
* 5063 127
s 5064
= 5062 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 371
= 142 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
* 5063 5
s 5079
= 263 5080
imp 5081 89
all 5082
imp 5083 89
* 1 5080
+ 5085 0
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5084 5091
imp 5092 89
imp 5093 89
imp 5078 5094
imp 5095 89
imp 5096 89
imp 5060 5097
imp 5098 89
imp 5099 89
imp 278 5100
imp 5101 89
imp 5102 89
imp 262 5103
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
imp 5114 89
all 5115
imp 5116 89
* 246 3160
= 281 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 4608
all 5123
all 5124
all 5125
all 5126
all 5127
+ 2097 1
s 3932
* 5130 127
s 5131
= 5129 5132
imp 5133 89
all 5134
imp 5135 89
* 1 5132
+ 5137 1393
= 142 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5136 5143
imp 5144 89
* 5130 5
s 5146
= 263 5147
imp 5148 89
all 5149
imp 5150 89
* 1 5147
+ 5152 0
= 17 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5151 5158
imp 5159 89
imp 5160 89
imp 5145 5161
imp 5162 89
imp 5163 89
imp 5128 5164
imp 5165 89
imp 5166 89
imp 278 5167
imp 5168 89
imp 5169 89
imp 262 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
+ 5118 5118
= 281 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 4608
all 5190
all 5191
all 5192
all 5193
all 5194
+ 3932 3932
s 5196
* 5197 127
s 5198
= 1246 5199
imp 5200 89
all 5201
imp 5202 89
* 1 5199
+ 5204 314
= 142 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
* 5197 5
s 5213
= 281 5214
imp 5215 89
all 5216
imp 5217 89
* 1 5214
+ 5219 279
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5218 5225
imp 5226 89
imp 5227 89
imp 5212 5228
imp 5229 89
imp 5230 89
imp 5195 5231
imp 5232 89
imp 5233 89
imp 278 5234
imp 5235 89
imp 5236 89
imp 262 5237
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
imp 5248 89
all 5249
imp 5250 89
* 295 295
+ 5252 4960
+ 5253 1410
+ 142 1412
= 5254 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
* 295 0
* 0 295
+ 5263 5264
+ 5265 1410
= 5266 1422
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5262 5274
imp 5275 89
imp 5251 5276
imp 5184 5277
* 246 3172
= 281 5279
imp 5280 89
all 5281
imp 5282 89
= 184 4578
imp 5284 89
all 5285
imp 5286 89
= 7 4578
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5287 5292
imp 5293 89
v n24
* 5295 5
+ 370 5296
* 5295 1
+ 127 5298
= 5297 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
+ 384 5296
+ 17 5298
= 5307 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5306 5316
imp 5317 89
imp 5318 89
imp 5294 5319
imp 5320 89
imp 354 5321
imp 339 5322
imp 323 5323
imp 304 5324
imp 5283 5325
all 5326
all 5327
all 5328
all 5329
all 5330
s 1398
+ 5332 1
s 4266
* 5334 127
s 5335
= 5333 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 1398
= 142 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
* 5334 5
s 5350
= 263 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 0
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
imp 5364 89
imp 5349 5365
imp 5366 89
imp 5367 89
imp 5331 5368
imp 5369 89
imp 5370 89
imp 278 5371
imp 5372 89
imp 5373 89
imp 262 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
+ 5279 5279
= 281 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 5325
all 5394
all 5395
all 5396
all 5397
all 5398
+ 4266 4266
s 5400
* 5401 127
s 5402
= 1328 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 307
= 142 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
* 5401 5
s 5417
= 281 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 279
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
imp 5431 89
imp 5416 5432
imp 5433 89
imp 5434 89
imp 5399 5435
imp 5436 89
imp 5437 89
imp 278 5438
imp 5439 89
imp 5440 89
imp 262 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
* 355 355
+ 5456 4960
+ 5457 4857
= 5458 4910
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
* 355 0
* 0 355
+ 5466 5467
+ 5468 4857
= 5469 4860
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5465 5477
imp 5478 89
imp 5455 5479
imp 5388 5480
all 5481
* 246 4017
= 281 5483
imp 5484 89
all 5485
imp 5486 89
= 184 5295
imp 5488 89
all 5489
imp 5490 89
= 7 5295
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5491 5496
imp 5497 89
v n25
* 5499 5
+ 370 5500
* 5499 1
+ 127 5502
= 5501 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
+ 384 5500
+ 17 5502
= 5511 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5510 5520
imp 5521 89
imp 5522 89
imp 5498 5523
imp 5524 89
imp 354 5525
imp 339 5526
imp 323 5527
imp 304 5528
imp 5487 5529
all 5530
all 5531
all 5532
all 5533
all 5534
+ 1316 1
s 4001
* 5537 127
s 5538
= 5536 5539
imp 5540 89
all 5541
imp 5542 89
* 1 5539
+ 5544 1173
= 142 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5543 5550
imp 5551 89
* 5537 5
s 5553
= 1246 5554
imp 5555 89
all 5556
imp 5557 89
* 1 5554
+ 5559 314
= 17 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
imp 5558 5565
imp 5566 89
imp 5567 89
imp 5552 5568
imp 5569 89
imp 5570 89
imp 5535 5571
imp 5572 89
imp 5573 89
imp 278 5574
imp 5575 89
imp 5576 89
imp 262 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
+ 5483 5483
= 281 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 5529
all 5597
all 5598
all 5599
all 5600
all 5601
+ 4001 4001
s 5603
* 5604 127
s 5605
= 1328 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 307
= 142 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
* 5604 5
s 5620
= 281 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 279
= 17 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
imp 5634 89
imp 5619 5635
imp 5636 89
imp 5637 89
imp 5602 5638
imp 5639 89
imp 5640 89
imp 278 5641
imp 5642 89
imp 5643 89
imp 262 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
* 371 371
* 0 142
* 368 5660
+ 5659 5661
+ 5662 1191
= 5663 1194
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
* 371 142
* 0 371
+ 5671 5672
+ 5673 1191
= 5674 1203
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5670 5682
imp 5683 89
imp 5658 5684
imp 5591 5685
all 5686
all 5687
* 246 4126
= 281 5689
imp 5690 89
all 5691
imp 5692 89
= 184 5499
imp 5694 89
all 5695
imp 5696 89
= 7 5499
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5697 5702
imp 5703 89
v n26
* 5705 5
+ 370 5706
* 5705 1
+ 127 5708
= 5707 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
+ 384 5706
+ 17 5708
= 5717 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5716 5726
imp 5727 89
imp 5728 89
imp 5704 5729
imp 5730 89
imp 354 5731
imp 339 5732
imp 323 5733
imp 304 5734
imp 5693 5735
all 5736
all 5737
all 5738
all 5739
all 5740
* 246 1190
s 5742
* 5743 127
s 5744
= 1228 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 288
= 142 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
* 5743 5
s 5759
= 1246 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 314
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 89
imp 5758 5774
imp 5775 89
imp 5776 89
imp 5741 5777
imp 5778 89
imp 5779 89
imp 278 5780
imp 5781 89
imp 5782 89
imp 262 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
+ 5689 5689
= 281 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 5735
all 5803
all 5804
all 5805
all 5806
all 5807
+ 5742 5742
s 5809
* 5810 127
s 5811
= 1328 5812
imp 5813 89
all 5814
imp 5815 89
* 1 5812
+ 5817 307
= 142 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5816 5823
imp 5824 89
* 5810 5
s 5826
= 281 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 279
= 17 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
imp 5840 89
imp 5825 5841
imp 5842 89
imp 5843 89
imp 5808 5844
imp 5845 89
imp 5846 89
imp 278 5847
imp 5848 89
imp 5849 89
imp 262 5850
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
imp 5861 89
all 5862
imp 5863 89
* 1393 279
+ 5865 5661
+ 5866 3704
= 5867 3707
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
* 1393 142
* 0 279
+ 5875 5876
+ 5877 3704
= 5878 3716
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5874 5886
imp 5887 89
imp 5864 5888
imp 5797 5889
all 5890
all 5891
all 5892
= 184 5705
imp 5894 89
all 5895
imp 5896 89
= 7 5705
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5897 5902
imp 5903 89
v n27
* 5905 5
+ 370 5906
* 5905 1
+ 127 5908
= 5907 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
+ 384 5906
+ 17 5908
= 5917 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5916 5926
imp 5927 89
imp 5928 89
imp 5904 5929
imp 5930 89
imp 354 5931
imp 339 5932
imp 323 5933
imp 304 5934
imp 1177 5935
all 5936
all 5937
all 5938
all 5939
all 5940
imp 5941 1265
imp 5942 89
imp 5943 89
imp 278 5944
imp 5945 89
imp 5946 89
imp 262 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
* 246 4470
+ 5962 1173
= 281 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 5935
all 5968
all 5969
all 5970
all 5971
all 5972
+ 4983 295
s 5974
* 5975 127
s 5976
= 1328 5977
imp 5978 89
all 5979
imp 5980 89
* 1 5977
+ 5982 307
= 142 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5981 5988
imp 5989 89
* 5975 5
s 5991
= 281 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 279
= 17 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 6005 89
imp 5990 6006
imp 6007 89
imp 6008 89
imp 5973 6009
imp 6010 89
imp 6011 89
imp 278 6012
imp 6013 89
imp 6014 89
imp 262 6015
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
imp 6026 89
all 6027
imp 6028 89
* 1398 279
+ 6030 5661
+ 6031 3494
= 6032 3497
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
* 1398 142
+ 6040 5876
+ 6041 3494
= 6042 3506
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6039 6050
imp 6051 89
imp 6029 6052
imp 5961 6053
all 6054
all 6055
all 6056
all 6057
= 281 5147
imp 6059 89
all 6060
imp 6061 89
+ 5152 279
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6070 89
imp 5145 6071
imp 6072 89
imp 6073 89
imp 5128 6074
imp 6075 89
imp 6076 89
imp 278 6077
imp 6078 89
imp 6079 89
imp 262 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
= 184 5905
imp 6095 89
all 6096
imp 6097 89
= 7 5905
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6098 6103
imp 6104 89
v n28
* 6106 5
+ 370 6107
* 6106 1
+ 127 6109
= 6108 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
+ 384 6107
+ 17 6109
= 6118 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6117 6127
imp 6128 89
imp 6129 89
imp 6105 6130
imp 6131 89
imp 354 6132
imp 339 6133
imp 323 6134
imp 304 6135
imp 1177 6136
all 6137
all 6138
all 6139
all 6140
all 6141
imp 6142 1265
imp 6143 89
imp 6144 89
imp 278 6145
imp 6146 89
imp 6147 89
imp 262 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
* 246 4578
+ 6163 1173
= 281 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 6136
all 6169
all 6170
all 6171
all 6172
all 6173
+ 5118 295
s 6175
* 6176 127
s 6177
= 1328 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 307
= 142 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
* 6176 5
s 6192
= 281 6193
imp 6194 89
all 6195
imp 6196 89
* 1 6193
+ 6198 279
= 17 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
imp 6206 89
imp 6191 6207
imp 6208 89
imp 6209 89
imp 6174 6210
imp 6211 89
imp 6212 89
imp 278 6213
imp 6214 89
imp 6215 89
imp 262 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
* 1173 279
+ 6231 3299
+ 6232 3173
= 6233 3176
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
* 1173 142
+ 6241 3312
+ 6242 3173
= 6243 3185
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6240 6251
imp 6252 89
imp 6230 6253
imp 6162 6254
all 6255
all 6256
all 6257
all 6258
all 6259
imp 6094 6260
= 1328 5336
imp 6262 89
all 6263
imp 6264 89
+ 5341 307
= 142 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
= 281 5351
imp 6274 89
all 6275
imp 6276 89
+ 5356 279
= 17 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 89
imp 6273 6286
imp 6287 89
imp 6288 89
imp 5331 6289
imp 6290 89
imp 6291 89
imp 278 6292
imp 6293 89
imp 6294 89
imp 262 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
= 184 6106
imp 6310 89
all 6311
imp 6312 89
= 7 6106
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6313 6318
imp 6319 89
v n29
* 6321 5
+ 370 6322
* 6321 1
+ 127 6324
= 6323 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
+ 384 6322
+ 17 6324
= 6333 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6332 6342
imp 6343 89
imp 6344 89
imp 6320 6345
imp 6346 89
imp 354 6347
imp 339 6348
imp 323 6349
imp 304 6350
imp 1177 6351
all 6352
all 6353
all 6354
all 6355
all 6356
imp 6357 1265
imp 6358 89
imp 6359 89
imp 278 6360
imp 6361 89
imp 6362 89
imp 262 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
* 246 5295
+ 6378 1173
= 281 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 6351
all 6384
all 6385
all 6386
all 6387
all 6388
+ 5279 295
s 6390
* 6391 127
s 6392
= 1328 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 307
= 142 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
* 6391 5
s 6407
= 281 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 279
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 89
imp 6406 6422
imp 6423 89
imp 6424 89
imp 6389 6425
imp 6426 89
imp 6427 89
imp 278 6428
imp 6429 89
imp 6430 89
imp 262 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
+ 3300 4018
= 6446 4021
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
+ 3313 4018
= 6454 4030
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6453 6462
imp 6463 89
imp 6445 6464
imp 6377 6465
all 6466
all 6467
all 6468
all 6469
all 6470
imp 6309 6471
all 6472
imp 1397 5529
all 6474
all 6475
all 6476
all 6477
all 6478
imp 6479 1479
imp 6480 89
imp 6481 89
imp 278 6482
imp 6483 89
imp 6484 89
imp 262 6485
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
imp 6496 89
all 6497
imp 6498 89
= 184 6321
imp 6500 89
all 6501
imp 6502 89
= 7 6321
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6503 6508
imp 6509 89
v n30
* 6511 5
+ 370 6512
* 6511 1
+ 127 6514
= 6513 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
+ 384 6512
+ 17 6514
= 6523 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6522 6532
imp 6533 89
imp 6534 89
imp 6510 6535
imp 6536 89
imp 354 6537
imp 339 6538
imp 323 6539
imp 304 6540
imp 1177 6541
all 6542
all 6543
all 6544
all 6545
all 6546
imp 6547 1265
imp 6548 89
imp 6549 89
imp 278 6550
imp 6551 89
imp 6552 89
imp 262 6553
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
imp 6564 89
all 6565
imp 6566 89
imp 3234 6541
all 6568
all 6569
all 6570
all 6571
all 6572
imp 6573 3276
imp 6574 89
imp 6575 89
imp 278 6576
imp 6577 89
imp 6578 89
imp 262 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
+ 3300 4127
= 6594 4130
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
+ 3313 4127
= 6602 4139
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6601 6610
imp 6611 89
imp 6593 6612
imp 6567 6613
all 6614
all 6615
all 6616
all 6617
all 6618
imp 6499 6619
all 6620
all 6621
spec 3336 371 3652
spec 6622 2385 6623
spec 6473 307 6624
spec 6261 0 6625
mp 5117 6626 3652
spec 6058 2385 6627
spec 5893 307 6628
spec 5688 0 6629
spec 5482 5 6630
spec 5278 1 6631
mp 5117 6632 3652
= 281 355
imp 6634 89
all 6635
imp 6636 89
imp 6637 4608
all 6638
all 6639
all 6640
all 6641
all 6642
* 280 127
s 6644
= 1246 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 314
= 142 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
= 1328 2583
imp 6659 89
all 6660
imp 6661 89
+ 2588 307
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6670 89
imp 6658 6671
imp 6672 89
imp 6673 89
imp 6643 6674
imp 6675 89
imp 6676 89
imp 278 6677
imp 6678 89
imp 6679 89
imp 262 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
+ 2385 2385
= 3876 1
+ 314 314
+ 314 6697
+ 314 6698
+ 3085 3085
= 1 6700
= 6700 1
+ 6697 6697
+ 288 288
+ 6704 1
+ 288 1
+ 288 6706
= 6705 6707
+ 295 5
+ 6709 1
+ 295 8
= 6710 6711
all 6712
spec 23 314 3652
spec 6713 314 6714
spec 6708 6697 6715
+ 6697 2385
+ 6704 3085
= 6718 6705
= 3085 1
+ 51 51
* 6721 314
* 6721 288
= 6723 1
* 51 314
+ 6725 6725
* 51 288
+ 6727 6727
= 6728 1
+ 314 6725
+ 288 6727
= 6731 6706
spec 56 314 3652
refl 6730
law 6734
subst 6732 6725 314 6733 6735
+ 1 6727
= 6728 6737
refl 6726
law 6739
subst 6738 6725 314 6733 6740
subst 6729 6730 6697 6736 6741
* 6721 1
+ 55 55
= 6743 6744
+ 51 5
* 6746 1
+ 55 59
= 6747 6748
all 6749
spec 80 51 3652
spec 6750 51 6751
spec 6745 314 6752
subst 6724 6726 6697 6742 6753
* 1 288
= 3085 6755
= 1 6721
= 6721 1
+ 51 0
s 6759
= 6760 208
add0 51
law 6762
refl 6760
law 6764
subst 6761 6759 51 6763 6765
addS 51 0
law 6767
subst 6758 6760 246 6766 6768
refl 6721
law 6770
subst 6757 6721 246 6769 6771
refl 2385
law 6773
subst 6756 246 6721 6772 6774
subst 6720 6722 6697 6754 6775
refl 6717
law 6777
subst 6719 2385 6697 6776 6778
+ 1 3085
= 6700 6780
refl 6695
law 6782
subst 6781 2385 6697 6776 6783
subst 6702 6717 6703 6779 6784
subst 6702 6703 6699 6716 6785
subst 6701 6695 6699 6786 6783
+ 51 6721
+ 51 6788
* 6789 314
* 6789 288
= 6791 1
* 6788 314
+ 6725 6793
* 6788 288
+ 6727 6795
= 6796 1
+ 314 6793
+ 288 6795
= 6799 6706
= 6795 1
+ 6725 6722
+ 6727 6723
= 6803 1
+ 314 6722
+ 288 6723
= 6806 6706
refl 6805
law 6808
subst 6807 6722 6697 6754 6809
+ 1 6723
= 6803 6811
refl 6802
law 6813
subst 6812 6725 314 6733 6814
subst 6804 6805 6698 6810 6815
* 6788 1
+ 55 6743
= 6817 6818
spec 6750 6721 6751
spec 6819 314 6820
subst 6801 6802 6698 6816 6821
refl 6798
law 6823
subst 6800 6793 6698 6822 6824
+ 1 6795
= 6796 6826
refl 6794
law 6828
subst 6827 6725 314 6733 6829
subst 6797 6798 6699 6825 6830
* 6789 1
+ 55 6817
= 6832 6833
spec 6750 6788 6751
spec 6834 314 6835
subst 6792 6794 6699 6831 6836
= 3876 6755
= 1886 1
+ 6788 51
= 6840 1
+ 6721 51
+ 51 6842
= 6843 263
+ 6721 1
+ 51 263
= 6845 6846
+ 6746 1
+ 51 8
= 6848 6849
all 6850
spec 23 51 3652
spec 6851 51 6852
spec 6847 51 6853
refl 6843
law 6855
subst 6844 6842 6788 6854 6856
+ 6788 1
+ 51 6845
= 6858 6859
spec 6851 6721 6852
spec 6860 51 6861
subst 6841 6843 6789 6857 6862
s 6788
= 1 6840
+ 6788 0
s 6866
= 6867 208
add0 6788
law 6869
refl 6867
law 6871
subst 6868 6866 6788 6870 6872
addS 6788 0
law 6874
subst 6841 6867 6864 6873 6875
refl 6840
law 6877
subst 6865 6840 6864 6876 6878
= 1886 208
= 368 1
s 6721
= 1 6842
= 6842 1
+ 6721 0
s 6885
= 6886 208
add0 6721
law 6888
refl 6886
law 6890
subst 6887 6885 6721 6889 6891
addS 6721 0
law 6893
subst 6884 6886 6882 6892 6894
refl 6842
law 6896
subst 6883 6842 6882 6895 6897
= 368 208
refl 368
law 6900
subst 6899 246 6721 6772 6901
subst 6881 6882 6842 6898 6902
subst 6881 6842 6788 6854 6903
refl 1886
law 6905
subst 6880 368 6788 6904 6906
subst 6839 6864 6840 6879 6907
subst 6839 6840 6789 6863 6908
refl 3740
law 6910
subst 6838 1886 6789 6909 6911
subst 6696 6790 6699 6837 6912
subst 6696 6699 6695 6787 6913
subst 6694 3740 6695 6914 3652
mp 5050 6633 6915
mp 4980 3652 3652
intro 6917
intro 6918
mp 4982 6916 6919
intro 6920
dne 6921
subst 4931 4934 0 4957 6922
subst 4898 1 1 4924 6923
mp 4890 4922 6924
mp 4845 4882 6925
= 247 1393
imp 6927 89
all 6928
imp 6929 89
= 247 1398
imp 6931 89
all 6932
imp 6933 89
= 1246 4780
imp 6935 89
all 6936
imp 6937 89
+ 4785 314
= 142 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6938 6944
imp 6945 89
imp 6946 4809
imp 6947 89
imp 6948 89
imp 4777 6949
imp 6950 89
imp 6951 89
imp 278 6952
imp 6953 89
imp 6954 89
imp 262 6955
imp 6956 89
imp 6957 89
all 6958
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
= 306 1398
imp 6970 89
all 6971
imp 6972 89
imp 6973 1407
imp 6974 89
imp 6969 6975
imp 6934 6976
= 247 1173
imp 6978 89
all 6979
imp 6980 89
* 1886 3172
= 281 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 5325
all 6987
all 6988
all 6989
all 6990
all 6991
s 4199
* 6993 127
s 6994
= 1328 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 307
= 142 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
* 6993 5
s 7009
= 281 7010
imp 7011 89
all 7012
imp 7013 89
* 1 7010
+ 7015 279
= 17 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7014 7021
imp 7022 89
imp 7023 89
imp 7008 7024
imp 7025 89
imp 7026 89
imp 6992 7027
imp 7028 89
imp 7029 89
imp 278 7030
imp 7031 89
imp 7032 89
imp 262 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 4875 89
imp 4871 7048
imp 7049 89
imp 7047 7050
imp 6981 7051
all 7052
= 247 1178
imp 7054 89
all 7055
imp 7056 89
imp 6499 1189
imp 7057 7058
all 7059
all 7060
spec 3613 371 3652
spec 7061 3740 7062
spec 7053 5 7063
spec 6977 1 7064
= 247 246
imp 7066 89
all 7067
imp 7068 89
imp 3342 89
all 7070
imp 7071 89
imp 7072 7072
imp 7069 7073
imp 123 7072
imp 1868 7075
all 7076
spec 140 246 3652
spec 7077 246 7078
spec 7074 371 7079
spec 107 246 3652
mp 7069 7080 7081
= 3654 1393
imp 7083 89
all 7084
imp 7085 89
= 247 368
imp 7087 89
all 7088
imp 7089 89
imp 3666 7072
imp 7090 7091
spec 7077 368 7078
spec 7092 371 7093
spec 117 246 3652
mp 7090 7094 7095
mp 7086 7096 3652
mp 6930 7082 7097
mp 6930 7065 7098
mp 4561 7099 3652
mp 2268 3652 3652
intro 7101
intro 7102
mp 2270 7100 7103
intro 7104
dne 7105
mp 2268 6926 7106
spec 3668 371 3673
mp 3662 7108 3683
mp 7086 7109 3652
mp 4836 7107 7110
= 281 4780
imp 7112 89
all 7113
imp 7114 89
+ 4785 279
= 142 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
= 1328 4795
imp 7124 89
all 7125
imp 7126 89
+ 4800 307
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 7123 7136
imp 7137 89
imp 7138 89
imp 4777 7139
imp 7140 89
imp 7141 89
imp 278 7142
imp 7143 89
imp 7144 89
imp 262 7145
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
imp 7156 89
all 7157
imp 7158 89
+ 127 2272
+ 51 2274
= 7160 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
+ 142 1410
= 7169 1422
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 1406 634
imp 6973 7177
imp 7176 7178
spec 4879 5 4880
spec 7179 51 7180
+ 4958 2272
= 7182 7161
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
+ 4958 2274
= 7160 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
+ 5252 1412
= 7169 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
+ 5252 1410
= 7206 1422
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 7176
imp 7205 7214
+ 279 4857
= 7216 4910
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
= 7216 4860
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 4867 7230
imp 7223 7231
all 7232
* 307 307
+ 142 1191
= 7235 1194
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
+ 127 1191
= 7243 1203
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
= 7235 1203
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7250 7257
imp 7242 7258
all 7259
all 7260
spec 1681 371 3652
spec 7261 5 7262
spec 7233 7234 7263
spec 7215 51 7264
= 7182 2275
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
= 4899 7198
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7213 7279
spec 4919 7234 4920
spec 7280 5 7281
refl 5
law 7283
= 4899 5255
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
+ 7234 4960
* 314 314
+ 7293 4960
= 7294 1
+ 7234 0
add0 7234
law 7297
+ 7293 1
= 7294 7299
= 4960 1
* 6788 0
mul0 6788
law 7303
* 6788 4959
= 7305 6817
mul0 0
law 7307
refl 7305
law 7309
subst 7306 4959 0 7308 7310
* 1 4959
= 4960 7312
refl 4960
law 7314
subst 7313 368 6788 6904 7315
subst 7301 7305 7302 7311 7316
subst 7301 7302 0 7304 7317
refl 7292
law 7319
subst 7300 4960 0 7318 7320
subst 7295 7296 7234 7298 7321
mp 4969 3652 3652
intro 7323
intro 7324
mp 4982 6916 7325
intro 7326
dne 7327
subst 7291 7292 7234 7322 7328
subst 7213 5 5 7284 7329
mp 7272 7282 7330
mp 7197 7265 7331
+ 288 4958
+ 7333 2272
+ 288 51
+ 7335 2274
= 7334 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
+ 17 5252
+ 7344 1410
+ 17 51
+ 7346 1412
= 7345 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
+ 51 1412
= 7206 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7354 7362
+ 17 5456
+ 7364 4857
+ 1554 4859
= 7365 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
+ 5456 4857
= 7374 4910
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7373 7381
all 7382
+ 1551 1191
+ 1554 1193
= 7384 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 7242
all 7393
all 7394
spec 1576 371 3652
spec 7395 7234 7396
spec 7383 51 7397
spec 7363 307 7398
= 4883 7336
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
= 7334 4838
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
+ 295 5252
+ 7414 1410
= 7415 4900
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
= 7415 1422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 4898 7429
imp 7422 7430
+ 307 51
+ 355 5456
+ 7433 4857
= 7434 4910
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
= 7434 4860
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 4867 7448
imp 7441 7449
all 7450
+ 307 7234
spec 7261 7452 7262
spec 7451 0 7453
spec 7431 7432 7454
+ 5263 1412
= 4899 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
+ 51 307
* 307 7464
+ 51 314
* 314 7466
= 7467 1
* 307 51
+ 7469 7234
* 314 51
+ 7471 7293
+ 1 7293
= 7472 7473
spec 53 307 3652
refl 7470
law 7476
subst 7474 7469 307 7475 7477
* 314 263
+ 7471 1295
= 7479 7480
* 288 8
+ 2388 2390
= 7482 7483
all 7484
spec 74 307 3652
spec 7485 51 7486
spec 7481 307 7487
subst 7468 7470 7452 7478 7488
+ 51 288
+ 7490 2272
= 7491 4838
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
+ 288 2272
+ 288 2274
= 7499 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
+ 295 1410
+ 295 1412
= 7508 7509
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
+ 51 295
+ 7517 1410
= 7518 1422
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
* 295 7517
+ 7526 1410
* 295 17
+ 7528 1412
= 7527 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7525 7536
imp 7516 7537
+ 355 4857
+ 355 4859
= 7539 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
* 355 127
+ 7548 4857
* 355 17
+ 7550 4859
= 7549 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 4867 7558
imp 7547 7559
all 7560
+ 371 1191
+ 142 1193
= 7562 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
* 371 127
+ 7571 1191
+ 161 1193
= 7572 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 7250 7580
imp 7570 7581
all 7582
all 7583
+ 279 3704
+ 142 3706
= 7585 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
+ 127 3704
= 7594 3716
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
+ 2070 3704
+ 161 3706
= 7602 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7601 7610
imp 7593 7611
all 7612
all 7613
all 7614
spec 2085 371 3652
spec 7615 307 7616
spec 7584 307 7617
spec 7561 7464 7618
spec 7538 0 7619
= 4899 1422
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
spec 2095 371 3652
spec 7627 307 7628
mp 7507 7620 7629
refl 0
law 7631
= 1393 1
= 1245 1
+ 314 1
+ 1 314
= 7635 7636
spec 15 307 3652
spec 7637 51 7638
+ 314 51
= 1 7640
= 7640 1
+ 307 0
s 7643
+ 314 0
s 7645
= 7646 208
add0 307
law 7648
refl 7644
law 7650
subst 7647 7643 307 7649 7651
addS 307 0
law 7653
subst 7642 7644 1327 7652 7654
refl 7432
law 7656
subst 7641 7432 1327 7655 7657
subst 7634 7432 7464 7639 7658
subst 7633 1327 7464 7659 3652
* 1393 0
+ 1393 7661
+ 0 3049
= 7662 7663
imp 7664 89
all 7665
imp 7666 89
+ 1398 2272
= 7668 4838
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
spec 7673 0 3652
* 371 0
+ 371 7675
* 371 51
+ 0 7677
= 7676 7678
spec 7665 51 3652
= 7662 1
* 1393 51
+ 0 7682
= 1 7683
= 7683 1
+ 0 371
spec 3 371 3652
= 7683 2
spec 53 371 3652
refl 7678
law 7690
subst 7688 7677 371 7689 7691
subst 7685 7686 371 7687 7692
subst 7684 7678 371 7693 7691
+ 371 0
add0 371
law 7696
+ 1393 1
= 7662 7698
mul0 371
law 7700
refl 7676
law 7702
subst 7699 7675 0 7701 7703
subst 7681 7695 371 7697 7704
subst 7681 371 7678 7694 7705
mp 7679 7680 7706
intro 7707
mp 7667 7674 7708
intro 7709
subst 4907 371 7464 7660 7710
subst 7525 0 0 7632 7711
mp 7498 7630 7712
subst 7463 7465 7452 7489 7713
subst 7429 4932 0 4952 7714
mp 7413 7455 7715
subst 7641 7432 7464 7639 7657
+ 7517 1412
= 4899 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7525 7725
spec 4919 7464 4920
spec 7726 0 7727
mp 7498 7728 7712
subst 7725 0 0 7632 7729
subst 4898 7464 7432 7717 7730
mp 7406 7716 7731
mp 7343 7399 7732
mp 7189 7332 7733
mp 7168 7181 7734
mp 2264 3652 3652
intro 7736
intro 7737
mp 2270 7100 7738
intro 7739
dne 7740
mp 2264 7735 7741
mp 6930 7742 7098
subst 7159 5 51 7743 3652
subst 4832 1 0 7111 7744
mp 4766 3652 7745
intro 7746
gen 7747
mp 4563 3652 7748
intro 7749
dne 7750
mp 4718 3652 7751
intro 7752
gen 7753
mp 4566 4651 7754
intro 7755
dne 7756
mp 4401 3652 7757
mp 4450 7758 3652
intro 7759
intro 7760
= 281 5742
imp 7762 89
all 7763
imp 7764 89
imp 7765 4156
all 7766
all 7767
all 7768
all 7769
all 7770
s 355
+ 7772 1
* 246 371
s 7774
* 7775 127
s 7776
= 7773 7777
imp 7778 89
all 7779
imp 7780 89
* 1 7777
+ 7782 355
= 142 7783
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 7781 7788
imp 7789 89
* 7775 5
s 7791
= 281 7792
imp 7793 89
all 7794
imp 7795 89
* 1 7792
+ 7797 279
= 17 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7796 7803
imp 7804 89
imp 7805 89
imp 7790 7806
imp 7807 89
imp 7808 89
imp 7771 7809
imp 7810 89
imp 7811 89
imp 278 7812
imp 7813 89
imp 7814 89
imp 262 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
+ 17 372
+ 0 374
= 7830 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
+ 127 3047
= 7839 3109
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
= 184 371
imp 7847 89
all 7848
imp 7849 89
imp 2744 119
imp 7850 7851
imp 7846 7852
= 7160 2284
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 2268 119
imp 2264 7861
imp 7860 7862
all 7863
spec 1627 295 3652
spec 7864 1 7865
spec 7853 0 7866
+ 0 372
= 7868 386
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
+ 0 3047
= 7876 3109
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
+ 17 3047
= 7884 7663
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7883 7891
= 4837 2275
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7860 7899
all 7900
spec 557 295 3652
spec 7901 0 7902
spec 7892 1 7903
= 7884 3100
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
* 0 17
+ 7912 3015
* 0 127
+ 7914 3026
= 7915 1
+ 0 3015
+ 0 3026
= 7918 2
mul0 17
law 7920
refl 7917
law 7922
subst 7919 3015 0 7921 7923
+ 1 3026
= 7915 7925
spec 49 17 3652
refl 7913
law 7928
subst 7926 7912 0 7927 7929
subst 7916 7917 4939 7924 7930
subst 7916 4939 0 4941 7931
+ 4959 2931
+ 7933 372
= 7934 375
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
* 142 0
+ 5660 7942
+ 7943 372
= 7944 386
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7941 7952
* 368 2928
+ 1939 7954
+ 7955 3047
= 7956 3062
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
* 279 17
+ 1799 7964
+ 7965 3047
= 7966 3100
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7963 7974
imp 7975 89
+ 1178 1178
= 281 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 4047
all 7982
all 7983
all 7984
all 7985
all 7986
+ 355 355
s 7988
* 7989 127
s 7990
= 1328 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 307
= 142 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
* 7989 5
s 8005
= 281 8006
imp 8007 89
all 8008
imp 8009 89
* 1 8006
+ 8011 279
= 17 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8010 8017
imp 8018 89
imp 8019 89
imp 8004 8020
imp 8021 89
imp 8022 89
imp 7987 8023
imp 8024 89
imp 8025 89
imp 278 8026
imp 8027 89
imp 8028 89
imp 262 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
= 281 1178
imp 8044 89
all 8045
imp 8046 89
imp 8047 4047
all 8048
all 8049
all 8050
all 8051
all 8052
* 7772 127
s 8054
= 1228 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 288
= 142 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
* 7772 5
s 8069
= 1246 8070
imp 8071 89
all 8072
imp 8073 89
* 1 8070
+ 8075 314
= 17 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 8074 8081
imp 8082 89
imp 8083 89
imp 8068 8084
imp 8085 89
imp 8086 89
imp 8053 8087
imp 8088 89
imp 8089 89
imp 278 8090
imp 8091 89
imp 8092 89
imp 262 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
= 281 1190
imp 8108 89
all 8109
imp 8110 89
imp 8111 4156
all 8112
all 8113
all 8114
all 8115
all 8116
* 5061 127
s 8118
= 4402 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 295
= 142 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
* 5061 5
s 8133
= 1228 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 288
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
imp 8147 89
imp 8132 8148
imp 8149 89
imp 8150 89
imp 8117 8151
imp 8152 89
imp 8153 89
imp 278 8154
imp 8155 89
imp 8156 89
imp 262 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
+ 1190 1190
= 281 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 4156
all 8177
all 8178
all 8179
all 8180
all 8181
+ 371 371
s 8183
* 8184 127
s 8185
= 1246 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 314
= 142 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
* 8184 5
s 8200
= 281 8201
imp 8202 89
all 8203
imp 8204 89
* 1 8201
+ 8206 279
= 17 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8205 8212
imp 8213 89
imp 8214 89
imp 8199 8215
imp 8216 89
imp 8217 89
imp 8182 8218
imp 8219 89
imp 8220 89
imp 278 8221
imp 8222 89
imp 8223 89
imp 262 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
+ 7234 7954
+ 8239 3047
= 8240 3062
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
* 307 279
* 279 307
+ 8248 8249
+ 8250 3047
= 8251 3109
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8247 8259
imp 8260 89
imp 8238 8261
imp 8171 8262
= 281 3229
imp 8264 89
all 8265
imp 8266 89
imp 8267 4500
all 8268
all 8269
all 8270
all 8271
all 8272
* 2097 127
s 8274
= 7773 8275
imp 8276 89
all 8277
imp 8278 89
* 1 8275
+ 8280 355
= 142 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
* 2097 5
s 8289
= 4402 8290
imp 8291 89
all 8292
imp 8293 89
* 1 8290
+ 8295 295
= 17 8296
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 8294 8301
imp 8302 89
imp 8303 89
imp 8288 8304
imp 8305 89
imp 8306 89
imp 8273 8307
imp 8308 89
imp 8309 89
imp 278 8310
imp 8311 89
imp 8312 89
imp 262 8313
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
imp 8324 89
all 8325
imp 8326 89
+ 3229 3229
= 281 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 4500
all 8333
all 8334
all 8335
all 8336
all 8337
+ 1393 1393
s 8339
* 8340 127
s 8341
= 1328 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 307
= 142 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
* 8340 5
s 8356
= 281 8357
imp 8358 89
all 8359
imp 8360 89
* 1 8357
+ 8362 279
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8361 8368
imp 8369 89
imp 8370 89
imp 8355 8371
imp 8372 89
imp 8373 89
imp 8338 8374
imp 8375 89
imp 8376 89
imp 278 8377
imp 8378 89
imp 8379 89
imp 262 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
* 368 7234
+ 7293 8395
+ 8396 2272
= 8397 2275
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
* 314 307
* 307 314
+ 8405 8406
+ 8407 2272
= 8408 2284
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8404 8416
imp 8417 89
imp 8394 8418
imp 8327 8419
all 8420
= 281 3160
imp 8422 89
all 8423
imp 8424 89
imp 8425 4608
all 8426
all 8427
all 8428
all 8429
all 8430
* 5332 127
s 8432
= 5062 8433
imp 8434 89
all 8435
imp 8436 89
* 1 8433
+ 8438 371
= 142 8439
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
imp 8437 8444
imp 8445 89
* 5332 5
s 8447
= 1246 8448
imp 8449 89
all 8450
imp 8451 89
* 1 8448
+ 8453 314
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
imp 8461 89
imp 8446 8462
imp 8463 89
imp 8464 89
imp 8431 8465
imp 8466 89
imp 8467 89
imp 278 8468
imp 8469 89
imp 8470 89
imp 262 8471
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
imp 8482 89
all 8483
imp 8484 89
+ 3160 3160
= 281 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 4608
all 8491
all 8492
all 8493
all 8494
all 8495
+ 1398 1398
s 8497
* 8498 127
s 8499
= 1328 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 307
= 142 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
* 8498 5
s 8514
= 281 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 279
= 17 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
imp 8528 89
imp 8513 8529
imp 8530 89
imp 8531 89
imp 8496 8532
imp 8533 89
imp 8534 89
imp 278 8535
imp 8536 89
imp 8537 89
imp 262 8538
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
imp 8549 89
all 8550
imp 8551 89
+ 4958 3299
+ 8553 1410
= 8554 1413
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
* 314 288
+ 3311 8562
+ 8563 1410
= 8564 1422
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8561 8572
imp 8573 89
imp 8552 8574
imp 8485 8575
all 8576
all 8577
= 281 3172
imp 8579 89
all 8580
imp 8581 89
imp 8582 5325
all 8583
all 8584
all 8585
all 8586
all 8587
* 1316 127
s 8589
= 1228 8590
imp 8591 89
all 8592
imp 8593 89
* 1 8590
+ 8595 288
= 142 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8594 8601
imp 8602 89
* 1316 5
s 8604
= 1246 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 314
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
imp 8618 89
imp 8603 8619
imp 8620 89
imp 8621 89
imp 8588 8622
imp 8623 89
imp 8624 89
imp 278 8625
imp 8626 89
imp 8627 89
imp 262 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
+ 3172 3172
= 281 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 5325
all 8648
all 8649
all 8650
all 8651
all 8652
+ 1173 1173
s 8654
* 8655 127
s 8656
= 1328 8657
imp 8658 89
all 8659
imp 8660 89
* 1 8657
+ 8662 307
= 142 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8661 8668
imp 8669 89
* 8655 5
s 8671
= 281 8672
imp 8673 89
all 8674
imp 8675 89
* 1 8672
+ 8677 279
= 17 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
imp 8685 89
imp 8670 8686
imp 8687 89
imp 8688 89
imp 8653 8689
imp 8690 89
imp 8691 89
imp 278 8692
imp 8693 89
imp 8694 89
imp 262 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
* 295 279
* 368 3311
+ 8710 8711
+ 8712 4857
= 8713 4910
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
* 295 142
+ 8721 3297
+ 8722 4857
= 8723 4860
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8720 8731
imp 8732 89
imp 8709 8733
imp 8642 8734
all 8735
all 8736
all 8737
imp 1177 5529
all 8739
all 8740
all 8741
all 8742
all 8743
imp 8744 1265
imp 8745 89
imp 8746 89
imp 278 8747
imp 8748 89
imp 8749 89
imp 262 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
+ 4017 1173
= 281 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 5529
all 8770
all 8771
all 8772
all 8773
all 8774
+ 1178 295
s 8776
* 8777 127
s 8778
= 1328 8779
imp 8780 89
all 8781
imp 8782 89
* 1 8779
+ 8784 307
= 142 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8783 8790
imp 8791 89
* 8777 5
s 8793
= 281 8794
imp 8795 89
all 8796
imp 8797 89
* 1 8794
+ 8799 279
= 17 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8798 8805
imp 8806 89
imp 8807 89
imp 8792 8808
imp 8809 89
imp 8810 89
imp 8775 8811
imp 8812 89
imp 8813 89
imp 278 8814
imp 8815 89
imp 8816 89
imp 262 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
* 355 279
* 368 8721
+ 8832 8833
+ 8834 1191
= 8835 1194
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
* 355 142
+ 8843 8710
+ 8844 1191
= 8845 1203
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8842 8853
imp 8854 89
imp 8831 8855
imp 8764 8856
all 8857
all 8858
all 8859
all 8860
= 281 8134
imp 8862 89
all 8863
imp 8864 89
+ 8139 279
= 17 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
imp 8865 8871
imp 8872 89
imp 8873 89
imp 8132 8874
imp 8875 89
imp 8876 89
imp 8117 8877
imp 8878 89
imp 8879 89
imp 278 8880
imp 8881 89
imp 8882 89
imp 262 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 1177 5735
all 8898
all 8899
all 8900
all 8901
all 8902
imp 8903 1265
imp 8904 89
imp 8905 89
imp 278 8906
imp 8907 89
imp 8908 89
imp 262 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
+ 4126 1173
= 281 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 5735
all 8929
all 8930
all 8931
all 8932
all 8933
+ 1190 295
s 8935
* 8936 127
s 8937
= 1328 8938
imp 8939 89
all 8940
imp 8941 89
* 1 8938
+ 8943 307
= 142 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8942 8949
imp 8950 89
* 8936 5
s 8952
= 281 8953
imp 8954 89
all 8955
imp 8956 89
* 1 8953
+ 8958 279
= 17 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8957 8964
imp 8965 89
imp 8966 89
imp 8951 8967
imp 8968 89
imp 8969 89
imp 8934 8970
imp 8971 89
imp 8972 89
imp 278 8973
imp 8974 89
imp 8975 89
imp 262 8976
imp 8977 89
imp 8978 89
all 8979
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
* 371 279
+ 8991 3299
+ 8992 3704
= 8993 3707
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
+ 5671 3312
+ 9001 3704
= 9002 3716
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9000 9010
imp 9011 89
imp 8990 9012
imp 8923 9013
all 9014
all 9015
all 9016
all 9017
all 9018
imp 8897 9019
= 1328 8275
imp 9021 89
all 9022
imp 9023 89
+ 8280 307
= 142 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9024 9030
imp 9031 89
= 281 8290
imp 9033 89
all 9034
imp 9035 89
+ 8295 279
= 17 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9036 9042
imp 9043 89
imp 9044 89
imp 9032 9045
imp 9046 89
imp 9047 89
imp 8273 9048
imp 9049 89
imp 9050 89
imp 278 9051
imp 9052 89
imp 9053 89
imp 262 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
+ 4470 1173
= 281 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 5935
all 9074
all 9075
all 9076
all 9077
all 9078
+ 3229 295
s 9080
* 9081 127
s 9082
= 1328 9083
imp 9084 89
all 9085
imp 9086 89
* 1 9083
+ 9088 307
= 142 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9087 9094
imp 9095 89
* 9081 5
s 9097
= 281 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 279
= 17 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
imp 9111 89
imp 9096 9112
imp 9113 89
imp 9114 89
imp 9079 9115
imp 9116 89
imp 9117 89
imp 278 9118
imp 9119 89
imp 9120 89
imp 262 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
+ 3300 3494
= 9136 3497
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
+ 3313 3494
= 9144 3506
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9143 9152
imp 9153 89
imp 9135 9154
imp 5961 9155
all 9156
all 9157
all 9158
all 9159
all 9160
imp 9068 9161
all 9162
imp 3234 6136
all 9164
all 9165
all 9166
all 9167
all 9168
imp 9169 3276
imp 9170 89
imp 9171 89
imp 278 9172
imp 9173 89
imp 9174 89
imp 262 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
+ 3300 3173
= 9190 3176
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
+ 3313 3173
= 9198 3185
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9197 9206
imp 9207 89
imp 9189 9208
imp 6162 9209
all 9210
all 9211
all 9212
all 9213
all 9214
imp 4634 9215
all 9216
all 9217
spec 3336 295 3652
spec 9218 279 9219
spec 9163 127 9220
spec 9020 17 9221
mp 8107 9222 3652
spec 8861 279 9223
spec 8738 127 9224
spec 8578 17 9225
spec 8421 5 9226
spec 8263 1 9227
mp 8107 9228 3652
imp 6637 4156
all 9230
all 9231
all 9232
all 9233
all 9234
imp 9235 6674
imp 9236 89
imp 9237 89
imp 278 9238
imp 9239 89
imp 9240 89
imp 262 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
+ 279 279
= 2399 1
* 6721 279
* 6721 307
= 9259 1
* 51 279
+ 9261 9261
* 51 307
+ 9263 9263
= 9264 1
+ 279 9261
+ 307 9263
+ 307 1
= 9267 9268
spec 56 279 3652
refl 9266
law 9271
subst 9269 9261 279 9270 9272
+ 1 9263
= 9264 9274
refl 9262
law 9276
subst 9275 9261 279 9270 9277
subst 9265 9266 9256 9273 9278
spec 6745 279 6752
subst 9260 9262 9256 9279 9280
* 1 307
= 2399 9282
refl 367
law 9284
subst 9283 246 6721 6772 9285
subst 9257 9258 9256 9281 9286
subst 9255 367 9256 9287 3652
mp 8043 9229 9288
subst 7976 127 0 3652 9289
mp 7951 3652 3652
intro 9291
intro 9292
mp 7953 9290 9293
intro 9294
dne 9295
subst 7911 7913 0 7932 9296
subst 7883 1 1 4924 9297
mp 7875 7904 9298
mp 7838 7867 9299
= 247 355
imp 9301 89
all 9302
imp 9303 89
= 247 371
imp 9305 89
all 9306
imp 9307 89
= 1246 7777
imp 9309 89
all 9310
imp 9311 89
+ 7782 314
= 142 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 9320 7806
imp 9321 89
imp 9322 89
imp 7771 9323
imp 9324 89
imp 9325 89
imp 278 9326
imp 9327 89
imp 9328 89
imp 262 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
= 306 371
imp 9344 89
all 9345
imp 9346 89
imp 2744 89
imp 9347 9348
imp 9349 89
imp 9343 9350
imp 9308 9351
= 1328 5065
imp 9353 89
all 9354
imp 9355 89
+ 5070 307
= 142 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
= 281 5080
imp 9365 89
all 9366
imp 9367 89
+ 5085 279
= 17 9369
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 9368 9374
imp 9375 89
imp 9376 89
imp 9364 9377
imp 9378 89
imp 9379 89
imp 5060 9380
imp 9381 89
imp 9382 89
imp 278 9383
imp 9384 89
imp 9385 89
imp 262 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 2271
imp 6930 9401
all 9402
imp 4634 1409
imp 6934 9404
all 9405
all 9406
spec 3613 295 3652
spec 9407 367 9408
spec 9403 5 9409
spec 9352 1 9410
spec 7074 295 7079
mp 7069 9412 7081
spec 7092 295 7093
mp 7090 9414 7095
mp 4646 9415 3652
mp 9304 9413 9416
mp 9304 9411 9417
mp 4109 9418 3652
mp 363 3652 3652
intro 9420
intro 9421
mp 365 9419 9422
intro 9423
dne 9424
mp 363 9300 9425
mp 2650 9426 4649
= 281 7777
imp 9428 89
all 9429
imp 9430 89
+ 7782 279
= 142 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9431 9437
imp 9438 89
= 1328 7792
imp 9440 89
all 9441
imp 9442 89
+ 7797 307
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
imp 9439 9452
imp 9453 89
imp 9454 89
imp 7771 9455
imp 9456 89
imp 9457 89
imp 278 9458
imp 9459 89
imp 9460 89
imp 262 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
+ 127 372
+ 307 374
= 9476 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
+ 142 3047
= 9485 3109
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 2744 634
imp 9347 9493
imp 9492 9494
spec 7864 5 7865
spec 9495 142 9496
+ 2931 372
= 9498 9477
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
+ 2931 374
= 9476 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
+ 7954 3049
= 9485 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
+ 7954 3047
= 9522 3109
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 9492
imp 9521 9530
+ 279 2272
= 9532 2275
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
= 9532 2284
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 7860 9546
imp 9539 9547
all 9548
= 7169 1413
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 4853 7176
imp 9556 9557
all 9558
all 9559
spec 1681 295 3652
spec 9560 5 9561
spec 9549 2983 9562
spec 9531 142 9563
= 9498 375
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
= 7884 9514
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9529 9578
spec 7901 2983 7902
spec 9579 5 9580
= 7884 3062
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
+ 4959 2983
* 368 2910
+ 4959 9590
= 9591 1
+ 1939 1939
+ 1939 9593
= 1 9590
= 9590 1
* 6788 1939
* 6788 2910
= 9598 1
* 51 1939
* 6721 1939
+ 9600 9601
* 51 2910
* 6721 2910
+ 9603 9604
= 9605 1
+ 1939 9601
+ 2910 9604
+ 2910 1
= 9608 9609
= 9604 1
+ 9600 9600
+ 9603 9603
= 9613 1
+ 1939 9600
+ 2910 9603
= 9616 9609
spec 56 1939 3652
refl 9615
law 9619
subst 9617 9600 1939 9618 9620
+ 1 9603
= 9613 9622
refl 9612
law 9624
subst 9623 9600 1939 9618 9625
subst 9614 9615 9593 9621 9626
spec 6745 1939 6752
subst 9611 9612 9593 9627 9628
refl 9607
law 9630
subst 9610 9601 9593 9629 9631
+ 1 9604
= 9605 9633
refl 9602
law 9635
subst 9634 9600 1939 9618 9636
subst 9606 9607 9594 9632 9637
spec 6819 1939 6820
subst 9599 9602 9594 9638 9639
* 1 2910
= 9590 9641
refl 2983
law 9643
subst 9642 368 6788 6904 9644
subst 9596 9597 9594 9640 9645
subst 9595 2983 9594 9646 9644
+ 0 9594
spec 3 9594 3652
+ 0 2983
+ 0 9590
= 9651 2
refl 9650
law 9653
subst 9652 2983 9594 9646 9654
+ 1 9590
= 9591 9656
refl 9589
law 9658
subst 9657 4959 0 7308 9659
subst 9592 9650 9648 9655 9660
subst 9592 9648 9594 9649 9661
subst 9592 9594 2983 9647 9662
mp 7941 3652 3652
intro 9664
intro 9665
mp 7953 9290 9666
intro 9667
dne 9668
subst 9588 9589 2983 9663 9669
subst 9529 5 5 7284 9670
mp 9571 9581 9671
mp 9513 9564 9672
+ 2932 372
+ 7464 374
= 9674 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
+ 17 7954
+ 9683 3047
+ 17 314
+ 9685 3049
= 9684 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
= 9522 3077
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9693 9700
+ 17 8395
+ 9702 2272
+ 1554 2274
= 9703 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
+ 8395 2272
= 9712 2275
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9711 9719
all 9720
+ 1551 1410
+ 1554 1412
= 9722 9723
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 9556
all 9731
all 9732
spec 1576 295 3652
spec 9733 2983 9734
spec 9721 142 9735
spec 9701 51 9736
= 7868 9675
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
= 9674 7831
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
+ 51 7954
+ 9752 3047
= 9753 7663
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
= 9753 3109
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 7883 9767
imp 9760 9768
+ 51 142
+ 51 8395
+ 9771 2272
= 9772 2275
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
= 9772 2284
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 7860 9786
imp 9779 9787
all 9788
spec 9560 2984 9561
spec 9789 0 9790
spec 9769 9770 9791
+ 4959 3049
= 7884 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
refl 2984
law 9801
+ 4959 372
+ 2932 374
= 9803 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
+ 4959 3047
= 9812 3109
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 9800
spec 7901 4959 7902
spec 9820 2984 9821
+ 1939 3047
+ 9752 3049
= 9823 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
+ 7234 3047
+ 2984 3049
= 9832 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 8897 9840
+ 2910 2272
+ 2984 2274
= 9842 9843
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 9068 9850
all 9851
+ 2910 1410
+ 2984 1412
= 9853 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 4634 9861
all 9862
all 9863
spec 3012 295 3652
spec 9864 279 9865
spec 9852 127 9866
spec 9841 17 9867
mp 8107 9868 3652
subst 9831 127 0 3652 9869
mp 9811 9822 9870
subst 9800 2984 2984 9802 9871
subst 9767 4959 0 7308 9872
mp 9751 9792 9873
+ 7464 372
= 9875 7831
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
+ 7466 3047
= 9883 3109
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
+ 7466 3049
= 7884 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9890 9898
spec 7901 9770 7902
spec 9899 0 9900
= 355 1
= 280 1
+ 142 51
+ 279 1
+ 1 279
= 9905 9906
spec 15 142 3652
spec 9907 51 9908
+ 279 51
= 1 9910
= 9910 1
+ 142 0
s 9913
+ 279 0
s 9915
= 9916 208
add0 142
law 9918
refl 9914
law 9920
subst 9917 9913 142 9919 9921
addS 142 0
law 9923
subst 9912 9914 286 9922 9924
refl 9904
law 9926
subst 9911 9904 286 9925 9927
subst 9903 9904 9770 9909 9928
subst 9902 286 9770 9929 3652
+ 355 5466
+ 0 2651
= 9931 9932
imp 9933 89
all 9934
imp 9935 89
+ 371 372
= 9937 7831
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
spec 9942 0 3652
+ 295 5263
* 295 51
+ 0 9945
= 9944 9946
spec 9934 51 3652
= 9931 1
* 355 51
+ 0 9950
= 1 9951
= 9951 1
+ 0 295
spec 3 295 3652
= 9951 2
spec 53 295 3652
refl 9946
law 9958
subst 9956 9945 295 9957 9959
subst 9953 9954 295 9955 9960
subst 9952 9946 295 9961 9959
+ 295 0
add0 295
law 9964
+ 355 1
= 9931 9966
mul0 295
law 9968
refl 9944
law 9970
subst 9967 5263 0 9969 9971
subst 9949 9963 295 9965 9972
subst 9949 295 9946 9962 9973
mp 9947 9948 9974
intro 9975
mp 9936 9943 9976
intro 9977
subst 7891 295 9770 9930 9978
subst 9890 0 0 7632 9979
mp 9882 9901 9980
mp 9744 9874 9981
mp 9682 9737 9982
mp 9505 9673 9983
mp 9484 9497 9984
mp 359 3652 3652
intro 9986
intro 9987
mp 365 9419 9988
intro 9989
dne 9990
mp 359 9985 9991
= 1328 5
imp 9993 89
all 9994
imp 9995 89
= 1 355
refl 295
law 9998
subst 9997 295 286 3652 9999
spec 107 286 3652
subst 9996 286 295 10000 10001
mp 6637 9992 10002
subst 9475 5 142 10003 3652
subst 7829 1 0 9427 10004
mp 4450 7761 10005
mp 4453 3652 10006
intro 10007
gen 10008
mp 4111 3652 10009
intro 10010
dne 10011
mp 4334 3652 10012
intro 10013
gen 10014
mp 4114 4198 10015
intro 10016
dne 10017
intro 10018
+ 127 3581
+ 0 1937
= 10020 10021
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
+ 142 3301
= 10029 3315
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
= 306 295
imp 10037 89
all 10038
imp 10039 89
imp 1936 634
imp 10040 10041
imp 10036 10042
= 9476 386
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 363 119
imp 359 10051
imp 10050 10052
all 10053
spec 1627 314 3652
spec 10054 5 10055
spec 10043 0 10056
= 2390 17
imp 10058 89
all 10059
imp 10060 89
= 1937 5
imp 10062 89
all 10063
imp 10064 89
+ 17 3301
= 10066 9932
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10065 10073
spec 1584 314 3652
spec 10074 5 10075
* 17 246
= 2390 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 10061
imp 10061 10081
imp 10083 89
imp 10082 10084
= 59 295
imp 10086 89
all 10087
imp 10088 89
= 59 246
imp 10090 89
all 10091
imp 10092 89
imp 10093 1825
imp 10089 10094
all 10095
imp 752 10094
all 10097
* 127 246
= 59 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 873
imp 873 10103
imp 10105 89
imp 10104 10106
imp 10107 89
imp 10098 10108
= 59 161
imp 10110 89
all 10111
imp 10112 89
imp 10113 946
imp 946 10113
imp 10115 89
imp 10114 10116
imp 10117 89
imp 1851 10118
all 10119
spec 1863 5 3652
spec 10120 246 10121
spec 10109 314 10122
= 2390 246
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 10096 10128
imp 10128 10096
imp 10130 89
imp 10129 10131
= 247 288
imp 10133 89
all 10134
imp 10135 89
= 1 288
imp 1869 10137
imp 10089 10138
all 10139
imp 10140 89
imp 10136 10141
imp 10142 89
= 247 295
imp 10144 89
all 10145
imp 10146 89
= 59 355
imp 10148 89
all 10149
imp 10150 89
= 1 295
imp 1869 10152
imp 10151 10153
all 10154
imp 10155 89
imp 10147 10156
imp 10157 89
imp 10151 1826
all 10159
imp 10065 89
imp 10160 10161
imp 10161 10160
imp 10163 89
imp 10162 10164
imp 10165 89
imp 10158 10166
spec 1883 314 3652
spec 10167 246 10168
mp 10143 10169 3652
mp 10130 3652 3652
intro 10171
intro 10172
mp 10132 10170 10173
intro 10174
dne 10175
= 3654 246
imp 10177 89
all 10178
imp 10179 89
spec 196 246 3652
= 6706 246
imp 10182 89
all 10183
imp 10184 89
= 3654 295
imp 10186 89
all 10187
imp 10188 89
+ 295 1
= 10190 5
imp 10191 89
all 10192
imp 10193 89
imp 10194 3666
imp 10189 10195
= 3654 17
imp 10197 89
all 10198
imp 10199 89
imp 123 3666
imp 10200 10201
all 10202
spec 140 368 3652
spec 10203 314 10204
spec 10196 246 10205
mp 4193 10206 3652
= 246 0
imp 10208 89
imp 207 10194
imp 10065 10210
spec 1515 314 3652
spec 10211 246 10212
mp 10127 10213 3652
= 0 246
= 263 246
imp 10216 89
all 10217
imp 10218 89
= 0 1
imp 10220 89
imp 438 10221
spec 204 0 3652
spec 10222 246 10223
spec 444 51 3652
mp 10219 10224 10225
= 1 246
refl 246
law 10228
subst 10227 246 0 3652 10229
mp 10215 10226 10230
intro 10231
mp 10209 10214 10232
mp 10185 10207 10233
mp 10180 10181 10234
intro 10235
mp 10128 10176 10236
mp 10096 10123 10237
mp 10082 3652 3652
intro 10239
intro 10240
mp 10085 10238 10241
intro 10242
dne 10243
* 246 5
= 2230 1
+ 5 5
= 1 10077
= 10077 1
* 5 6721
* 17 6721
= 10251 1
* 5 51
+ 10253 10253
+ 3027 3027
= 10255 1
+ 5 10253
+ 17 3027
= 10258 25
spec 53 5 3652
refl 10257
law 10261
subst 10259 10253 5 10260 10262
+ 1 3027
= 10255 10264
refl 10254
law 10266
subst 10265 10253 5 10260 10267
subst 10256 10257 10247 10263 10268
* 17 263
+ 3027 70
= 10270 10271
* 127 8
+ 163 489
= 10273 10274
all 10275
spec 74 5 3652
spec 10276 51 10277
spec 10272 51 10278
subst 10252 10254 10247 10269 10279
= 10077 70
refl 3356
law 10282
subst 10281 246 6721 6772 10283
subst 10249 10250 10247 10280 10284
subst 10248 3356 10247 10285 10283
* 6721 5
* 6721 17
= 10288 1
+ 264 264
* 51 17
+ 10291 10291
= 10292 1
+ 5 264
+ 17 10291
= 10295 25
spec 56 5 3652
refl 10294
law 10298
subst 10296 264 5 10297 10299
+ 1 10291
= 10292 10301
refl 10290
law 10303
subst 10302 264 5 10297 10304
subst 10293 10294 10247 10300 10305
spec 6745 5 6752
subst 10289 10290 10247 10306 10307
* 1 17
= 2230 10309
refl 10245
law 10311
subst 10310 246 6721 6772 10312
subst 10246 10287 10247 10308 10313
subst 10246 10247 3356 10286 10314
+ 2218 3581
= 10316 10021
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10073 10065
spec 1549 314 3652
spec 10324 10245 10325
+ 0 3581
= 10327 3583
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
+ 0 3301
= 10335 3315
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 10073
= 7830 375
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10050 10350
all 10351
spec 557 314 3652
spec 10352 0 10353
spec 10343 10245 10354
= 263 3447
imp 10356 89
all 10357
imp 10358 89
+ 3452 0
= 17 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10359 10365
imp 10366 89
imp 10367 89
imp 3445 10368
imp 10369 89
imp 10370 89
imp 1920 10371
imp 10372 89
imp 10373 89
imp 3415 10374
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
imp 359 3371
all 10386
all 10387
= 1246 3447
imp 10389 89
all 10390
imp 10391 89
+ 3452 314
= 17 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10392 10398
imp 10399 89
imp 10400 89
imp 10388 10401
imp 10402 89
imp 10403 89
imp 2473 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 2733 1887
+ 374 127
= 10414 1886
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 9347 10419
imp 10420 89
imp 2740 10421
imp 10422 89
imp 10413 10423
imp 10424 89
= 1398 0
+ 802 1393
= 1 10427
imp 10426 10428
= 263 1173
imp 10430 89
all 10431
imp 10432 89
+ 1412 5
+ 1939 1398
= 10434 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 4875 10440
imp 10441 89
imp 10433 10442
imp 10443 89
imp 10429 10444
imp 10445 89
imp 10446 1968
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 790 10451
imp 7850 10452
all 10453
all 10454
= 263 1248
imp 10456 89
all 10457
imp 10458 89
+ 1253 0
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10459 10465
imp 10466 89
imp 10467 89
imp 10455 10468
imp 10469 89
imp 10470 89
imp 1920 10471
imp 10472 89
imp 10473 89
imp 10425 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
= 1246 1231
imp 10486 89
all 10487
imp 10488 89
+ 1236 314
= 142 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10489 10495
imp 10496 89
imp 10497 2187
imp 10498 89
imp 10499 89
imp 3208 10500
imp 10501 89
imp 10502 89
imp 278 10503
imp 10504 89
imp 10505 89
imp 262 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
+ 383 2651
= 10335 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10520 10528
imp 10485 10529
imp 10412 10530
imp 7850 3371
all 10532
all 10533
= 1228 1248
imp 10535 89
all 10536
imp 10537 89
+ 1253 288
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10538 10544
imp 10545 89
imp 10546 89
imp 10534 10547
imp 10548 89
imp 10549 89
imp 2473 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
= 371 0
imp 10559 1887
= 306 1393
imp 10561 89
all 10562
imp 10563 89
+ 3049 127
= 10565 1886
imp 10566 89
all 10567
imp 10568 89
imp 10569 89
imp 10564 10570
imp 10571 89
imp 4836 10572
imp 10573 89
imp 10560 10574
imp 10575 89
= 1173 0
+ 802 1398
= 1 10578
imp 10577 10579
= 263 1178
imp 10581 89
all 10582
imp 10583 89
+ 4859 5
+ 1939 1173
= 10585 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 1186 10591
imp 10592 89
imp 10584 10593
imp 10594 89
imp 10580 10595
imp 10596 89
imp 10597 1968
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
imp 790 10602
imp 2264 10603
all 10604
all 10605
= 263 8070
imp 10607 89
all 10608
imp 10609 89
+ 8075 0
= 17 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10610 10616
imp 10617 89
imp 10618 89
imp 10606 10619
imp 10620 89
imp 10621 89
imp 1920 10622
imp 10623 89
imp 10624 89
imp 10576 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
= 1328 8055
imp 10637 89
all 10638
imp 10639 89
+ 8060 307
= 142 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10640 10646
imp 10647 89
= 281 8070
imp 10649 89
all 10650
imp 10651 89
+ 8075 279
= 17 10653
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 10652 10658
imp 10659 89
imp 10660 89
imp 10648 10661
imp 10662 89
imp 10663 89
imp 8053 10664
imp 10665 89
imp 10666 89
imp 278 10667
imp 10668 89
imp 10669 89
imp 262 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
+ 2218 374
= 7868 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10684 10692
imp 10636 10693
imp 10558 10694
all 10695
imp 2264 3371
all 10697
all 10698
= 4402 8070
imp 10700 89
all 10701
imp 10702 89
+ 8075 295
= 17 10704
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 10703 10709
imp 10710 89
imp 10711 89
imp 10699 10712
imp 10713 89
imp 10714 89
imp 2473 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 3416 1887
+ 2274 127
= 10725 1886
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 6973 10730
imp 10731 89
imp 3423 10732
imp 10733 89
imp 10724 10734
imp 10735 89
= 1178 0
+ 802 1173
= 1 10738
imp 10737 10739
= 263 1190
imp 10741 89
all 10742
imp 10743 89
+ 1193 5
+ 1939 1178
= 10745 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 3700 10751
imp 10752 89
imp 10744 10753
imp 10754 89
imp 10740 10755
imp 10756 89
imp 10757 1968
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 790 10762
imp 1402 10763
all 10764
all 10765
= 1328 8134
imp 10767 89
all 10768
imp 10769 89
+ 8139 307
= 17 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
imp 10778 89
imp 10766 10779
imp 10780 89
imp 10781 89
imp 1920 10782
imp 10783 89
imp 10784 89
imp 10736 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
= 1328 8119
imp 10797 89
all 10798
imp 10799 89
+ 8124 307
= 142 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10800 10806
imp 10807 89
imp 10808 8874
imp 10809 89
imp 10810 89
imp 8117 10811
imp 10812 89
imp 10813 89
imp 278 10814
imp 10815 89
imp 10816 89
imp 262 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
+ 2218 3049
= 9485 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10831 10839
imp 10796 10840
imp 10723 10841
all 10842
all 10843
imp 1402 3371
all 10845
all 10846
imp 10847 10779
imp 10848 89
imp 10849 89
imp 2473 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10426 1887
= 306 1173
imp 10860 89
all 10861
imp 10862 89
+ 1412 127
= 10864 1886
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10433 10871
imp 10872 89
imp 10859 10873
imp 10874 89
= 1190 0
+ 802 1178
= 1 10877
imp 10876 10878
= 263 3229
imp 10880 89
all 10881
imp 10882 89
+ 3706 5
+ 1939 1190
= 10884 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 3490 10890
imp 10891 89
imp 10883 10892
imp 10893 89
imp 10879 10894
imp 10895 89
imp 10896 1968
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 790 10901
imp 4871 10902
all 10903
all 10904
= 1328 8290
imp 10906 89
all 10907
imp 10908 89
+ 8295 307
= 17 10910
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 10917 89
imp 10905 10918
imp 10919 89
imp 10920 89
imp 1920 10921
imp 10922 89
imp 10923 89
imp 10875 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 3482 4500
all 10936
all 10937
all 10938
all 10939
all 10940
imp 10941 3560
imp 10942 89
imp 10943 89
imp 278 10944
imp 10945 89
imp 10946 89
imp 262 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
+ 142 2272
+ 2218 2274
= 10962 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10961 10970
imp 10935 10971
imp 10858 10972
all 10973
all 10974
all 10975
imp 10577 1887
= 306 1178
imp 10978 89
all 10979
imp 10980 89
+ 4859 127
= 10982 1886
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10584 10989
imp 10990 89
imp 10977 10991
imp 10992 89
= 3229 0
+ 802 1190
= 1 10995
imp 10994 10996
= 263 3160
imp 10998 89
all 10999
imp 11000 89
+ 3496 5
+ 1939 3229
= 11002 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 3168 11008
imp 11009 89
imp 11001 11010
imp 11011 89
imp 10997 11012
imp 11013 89
imp 11014 1968
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 790 11019
imp 359 11020
all 11021
all 11022
imp 11023 3461
imp 11024 89
imp 11025 89
imp 1920 11026
imp 11027 89
imp 11028 89
imp 10993 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 3482 4608
all 11041
all 11042
all 11043
all 11044
all 11045
imp 11046 3560
imp 11047 89
imp 11048 89
imp 278 11049
imp 11050 89
imp 11051 89
imp 262 11052
imp 11053 89
imp 11054 89
all 11055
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
+ 2218 1412
= 7169 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
imp 11066 11074
imp 11040 11075
imp 3398 11076
all 11077
all 11078
all 11079
all 11080
= 247 314
imp 11082 89
all 11083
imp 11084 89
+ 246 279
= 11086 307
imp 11085 11087
= 7635 246
imp 11089 89
all 11090
imp 11091 89
imp 11092 1885
imp 11093 89
imp 11088 11094
imp 11095 89
= 2390 314
imp 11097 89
all 11098
imp 11099 89
= 1937 288
imp 11101 89
all 11102
imp 11103 89
imp 10136 11082
imp 10185 206
imp 11106 89
imp 11105 11107
imp 11108 89
imp 10737 1887
= 306 1190
imp 11111 89
all 11112
imp 11113 89
+ 1193 127
= 11115 1886
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11114 11120
imp 11121 89
imp 10744 11122
imp 11123 89
imp 11110 11124
imp 11125 89
= 3160 0
imp 11127 3418
= 263 3172
imp 11129 89
all 11130
imp 11131 89
+ 3175 5
= 11133 3425
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 4013 11138
imp 11139 89
imp 11132 11140
imp 11141 89
imp 11128 11142
imp 11143 89
imp 11144 1968
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 790 11149
imp 359 11150
all 11151
all 11152
imp 11153 3461
imp 11154 89
imp 11155 89
imp 1920 11156
imp 11157 89
imp 11158 89
imp 11126 11159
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
imp 3482 5325
all 11171
all 11172
all 11173
all 11174
all 11175
imp 11176 3560
imp 11177 89
imp 11178 89
imp 278 11179
imp 11180 89
imp 11181 89
imp 262 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
+ 142 4857
+ 2218 4859
= 11197 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11196 11205
imp 11170 11206
imp 3398 11207
all 11208
all 11209
all 11210
all 11211
all 11212
imp 11109 11213
imp 10136 11214
imp 11104 11215
imp 10147 11216
= 2651 17
imp 11218 89
all 11219
imp 11220 89
imp 3482 5529
all 11222
all 11223
all 11224
all 11225
all 11226
imp 11227 3560
imp 11228 89
imp 11229 89
imp 278 11230
imp 11231 89
imp 11232 89
imp 262 11233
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
+ 2218 1193
= 7235 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11247 11255
imp 3478 11256
imp 3398 11257
all 11258
all 11259
all 11260
all 11261
all 11262
imp 3351 11263
imp 1868 11264
imp 11221 11265
imp 9304 11266
all 11267
spec 3604 314 3652
spec 11268 307 11269
spec 11217 279 11270
spec 7074 314 7079
mp 7069 11272 7081
spec 7092 314 7093
mp 7090 11274 7095
mp 4193 11275 3652
mp 10136 11273 11276
mp 10136 11271 11277
mp 11100 11278 3652
mp 11085 11279 3652
mp 11096 11280 3652
spec 11081 142 11281
spec 10976 127 11282
spec 10844 0 11283
spec 10696 5 11284
spec 10531 1 11285
mp 3398 11286 3652
mp 10385 11287 3652
mp 3580 11288 3652
mp 10334 10355 11289
mp 10323 10326 11290
subst 10065 10245 3356 10315 11291
mp 10081 10244 11292
mp 10061 10076 11293
mp 10028 10057 11294
= 7 288
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 2732 11300
imp 1936 89
imp 10040 11302
imp 11303 89
imp 10520 11304
imp 10147 11305
imp 10684 366
imp 9304 11307
all 11308
imp 7850 9348
imp 11310 89
imp 4182 11311
imp 9308 11312
all 11313
all 11314
spec 3613 314 3652
spec 11315 127 11316
spec 11309 5 11317
spec 11306 1 11318
mp 10136 11319 11277
mp 3580 11320 3652
mp 2732 3652 3652
intro 11322
intro 11323
mp 11301 11321 11324
intro 11325
dne 11326
mp 2732 11295 11327
mp 2712 11328 4196
mp 507 10019 11329
mp 4000 3652 11330
intro 11331
gen 11332
mp 3616 3652 11333
intro 11334
dne 11335
mp 3864 3652 11336
intro 11337
gen 11338
mp 3619 3687 11339
intro 11340
dne 11341
intro 11342
intro 11343
intro 11344
intro 11345
intro 11346
intro 11347
intro 11348
intro 11349
gen 11350
gen 11351
gen 11352
gen 11353
gen 11354
gen 11355
intro 11356
= 127 208
imp 11358 89
all 11359
spec 439 17 3652
= 0 17
imp 11362 89
= 2 127
imp 11364 89
all 11365
imp 11366 89
imp 10221 438
imp 112 11368
spec 225 0 3652
spec 11369 17 11370
spec 112 17 3652
mp 11367 11371 11372
subst 206 0 17 3652 7632
mp 482 3652 11374
intro 11375
mp 11363 11373 11376
mp 488 11361 11377
imp 675 89
imp 617 11379
imp 11380 89
imp 1397 3733
all 11382
all 11383
all 11384
all 11385
all 11386
imp 11387 1479
imp 11388 89
imp 11389 89
imp 278 11390
imp 11391 89
imp 11392 89
imp 262 11393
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
imp 11404 89
all 11405
imp 11406 89
= 281 314
imp 11408 89
all 11409
imp 11410 89
imp 2366 89
imp 11411 11412
imp 11413 89
+ 2220 2388
+ 307 2390
= 11415 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
+ 2231 2388
= 11424 2391
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 11423 11432
imp 11433 89
imp 11434 89
imp 11414 11435
imp 11436 89
imp 11437 89
imp 11407 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
all 11444
= 281 7772
imp 11446 89
all 11447
imp 11448 89
+ 370 4857
= 11450 4910
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
+ 384 4857
= 11458 4860
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11457 11466
imp 11467 89
imp 11468 89
imp 7050 11469
imp 11470 89
imp 354 11471
imp 339 11472
imp 323 11473
imp 304 11474
imp 11449 11475
all 11476
all 11477
all 11478
all 11479
all 11480
* 324 127
s 11482
= 1246 11483
imp 11484 89
all 11485
imp 11486 89
* 1 11483
+ 11488 314
= 142 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11487 11494
imp 11495 89
= 1328 2675
imp 11497 89
all 11498
imp 11499 89
+ 2680 307
= 17 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 89
imp 11496 11509
imp 11510 89
imp 11511 89
imp 11481 11512
imp 11513 89
imp 11514 89
imp 278 11515
imp 11516 89
imp 11517 89
imp 262 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
= 281 5061
imp 11533 89
all 11534
imp 11535 89
imp 11536 1220
all 11537
all 11538
all 11539
all 11540
all 11541
s 1327
* 11543 127
s 11544
= 1228 11545
imp 11546 89
all 11547
imp 11548 89
* 1 11545
+ 11550 288
= 142 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11549 11556
imp 11557 89
* 11543 5
s 11559
= 281 11560
imp 11561 89
all 11562
imp 11563 89
* 1 11560
+ 11565 279
= 17 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11564 11571
imp 11572 89
imp 11573 89
imp 11558 11574
imp 11575 89
imp 11576 89
imp 11542 11577
imp 11578 89
imp 11579 89
imp 278 11580
imp 11581 89
imp 11582 89
imp 262 11583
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
imp 11594 89
all 11595
imp 11596 89
= 1328 288
imp 11598 89
all 11599
imp 11600 89
imp 2716 89
imp 11601 11602
imp 11603 89
+ 2220 3581
+ 314 1937
= 11605 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
+ 2231 3581
+ 142 1937
= 11614 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11613 11623
imp 11624 89
imp 11625 89
imp 11604 11626
imp 11627 89
imp 11628 89
imp 3580 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11597 11637
imp 2101 3733
all 11639
all 11640
all 11641
all 11642
all 11643
imp 11644 2142
imp 11645 89
imp 11646 89
imp 278 11647
imp 11648 89
imp 11649 89
imp 262 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 3208 2190
imp 11665 89
imp 11666 89
imp 278 11667
imp 11668 89
imp 11669 89
imp 262 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
= 287 295
imp 11685 89
all 11686
imp 11687 89
imp 10040 89
imp 11688 11689
imp 11690 89
+ 2220 3301
+ 279 2651
= 11692 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
+ 2231 3301
+ 142 2651
= 11701 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11700 11710
imp 11711 89
imp 11712 89
imp 11691 11713
imp 11714 89
imp 11715 89
imp 11684 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11664 11724
all 11725
imp 2101 3523
all 11727
all 11728
all 11729
all 11730
all 11731
imp 11732 2142
imp 11733 89
imp 11734 89
imp 278 11735
imp 11736 89
imp 11737 89
imp 262 11738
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
imp 1177 4047
all 11753
all 11754
all 11755
all 11756
all 11757
imp 11758 2190
imp 11759 89
imp 11760 89
imp 278 11761
imp 11762 89
imp 11763 89
imp 262 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
= 287 355
imp 11779 89
all 11780
imp 11781 89
imp 3403 89
imp 11782 11783
imp 11784 89
+ 2220 372
+ 279 374
= 11786 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
+ 2231 372
+ 142 374
= 11795 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11794 11804
imp 11805 89
imp 11806 89
imp 11785 11807
imp 11808 89
imp 11809 89
imp 11778 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11752 11818
all 11819
all 11820
spec 2259 142 3652
spec 11821 1 11822
spec 11726 17 11823
spec 11638 5 11824
imp 6637 1220
all 11826
all 11827
all 11828
all 11829
all 11830
= 1228 6645
imp 11832 89
all 11833
imp 11834 89
+ 6650 288
= 142 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11835 11841
imp 11842 89
= 1246 2583
imp 11844 89
all 11845
imp 11846 89
+ 2588 314
= 17 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11847 11853
imp 11854 89
imp 11855 89
imp 11843 11856
imp 11857 89
imp 11858 89
imp 11831 11859
imp 11860 89
imp 11861 89
imp 278 11862
imp 11863 89
imp 11864 89
imp 262 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
subst 11879 127 208 3652 3652
mp 11532 11825 11880
mp 11437 3652 3652
intro 11882
intro 11883
mp 11439 3652 11884
intro 11885
dne 11886
mp 11414 3652 3652
intro 11888
intro 11889
mp 11436 11887 11890
intro 11891
dne 11892
mp 11414 3652 11893
intro 11894
gen 11895
mp 11442 3652 11896
intro 11897
dne 11898
mp 2217 3652 11899
intro 11900
gen 11901
mp 11445 11881 11902
intro 11903
dne 11904
mp 11381 3652 11905
intro 11906
gen 11907
mp 11360 11378 11908
intro 11909
dne 11910
mp 3608 3652 11911
intro 11912
imp 617 676
imp 11914 89
= 1 5
imp 285 1439
all 11917
all 11918
all 11919
all 11920
all 11921
imp 11922 2335
imp 11923 89
imp 11924 89
imp 278 11925
imp 11926 89
imp 11927 89
imp 262 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 285 11475
all 11943
all 11944
all 11945
all 11946
all 11947
= 1246 249
imp 11949 89
all 11950
imp 11951 89
+ 254 314
= 142 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
imp 11960 2332
imp 11961 89
imp 11962 89
imp 11948 11963
imp 11964 89
imp 11965 89
imp 278 11966
imp 11967 89
imp 11968 89
imp 262 11969
imp 11970 89
imp 11971 89
all 11972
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
= 17 51
imp 11984 207
imp 11985 89
imp 11983 11986
imp 285 1220
all 11988
all 11989
all 11990
all 11991
all 11992
imp 11993 2335
imp 11994 89
imp 11995 89
imp 278 11996
imp 11997 89
imp 11998 89
imp 262 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 2358
all 12014
spec 2361 127 3652
spec 12015 5 12016
spec 11987 1 12017
imp 6637 11475
all 12019
all 12020
all 12021
all 12022
all 12023
imp 12024 6674
imp 12025 89
imp 12026 89
imp 278 12027
imp 12028 89
imp 12029 89
imp 262 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
subst 12044 17 0 3652 3652
mp 11942 12018 12045
mp 206 3652 3652
intro 12047
intro 12048
mp 2357 12046 12049
intro 12050
dne 12051
subst 11916 1 0 12052 4924
imp 2808 89
imp 627 12054
imp 12055 89
mp 2356 3652 3652
intro 12057
intro 12058
mp 2357 12046 12059
intro 12060
dne 12061
subst 508 5 51 12062 7284
mp 2880 3652 3652
imp 7072 438
imp 10219 12065
spec 3671 246 3672
spec 12066 127 12067
spec 117 51 3652
mp 10219 12068 12069
mp 2880 12070 3652
mp 821 12064 12071
intro 12072
subst 12056 51 5 12063 12073
subst 11915 0 1 12053 12074
mp 3608 3652 12075
intro 12076
mp 1772 11913 12077
intro 12078
dne 12079
intro 12080
intro 12081
gen 12082
gen 12083
gen 12084
gen 12085
mp 3614 11357 12086
intro 12087
= 184 1229
imp 12089 89
all 12090
imp 12091 89
imp 12092 3371
all 12093
all 12094
= 1328 2125
imp 12096 89
all 12097
imp 12098 89
+ 2130 307
= 17 12100
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 12099 12105
imp 12106 89
imp 12107 89
imp 12095 12108
imp 12109 89
imp 12110 89
imp 2473 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
= 184 7772
imp 12120 89
all 12121
imp 12122 89
imp 12123 3442
all 12124
all 12125
s 1227
* 12127 5
s 12128
= 1328 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 307
= 17 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
imp 12142 89
imp 12126 12143
imp 12144 89
imp 12145 89
imp 1920 12146
imp 12147 89
imp 12148 89
imp 3415 12149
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
imp 12160 3591
imp 12119 12161
all 12162
all 12163
all 12164
all 12165
imp 3597 12166
all 12167
imp 1924 3371
all 12169
all 12170
= 1328 265
imp 12172 89
all 12173
imp 12174 89
+ 270 307
= 17 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 12175 12181
imp 12182 89
imp 12183 89
imp 12171 12184
imp 12185 89
imp 12186 89
imp 2473 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 1925 1887
+ 1937 127
= 12197 1886
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
imp 10040 12202
imp 12203 89
imp 1932 12204
imp 12205 89
imp 12196 12206
imp 12207 89
+ 802 355
= 1 12209
imp 10559 12210
+ 3049 5
+ 1939 371
= 12212 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 2268 12218
imp 12219 89
imp 4836 12220
imp 12221 89
imp 12211 12222
imp 12223 89
imp 12224 1968
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 790 12229
imp 1924 12230
all 12231
all 12232
imp 12233 12184
imp 12234 89
imp 12235 89
imp 1920 12236
imp 12237 89
imp 12238 89
imp 12208 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 3482 3733
all 12251
all 12252
all 12253
all 12254
all 12255
imp 12256 3560
imp 12257 89
imp 12258 89
imp 278 12259
imp 12260 89
imp 12261 89
imp 262 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
+ 142 2388
+ 2218 2390
= 12277 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
all 12283
imp 12284 89
imp 12276 12285
imp 12250 12286
imp 12195 12287
all 12288
all 12289
all 12290
all 12291
ind 3597
+ 1886 2388
= 12294 12278
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
+ 1886 2390
= 12277 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
+ 279 3581
+ 1886 1937
= 12310 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
+ 1886 3581
+ 17 1937
= 12319 12320
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
= 12310 12320
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12327 12334
imp 12318 12335
+ 307 3301
= 12337 3303
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
+ 127 3301
= 12345 3315
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
= 12337 3315
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12352 12359
imp 12344 12360
all 12361
+ 142 372
= 12363 375
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
= 12363 386
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 10050 12377
imp 12370 12378
all 12379
all 12380
spec 1681 307 3652
spec 12381 17 12382
spec 12362 1886 12383
spec 12336 10245 12384
+ 142 1293
+ 1886 1295
= 12386 12387
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
= 1295 307
imp 12395 89
all 12396
imp 12397 89
+ 279 2388
= 12399 2421
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 12334
imp 11100 12407
= 10020 12320
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 12352
imp 11104 12416
all 12417
= 2651 127
imp 12419 89
all 12420
imp 12421 89
imp 545 10050
imp 12422 12423
all 12424
all 12425
spec 1691 307 3652
spec 12426 279 12427
spec 12418 17 12428
spec 12408 1886 12429
mp 12398 12430 3652
imp 2621 2008
+ 1295 5
= 12433 1886
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 2381 12438
imp 12439 89
imp 2626 12440
imp 12441 89
imp 12432 12442
imp 12443 89
+ 17 2388
= 12445 12302
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12444 12452
imp 507 2008
= 518 1886
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 517 12459
imp 12460 89
imp 513 12461
imp 12462 89
imp 12454 12463
imp 12464 89
+ 1886 489
= 659 12466
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12465 12473
all 12474
spec 670 1886 3652
spec 12475 279 12476
spec 12453 17 12477
imp 1924 3442
all 12479
all 12480
imp 12481 1990
imp 12482 89
imp 12483 89
imp 1920 12484
imp 12485 89
imp 12486 89
imp 3415 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 12444
imp 10426 1927
= 10434 1940
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 4875 12505
imp 12506 89
imp 10433 12507
imp 12508 89
imp 12500 12509
imp 12510 89
imp 12511 1968
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 790 12516
imp 1924 12517
all 12518
all 12519
imp 12520 1990
imp 12521 89
imp 12522 89
imp 1920 12523
imp 12524 89
imp 12525 89
imp 10425 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 2707 2008
+ 2390 5
= 12539 1886
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 11299 12544
imp 12545 89
imp 2712 12546
imp 12547 89
imp 12538 12548
imp 12549 89
imp 12537 12550
all 12551
spec 2023 279 3652
spec 12552 142 12553
spec 12499 17 12554
mp 12250 12555 3652
mp 1908 12478 12556
mp 12394 12431 12557
mp 12309 12385 12558
+ 17 3581
+ 383 1937
= 12560 12561
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
* 246 246
= 12569 1
subst 2008 1886 6789 6909 6906
* 6721 6721
= 12572 1
+ 6721 6721
spec 6847 6721 6853
* 51 6721
+ 12576 12576
= 12577 1
+ 6721 12576
= 12579 6845
= 12576 1
* 51 51
+ 12582 12582
= 12583 1
+ 51 12582
= 12585 263
spec 56 51 3652
refl 12585
law 12588
subst 12586 12582 51 12587 12589
+ 1 12582
= 12583 12591
refl 12583
law 12593
subst 12592 12582 51 12587 12594
subst 12584 12585 6721 12590 12595
* 51 263
+ 12582 55
= 12597 12598
* 51 8
+ 264 55
= 12600 12601
all 12602
spec 74 51 3652
spec 12603 51 12604
spec 12599 51 12605
subst 12581 12583 6721 12596 12606
refl 12579
law 12608
subst 12580 12576 6721 12607 12609
+ 1 12576
= 12577 12611
refl 12577
law 12613
subst 12612 12576 6721 12607 12614
subst 12578 12579 12574 12610 12615
spec 6745 6721 6752
subst 12573 12577 12574 12616 12617
subst 12573 12574 6789 12575 12618
* 6721 246
= 12620 6743
refl 12620
law 12622
subst 12621 246 6721 6772 12623
* 1 246
= 12569 12625
refl 12569
law 12627
subst 12626 246 6721 6772 12628
subst 12570 12620 12572 12624 12629
subst 12570 12572 6789 12619 12630
subst 12570 6789 1886 12571 12631
+ 246 2388
= 12633 2413
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
+ 246 2390
= 12633 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
+ 246 3581
+ 246 1937
= 12649 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
= 12649 12320
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
+ 12569 3581
+ 2230 1937
= 12665 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
all 12671
imp 12672 89
imp 12664 12673
imp 12657 12674
+ 246 3301
+ 246 2651
= 12676 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
+ 2218 3301
+ 2230 2651
= 12685 12686
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12352 12693
imp 12684 12694
all 12695
+ 246 372
= 12697 11796
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
+ 2218 372
+ 161 374
= 12705 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 10050 12713
imp 12704 12714
all 12715
all 12716
+ 279 3047
= 12718 3062
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
+ 2070 3047
+ 161 3049
= 12726 12727
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 7846 12734
imp 12725 12735
all 12736
all 12737
all 12738
spec 2085 307 3652
spec 12739 246 12740
spec 12717 246 12741
spec 12696 246 12742
spec 12675 5 12743
= 12560 12320
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
spec 2095 307 3652
spec 12751 246 12752
mp 12648 12744 12753
= 12560 11615
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
* 246 51
* 368 0
+ 12762 12763
= 12764 1
subst 10227 246 6721 6772 10229
+ 6721 12763
= 12767 6845
= 12763 1
* 1 0
= 12763 12770
refl 12763
law 12772
subst 12771 368 6788 6904 12773
subst 12769 7302 0 7304 12774
refl 12767
law 12776
subst 12768 12763 0 12775 12777
+ 1 12763
= 12764 12779
= 12762 1
* 6721 51
= 12782 1
spec 6745 51 6752
subst 12783 12583 6721 12596 12784
= 12762 52
refl 12762
law 12787
subst 12786 246 6721 6772 12788
subst 12781 12782 6721 12785 12789
refl 12764
law 12791
subst 12780 12762 6721 12790 12792
subst 12765 12767 6885 12778 12793
subst 12765 6885 6721 6889 12794
subst 12765 6721 246 12766 12795
+ 12764 2388
= 12797 2413
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
* 246 0
+ 51 12805
+ 12806 2388
= 12807 2421
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 12804 12815
imp 12816 89
imp 12817 89
imp 2384 12818
= 281 51
imp 12820 89
all 12821
imp 12822 89
imp 12823 3733
all 12824
all 12825
all 12826
all 12827
all 12828
s 2218
= 1328 12830
imp 12831 89
all 12832
imp 12833 89
* 1 12830
+ 12835 307
= 142 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12834 12841
imp 12842 89
s 10245
= 281 12844
imp 12845 89
all 12846
imp 12847 89
* 1 12844
+ 12849 279
= 17 12850
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 12848 12855
imp 12856 89
imp 12857 89
imp 12843 12858
imp 12859 89
imp 12860 89
imp 12829 12861
imp 12862 89
imp 12863 89
imp 278 12864
imp 12865 89
imp 12866 89
imp 262 12867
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
imp 12878 89
all 12879
imp 12880 89
imp 285 3733
all 12882
all 12883
all 12884
all 12885
all 12886
imp 12887 413
imp 12888 89
imp 12889 89
imp 278 12890
imp 12891 89
imp 12892 89
imp 262 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 285 3523
all 12908
all 12909
all 12910
all 12911
all 12912
imp 12913 413
imp 12914 89
imp 12915 89
imp 278 12916
imp 12917 89
imp 12918 89
imp 262 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12823 3523
all 12934
all 12935
all 12936
all 12937
all 12938
= 1246 12830
imp 12940 89
all 12941
imp 12942 89
+ 12835 314
= 142 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12943 12949
imp 12950 89
imp 12951 12858
imp 12952 89
imp 12953 89
imp 12939 12954
imp 12955 89
imp 12956 89
imp 278 12957
imp 12958 89
imp 12959 89
imp 262 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 2716 11300
imp 12975 89
+ 12764 3581
= 12977 11615
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
+ 12806 3581
= 12985 12320
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12984 12993
imp 12994 89
imp 12995 89
imp 12976 12996
imp 12997 89
imp 12974 12998
imp 12933 12999
imp 285 3202
all 13001
all 13002
all 13003
all 13004
all 13005
imp 13006 413
imp 13007 89
imp 13008 89
imp 278 13009
imp 13010 89
imp 13011 89
imp 262 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 12823 3202
all 13027
all 13028
all 13029
all 13030
all 13031
imp 13032 12861
imp 13033 89
imp 13034 89
imp 278 13035
imp 13036 89
imp 13037 89
imp 262 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 3355 11302
imp 13053 89
+ 12764 3301
= 13055 3303
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
+ 12806 3301
= 13063 3315
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 13062 13071
imp 13072 89
imp 13073 89
imp 13054 13074
imp 13075 89
imp 13052 13076
imp 13026 13077
all 13078
imp 285 4047
all 13080
all 13081
all 13082
all 13083
all 13084
= 1246 265
imp 13086 89
all 13087
imp 13088 89
+ 270 314
= 17 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13089 13095
imp 13096 89
imp 13097 89
imp 262 13098
imp 13099 89
imp 13100 89
imp 13085 13101
imp 13102 89
imp 13103 89
imp 278 13104
imp 13105 89
imp 13106 89
imp 262 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 12823 4047
all 13122
all 13123
all 13124
all 13125
all 13126
imp 13127 12861
imp 13128 89
imp 13129 89
imp 278 13130
imp 13131 89
imp 13132 89
imp 262 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
+ 12762 369
+ 13148 372
= 13149 375
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
+ 51 383
+ 13157 372
= 13158 386
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13156 13166
imp 13167 89
imp 13168 89
imp 366 13169
imp 13170 89
imp 13147 13171
imp 13121 13172
all 13173
all 13174
imp 285 4156
all 13176
all 13177
all 13178
all 13179
all 13180
= 1228 249
imp 13182 89
all 13183
imp 13184 89
+ 254 288
= 142 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13185 13191
imp 13192 89
imp 13193 13098
imp 13194 89
imp 13195 89
imp 13181 13196
imp 13197 89
imp 13198 89
imp 278 13199
imp 13200 89
imp 13201 89
imp 262 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 12823 4156
all 13217
all 13218
all 13219
all 13220
all 13221
imp 13222 12861
imp 13223 89
imp 13224 89
imp 278 13225
imp 13226 89
imp 13227 89
imp 262 13228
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
imp 13239 89
all 13240
imp 13241 89
imp 3119 89
imp 11311 13243
imp 13244 89
imp 13242 13245
imp 13216 13246
all 13247
all 13248
all 13249
imp 1177 4500
all 13251
all 13252
all 13253
all 13254
all 13255
imp 13256 1265
imp 13257 89
imp 13258 89
imp 278 13259
imp 13260 89
imp 13261 89
imp 262 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 1320 4500
all 13277
all 13278
all 13279
all 13280
all 13281
imp 13282 1363
imp 13283 89
imp 13284 89
imp 278 13285
imp 13286 89
imp 13287 89
imp 262 13288
imp 13289 89
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 2297
imp 13276 13303
all 13304
all 13305
all 13306
all 13307
spec 2460 307 3652
spec 13308 0 13309
spec 13250 51 13310
spec 13175 0 13311
spec 13079 5 13312
spec 13000 1 13313
spec 433 307 3652
mp 12907 13314 13315
imp 6637 3523
all 13317
all 13318
all 13319
all 13320
all 13321
imp 13322 6674
imp 13323 89
imp 13324 89
imp 278 13325
imp 13326 89
imp 13327 89
imp 262 13328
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
imp 12171 2497
imp 13343 89
imp 13344 89
imp 2473 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 13353 1825
spec 2510 246 3652
spec 13354 127 13355
mp 12195 13356 3652
subst 13342 127 51 13357 3652
mp 12881 13316 13358
mp 12817 3652 3652
intro 13360
intro 13361
mp 12819 13359 13362
intro 13363
dne 13364
mp 12804 3652 3652
intro 13366
intro 13367
mp 12816 13365 13368
intro 13369
dne 13370
subst 12761 12764 246 12796 13371
subst 12664 5 5 7284 13372
mp 12640 12754 13373
subst 12568 12569 1886 12632 13374
subst 12327 10245 10245 10312 13375
mp 12301 12559 13376
intro 13377
intro 13378
intro 13379
gen 13380
gen 13381
gen 13382
gen 13383
mp 12292 12293 13384
= 306 3447
imp 13386 89
all 13387
imp 13388 89
+ 3452 127
= 17 13390
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13389 13395
imp 13396 89
imp 13397 89
imp 10388 13398
imp 13399 89
imp 13400 89
imp 2473 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
= 142 12625
imp 13410 89
imp 13409 13411
imp 13412 89
imp 13413 89
all 13414
imp 12123 3371
all 13416
all 13417
= 306 12129
imp 13419 89
all 13420
imp 13421 89
+ 12134 127
= 17 13423
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 13422 13428
imp 13429 89
imp 13430 89
imp 13418 13431
imp 13432 89
imp 13433 89
imp 2473 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
= 306 1248
imp 13443 89
all 13444
imp 13445 89
+ 1253 127
= 17 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 13446 13452
imp 13453 89
imp 13454 89
imp 10534 13455
imp 13456 89
imp 13457 89
imp 2473 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
= 5 12625
imp 13467 89
imp 13466 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13442 13473
imp 2515 3371
all 13475
all 13476
imp 13477 2551
imp 13478 89
imp 13479 89
imp 2473 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 2377 3371
all 13489
all 13490
imp 13491 2597
imp 13492 89
imp 13493 89
imp 2473 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 13468
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13488 13507
all 13508
spec 2619 246 3652
spec 13509 142 13510
spec 13474 127 13511
mp 12119 13512 3652
+ 279 3301
= 13514 10521
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
= 287 8070
imp 13522 89
all 13523
imp 13524 89
+ 8075 142
= 17 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
imp 13525 13531
imp 13532 89
imp 13533 89
imp 10606 13534
imp 13535 89
imp 13536 89
imp 1920 13537
imp 13538 89
imp 13539 89
imp 10576 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
+ 2801 314
= 142 13552
imp 1925 13553
= 281 295
imp 13555 89
all 13556
imp 13557 89
+ 1937 279
= 13559 2644
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13558 13564
imp 13565 89
imp 1932 13566
imp 13567 89
imp 13554 13568
imp 13569 89
imp 13570 89
imp 13551 13571
imp 13572 89
imp 13573 89
all 13574
= 184 5061
imp 13576 89
all 13577
imp 13578 89
imp 13579 10452
all 13580
all 13581
= 1246 1346
imp 13583 89
all 13584
imp 13585 89
+ 1351 314
= 17 13587
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13586 13592
imp 13593 89
imp 13594 89
imp 13582 13595
imp 13596 89
imp 13597 89
imp 1920 13598
imp 13599 89
imp 13600 89
imp 10425 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
= 184 2097
imp 13613 89
all 13614
imp 13615 89
imp 13616 10603
all 13617
all 13618
s 7772
* 13620 5
s 13621
= 287 13622
imp 13623 89
all 13624
imp 13625 89
* 1 13622
+ 13627 142
= 17 13628
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 13626 13633
imp 13634 89
imp 13635 89
imp 13619 13636
imp 13637 89
imp 13638 89
imp 1920 13639
imp 13640 89
imp 13641 89
imp 10576 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
= 287 8134
imp 13654 89
all 13655
imp 13656 89
+ 8139 142
= 17 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 13665 89
imp 10766 13666
imp 13667 89
imp 13668 89
imp 1920 13669
imp 13670 89
imp 13671 89
imp 10736 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
+ 2801 288
= 5 13684
imp 2643 13685
+ 2651 17
= 13687 2734
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 359 13692
imp 13693 89
imp 2650 13694
imp 13695 89
imp 13686 13696
imp 13697 89
imp 13698 89
imp 13683 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13653 13704
imp 2642 10763
all 13706
all 13707
imp 13708 2689
imp 13709 89
imp 13710 89
imp 1920 13711
imp 13712 89
imp 13713 89
imp 10736 13714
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
imp 2732 10902
all 13726
all 13727
imp 13728 2782
imp 13729 89
imp 13730 89
imp 1920 13731
imp 13732 89
imp 13733 89
imp 10875 13734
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
+ 2801 295
= 5 13746
imp 2733 13747
+ 374 17
= 13749 12209
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 7850 13754
imp 13755 89
imp 2740 13756
imp 13757 89
imp 13748 13758
imp 13759 89
imp 13760 89
imp 13745 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13725 13766
all 13767
imp 10876 2645
= 10884 2653
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 3490 13774
imp 13775 89
imp 10883 13776
imp 13777 89
imp 13769 13778
imp 13779 89
imp 13780 1968
imp 13781 89
imp 13782 89
all 13783
imp 13784 89
imp 790 13785
imp 2642 13786
all 13787
all 13788
imp 13789 2689
imp 13790 89
imp 13791 89
imp 1920 13792
imp 13793 89
imp 13794 89
imp 10875 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 10994 2735
= 11002 2746
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 3168 13812
imp 13813 89
imp 11001 13814
imp 13815 89
imp 13807 13816
imp 13817 89
imp 13818 1968
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 790 13823
imp 2732 13824
all 13825
all 13826
imp 13827 2782
imp 13828 89
imp 13829 89
imp 1920 13830
imp 13831 89
imp 13832 89
imp 10993 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 10559 2803
+ 3049 17
= 13846 2810
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 2264 13851
imp 13852 89
imp 4836 13853
imp 13854 89
imp 13845 13855
imp 13856 89
imp 13857 89
imp 13844 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13806 13863
all 13864
all 13865
spec 2831 314 3652
spec 13866 307 13867
spec 13768 279 13868
spec 13705 127 13869
mp 13612 13870 3652
+ 307 372
+ 367 374
= 13872 13873
imp 13874 89
all 13875
imp 13876 89
imp 13877 89
all 13878
imp 13879 89
imp 10961 89
all 13881
imp 13882 89
imp 13883 89
all 13884
spec 12066 295 12067
mp 10219 13886 12069
mp 9304 13887 3652
mp 2650 4642 13888
spec 4640 5 13889
+ 314 3047
+ 2399 3049
= 13891 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
+ 2385 2274
= 7499 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
+ 246 288
+ 13908 2272
+ 246 2385
+ 13910 2274
= 13909 13911
imp 13912 89
all 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
+ 17 295
+ 13919 1410
+ 17 3085
+ 13921 1412
= 13920 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
+ 3085 1412
= 7508 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13929 13937
+ 17 355
+ 13939 4857
= 13940 7366
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
= 7539 4910
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13947 13954
all 13955
spec 7395 307 7396
spec 13956 367 13957
spec 13938 246 13958
+ 246 295
+ 13960 1410
= 13961 1422
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
+ 367 246
+ 246 367
+ 2399 246
= 13971 1
+ 51 9256
+ 51 13973
+ 246 2399
= 1 13975
= 13975 1
+ 6721 9256
spec 6847 9256 6853
+ 6721 367
+ 6721 2399
= 13981 6845
refl 13980
law 13983
subst 13982 367 9256 9287 13984
+ 1 2399
= 13975 13986
refl 13970
law 13988
subst 13987 246 6721 6772 13989
subst 13977 13980 13978 13985 13990
subst 13977 13978 13974 13979 13991
subst 13976 13970 13974 13992 13989
+ 9256 6721
+ 307 307
+ 13995 6721
= 13996 1
+ 51 279
+ 51 13998
+ 279 13999
+ 51 7464
+ 307 14001
= 14002 1
+ 279 13998
+ 51 14004
+ 307 7464
+ 51 14006
= 14007 263
+ 307 263
+ 51 9268
= 14009 14010
+ 314 8
+ 5 7635
= 14012 14013
all 14014
spec 34 279 3652
spec 14015 51 14016
spec 14011 279 14017
refl 14005
law 14019
subst 14008 14004 13973 14018 14020
spec 14011 13998 14017
subst 14003 14005 13974 14021 14022
+ 279 6721
+ 279 14024
+ 307 6721
+ 307 14026
= 14027 9268
= 14026 1
+ 51 9910
+ 51 7432
= 14031 263
+ 1 307
= 9268 14033
spec 15 279 3652
spec 14034 51 14035
refl 14030
law 14037
subst 14032 9910 13998 14036 14038
spec 14011 51 14017
subst 14029 14030 13999 14039 14040
refl 14025
law 14042
subst 14028 14024 13999 14041 14043
+ 13995 1
+ 307 9268
= 14045 14046
+ 314 5
+ 14048 1
= 14049 14012
all 14050
spec 23 279 3652
spec 14051 279 14052
spec 14047 6721 14053
subst 13997 14025 14000 14044 14054
subst 13997 14000 13974 14023 14055
+ 9256 246
+ 13995 246
= 14058 14045
refl 14057
law 14060
subst 14059 246 6721 6772 14061
+ 1 246
= 13971 14063
refl 13969
law 14065
subst 14064 367 9256 9287 14066
subst 13972 14057 13994 14062 14067
subst 13972 13994 13974 14056 14068
subst 13972 13974 13970 13993 14069
+ 3085 246
+ 14071 1412
= 4899 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
+ 307 246
+ 246 307
+ 314 246
= 14082 1
+ 246 314
= 1 14084
= 14084 1
+ 6721 307
spec 6847 307 6853
= 14084 7636
refl 14081
law 14090
subst 14089 246 6721 6772 14091
subst 14086 14087 14001 14088 14092
subst 14085 14081 14001 14093 14091
+ 314 6721
= 14095 1
+ 51 7640
= 14097 263
refl 14031
law 14099
subst 14098 7432 7464 7639 14100
+ 314 263
+ 51 7635
= 14102 14103
+ 288 8
+ 5 6706
= 14105 14106
all 14107
spec 34 307 3652
spec 14108 51 14109
spec 14104 51 14110
subst 14096 14031 14001 14101 14111
= 14082 7635
refl 14080
law 14114
subst 14113 246 6721 6772 14115
subst 14083 14026 14001 14112 14116
subst 14083 14001 14081 14094 14117
+ 2930 2272
+ 2385 246
+ 14120 2274
= 14119 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
+ 288 246
+ 14129 2272
+ 2930 2274
= 14130 14131
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
+ 295 246
+ 14139 1410
+ 2928 1412
= 14140 14141
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
+ 2928 1410
= 14149 1422
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
= 14140 1422
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
imp 14156 14163
imp 14148 14164
+ 355 246
+ 14166 4857
= 14167 4910
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
= 14167 4860
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
all 14179
imp 14180 89
imp 4867 14181
imp 14174 14182
all 14183
spec 7261 14080 7262
spec 14184 1939 14185
spec 14165 13969 14186
= 307 2653
imp 2733 14188
= 1246 371
imp 14190 89
all 14191
imp 14192 89
+ 374 314
+ 2910 355
= 14194 14195
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14193 14200
imp 14201 89
imp 2740 14202
imp 14203 89
imp 14189 14204
imp 14205 89
= 13960 355
imp 9308 14207
+ 371 1
= 14209 246
imp 14210 89
all 14211
imp 14212 89
imp 14213 2643
imp 14214 89
imp 14208 14215
imp 14216 89
= 3049 371
imp 14218 89
all 14219
imp 14220 89
= 2274 1393
imp 14222 89
all 14223
imp 14224 89
+ 246 355
= 14226 371
imp 6930 14227
= 7698 246
imp 14229 89
all 14230
imp 14231 89
imp 14232 2733
imp 14233 89
imp 14228 14234
imp 14235 89
= 1 14195
imp 10559 14237
+ 2930 371
= 12212 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 2268 14244
imp 14245 89
imp 4836 14246
imp 14247 89
imp 14238 14248
imp 14249 89
+ 2908 1410
= 14251 14141
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14250 14258
imp 14236 14259
imp 6930 14260
imp 14225 14261
= 1412 1398
imp 14263 89
all 14264
imp 14265 89
+ 246 371
= 14267 1393
imp 6934 14268
+ 1398 1
= 14270 246
imp 14271 89
all 14272
imp 14273 89
imp 14274 10559
imp 14275 89
imp 14269 14276
imp 14277 89
+ 2908 4857
+ 2910 4859
= 14279 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 3436 14287
imp 14278 14288
imp 6934 14289
imp 14266 14290
all 14291
= 4859 1173
imp 14293 89
all 14294
imp 14295 89
= 2881 1398
imp 6981 14297
+ 1173 1
= 14299 246
imp 14300 89
all 14301
imp 14302 89
imp 14303 482
imp 14304 89
imp 14298 14305
imp 14306 89
imp 10426 2893
= 10434 2896
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 4875 14313
imp 14314 89
imp 10433 14315
imp 14316 89
imp 14308 14317
imp 14318 89
+ 2908 1191
+ 2910 1193
= 14320 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14319 14328
imp 14307 14329
imp 6981 14330
imp 14296 14331
all 14332
all 14333
= 1193 142
imp 14335 89
all 14336
imp 14337 89
+ 2908 3704
+ 2910 3706
= 14339 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 2907 14347
imp 2891 14348
imp 2880 14349
imp 14338 14350
all 14351
all 14352
all 14353
spec 2926 371 3652
spec 14354 355 14355
spec 14334 295 14356
spec 14292 17 14357
spec 14262 307 14358
mp 14221 14359 3652
mp 9308 14360 3652
mp 14217 14361 3652
mp 14206 14362 3652
mp 14138 14187 14363
* 2218 2218
+ 14365 2272
= 14366 14121
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
+ 14365 2274
= 14119 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
* 383 383
+ 14382 1412
= 14149 14383
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
+ 14382 1410
= 14391 1422
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14398 14156
imp 14390 14399
+ 7234 4857
= 14401 4910
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
= 14401 4860
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 4867 14415
imp 14408 14416
all 14417
* 10245 10245
spec 7261 1939 7262
spec 14418 14419 14420
spec 14400 13969 14421
+ 279 1410
+ 383 1412
= 14423 14424
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
= 14423 1422
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
* 383 17
+ 14439 1412
= 14149 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14438 14447
imp 14431 14448
+ 307 4857
+ 367 4859
= 14450 14451
imp 14452 89
all 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
* 307 127
+ 14459 4857
* 367 17
+ 14461 4859
= 14460 14462
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 4867 14469
imp 14458 14470
all 14471
+ 314 1191
= 14473 7563
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
* 314 127
+ 14481 1191
= 14482 7573
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
imp 7250 14489
imp 14480 14490
all 14491
all 14492
spec 7615 17 7616
spec 14493 10245 14494
spec 14472 17 14495
spec 14449 10245 14496
imp 4871 3371
all 14498
all 14499
= 1246 8290
imp 14501 89
all 14502
imp 14503 89
+ 8295 314
= 17 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14504 14510
imp 14511 89
imp 14512 89
imp 14500 14513
imp 14514 89
imp 14515 89
imp 2473 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 1182 11020
all 14525
all 14526
imp 14527 8462
imp 14528 89
imp 14529 89
imp 1920 14530
imp 14531 89
imp 14532 89
imp 10993 14533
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
imp 1177 4608
all 14545
all 14546
all 14547
all 14548
all 14549
imp 14550 10500
imp 14551 89
imp 14552 89
imp 278 14553
imp 14554 89
imp 14555 89
imp 262 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 14570 14431
imp 14544 14571
imp 14524 14572
imp 1182 3371
all 14574
all 14575
= 1228 8448
imp 14577 89
all 14578
imp 14579 89
+ 8453 288
= 17 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14580 14586
imp 14587 89
imp 14588 89
imp 14576 14589
imp 14590 89
imp 14591 89
imp 2473 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
+ 802 3229
= 1 14601
imp 11127 14602
+ 1939 3160
= 11133 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
imp 4013 14609
imp 14610 89
imp 11132 14611
imp 14612 89
imp 14603 14613
imp 14614 89
imp 14615 1968
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 790 14620
imp 3696 14621
all 14622
all 14623
= 1228 8605
imp 14625 89
all 14626
imp 14627 89
+ 8610 288
= 17 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14628 14634
imp 14635 89
imp 14636 89
imp 14624 14637
imp 14638 89
imp 14639 89
imp 1920 14640
imp 14641 89
imp 14642 89
imp 11126 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 8047 5325
all 14655
all 14656
all 14657
all 14658
all 14659
imp 14660 10664
imp 14661 89
imp 14662 89
imp 278 14663
imp 14664 89
imp 14665 89
imp 262 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
= 14450 11198
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 14680 14687
imp 14654 14688
imp 14600 14689
all 14690
imp 3696 3371
all 14692
all 14693
= 4402 8605
imp 14695 89
all 14696
imp 14697 89
+ 8610 295
= 17 14699
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 14698 14704
imp 14705 89
imp 14706 89
imp 14694 14707
imp 14708 89
imp 14709 89
imp 2473 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 10876 1887
= 306 3229
imp 14720 89
all 14721
imp 14722 89
+ 3706 127
= 14724 1886
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
imp 14723 14729
imp 14730 89
imp 10883 14731
imp 14732 89
imp 14719 14733
imp 14734 89
= 3172 0
+ 802 3160
= 1 14737
imp 14736 14738
= 263 4017
imp 14740 89
all 14741
imp 14742 89
+ 4020 5
+ 1939 3172
= 14744 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 4122 14750
imp 14751 89
imp 14743 14752
imp 14753 89
imp 14739 14754
imp 14755 89
imp 14756 1968
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 790 14761
imp 3486 14762
all 14763
all 14764
s 1178
* 14766 5
s 14767
= 1328 14768
imp 14769 89
all 14770
imp 14771 89
* 1 14768
+ 14773 307
= 17 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14772 14779
imp 14780 89
imp 14781 89
imp 14765 14782
imp 14783 89
imp 14784 89
imp 1920 14785
imp 14786 89
imp 14787 89
imp 14735 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 8111 5529
all 14800
all 14801
all 14802
all 14803
all 14804
imp 14805 10811
imp 14806 89
imp 14807 89
imp 278 14808
imp 14809 89
imp 14810 89
imp 262 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 11255
imp 14799 14826
imp 14718 14827
all 14828
all 14829
imp 3486 3371
all 14831
all 14832
imp 14833 14782
imp 14834 89
imp 14835 89
imp 2473 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 10994 1887
= 306 3160
imp 14846 89
all 14847
imp 14848 89
+ 3496 127
= 14850 1886
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14849 14855
imp 14856 89
imp 11001 14857
imp 14858 89
imp 14845 14859
imp 14860 89
= 4017 0
+ 802 3172
= 1 14863
imp 14862 14864
= 263 4126
imp 14866 89
all 14867
imp 14868 89
+ 4129 5
+ 1939 4017
= 14870 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 4466 14876
imp 14877 89
imp 14869 14878
imp 14879 89
imp 14865 14880
imp 14881 89
imp 14882 1968
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 790 14887
imp 3164 14888
all 14889
all 14890
s 1190
* 14892 5
s 14893
= 1328 14894
imp 14895 89
all 14896
imp 14897 89
* 1 14894
+ 14899 307
= 17 14900
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
imp 14898 14905
imp 14906 89
imp 14907 89
imp 14891 14908
imp 14909 89
imp 14910 89
imp 1920 14911
imp 14912 89
imp 14913 89
imp 14861 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 3482 5735
all 14926
all 14927
all 14928
all 14929
all 14930
imp 14931 3560
imp 14932 89
imp 14933 89
imp 278 14934
imp 14935 89
imp 14936 89
imp 262 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
+ 142 3704
+ 2218 3706
= 14952 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14951 14960
imp 14925 14961
imp 14844 14962
all 14963
all 14964
all 14965
spec 14966 127 3652
spec 14830 17 14967
spec 14691 5 14968
spec 14573 1 14969
mp 10858 14970 3652
mp 10935 14971 3652
mp 10961 14972 3652
mp 10970 14497 14973
mp 10970 14974 14973
mp 14381 14422 14975
+ 14120 2272
= 14977 14374
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
+ 14071 1410
= 14985 1422
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 14079
spec 4919 13969 4920
spec 14993 14419 14994
+ 2910 2983
+ 14996 2272
+ 314 2274
= 14997 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
all 15003
imp 15004 89
+ 564 1809
+ 15006 2272
+ 307 2274
= 15007 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 15005 15016
imp 15017 89
+ 2930 1410
+ 51 9590
+ 15020 1412
= 15019 15021
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
+ 2930 9590
+ 15029 1410
+ 288 1412
= 15030 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
all 15036
imp 15037 89
* 127 142
+ 618 15039
+ 15040 1410
= 15041 1422
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
imp 15038 15049
imp 15050 89
= 14985 14383
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 15051 15058
imp 15028 15059
+ 2928 4857
+ 2932 4859
= 15061 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
+ 2941 4857
= 15070 4910
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
+ 2952 4857
= 15078 4860
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15077 15086
imp 15087 89
+ 2964 4857
+ 2966 4859
= 15089 15090
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15088 15097
imp 15069 15098
all 15099
+ 7234 1191
+ 2932 1193
= 15101 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
+ 7234 2931
+ 15110 1191
= 15111 1194
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
* 307 142
* 142 307
+ 15119 15120
+ 15121 1191
= 15122 1203
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 15118 15130
imp 15131 89
+ 2964 1191
* 2399 2399
+ 15134 1193
= 15133 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 15132 15142
imp 15109 15143
all 15144
all 15145
+ 2928 3704
+ 2932 3706
= 15147 15148
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
+ 2941 3704
= 15156 3707
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
+ 2952 3704
= 15164 3716
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 15163 15172
imp 15173 89
+ 2964 3704
+ 2966 3706
= 15175 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15174 15183
imp 15155 15184
all 15185
all 15186
all 15187
spec 2980 371 3652
spec 15188 5 15189
spec 15146 1 15190
spec 15100 279 15191
spec 15060 142 15192
= 15019 9854
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 14570 15200
+ 2910 4857
+ 2984 4859
= 15202 15203
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 14680 15210
all 15211
+ 2910 1191
+ 2984 1193
= 15213 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 6499 15221
all 15222
all 15223
spec 3012 371 3652
spec 15224 127 15225
spec 15212 5 15226
spec 15201 1 15227
mp 10961 15228 3652
mp 9850 15193 15229
= 281 8497
imp 15231 89
all 15232
imp 15233 89
imp 15234 4500
all 15235
all 15236
all 15237
all 15238
all 15239
s 6704
* 15241 127
s 15242
= 7773 15243
imp 15244 89
all 15245
imp 15246 89
* 1 15243
+ 15248 355
= 142 15249
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 15247 15254
imp 15255 89
* 15241 5
s 15257
= 4402 15258
imp 15259 89
all 15260
imp 15261 89
* 1 15258
+ 15263 295
= 17 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15262 15269
imp 15270 89
imp 15271 89
imp 15256 15272
imp 15273 89
imp 15274 89
imp 15240 15275
imp 15276 89
imp 15277 89
imp 278 15278
imp 15279 89
imp 15280 89
imp 262 15281
imp 15282 89
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
= 1328 1248
imp 15296 89
all 15297
imp 15298 89
+ 1253 307
= 17 15300
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 15299 15305
imp 15306 89
imp 15307 89
imp 10497 15308
imp 15309 89
imp 15310 89
imp 14550 15311
imp 15312 89
imp 15313 89
imp 278 15314
imp 15315 89
imp 15316 89
imp 262 15317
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
imp 15328 89
all 15329
imp 15330 89
= 281 8654
imp 15332 89
all 15333
imp 15334 89
imp 15335 4608
all 15336
all 15337
all 15338
all 15339
all 15340
+ 295 295
s 15342
* 15343 127
s 15344
= 5062 15345
imp 15346 89
all 15347
imp 15348 89
* 1 15345
+ 15350 371
= 142 15351
imp 15352 89
all 15353
imp 15354 89
imp 15355 89
imp 15349 15356
imp 15357 89
* 15343 5
s 15359
= 281 15360
imp 15361 89
all 15362
imp 15363 89
* 1 15360
+ 15365 279
= 17 15366
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
imp 15364 15371
imp 15372 89
imp 15373 89
imp 15358 15374
imp 15375 89
imp 15376 89
imp 15341 15377
imp 15378 89
imp 15379 89
imp 278 15380
imp 15381 89
imp 15382 89
imp 262 15383
imp 15384 89
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
all 15395
imp 15396 89
imp 15397 15051
imp 15331 15398
imp 14660 8087
imp 15400 89
imp 15401 89
imp 278 15402
imp 15403 89
imp 15404 89
imp 262 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 7981 5325
all 15420
all 15421
all 15422
all 15423
all 15424
imp 15425 8023
imp 15426 89
imp 15427 89
imp 278 15428
imp 15429 89
imp 15430 89
imp 262 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
imp 15445 15088
imp 15419 15446
all 15447
= 1246 8134
imp 15449 89
all 15450
imp 15451 89
+ 8139 314
= 17 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15452 15458
imp 15459 89
imp 15460 89
imp 8132 15461
imp 15462 89
imp 15463 89
imp 14805 15464
imp 15465 89
imp 15466 89
imp 278 15467
imp 15468 89
imp 15469 89
imp 262 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 8176 5529
all 15485
all 15486
all 15487
all 15488
all 15489
= 1328 8186
imp 15491 89
all 15492
imp 15493 89
+ 8191 307
= 142 15495
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 15494 15500
imp 15501 89
imp 15502 8215
imp 15503 89
imp 15504 89
imp 15490 15505
imp 15506 89
imp 15507 89
imp 278 15508
imp 15509 89
imp 15510 89
imp 262 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
* 368 2950
+ 7234 15526
+ 15527 1191
= 15528 1194
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
+ 15119 8249
+ 15536 1191
= 15537 1203
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 15535 15545
imp 15546 89
imp 15525 15547
imp 15484 15548
all 15549
all 15550
imp 8267 5735
all 15552
all 15553
all 15554
all 15555
all 15556
= 1228 8275
imp 15558 89
all 15559
imp 15560 89
+ 8280 288
= 142 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15561 15567
imp 15568 89
imp 15569 14513
imp 15570 89
imp 15571 89
imp 15557 15572
imp 15573 89
imp 15574 89
imp 278 15575
imp 15576 89
imp 15577 89
imp 262 15578
imp 15579 89
imp 15580 89
all 15581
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
imp 8332 5735
all 15593
all 15594
all 15595
all 15596
all 15597
imp 15598 8374
imp 15599 89
imp 15600 89
imp 278 15601
imp 15602 89
imp 15603 89
imp 262 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
* 368 15119
+ 3312 15619
+ 15620 3704
= 15621 3707
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
+ 3298 8248
+ 15629 3704
= 15630 3716
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15628 15638
imp 15639 89
imp 15618 15640
imp 15592 15641
all 15642
all 15643
all 15644
+ 3160 1173
= 281 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 5935
all 15651
all 15652
all 15653
all 15654
all 15655
+ 1398 295
s 15657
* 15658 127
s 15659
= 1328 15660
imp 15661 89
all 15662
imp 15663 89
* 1 15660
+ 15665 307
= 142 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15664 15671
imp 15672 89
* 15658 5
s 15674
= 281 15675
imp 15676 89
all 15677
imp 15678 89
* 1 15675
+ 15680 279
= 17 15681
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 15679 15686
imp 15687 89
imp 15688 89
imp 15673 15689
imp 15690 89
imp 15691 89
imp 15656 15692
imp 15693 89
imp 15694 89
imp 278 15695
imp 15696 89
imp 15697 89
imp 262 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 15712 9154
imp 5961 15713
all 15714
all 15715
all 15716
all 15717
+ 3172 1173
= 281 15719
imp 15720 89
all 15721
imp 15722 89
imp 15723 6136
all 15724
all 15725
all 15726
all 15727
all 15728
+ 1173 295
s 15730
* 15731 127
s 15732
= 1328 15733
imp 15734 89
all 15735
imp 15736 89
* 1 15733
+ 15738 307
= 142 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15737 15744
imp 15745 89
* 15731 5
s 15747
= 281 15748
imp 15749 89
all 15750
imp 15751 89
* 1 15748
+ 15753 279
= 17 15754
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15752 15759
imp 15760 89
imp 15761 89
imp 15746 15762
imp 15763 89
imp 15764 89
imp 15729 15765
imp 15766 89
imp 15767 89
imp 278 15768
imp 15769 89
imp 15770 89
imp 262 15771
imp 15772 89
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
+ 8710 3299
+ 15786 3173
= 15787 3176
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
+ 8721 3312
+ 15795 3173
= 15796 3185
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 15794 15804
imp 15805 89
imp 15785 15806
imp 6162 15807
all 15808
all 15809
all 15810
all 15811
all 15812
imp 14570 15813
imp 8769 6351
all 15815
all 15816
all 15817
all 15818
all 15819
imp 15820 8811
imp 15821 89
imp 15822 89
imp 278 15823
imp 15824 89
imp 15825 89
imp 262 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 6464
imp 6377 15841
all 15842
all 15843
all 15844
all 15845
all 15846
imp 14680 15847
all 15848
spec 6622 127 6623
spec 15849 5 15850
spec 15814 1 15851
mp 10961 15852 3652
spec 15718 127 15853
spec 15645 5 15854
spec 15551 1 15855
spec 15448 279 15856
spec 15399 142 15857
mp 10961 15858 3652
= 5062 6645
imp 15860 89
all 15861
imp 15862 89
+ 6650 371
= 142 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15863 15869
imp 15870 89
= 7773 2583
imp 15872 89
all 15873
imp 15874 89
+ 2588 355
= 17 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15875 15881
imp 15882 89
imp 15883 89
imp 15871 15884
imp 15885 89
imp 15886 89
imp 6643 15887
imp 15888 89
imp 15889 89
imp 278 15890
imp 15891 89
imp 15892 89
imp 262 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
+ 127 127
= 288 1
* 142 246
= 15910 1
* 127 6721
* 142 6721
= 15913 1
+ 3014 3014
* 142 51
+ 15916 15916
= 15917 1
+ 127 3014
+ 142 15916
= 15920 143
spec 53 127 3652
refl 15919
law 15923
subst 15921 3014 127 15922 15924
+ 1 15916
= 15917 15926
refl 15915
law 15928
subst 15927 3014 127 15922 15929
subst 15918 15919 15908 15925 15930
* 142 263
+ 15916 537
= 15932 15933
* 279 8
+ 1552 1555
= 15935 15936
all 15937
spec 74 127 3652
spec 15938 51 15939
spec 15934 51 15940
subst 15914 15915 15908 15931 15941
= 15910 537
refl 10099
law 15944
subst 15943 246 6721 6772 15945
subst 15911 15912 15908 15942 15946
subst 15909 10099 15908 15947 3652
subst 15907 314 15908 15948 3652
mp 15295 15859 15949
mp 15018 15230 15950
mp 14984 14995 15951
mp 14373 14976 15952
mp 14128 14364 15953
subst 14079 14080 14081 14118 15954
subst 13968 13969 13970 14070 15955
mp 13918 13959 15956
mp 13907 3652 15957
intro 15958
gen 15959
mp 13882 3652 15960
intro 15961
dne 15962
mp 13899 3652 15963
intro 15964
gen 15965
mp 13885 13890 15966
intro 15967
dne 15968
intro 15969
mp 13570 3652 3652
intro 15971
intro 15972
mp 13572 3652 15973
intro 15974
dne 15975
mp 13570 15970 15976
intro 15977
mp 13551 3652 3652
intro 15979
intro 15980
mp 13572 3652 15981
intro 15982
dne 15983
mp 13551 15978 15984
intro 15985
mp 13573 15986 3652
mp 13880 3652 15987
intro 15988
gen 15989
mp 13575 13871 15990
intro 15991
dne 15992
intro 15993
mp 13410 3652 3652
intro 15995
intro 15996
mp 13412 3652 15997
intro 15998
dne 15999
mp 13410 15994 16000
intro 16001
mp 13409 3652 3652
intro 16003
intro 16004
mp 13412 3652 16005
intro 16006
dne 16007
mp 13409 16002 16008
intro 16009
mp 13413 16010 3652
mp 13521 3652 16011
intro 16012
gen 16013
mp 13415 13513 16014
intro 16015
dne 16016
intro 16017
intro 16018
intro 16019
gen 16020
gen 16021
gen 16022
gen 16023
intro 16024
gen 16025
mp 12168 13385 16026
intro 16027
intro 16028
intro 16029
intro 16030
gen 16031
gen 16032
gen 16033
mp 3605 12088 16034
intro 16035
imp 1320 3202
all 16037
all 16038
all 16039
all 16040
all 16041
= 1228 1331
imp 16043 89
all 16044
imp 16045 89
+ 1336 288
= 142 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 16046 16052
imp 16053 89
imp 16054 13595
imp 16055 89
imp 16056 89
imp 16042 16057
imp 16058 89
imp 16059 89
imp 278 16060
imp 16061 89
imp 16062 89
imp 262 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
all 16075
imp 16076 89
+ 3229 1316
= 281 16078
imp 16079 89
all 16080
imp 16081 89
imp 16082 3202
all 16083
all 16084
all 16085
all 16086
all 16087
+ 1393 1229
s 16089
* 16090 127
s 16091
= 1328 16092
imp 16093 89
all 16094
imp 16095 89
* 1 16092
+ 16097 307
= 142 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16096 16103
imp 16104 89
* 16090 5
s 16106
= 281 16107
imp 16108 89
all 16109
imp 16110 89
* 1 16107
+ 16112 279
= 17 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16111 16118
imp 16119 89
imp 16120 89
imp 16105 16121
imp 16122 89
imp 16123 89
imp 16088 16124
imp 16125 89
imp 16126 89
imp 278 16127
imp 16128 89
imp 16129 89
imp 262 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16144 3325
imp 16077 16145
all 16146
all 16147
all 16148
all 16149
imp 3331 16150
all 16151
imp 12913 13196
imp 16153 89
imp 16154 89
imp 278 16155
imp 16156 89
imp 16157 89
imp 262 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
+ 1190 0
= 281 16173
imp 16174 89
all 16175
imp 16176 89
imp 16177 3523
all 16178
all 16179
all 16180
all 16181
all 16182
s 7695
* 16184 127
s 16185
= 1328 16186
imp 16187 89
all 16188
imp 16189 89
* 1 16186
+ 16191 307
= 142 16192
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
imp 16190 16197
imp 16198 89
* 16184 5
s 16200
= 281 16201
imp 16202 89
all 16203
imp 16204 89
* 1 16201
+ 16206 279
= 17 16207
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 16205 16212
imp 16213 89
imp 16214 89
imp 16199 16215
imp 16216 89
imp 16217 89
imp 16183 16218
imp 16219 89
imp 16220 89
imp 278 16221
imp 16222 89
imp 16223 89
imp 262 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
+ 15620 3581
+ 127 1937
= 16239 16240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
+ 15629 3581
= 16248 12320
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
imp 16247 16256
imp 16257 89
imp 16238 16258
imp 16172 16259
all 16260
all 16261
all 16262
all 16263
ind 3331
* 288 307
* 314 17
* 368 16267
+ 16266 16268
+ 16269 3301
= 16270 11702
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
* 288 17
+ 16278 8405
+ 16279 3301
= 16280 3303
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 16277 16288
imp 16289 89
= 127 51
imp 16291 1772
= 4402 249
imp 16293 89
all 16294
imp 16295 89
+ 254 295
= 142 16297
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 16296 16302
imp 16303 89
imp 16304 2332
imp 16305 89
imp 16306 89
imp 13006 16307
imp 16308 89
imp 16309 89
imp 278 16310
imp 16311 89
imp 16312 89
imp 262 16313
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
imp 16324 89
all 16325
imp 16326 89
= 142 51
imp 16328 207
imp 16329 89
imp 16327 16330
imp 13085 2335
imp 16332 89
imp 16333 89
imp 278 16334
imp 16335 89
imp 16336 89
imp 262 16337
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
imp 16348 89
all 16349
imp 16350 89
imp 16351 2358
all 16352
spec 2361 314 3652
spec 16353 127 16354
spec 16331 17 16355
mp 16172 16356 3652
mp 482 3652 3652
intro 16358
intro 16359
mp 16292 16357 16360
intro 16361
dne 16362
refl 17
law 16364
subst 483 17 0 16363 16365
* 368 4935
+ 16278 16367
+ 16368 3301
= 16369 11702
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
+ 4970 16267
+ 16377 3301
= 16378 3303
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16376 16386
imp 16387 89
= 1 142
mp 16291 3652 3652
intro 16390
intro 16391
mp 16292 16357 16392
intro 16393
dne 16394
refl 127
law 16396
subst 16389 127 51 16395 16397
* 288 51
+ 16399 16367
+ 16400 3301
= 16401 11702
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
+ 4970 7471
+ 16409 3301
= 16410 3315
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16408 16418
imp 16419 89
= 279 5
= 142 1
imp 16422 89
imp 16421 16423
imp 8111 3523
all 16425
all 16426
all 16427
all 16428
all 16429
imp 16430 10811
imp 16431 89
imp 16432 89
imp 278 16433
imp 16434 89
imp 16435 89
imp 262 16436
imp 16437 89
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
all 16448
imp 16449 89
= 7773 8119
imp 16451 89
all 16452
imp 16453 89
+ 8124 355
= 142 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16454 16460
imp 16461 89
= 4402 8134
imp 16463 89
all 16464
imp 16465 89
+ 8139 295
= 17 16467
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 16466 16472
imp 16473 89
imp 16474 89
imp 16462 16475
imp 16476 89
imp 16477 89
imp 16430 16478
imp 16479 89
imp 16480 89
imp 278 16481
imp 16482 89
imp 16483 89
imp 262 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 8267 3202
all 16499
all 16500
all 16501
all 16502
all 16503
= 5062 8275
imp 16505 89
all 16506
imp 16507 89
+ 8280 371
= 142 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
= 7773 8290
imp 16517 89
all 16518
imp 16519 89
+ 8295 355
= 17 16521
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 16520 16526
imp 16527 89
imp 16528 89
imp 16516 16529
imp 16530 89
imp 16531 89
imp 16504 16532
imp 16533 89
imp 16534 89
imp 278 16535
imp 16536 89
imp 16537 89
imp 262 16538
imp 16539 89
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
= 1246 8275
imp 16553 89
all 16554
imp 16555 89
+ 8280 314
= 142 16557
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 16556 16562
imp 16563 89
imp 16564 9045
imp 16565 89
imp 16566 89
imp 16504 16567
imp 16568 89
imp 16569 89
imp 278 16570
imp 16571 89
imp 16572 89
imp 262 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
= 307 17
= 279 1
imp 16589 89
imp 16588 16590
imp 16591 89
imp 16587 16592
imp 16552 16593
imp 8425 4047
all 16595
all 16596
all 16597
all 16598
all 16599
= 5129 8433
imp 16601 89
all 16602
imp 16603 89
+ 8438 1393
= 142 16605
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
imp 16604 16610
imp 16611 89
= 5062 8448
imp 16613 89
all 16614
imp 16615 89
+ 8453 371
= 17 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16616 16622
imp 16623 89
imp 16624 89
imp 16612 16625
imp 16626 89
imp 16627 89
imp 16600 16628
imp 16629 89
imp 16630 89
imp 278 16631
imp 16632 89
imp 16633 89
imp 262 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
= 1328 8433
imp 16649 89
all 16650
imp 16651 89
+ 8438 307
= 142 16653
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 16652 16658
imp 16659 89
= 281 8448
imp 16661 89
all 16662
imp 16663 89
+ 8453 279
= 17 16665
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
imp 16664 16670
imp 16671 89
imp 16672 89
imp 16660 16673
imp 16674 89
imp 16675 89
imp 16600 16676
imp 16677 89
imp 16678 89
imp 278 16679
imp 16680 89
imp 16681 89
imp 262 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
= 314 5
= 307 1
imp 16698 89
imp 16697 16699
imp 16700 89
imp 16696 16701
imp 16648 16702
all 16703
imp 8582 4156
all 16705
all 16706
all 16707
all 16708
all 16709
= 5333 8590
imp 16711 89
all 16712
imp 16713 89
+ 8595 1398
= 142 16715
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
imp 16714 16720
imp 16721 89
imp 16722 8619
imp 16723 89
imp 16724 89
imp 16710 16725
imp 16726 89
imp 16727 89
imp 278 16728
imp 16729 89
imp 16730 89
imp 262 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
= 1328 8590
imp 16746 89
all 16747
imp 16748 89
+ 8595 307
= 142 16750
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16749 16755
imp 16756 89
= 281 8605
imp 16758 89
all 16759
imp 16760 89
+ 8610 279
= 17 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 16761 16767
imp 16768 89
imp 16769 89
imp 16757 16770
imp 16771 89
imp 16772 89
imp 16710 16773
imp 16774 89
imp 16775 89
imp 278 16776
imp 16777 89
imp 16778 89
imp 262 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
= 288 5
imp 16794 635
imp 16795 89
imp 16793 16796
imp 16745 16797
all 16798
all 16799
= 281 4017
imp 16801 89
all 16802
imp 16803 89
imp 16804 4500
all 16805
all 16806
all 16807
all 16808
all 16809
* 14766 127
s 16811
= 1228 16812
imp 16813 89
all 16814
imp 16815 89
* 1 16812
+ 16817 288
= 142 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16816 16823
imp 16824 89
= 1246 14768
imp 16826 89
all 16827
imp 16828 89
+ 14773 314
= 17 16830
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16829 16835
imp 16836 89
imp 16837 89
imp 16825 16838
imp 16839 89
imp 16840 89
imp 16810 16841
imp 16842 89
imp 16843 89
imp 278 16844
imp 16845 89
imp 16846 89
imp 262 16847
imp 16848 89
imp 16849 89
all 16850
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
= 1328 16812
imp 16862 89
all 16863
imp 16864 89
+ 16817 307
= 142 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16865 16871
imp 16872 89
= 281 14768
imp 16874 89
all 16875
imp 16876 89
+ 14773 279
= 17 16878
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 16877 16883
imp 16884 89
imp 16885 89
imp 16873 16886
imp 16887 89
imp 16888 89
imp 16810 16889
imp 16890 89
imp 16891 89
imp 278 16892
imp 16893 89
imp 16894 89
imp 262 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 16909 637
imp 16861 16910
all 16911
all 16912
all 16913
imp 14550 1265
imp 16915 89
imp 16916 89
imp 278 16917
imp 16918 89
imp 16919 89
imp 262 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 14550 2190
imp 16935 89
imp 16936 89
imp 278 16937
imp 16938 89
imp 16939 89
imp 262 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
all 16952
imp 16953 89
imp 16954 637
imp 16934 16955
all 16956
all 16957
all 16958
all 16959
spec 2449 314 3652
spec 16960 307 16961
spec 16914 279 16962
spec 16800 142 16963
spec 16704 5 16964
spec 16594 1 16965
mp 16498 16966 3652
imp 6637 3202
all 16968
all 16969
all 16970
all 16971
all 16972
imp 16973 6674
imp 16974 89
imp 16975 89
imp 278 16976
imp 16977 89
imp 16978 89
imp 262 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
subst 16993 7643 307 7649 3652
mp 16450 16967 16994
mp 16422 3652 3652
intro 16996
intro 16997
mp 16424 16995 16998
intro 16999
dne 17000
= 16401 3315
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
all 17006
imp 17007 89
+ 314 2651
= 16410 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
imp 17008 17017
imp 17018 89
mp 16421 3652 3652
intro 17020
intro 17021
mp 16424 16995 17022
intro 17023
dne 17024
+ 16399 3016
+ 17026 3301
+ 288 2651
= 17027 17028
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
+ 4970 3027
+ 17036 3301
= 17037 3315
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17035 17045
imp 17046 89
+ 3017 372
= 17048 375
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
+ 3028 372
= 17056 386
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
imp 17055 17064
imp 17065 89
all 17066
spec 3041 314 3652
spec 17067 279 17068
spec 17047 142 17069
subst 17019 279 5 17025 17070
subst 16420 142 1 17001 17071
subst 16388 51 127 16398 17072
subst 16290 0 17 16366 17073
intro 17074
intro 17075
gen 17076
gen 17077
gen 17078
gen 17079
mp 16264 16265 17080
= 1328 371
imp 17082 89
all 17083
imp 17084 89
= 281 371
imp 17086 89
all 17087
imp 17088 89
imp 17089 89
imp 17085 17090
imp 17091 89
+ 2220 3047
= 17093 3077
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
all 17098
imp 17099 89
+ 2231 3047
= 17101 3088
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
imp 17100 17109
imp 17110 89
imp 17111 89
imp 17092 17112
imp 17113 89
imp 17114 89
imp 10831 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
all 17121
= 281 14766
imp 17123 89
all 17124
imp 17125 89
imp 17126 4047
all 17127
all 17128
all 17129
all 17130
all 17131
* 13620 127
s 17133
= 4402 17134
imp 17135 89
all 17136
imp 17137 89
* 1 17134
+ 17139 295
= 142 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17138 17145
imp 17146 89
= 281 13622
imp 17148 89
all 17149
imp 17150 89
+ 13627 279
= 17 17152
imp 17153 89
all 17154
imp 17155 89
imp 17156 89
imp 17151 17157
imp 17158 89
imp 17159 89
imp 17147 17160
imp 17161 89
imp 17162 89
imp 17132 17163
imp 17164 89
imp 17165 89
imp 278 17166
imp 17167 89
imp 17168 89
imp 262 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
= 1246 1393
imp 17184 89
all 17185
imp 17186 89
imp 10564 89
imp 17187 17188
imp 17189 89
+ 2220 2272
= 17191 7500
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
+ 2231 2272
+ 142 2274
= 17199 17200
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 17198 17208
imp 17209 89
imp 17210 89
imp 17190 17211
imp 17212 89
imp 17213 89
imp 9068 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17183 17222
= 281 14892
imp 17224 89
all 17225
imp 17226 89
imp 17227 4156
all 17228
all 17229
all 17230
all 17231
all 17232
s 5061
* 17234 127
s 17235
= 1328 17236
imp 17237 89
all 17238
imp 17239 89
* 1 17236
+ 17241 307
= 142 17242
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
imp 17240 17247
imp 17248 89
* 17234 5
s 17250
= 281 17251
imp 17252 89
all 17253
imp 17254 89
* 1 17251
+ 17256 279
= 17 17257
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
imp 17255 17262
imp 17263 89
imp 17264 89
imp 17249 17265
imp 17266 89
imp 17267 89
imp 17233 17268
imp 17269 89
imp 17270 89
imp 278 17271
imp 17272 89
imp 17273 89
imp 262 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 8431 16676
imp 17289 89
imp 17290 89
imp 278 17291
imp 17292 89
imp 17293 89
imp 262 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
= 287 1398
imp 17309 89
all 17310
imp 17311 89
imp 6973 89
imp 17312 17313
imp 17314 89
+ 2220 1410
+ 279 1412
= 17316 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
+ 2231 1410
= 17325 5255
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17324 17333
imp 17334 89
imp 17335 89
imp 17315 17336
imp 17337 89
imp 17338 89
imp 17308 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 17288 17347
all 17348
imp 2101 4500
all 17350
all 17351
all 17352
all 17353
all 17354
imp 17355 2142
imp 17356 89
imp 17357 89
imp 278 17358
imp 17359 89
imp 17360 89
imp 262 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 1177 5325
all 17376
all 17377
all 17378
all 17379
all 17380
imp 17381 2190
imp 17382 89
imp 17383 89
imp 278 17384
imp 17385 89
imp 17386 89
imp 262 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
= 287 1173
imp 17402 89
all 17403
imp 17404 89
imp 10863 89
imp 17405 17406
imp 17407 89
+ 2220 4857
+ 279 4859
= 17409 17410
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
+ 2231 4857
+ 142 4859
= 17418 17419
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
imp 17417 17427
imp 17428 89
imp 17429 89
imp 17408 17430
imp 17431 89
imp 17432 89
imp 17401 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 17375 17441
all 17442
all 17443
spec 2259 288 3652
spec 17444 142 17445
spec 17349 127 17446
spec 17223 17 17447
mp 16077 17448 3652
* 295 307
* 368 3297
+ 17450 17451
+ 17452 372
= 17453 11796
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
+ 8710 16266
+ 17461 372
= 17462 375
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
imp 17460 17470
imp 17471 89
* 368 17450
+ 3133 17473
+ 17474 3047
= 17475 3050
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
* 295 314
+ 3121 17483
+ 17484 3047
= 17485 3062
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 17482 17493
imp 17494 89
+ 4126 3160
= 281 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 4608
all 17501
all 17502
all 17503
all 17504
all 17505
+ 1190 1398
s 17507
* 17508 127
s 17509
= 1328 17510
imp 17511 89
all 17512
imp 17513 89
* 1 17510
+ 17515 307
= 142 17516
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
imp 17514 17521
imp 17522 89
* 17508 5
s 17524
= 281 17525
imp 17526 89
all 17527
imp 17528 89
* 1 17525
+ 17530 279
= 17 17531
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 17529 17536
imp 17537 89
imp 17538 89
imp 17523 17539
imp 17540 89
imp 17541 89
imp 17506 17542
imp 17543 89
imp 17544 89
imp 278 17545
imp 17546 89
imp 17547 89
imp 262 17548
imp 17549 89
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
= 1328 1398
imp 17563 89
all 17564
imp 17565 89
imp 3482 89
imp 17566 17567
imp 17568 89
+ 314 1412
= 17316 17570
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
+ 307 1412
= 17325 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
imp 17577 17586
imp 17587 89
imp 17588 89
imp 17569 17589
imp 17590 89
imp 17591 89
imp 17562 17592
imp 17593 89
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
+ 3172 1190
s 17600
= 281 17601
imp 17602 89
all 17603
imp 17604 89
imp 17605 4156
all 17606
all 17607
all 17608
all 17609
all 17610
+ 1173 371
s 17612
s 17613
* 17614 127
s 17615
= 1228 17616
imp 17617 89
all 17618
imp 17619 89
* 1 17616
+ 17621 288
= 142 17622
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17620 17627
imp 17628 89
* 17614 5
s 17630
= 1246 17631
imp 17632 89
all 17633
imp 17634 89
* 1 17631
+ 17636 314
= 17 17637
imp 17638 89
all 17639
imp 17640 89
imp 17641 89
imp 17635 17642
imp 17643 89
imp 17644 89
imp 17629 17645
imp 17646 89
imp 17647 89
imp 17611 17648
imp 17649 89
imp 17650 89
imp 278 17651
imp 17652 89
imp 17653 89
imp 262 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
+ 4017 3229
s 17669
= 281 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 4500
all 17675
all 17676
all 17677
all 17678
all 17679
+ 1178 1393
s 17681
s 17682
* 17683 127
s 17684
= 4402 17685
imp 17686 89
all 17687
imp 17688 89
* 1 17685
+ 17690 295
= 142 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17689 17696
imp 17697 89
* 17683 5
s 17699
= 281 17700
imp 17701 89
all 17702
imp 17703 89
* 1 17700
+ 17705 279
= 17 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17704 17711
imp 17712 89
imp 17713 89
imp 17698 17714
imp 17715 89
imp 17716 89
imp 17680 17717
imp 17718 89
imp 17719 89
imp 278 17720
imp 17721 89
imp 17722 89
imp 262 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
+ 4470 3172
= 281 17738
imp 17739 89
all 17740
imp 17741 89
imp 17742 5325
all 17743
all 17744
all 17745
all 17746
all 17747
s 3230
* 17749 127
s 17750
= 1328 17751
imp 17752 89
all 17753
imp 17754 89
* 1 17751
+ 17756 307
= 142 17757
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
imp 17755 17762
imp 17763 89
* 17749 5
s 17765
= 281 17766
imp 17767 89
all 17768
imp 17769 89
* 1 17766
+ 17771 279
= 17 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 17770 17777
imp 17778 89
imp 17779 89
imp 17764 17780
imp 17781 89
imp 17782 89
imp 17748 17783
imp 17784 89
imp 17785 89
imp 278 17786
imp 17787 89
imp 17788 89
imp 262 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
= 1246 1173
imp 17804 89
all 17805
imp 17806 89
imp 17807 17406
imp 17808 89
+ 288 4859
= 17409 17810
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 17427
imp 17818 89
imp 17819 89
imp 17809 17820
imp 17821 89
imp 17822 89
imp 17803 17823
imp 17824 89
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17737 17831
s 17496
= 281 17833
imp 17834 89
all 17835
imp 17836 89
imp 17837 4608
all 17838
all 17839
all 17840
all 17841
all 17842
s 17508
* 17844 127
s 17845
= 1328 17846
imp 17847 89
all 17848
imp 17849 89
* 1 17846
+ 17851 307
= 142 17852
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 17850 17857
imp 17858 89
* 17844 5
s 17860
= 281 17861
imp 17862 89
all 17863
imp 17864 89
* 1 17861
+ 17866 279
= 17 17867
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 17865 17872
imp 17873 89
imp 17874 89
imp 17859 17875
imp 17876 89
imp 17877 89
imp 17843 17878
imp 17879 89
imp 17880 89
imp 278 17881
imp 17882 89
imp 17883 89
imp 262 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
+ 4578 4017
= 281 17899
imp 17900 89
all 17901
imp 17902 89
imp 17903 5529
all 17904
all 17905
all 17906
all 17907
all 17908
+ 3160 1178
s 17910
* 17911 127
s 17912
= 1328 17913
imp 17914 89
all 17915
imp 17916 89
* 1 17913
+ 17918 307
= 142 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17917 17924
imp 17925 89
* 17911 5
s 17927
= 281 17928
imp 17929 89
all 17930
imp 17931 89
* 1 17928
+ 17933 279
= 17 17934
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 17932 17939
imp 17940 89
imp 17941 89
imp 17926 17942
imp 17943 89
imp 17944 89
imp 17909 17945
imp 17946 89
imp 17947 89
imp 278 17948
imp 17949 89
imp 17950 89
imp 262 17951
imp 17952 89
imp 17953 89
all 17954
imp 17955 89
imp 17956 89
all 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
all 17963
imp 17964 89
= 287 1178
imp 17966 89
all 17967
imp 17968 89
imp 10981 89
imp 17969 17970
imp 17971 89
+ 2220 1191
+ 279 1193
= 17973 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
+ 2231 1191
= 17982 7563
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
imp 17981 17990
imp 17991 89
imp 17992 89
imp 17972 17993
imp 17994 89
imp 17995 89
imp 17965 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 17898 18004
all 18005
imp 2101 5325
all 18007
all 18008
all 18009
all 18010
all 18011
imp 18012 2142
imp 18013 89
imp 18014 89
imp 278 18015
imp 18016 89
imp 18017 89
imp 262 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
imp 8903 2190
imp 18033 89
imp 18034 89
imp 278 18035
imp 18036 89
imp 18037 89
imp 262 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
= 287 1190
imp 18053 89
all 18054
imp 18055 89
imp 11114 89
imp 18056 18057
imp 18058 89
+ 2220 3704
+ 279 3706
= 18060 18061
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
+ 2231 3704
= 18069 7586
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18068 18077
imp 18078 89
imp 18079 89
imp 18059 18080
imp 18081 89
imp 18082 89
imp 18052 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
all 18089
imp 18090 89
imp 18032 18091
all 18092
all 18093
+ 295 307
spec 2259 355 3652
spec 18094 18095 18096
spec 18006 127 18097
spec 17832 17 18098
imp 6637 4500
all 18100
all 18101
all 18102
all 18103
all 18104
= 4402 6645
imp 18106 89
all 18107
imp 18108 89
+ 6650 295
= 142 18110
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 18109 18115
imp 18116 89
= 1228 2583
imp 18118 89
all 18119
imp 18120 89
+ 2588 288
= 17 18122
imp 18123 89
all 18124
imp 18125 89
imp 18126 89
imp 18121 18127
imp 18128 89
imp 18129 89
imp 18117 18130
imp 18131 89
imp 18132 89
imp 18105 18133
imp 18134 89
imp 18135 89
imp 278 18136
imp 18137 89
imp 18138 89
imp 262 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
+ 295 1327
s 18095
+ 355 1245
= 18156 1
+ 307 295
+ 51 18158
+ 355 314
s 18160
= 1 18161
= 18161 1
+ 18158 51
+ 314 355
+ 18165 51
= 18166 1
+ 307 7517
spec 14104 295 14110
+ 295 51
+ 307 18170
+ 355 51
+ 314 18172
= 18173 7635
+ 1 355
= 9966 18175
spec 15 295 3652
spec 18176 51 18177
refl 18171
law 18179
subst 18174 18170 7517 18178 18180
+ 18165 1
+ 314 9966
= 18182 18183
+ 288 5
+ 18185 1
= 18186 14105
all 18187
spec 23 307 3652
spec 18188 295 18189
spec 18184 51 18190
subst 18167 18171 18168 18181 18191
subst 18167 18168 18159 18169 18192
s 18158
= 1 18166
+ 18158 0
s 18196
+ 18165 0
s 18198
= 18199 208
add0 18158
law 18201
refl 18197
law 18203
subst 18200 18196 18158 18202 18204
addS 18158 0
law 18206
subst 18167 18197 18194 18205 18207
refl 18164
law 18209
subst 18195 18164 18194 18208 18210
= 18161 208
spec 18176 307 18177
refl 18155
law 18214
subst 18212 18095 18158 18213 18215
subst 18163 18194 18164 18211 18216
subst 18163 18164 18159 18193 18217
subst 18162 18155 18159 18218 18215
+ 295 7464
+ 355 7466
= 18221 1
+ 51 18095
+ 51 18160
= 18224 263
refl 18223
law 18226
subst 18225 18095 18158 18213 18227
+ 355 263
+ 51 9966
= 18229 18230
+ 371 8
+ 5 14209
= 18232 18233
all 18234
spec 34 295 3652
spec 18235 51 18236
spec 18231 307 18237
subst 18222 18223 18159 18228 18238
= 18156 9966
refl 18154
law 18241
subst 18240 1327 7464 7659 18242
subst 18157 18220 18159 18239 18243
subst 18157 18159 18155 18219 18244
subst 18153 18154 18155 18245 3652
mp 17668 18099 18246
* 368 3133
+ 3058 18248
+ 18249 2272
= 18250 15008
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
+ 3120 3044
+ 18258 2272
+ 279 2274
= 18259 18260
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
imp 18257 18268
imp 18269 89
* 1393 295
* 368 3058
+ 18271 18272
+ 18273 1410
= 18274 17570
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
* 1393 288
+ 18282 3043
+ 18283 1410
= 18284 17578
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18281 18292
imp 18293 89
= 1411 7509
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
= 1421 15031
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
imp 18301 18309
imp 18310 89
* 368 5671
+ 5865 18312
+ 18313 1410
= 18314 1413
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
+ 5875 8991
+ 18322 1410
= 18323 1422
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
imp 18321 18331
imp 18332 89
* 1398 307
* 368 5865
+ 18334 18335
+ 18336 4857
= 18337 17419
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
* 1393 307
+ 6030 18345
+ 18346 4857
= 18347 4910
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
imp 18344 18355
imp 18356 89
* 368 279
+ 2399 18358
+ 18359 4857
= 18360 7540
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
+ 307 367
+ 18368 4857
+ 295 4859
= 18369 18370
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
imp 18367 18378
imp 18379 89
* 368 127
+ 383 18381
+ 18382 4857
= 18383 17810
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
+ 142 2218
+ 18391 4857
= 18392 4860
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
imp 18390 18400
imp 18401 89
* 1398 355
* 368 18271
+ 18403 18404
+ 18405 4857
= 18406 17810
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
* 1398 295
* 1393 355
+ 18414 18415
+ 18416 4857
= 18417 4860
imp 18418 89
all 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18413 18425
imp 18426 89
imp 18402 18427
imp 18380 18428
imp 18357 18429
* 1173 314
* 368 18334
+ 18431 18432
+ 18433 1191
= 18434 17974
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
* 1173 307
* 1398 314
+ 18442 18443
+ 18444 1191
= 18445 7563
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
imp 18441 18453
imp 18454 89
+ 2387 1191
+ 371 1193
= 18456 18457
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
+ 2400 1191
+ 355 1193
= 18465 18466
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
imp 18464 18474
imp 18475 89
* 1173 371
* 368 18403
+ 18477 18478
+ 18479 1191
= 18480 1194
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
* 1173 355
* 1398 371
+ 18488 18489
+ 18490 1191
= 18491 1203
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
imp 18487 18499
imp 18500 89
imp 1213 18501
imp 18476 18502
imp 18455 18503
all 18504
* 1178 288
* 368 18431
+ 18506 18507
+ 18508 3704
+ 307 3706
= 18509 18510
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
* 1178 314
* 1173 288
+ 18518 18519
+ 18520 3704
= 18521 7586
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
imp 18517 18529
imp 18530 89
* 368 314
+ 3085 18532
+ 18533 3704
+ 1393 3706
= 18534 18535
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
all 18540
imp 18541 89
+ 288 2385
+ 18543 3704
+ 371 3706
= 18544 18545
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
imp 18542 18553
imp 18554 89
+ 2399 369
+ 18556 3704
= 18557 3707
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
+ 307 383
+ 18565 3704
= 18566 3716
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 18564 18574
imp 18575 89
* 1178 1393
* 368 18477
+ 18577 18578
+ 18579 3704
= 18580 3707
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
* 1178 371
* 1173 1393
+ 18588 18589
+ 18590 3704
= 18591 3716
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18587 18599
imp 18600 89
imp 18576 18601
imp 18555 18602
imp 18531 18603
all 18604
all 18605
* 1190 295
* 368 18506
+ 18607 18608
+ 18609 3494
+ 279 3496
= 18610 18611
imp 18612 89
all 18613
imp 18614 89
imp 18615 89
all 18616
imp 18617 89
* 1190 288
* 1178 295
+ 18619 18620
+ 18621 3494
+ 142 3496
= 18622 18623
imp 18624 89
all 18625
imp 18626 89
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
imp 18618 18631
imp 18632 89
+ 3075 3494
+ 1398 3496
= 18634 18635
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
+ 3086 3494
+ 1393 3496
= 18643 18644
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
imp 18642 18652
imp 18653 89
* 1190 1398
* 368 18577
+ 18655 18656
+ 18657 3494
= 18658 3497
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
* 1190 1393
* 1178 1398
+ 18666 18667
+ 18668 3494
= 18669 3506
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
imp 18665 18677
imp 18678 89
imp 3516 18679
imp 18654 18680
imp 18633 18681
all 18682
all 18683
all 18684
* 3229 355
* 368 18607
+ 18686 18687
+ 18688 3173
+ 279 3175
= 18689 18690
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
* 3229 295
* 1190 355
+ 18698 18699
+ 18700 3173
+ 142 3175
= 18701 18702
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
imp 18697 18710
imp 18711 89
* 368 295
+ 4054 18713
+ 18714 3173
+ 1173 3175
= 18715 18716
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
all 18721
imp 18722 89
+ 355 3073
+ 18724 3173
+ 307 3175
= 18725 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
imp 18723 18734
imp 18735 89
* 3229 1173
* 1190 307
* 368 18738
+ 18737 18739
+ 18740 3173
= 18741 3176
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
* 3229 307
* 1190 1173
+ 18749 18750
+ 18751 3173
= 18752 3185
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
imp 18748 18760
imp 18761 89
imp 3195 18762
imp 18736 18763
imp 18712 18764
all 18765
all 18766
all 18767
all 18768
* 3160 371
* 368 18686
+ 18770 18771
+ 18772 4018
+ 279 4020
= 18773 18774
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
* 3160 355
* 3229 371
+ 18782 18783
+ 18784 4018
+ 142 4020
= 18785 18786
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 18781 18794
imp 18795 89
* 368 355
+ 7774 18797
+ 18798 4018
+ 314 4020
= 18799 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
+ 371 4054
+ 18808 4018
+ 307 4020
= 18809 18810
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
imp 18807 18818
imp 18819 89
* 3160 314
* 368 18749
+ 18821 18822
+ 18823 4018
= 18824 4021
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
* 3160 307
* 3229 314
+ 18832 18833
+ 18834 4018
= 18835 4030
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18831 18843
imp 18844 89
imp 4040 18845
imp 18820 18846
imp 18796 18847
all 18848
all 18849
all 18850
all 18851
all 18852
* 3172 1393
* 3160 288
* 368 18855
+ 18854 18856
+ 18857 4127
+ 279 4129
= 18858 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
* 3172 288
* 3160 1393
+ 18867 18868
+ 18869 4127
+ 142 4129
= 18870 18871
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
imp 18866 18879
imp 18880 89
+ 3796 3074
+ 18882 4127
+ 314 4129
= 18883 18884
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
+ 1393 3085
+ 18892 4127
+ 307 4129
= 18893 18894
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
imp 18891 18902
imp 18903 89
* 3172 314
* 368 18832
+ 18905 18906
+ 18907 4127
= 18908 4130
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
all 18913
imp 18914 89
* 3172 307
+ 18916 18821
+ 18917 4127
= 18918 4139
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 18915 18926
imp 18927 89
imp 4149 18928
imp 18904 18929
imp 18881 18930
all 18931
all 18932
all 18933
all 18934
all 18935
all 18936
* 4017 295
* 368 18867
+ 18938 18939
+ 18940 4471
+ 279 4473
= 18941 18942
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
* 4017 288
* 3172 295
+ 18950 18951
+ 18952 4471
+ 142 4473
= 18953 18954
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
imp 18949 18962
imp 18963 89
+ 3075 4471
+ 314 4473
= 18965 18966
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
+ 3086 4471
+ 307 4473
= 18974 18975
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
imp 18973 18983
imp 18984 89
* 4017 314
* 368 18916
+ 18986 18987
+ 18988 4471
= 18989 4474
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
* 4017 307
+ 18997 18905
+ 18998 4471
= 18999 4483
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
imp 18996 19007
imp 19008 89
imp 4493 19009
imp 18985 19010
imp 18964 19011
all 19012
all 19013
all 19014
all 19015
all 19016
all 19017
all 19018
* 4126 295
+ 19020 3045
+ 19021 4579
+ 279 4581
= 19022 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
* 4126 288
+ 19031 3059
+ 19032 4579
+ 142 4581
= 19033 19034
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
imp 19030 19042
imp 19043 89
+ 3075 4579
+ 314 4581
= 19045 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
all 19051
imp 19052 89
+ 3086 4579
+ 307 4581
= 19054 19055
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 19053 19063
imp 19064 89
* 4126 314
+ 19066 3122
+ 19067 4579
= 19068 4582
imp 19069 89
all 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
* 4126 307
+ 19076 3133
+ 19077 4579
= 19078 4591
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 19075 19086
imp 19087 89
imp 4601 19088
imp 19065 19089
imp 19044 19090
all 19091
all 19092
all 19093
all 19094
all 19095
all 19096
all 19097
all 19098
+ 3046 5296
+ 279 5298
= 19100 19101
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
+ 3060 5296
+ 142 5298
= 19109 19110
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 19108 19118
imp 19119 89
+ 3075 5296
+ 314 5298
= 19121 19122
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
+ 3086 5296
+ 307 5298
= 19130 19131
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
imp 19129 19139
imp 19140 89
+ 3123 5296
= 19142 5299
imp 19143 89
all 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
+ 3134 5296
= 19150 5308
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 19157 89
imp 19149 19158
imp 19159 89
imp 5318 19160
imp 19141 19161
imp 19120 19162
all 19163
all 19164
all 19165
all 19166
all 19167
all 19168
all 19169
all 19170
all 19171
spec 3158 1393 3652
spec 19172 355 19173
spec 19099 295 19174
spec 19019 127 19175
spec 18937 17 19176
spec 18853 314 19177
spec 18769 307 19178
spec 18685 5 19179
spec 18606 1 19180
spec 18505 279 19181
spec 18430 142 19182
= 1228 8433
imp 19184 89
all 19185
imp 19186 89
+ 8438 288
= 142 19188
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
imp 19187 19193
imp 19194 89
imp 19195 8462
imp 19196 89
imp 19197 89
imp 8431 19198
imp 19199 89
imp 19200 89
imp 278 19201
imp 19202 89
imp 19203 89
imp 262 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
all 19216
imp 19217 89
= 4402 8590
imp 19219 89
all 19220
imp 19221 89
+ 8595 295
= 142 19223
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
imp 19222 19228
imp 19229 89
imp 19230 14637
imp 19231 89
imp 19232 89
imp 8588 19233
imp 19234 89
imp 19235 89
imp 278 19236
imp 19237 89
imp 19238 89
imp 262 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
= 1246 17751
imp 19254 89
all 19255
imp 19256 89
+ 17756 314
= 142 19258
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
imp 19257 19263
imp 19264 89
imp 19265 17780
imp 19266 89
imp 19267 89
imp 17748 19268
imp 19269 89
imp 19270 89
imp 278 19271
imp 19272 89
imp 19273 89
imp 262 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
= 18347 4860
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
imp 18344 19296
imp 19297 89
imp 19288 19298
imp 19253 19299
imp 16804 5529
all 19301
all 19302
all 19303
all 19304
all 19305
= 7773 16812
imp 19307 89
all 19308
imp 19309 89
+ 16817 355
= 142 19311
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19310 19316
imp 19317 89
= 4402 14768
imp 19319 89
all 19320
imp 19321 89
+ 14773 295
= 17 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 19322 19328
imp 19329 89
imp 19330 89
imp 19318 19331
imp 19332 89
imp 19333 89
imp 19306 19334
imp 19335 89
imp 19336 89
imp 278 19337
imp 19338 89
imp 19339 89
imp 262 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
= 18434 1194
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
= 18445 1203
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19361 19369
imp 19370 89
imp 17965 19371
imp 19354 19372
all 19373
= 281 4126
imp 19375 89
all 19376
imp 19377 89
imp 19378 5735
all 19379
all 19380
all 19381
all 19382
all 19383
* 14892 127
s 19385
= 5062 19386
imp 19387 89
all 19388
imp 19389 89
* 1 19386
+ 19391 371
= 142 19392
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
imp 19390 19397
imp 19398 89
= 1246 14894
imp 19400 89
all 19401
imp 19402 89
+ 14899 314
= 17 19404
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
imp 19403 19409
imp 19410 89
imp 19411 89
imp 19399 19412
imp 19413 89
imp 19414 89
imp 19384 19415
imp 19416 89
imp 19417 89
imp 278 19418
imp 19419 89
imp 19420 89
imp 262 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
+ 5295 4126
= 281 19436
imp 19437 89
all 19438
imp 19439 89
imp 19440 5735
all 19441
all 19442
all 19443
all 19444
all 19445
* 17601 127
s 19447
= 1328 19448
imp 19449 89
all 19450
imp 19451 89
* 1 19448
+ 19453 307
= 142 19454
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 19452 19459
imp 19460 89
* 17601 5
s 19462
= 281 19463
imp 19464 89
all 19465
imp 19466 89
* 1 19463
+ 19468 279
= 17 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19467 19474
imp 19475 89
imp 19476 89
imp 19461 19477
imp 19478 89
imp 19479 89
imp 19446 19480
imp 19481 89
imp 19482 89
imp 278 19483
imp 19484 89
imp 19485 89
imp 262 19486
imp 19487 89
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
* 368 6241
+ 18506 19501
+ 19502 3704
= 19503 3707
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
* 1178 142
+ 19511 18519
+ 19512 3704
= 19513 3716
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
imp 19510 19521
imp 19522 89
imp 19500 19523
imp 19435 19524
all 19525
all 19526
= 281 4470
imp 19528 89
all 19529
imp 19530 89
imp 19531 5935
all 19532
all 19533
all 19534
all 19535
all 19536
s 3229
* 19538 127
s 19539
= 1228 19540
imp 19541 89
all 19542
imp 19543 89
* 1 19540
+ 19545 288
= 142 19546
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 19544 19551
imp 19552 89
* 19538 5
s 19554
= 1246 19555
imp 19556 89
all 19557
imp 19558 89
* 1 19555
+ 19560 314
= 17 19561
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 19559 19566
imp 19567 89
imp 19568 89
imp 19553 19569
imp 19570 89
imp 19571 89
imp 19537 19572
imp 19573 89
imp 19574 89
imp 278 19575
imp 19576 89
imp 19577 89
imp 262 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
+ 5499 4470
= 281 19593
imp 19594 89
all 19595
imp 19596 89
imp 19597 5935
all 19598
all 19599
all 19600
all 19601
all 19602
* 17670 127
s 19604
= 1328 19605
imp 19606 89
all 19607
imp 19608 89
* 1 19605
+ 19610 307
= 142 19611
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
imp 19609 19616
imp 19617 89
* 17670 5
s 19619
= 281 19620
imp 19621 89
all 19622
imp 19623 89
* 1 19620
+ 19625 279
= 17 19626
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 19624 19631
imp 19632 89
imp 19633 89
imp 19618 19634
imp 19635 89
imp 19636 89
imp 19603 19637
imp 19638 89
imp 19639 89
imp 278 19640
imp 19641 89
imp 19642 89
imp 262 19643
imp 19644 89
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
* 1190 279
* 368 19511
+ 19658 19659
+ 19660 3494
= 19661 3497
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
* 1190 142
* 1178 279
+ 19669 19670
+ 19671 3494
= 19672 3506
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
imp 19668 19680
imp 19681 89
imp 19657 19682
imp 19592 19683
all 19684
all 19685
all 19686
spec 19687 127 3652
spec 19527 17 19688
spec 19374 5 19689
spec 19300 1 19690
mp 19218 19691 3652
mp 17562 19692 3652
mp 18333 19183 19693
mp 18311 19694 3652
mp 17588 19695 3652
intro 19696
mp 17588 3652 3652
intro 19698
intro 19699
mp 17590 3652 19700
intro 19701
dne 19702
mp 17588 19697 19703
intro 19704
mp 17569 3652 3652
intro 19706
intro 19707
mp 17590 3652 19708
intro 19709
dne 19710
mp 17569 19705 19711
intro 19712
mp 17591 3652 3652
intro 19714
intro 19715
mp 17593 3652 19716
intro 19717
dne 19718
mp 17591 19713 19719
intro 19720
mp 17562 3652 3652
intro 19722
intro 19723
mp 17593 3652 19724
intro 19725
dne 19726
mp 17562 19721 19727
intro 19728
mp 17594 19729 3652
mp 18294 3652 19730
intro 19731
gen 19732
mp 17596 3652 19733
intro 19734
dne 19735
mp 18270 3652 19736
intro 19737
gen 19738
mp 17599 18247 19739
intro 19740
dne 19741
intro 19742
mp 17111 3652 3652
intro 19744
intro 19745
mp 17113 3652 19746
intro 19747
dne 19748
mp 17111 19743 19749
intro 19750
mp 17092 3652 3652
intro 19752
intro 19753
mp 17113 3652 19754
intro 19755
dne 19756
mp 17092 19751 19757
intro 19758
mp 17114 3652 3652
intro 19760
intro 19761
mp 17116 3652 19762
intro 19763
dne 19764
mp 17114 19759 19765
intro 19766
mp 10831 3652 3652
intro 19768
intro 19769
mp 17116 3652 19770
intro 19771
dne 19772
mp 10831 19767 19773
intro 19774
mp 17117 19775 3652
mp 17495 3652 19776
intro 19777
gen 19778
mp 17119 3652 19779
intro 19780
dne 19781
mp 17472 3652 19782
intro 19783
gen 19784
mp 17122 17449 19785
intro 19786
dne 19787
intro 19788
intro 19789
gen 19790
gen 19791
gen 19792
gen 19793
intro 19794
gen 19795
mp 16152 17081 19796
intro 19797
gen 19798
gen 19799
gen 19800
gen 19801
mp 3337 16036 19802
intro 19803
+ 370 3049
= 3124 19805
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
* 368 3120
+ 18282 19813
+ 19814 2272
+ 18359 2274
= 19815 19816
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
+ 18359 2272
= 19824 2284
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
= 19815 2284
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19831 19838
imp 19823 19839
* 368 18282
+ 18414 19841
+ 19842 1410
= 19843 1413
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
= 19843 1422
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 4853 19857
imp 19850 19858
all 19859
= 11197 4910
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
= 11197 4860
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 4867 19874
imp 19867 19875
all 19876
all 19877
spec 1681 355 3652
spec 19878 8712 19879
spec 19860 2220 19880
spec 19840 5 19881
* 246 3046
* 368 3060
+ 19883 19884
+ 19885 3047
= 19886 19805
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
+ 19885 3049
= 3124 19894
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
* 368 3043
+ 18415 19902
* 246 19903
* 371 355
+ 18271 19905
* 368 19906
+ 19904 19907
+ 19908 2274
= 19815 19909
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
+ 19908 2272
= 19917 2284
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 19924 19838
imp 19916 19925
* 368 16266
+ 17483 19927
* 246 19928
* 288 314
+ 17450 19930
* 368 19931
+ 19929 19932
spec 19860 19933 19880
spec 19926 2220 19934
* 295 2387
* 3074 2400
+ 19936 19937
* 355 18533
* 18713 18543
+ 19939 19940
= 19941 1
* 307 288
* 307 295
* 314 295
+ 19945 19945
+ 8562 19946
+ 8562 19947
+ 8562 19948
+ 19944 19949
+ 19944 19950
+ 19944 19951
+ 19943 19952
+ 19943 19953
+ 19943 19954
+ 19943 19955
+ 19943 19956
+ 19943 19957
* 368 17483
+ 3044 19959
* 246 19960
* 295 288
+ 3133 19962
* 368 19963
+ 19961 19964
= 1 19965
= 19965 1
+ 19943 19946
+ 19943 19968
+ 19943 19969
+ 19943 19970
+ 19943 19971
+ 19943 19972
+ 8562 8562
+ 8562 19974
+ 19944 19975
+ 19944 19976
+ 19944 19977
+ 19973 19978
* 288 355
+ 19980 19980
+ 19945 19981
+ 19945 19982
+ 19945 19983
+ 19945 19984
+ 19945 19985
+ 19945 19986
* 314 355
* 288 295
+ 19989 19989
+ 19989 19990
+ 19988 19991
+ 19988 19992
+ 19988 19993
+ 19987 19994
= 19995 1
+ 19972 19978
+ 19943 19997
+ 19986 19994
+ 19945 19999
+ 19945 1
= 20000 20001
= 19999 1
+ 19971 19978
+ 19943 20004
+ 19985 19994
+ 19945 20006
= 20007 20001
= 20006 1
+ 19970 19978
+ 19943 20010
+ 19984 19994
+ 19945 20012
= 20013 20001
= 20012 1
+ 19969 19978
+ 19943 20016
+ 19983 19994
+ 19945 20018
= 20019 20001
= 20018 1
+ 19968 19978
+ 19943 20022
+ 19982 19994
+ 19945 20024
= 20025 20001
= 20024 1
+ 19946 19978
+ 19943 20028
+ 19981 19994
+ 19945 20030
= 20031 20001
= 20030 1
+ 8562 19945
+ 8562 20034
+ 8562 20035
+ 19944 20036
+ 19944 20037
+ 19944 20038
+ 19945 20039
+ 19989 19980
+ 19989 20041
+ 19989 20042
+ 19988 20043
+ 19988 20044
+ 19988 20045
+ 19980 20046
= 20047 1
+ 19945 20038
+ 19944 20049
+ 19980 20045
+ 19988 20051
+ 19988 1
= 20052 20053
= 20051 1
+ 19945 20037
+ 19944 20056
+ 19980 20044
+ 19988 20058
= 20059 20053
= 20058 1
+ 19945 20036
+ 19944 20062
+ 19980 20043
+ 19988 20064
= 20065 20053
= 20064 1
+ 19945 20035
+ 8562 20068
+ 19980 20042
+ 19989 20070
+ 19989 1
= 20071 20072
= 20070 1
+ 19945 20034
+ 8562 20075
+ 19980 20041
+ 19989 20077
= 20078 20072
+ 19980 20072
+ 19980 1
+ 19989 20081
= 20080 20082
* 295 371
+ 20084 8
+ 20084 1
+ 5 20086
= 20085 20087
all 20088
spec 34 19945 3652
spec 20089 8562 20090
spec 20083 19945 20091
refl 20076
law 20093
subst 20079 20075 19947 20092 20094
spec 20083 20034 20091
subst 20074 20076 19948 20095 20096
refl 20069
law 20098
subst 20073 20068 19948 20097 20099
spec 20083 20035 20091
subst 20067 20069 19949 20100 20101
refl 20063
law 20103
subst 20066 20062 19949 20102 20104
+ 19980 20053
+ 19988 20081
= 20106 20107
spec 20089 19944 20090
spec 20108 20036 20109
subst 20061 20063 19950 20105 20110
refl 20057
law 20112
subst 20060 20056 19950 20111 20113
spec 20108 20037 20109
subst 20055 20057 19951 20114 20115
refl 20050
law 20117
subst 20054 20049 19951 20116 20118
spec 20108 20038 20109
subst 20048 20050 19952 20119 20120
+ 19945 19978
+ 19945 20122
+ 19980 19994
+ 19980 20124
= 20125 20081
= 20124 1
+ 19945 19977
+ 19944 20128
+ 19980 19993
+ 19988 20130
= 20131 20053
= 20130 1
+ 19945 19976
+ 19944 20134
+ 19980 19992
+ 19988 20136
= 20137 20053
= 20136 1
+ 19945 19975
+ 19944 20140
+ 19980 19991
+ 19988 20142
= 20143 20053
= 20142 1
+ 19945 19974
+ 8562 20146
+ 19980 19990
+ 19989 20148
= 20149 20072
= 20148 1
+ 19945 8562
+ 8562 20152
+ 19980 19989
+ 19989 20154
= 20155 20072
+ 1 19980
= 20081 20157
spec 15 19945 3652
spec 20158 8562 20159
refl 20153
law 20161
subst 20156 20152 20034 20160 20162
spec 20083 8562 20091
subst 20151 20153 20035 20163 20164
refl 20147
law 20166
subst 20150 20146 20035 20165 20167
spec 20083 19974 20091
subst 20145 20147 20036 20168 20169
refl 20141
law 20171
subst 20144 20140 20036 20170 20172
spec 20108 19975 20109
subst 20139 20141 20037 20173 20174
refl 20135
law 20176
subst 20138 20134 20037 20175 20177
spec 20108 19976 20109
subst 20133 20135 20038 20178 20179
refl 20129
law 20181
subst 20132 20128 20038 20180 20182
spec 20108 19977 20109
subst 20127 20129 20039 20183 20184
refl 20123
law 20186
subst 20126 20122 20039 20185 20187
+ 19981 1
+ 19980 20081
= 20189 20190
+ 20084 5
+ 20192 1
= 20193 20085
all 20194
spec 23 19945 3652
spec 20195 19945 20196
spec 20191 19978 20197
subst 20033 20123 20040 20188 20198
subst 20033 20040 19952 20121 20199
refl 20029
law 20201
subst 20032 20028 19952 20200 20202
+ 19982 1
+ 19945 20189
= 20204 20205
+ 19980 5
+ 20207 1
+ 19980 8
= 20208 20209
all 20210
spec 23 19943 3652
spec 20211 19946 20212
spec 20206 19978 20213
subst 20027 20029 19953 20203 20214
refl 20023
law 20216
subst 20026 20022 19953 20215 20217
+ 19983 1
+ 19945 20204
= 20219 20220
spec 20211 19968 20212
spec 20221 19978 20222
subst 20021 20023 19954 20218 20223
refl 20017
law 20225
subst 20020 20016 19954 20224 20226
+ 19984 1
+ 19945 20219
= 20228 20229
spec 20211 19969 20212
spec 20230 19978 20231
subst 20015 20017 19955 20227 20232
refl 20011
law 20234
subst 20014 20010 19955 20233 20235
+ 19985 1
+ 19945 20228
= 20237 20238
spec 20211 19970 20212
spec 20239 19978 20240
subst 20009 20011 19956 20236 20241
refl 20005
law 20243
subst 20008 20004 19956 20242 20244
+ 19986 1
+ 19945 20237
= 20246 20247
spec 20211 19971 20212
spec 20248 19978 20249
subst 20003 20005 19957 20245 20250
refl 19998
law 20252
subst 20002 19997 19957 20251 20253
+ 19987 1
+ 19945 20246
= 20255 20256
spec 20211 19972 20212
spec 20257 19978 20258
subst 19996 19998 19958 20254 20259
+ 19973 19932
+ 19987 19964
= 20262 20255
= 19964 1
+ 19944 8562
* 6788 20265
+ 19988 19989
* 6788 20267
= 20268 1
+ 19944 19974
+ 19944 20270
+ 20265 20271
+ 19988 19990
+ 19988 20273
+ 20267 20274
= 20275 1
+ 8562 20271
+ 19944 20277
+ 19989 20274
+ 19988 20279
= 20280 20053
= 20279 1
+ 8562 20270
+ 19944 20283
+ 19989 20273
+ 19988 20285
= 20286 20053
+ 19989 20053
+ 19988 20072
= 20288 20289
* 295 355
+ 20291 8
+ 20291 1
+ 5 20293
= 20292 20294
all 20295
spec 34 8562 3652
spec 20296 19944 20297
spec 20290 19974 20298
refl 20284
law 20300
subst 20287 20283 19976 20299 20301
spec 20290 20270 20298
subst 20282 20284 19977 20302 20303
refl 20278
law 20305
subst 20281 20277 19977 20304 20306
+ 20267 1
= 20308 20289
* 288 371
+ 20310 5
+ 20311 1
+ 20310 8
= 20312 20313
all 20314
spec 23 19944 3652
spec 20315 8562 20316
spec 20309 20271 20317
subst 20276 20278 19978 20307 20318
* 51 20265
* 6721 20265
+ 20320 20321
* 51 20267
* 6721 20267
+ 20323 20324
= 20325 1
+ 20265 20321
+ 20267 20324
= 20328 20308
= 20324 1
+ 20265 20265
+ 20267 20267
= 20332 1
+ 8562 20265
+ 19944 20334
+ 19989 20267
+ 19988 20336
= 20337 20053
spec 20290 8562 20298
refl 20335
law 20340
subst 20338 20334 20270 20339 20341
spec 20309 20265 20317
subst 20333 20335 20271 20342 20343
+ 20320 20320
+ 20323 20323
= 20346 1
+ 20265 20320
+ 20267 20323
= 20349 20308
= 20323 1
* 51 19944
* 51 8562
+ 20352 20353
* 51 19988
* 51 19989
+ 20355 20356
= 20357 1
+ 19944 20353
+ 19988 20356
= 20360 20053
spec 56 8562 3652
refl 20359
law 20363
subst 20361 20353 8562 20362 20364
+ 1 20356
= 20357 20366
spec 56 19944 3652
refl 20354
law 20369
subst 20367 20352 19944 20368 20370
subst 20358 20359 20265 20365 20371
* 51 20053
+ 20355 55
= 20373 20374
spec 12603 19944 12604
spec 20375 8562 20376
subst 20351 20354 20265 20372 20377
refl 20348
law 20379
subst 20350 20320 20265 20378 20380
+ 1 20323
= 20346 20382
refl 20345
law 20384
subst 20383 20320 20265 20378 20385
subst 20347 20348 20331 20381 20386
spec 6745 20265 6752
subst 20330 20345 20331 20387 20388
subst 20330 20331 20271 20344 20389
refl 20327
law 20391
subst 20329 20321 20271 20390 20392
+ 1 20324
= 20325 20394
refl 20322
law 20396
subst 20395 20320 20265 20378 20397
subst 20326 20327 20272 20393 20398
spec 6819 20265 6820
subst 20269 20322 20272 20399 20400
subst 20269 20272 19978 20319 20401
* 6788 19931
* 6788 19963
= 20404 6817
= 19963 1
+ 19944 19930
+ 19988 19962
= 20408 20053
* 1 295
= 1937 20410
spec 66 288 3652
spec 20411 314 20412
refl 20407
law 20414
subst 20409 19930 8562 20413 20415
+ 1 19962
= 19963 20417
* 1 355
= 2651 20419
spec 66 295 3652
spec 20420 307 20421
refl 19931
law 20423
subst 20418 17450 19944 20422 20424
subst 20406 20407 20265 20416 20425
refl 20403
law 20427
subst 20405 19931 20265 20426 20428
* 1 19963
= 19964 20430
refl 19932
law 20432
subst 20431 368 6788 6904 20433
subst 20264 20403 20266 20429 20434
subst 20264 20266 19978 20402 20435
refl 20261
law 20437
subst 20263 19932 19978 20436 20438
+ 1 19964
= 19965 20440
= 19961 1
+ 19943 19945
+ 19943 20443
+ 19943 20444
* 6721 20445
+ 19945 19980
+ 19945 20447
+ 19945 20448
* 6721 20449
= 20450 1
+ 20445 20445
+ 20449 20449
= 20453 1
+ 20444 20445
+ 19943 20455
+ 20448 20449
+ 19945 20457
= 20458 20001
= 20457 1
+ 20443 20445
+ 19943 20461
+ 20447 20449
+ 19945 20463
= 20464 20001
= 20463 1
+ 19945 20445
+ 19943 20467
+ 19980 20449
+ 19945 20469
= 20470 20001
= 20469 1
+ 19945 20444
+ 19943 20473
+ 19980 20448
+ 19945 20475
= 20476 20001
= 20475 1
+ 19945 20443
+ 19943 20479
+ 19980 20447
+ 19945 20481
= 20482 20001
+ 19980 20001
+ 19945 20081
= 20484 20485
spec 20089 19943 20090
spec 20486 19945 20487
refl 20480
law 20489
subst 20483 20479 19968 20488 20490
spec 20486 20443 20487
subst 20478 20480 19969 20491 20492
refl 20474
law 20494
subst 20477 20473 19969 20493 20495
spec 20486 20444 20487
subst 20472 20474 19970 20496 20497
refl 20468
law 20499
subst 20471 20467 19970 20498 20500
+ 20447 1
= 20502 20485
spec 20211 19945 20212
spec 20503 20445 20504
subst 20466 20468 19971 20501 20505
refl 20462
law 20507
subst 20465 20461 19971 20506 20508
+ 20448 1
+ 19945 20502
= 20510 20511
spec 20211 20443 20212
spec 20512 20445 20513
subst 20460 20462 19972 20509 20514
refl 20456
law 20516
subst 20459 20455 19972 20515 20517
+ 20449 1
+ 19945 20510
= 20519 20520
spec 20211 20444 20212
spec 20521 20445 20522
subst 20454 20456 19973 20518 20523
* 51 20445
+ 20525 20525
* 51 20449
+ 20527 20527
= 20528 1
+ 20445 20525
+ 20449 20527
= 20531 20519
= 20527 1
* 51 19943
* 51 20444
+ 20534 20535
* 51 19945
* 51 20448
+ 20537 20538
= 20539 1
+ 19943 20535
+ 19945 20538
= 20542 20001
= 20538 1
* 51 20443
+ 20534 20545
* 51 20447
+ 20537 20547
= 20548 1
+ 19943 20545
+ 19945 20547
= 20551 20001
= 20547 1
+ 20534 20537
* 51 19980
+ 20537 20555
= 20556 1
+ 19943 20537
+ 19945 20555
= 20559 20001
spec 56 19945 3652
refl 20558
law 20562
subst 20560 20537 19945 20561 20563
+ 1 20555
= 20556 20565
spec 56 19943 3652
refl 20554
law 20568
subst 20566 20534 19943 20567 20569
subst 20557 20558 20443 20564 20570
* 51 20001
+ 20537 55
= 20572 20573
spec 12603 19943 12604
spec 20574 19945 20575
subst 20553 20554 20443 20571 20576
refl 20550
law 20578
subst 20552 20545 20443 20577 20579
+ 1 20547
= 20548 20581
refl 20546
law 20583
subst 20582 20534 19943 20567 20584
subst 20549 20550 20444 20580 20585
spec 20574 20443 20575
subst 20544 20546 20444 20586 20587
refl 20541
law 20589
subst 20543 20535 20444 20588 20590
+ 1 20538
= 20539 20592
refl 20536
law 20594
subst 20593 20534 19943 20567 20595
subst 20540 20541 20445 20591 20596
spec 20574 20444 20575
subst 20533 20536 20445 20597 20598
refl 20530
law 20600
subst 20532 20525 20445 20599 20601
+ 1 20527
= 20528 20603
refl 20526
law 20605
subst 20604 20525 20445 20599 20606
subst 20529 20530 20452 20602 20607
spec 6745 20445 6752
subst 20451 20526 20452 20608 20609
subst 20451 20452 19973 20524 20610
* 6721 19928
* 6721 19960
= 20613 6743
= 19960 1
+ 19943 19943
+ 19943 20616
+ 19945 20617
+ 19945 19946
+ 19980 20619
= 20620 1
+ 19945 20616
+ 19943 20622
+ 19980 19946
+ 19945 20624
= 20625 20001
= 20624 1
+ 19945 19943
+ 19943 20628
+ 19980 19945
+ 19945 20630
= 20631 20001
spec 20158 19943 20159
refl 20629
law 20634
subst 20632 20628 20443 20633 20635
spec 20486 19943 20487
subst 20627 20629 20444 20636 20637
refl 20623
law 20639
subst 20626 20622 20444 20638 20640
spec 20486 20616 20487
subst 20621 20623 20445 20641 20642
+ 19945 19927
+ 19980 19959
= 20645 20081
= 19959 1
* 6788 19943
* 6788 19945
= 20649 1
* 6721 19943
+ 20534 20651
* 6721 19945
+ 20537 20653
= 20654 1
+ 19943 20651
+ 19945 20653
= 20657 20001
= 20653 1
+ 20534 20534
+ 20537 20537
= 20661 1
+ 19943 20534
+ 19945 20537
= 20664 20001
refl 20663
law 20666
subst 20665 20534 19943 20567 20667
+ 1 20537
= 20661 20669
refl 20660
law 20671
subst 20670 20534 19943 20567 20672
subst 20662 20663 20616 20668 20673
spec 6745 19943 6752
subst 20659 20660 20616 20674 20675
refl 20656
law 20677
subst 20658 20651 20616 20676 20678
+ 1 20653
= 20654 20680
refl 20652
law 20682
subst 20681 20534 19943 20567 20683
subst 20655 20656 20617 20679 20684
spec 6819 19943 6820
subst 20650 20652 20617 20685 20686
* 6788 16266
* 6788 17483
= 20689 6817
spec 20411 307 20412
refl 20688
law 20692
subst 20690 16266 19943 20691 20693
* 1 17483
= 19959 20695
refl 19927
law 20697
subst 20696 368 6788 6904 20698
subst 20647 20688 20648 20694 20699
subst 20647 20648 20617 20687 20700
refl 20644
law 20702
subst 20646 19927 20617 20701 20703
+ 1 19959
= 19960 20705
spec 20420 314 20421
refl 19928
law 20708
subst 20706 17483 19945 20707 20709
subst 20615 20644 20618 20704 20710
subst 20615 20618 20445 20643 20711
refl 20612
law 20713
subst 20614 19928 20445 20712 20714
* 1 19960
= 19961 20716
refl 19929
law 20718
subst 20717 246 6721 6772 20719
subst 20442 20612 20446 20715 20720
subst 20442 20446 19973 20611 20721
refl 19933
law 20723
subst 20441 19929 19973 20722 20724
subst 19967 20261 19979 20439 20725
subst 19967 19979 19958 20260 20726
subst 19966 19933 19958 20727 20724
+ 19944 19946
+ 19944 20729
+ 19944 20730
+ 19943 19975
+ 19943 20732
+ 19943 20733
+ 19943 20734
+ 19943 20735
+ 19943 20736
+ 20731 20737
+ 19988 19981
+ 19988 20739
+ 19988 20740
+ 19945 19991
+ 19945 20742
+ 19945 20743
+ 19945 20744
+ 19945 20745
+ 19945 20746
+ 20741 20747
= 20748 1
+ 19943 19951
+ 19943 20750
+ 19943 20751
+ 19943 20752
+ 19943 20753
+ 19943 20754
+ 19944 20755
+ 19989 19981
+ 19989 20757
+ 19989 20758
+ 19988 20759
+ 19988 20760
+ 19945 20761
+ 19945 20762
+ 19945 20763
+ 19945 20764
+ 19945 20765
+ 19945 20766
+ 19988 20767
= 20768 1
+ 19944 20754
+ 19943 20770
+ 19988 20766
+ 19945 20772
= 20773 20001
= 20772 1
+ 19944 20753
+ 19943 20776
+ 19988 20765
+ 19945 20778
= 20779 20001
= 20778 1
+ 19944 20752
+ 19943 20782
+ 19988 20764
+ 19945 20784
= 20785 20001
= 20784 1
+ 19944 20751
+ 19943 20788
+ 19988 20763
+ 19945 20790
= 20791 20001
= 20790 1
+ 19944 20750
+ 19943 20794
+ 19988 20762
+ 19945 20796
= 20797 20001
+ 19988 20001
+ 19945 20053
= 20799 20800
+ 20310 1
+ 5 20802
= 20313 20803
all 20804
spec 34 19944 3652
spec 20805 19943 20806
spec 20801 19951 20807
refl 20795
law 20809
subst 20798 20794 19953 20808 20810
spec 20801 20750 20807
subst 20793 20795 19954 20811 20812
refl 20789
law 20814
subst 20792 20788 19954 20813 20815
spec 20801 20751 20807
subst 20787 20789 19955 20816 20817
refl 20783
law 20819
subst 20786 20782 19955 20818 20820
spec 20801 20752 20807
subst 20781 20783 19956 20821 20822
refl 20777
law 20824
subst 20780 20776 19956 20823 20825
spec 20801 20753 20807
subst 20775 20777 19957 20826 20827
refl 20771
law 20829
subst 20774 20770 19957 20828 20830
spec 20801 20754 20807
subst 20769 20771 19958 20831 20832
+ 20730 20737
+ 19944 20834
+ 20740 20747
+ 19988 20836
= 20837 20053
= 20836 1
+ 19943 19950
+ 19943 20840
+ 19943 20841
+ 19943 20842
+ 19943 20843
+ 19943 20844
+ 19944 20845
+ 19945 20760
+ 19945 20847
+ 19945 20848
+ 19945 20849
+ 19945 20850
+ 19945 20851
+ 19988 20852
= 20853 1
+ 19944 20844
+ 19943 20855
+ 19988 20851
+ 19945 20857
= 20858 20001
= 20857 1
+ 19944 20843
+ 19943 20861
+ 19988 20850
+ 19945 20863
= 20864 20001
= 20863 1
+ 19944 20842
+ 19943 20867
+ 19988 20849
+ 19945 20869
= 20870 20001
= 20869 1
+ 19944 20841
+ 19943 20873
+ 19988 20848
+ 19945 20875
= 20876 20001
= 20875 1
+ 19944 20840
+ 19943 20879
+ 19988 20847
+ 19945 20881
= 20882 20001
spec 20801 19950 20807
refl 20880
law 20885
subst 20883 20879 20750 20884 20886
spec 20801 20840 20807
subst 20878 20880 20751 20887 20888
refl 20874
law 20890
subst 20877 20873 20751 20889 20891
spec 20801 20841 20807
subst 20872 20874 20752 20892 20893
refl 20868
law 20895
subst 20871 20867 20752 20894 20896
spec 20801 20842 20807
subst 20866 20868 20753 20897 20898
refl 20862
law 20900
subst 20865 20861 20753 20899 20901
spec 20801 20843 20807
subst 20860 20862 20754 20902 20903
refl 20856
law 20905
subst 20859 20855 20754 20904 20906
spec 20801 20844 20807
subst 20854 20856 20755 20907 20908
+ 20729 20737
+ 19944 20910
+ 20739 20747
+ 19988 20912
= 20913 20053
= 20912 1
+ 19943 19949
+ 19943 20916
+ 19943 20917
+ 19943 20918
+ 19943 20919
+ 19943 20920
+ 19944 20921
+ 19945 20759
+ 19945 20923
+ 19945 20924
+ 19945 20925
+ 19945 20926
+ 19945 20927
+ 19988 20928
= 20929 1
+ 19944 20920
+ 19943 20931
+ 19988 20927
+ 19945 20933
= 20934 20001
= 20933 1
+ 19944 20919
+ 19943 20937
+ 19988 20926
+ 19945 20939
= 20940 20001
= 20939 1
+ 19944 20918
+ 19943 20943
+ 19988 20925
+ 19945 20945
= 20946 20001
= 20945 1
+ 19944 20917
+ 19943 20949
+ 19988 20924
+ 19945 20951
= 20952 20001
= 20951 1
+ 19944 20916
+ 19943 20955
+ 19988 20923
+ 19945 20957
= 20958 20001
spec 20801 19949 20807
refl 20956
law 20961
subst 20959 20955 20840 20960 20962
spec 20801 20916 20807
subst 20954 20956 20841 20963 20964
refl 20950
law 20966
subst 20953 20949 20841 20965 20967
spec 20801 20917 20807
subst 20948 20950 20842 20968 20969
refl 20944
law 20971
subst 20947 20943 20842 20970 20972
spec 20801 20918 20807
subst 20942 20944 20843 20973 20974
refl 20938
law 20976
subst 20941 20937 20843 20975 20977
spec 20801 20919 20807
subst 20936 20938 20844 20978 20979
refl 20932
law 20981
subst 20935 20931 20844 20980 20982
spec 20801 20920 20807
subst 20930 20932 20845 20983 20984
+ 19946 20737
+ 19944 20986
+ 19981 20747
+ 19988 20988
= 20989 20053
= 20988 1
+ 19943 20036
+ 19943 20992
+ 19943 20993
+ 19943 20994
+ 19943 20995
+ 19943 20996
+ 19945 20997
+ 19945 20043
+ 19945 20999
+ 19945 21000
+ 19945 21001
+ 19945 21002
+ 19945 21003
+ 19980 21004
= 21005 1
+ 19945 20996
+ 19943 21007
+ 19980 21003
+ 19945 21009
= 21010 20001
= 21009 1
+ 19945 20995
+ 19943 21013
+ 19980 21002
+ 19945 21015
= 21016 20001
= 21015 1
+ 19945 20994
+ 19943 21019
+ 19980 21001
+ 19945 21021
= 21022 20001
= 21021 1
+ 19945 20993
+ 19943 21025
+ 19980 21000
+ 19945 21027
= 21028 20001
= 21027 1
+ 19945 20992
+ 19943 21031
+ 19980 20999
+ 19945 21033
= 21034 20001
= 21033 1
+ 19943 20062
+ 19945 20064
= 21038 20001
refl 21037
law 21040
subst 21039 20062 19949 20102 21041
spec 20486 20036 20487
subst 21036 21037 20916 21042 21043
refl 21032
law 21045
subst 21035 21031 20916 21044 21046
spec 20486 20992 20487
subst 21030 21032 20917 21047 21048
refl 21026
law 21050
subst 21029 21025 20917 21049 21051
spec 20486 20993 20487
subst 21024 21026 20918 21052 21053
refl 21020
law 21055
subst 21023 21019 20918 21054 21056
spec 20486 20994 20487
subst 21018 21020 20919 21057 21058
refl 21014
law 21060
subst 21017 21013 20919 21059 21061
spec 20486 20995 20487
subst 21012 21014 20920 21062 21063
refl 21008
law 21065
subst 21011 21007 20920 21064 21066
spec 20486 20996 20487
subst 21006 21008 20921 21067 21068
+ 19945 20737
+ 19945 21070
+ 19980 20747
+ 19980 21072
= 21073 20081
= 21072 1
+ 19945 20736
+ 19943 21076
+ 19980 20746
+ 19945 21078
= 21079 20001
= 21078 1
+ 19945 20735
+ 19943 21082
+ 19980 20745
+ 19945 21084
= 21085 20001
= 21084 1
+ 19945 20734
+ 19943 21088
+ 19980 20744
+ 19945 21090
= 21091 20001
= 21090 1
+ 19945 20733
+ 19943 21094
+ 19980 20743
+ 19945 21096
= 21097 20001
= 21096 1
+ 19945 20732
+ 19943 21100
+ 19980 20742
+ 19945 21102
= 21103 20001
= 21102 1
+ 19943 20140
+ 19945 20142
= 21107 20001
refl 21106
law 21109
subst 21108 20140 20036 20170 21110
spec 20486 19975 20487
subst 21105 21106 20992 21111 21112
refl 21101
law 21114
subst 21104 21100 20992 21113 21115
spec 20486 20732 20487
subst 21099 21101 20993 21116 21117
refl 21095
law 21119
subst 21098 21094 20993 21118 21120
spec 20486 20733 20487
subst 21093 21095 20994 21121 21122
refl 21089
law 21124
subst 21092 21088 20994 21123 21125
spec 20486 20734 20487
subst 21087 21089 20995 21126 21127
refl 21083
law 21129
subst 21086 21082 20995 21128 21130
spec 20486 20735 20487
subst 21081 21083 20996 21131 21132
refl 21077
law 21134
subst 21080 21076 20996 21133 21135
spec 20486 20736 20487
subst 21075 21077 20997 21136 21137
refl 21071
law 21139
subst 21074 21070 20997 21138 21140
spec 20191 20737 20197
subst 20991 21071 20998 21141 21142
subst 20991 20998 20921 21069 21143
refl 20987
law 21145
subst 20990 20986 20921 21144 21146
+ 20739 1
+ 19988 20189
= 21148 21149
spec 20315 19946 20316
spec 21150 20737 21151
subst 20915 20987 20922 21147 21152
subst 20915 20922 20845 20985 21153
refl 20911
law 21155
subst 20914 20910 20845 21154 21156
+ 20740 1
+ 19988 21148
= 21158 21159
spec 20315 20729 20316
spec 21160 20737 21161
subst 20839 20911 20846 21157 21162
subst 20839 20846 20755 20909 21163
refl 20835
law 21165
subst 20838 20834 20755 21164 21166
+ 20741 1
+ 19988 21158
= 21168 21169
spec 20315 20730 20316
spec 21170 20737 21171
subst 20749 20835 20756 21167 21172
subst 20749 20756 19958 20833 21173
+ 20731 19937
+ 20741 19940
= 21176 21168
= 19940 1
+ 288 6704
+ 307 314
+ 307 21180
* 21179 21181
+ 295 15342
+ 314 288
+ 314 21184
* 21183 21185
= 21186 1
+ 19943 8562
+ 19943 21188
+ 19943 19974
+ 19943 21190
+ 19943 21191
+ 19943 21192
+ 21189 21193
+ 19945 19989
+ 19945 21195
+ 19945 19990
+ 19945 21197
+ 19945 21198
+ 19945 21199
+ 21196 21200
= 21201 1
+ 21188 21193
+ 19943 21203
+ 21195 21200
+ 19945 21205
= 21206 20001
= 21205 1
+ 8562 21193
+ 19943 21209
+ 19989 21200
+ 19945 21211
= 21212 20001
= 21211 1
+ 8562 21192
+ 19943 21215
+ 19989 21199
+ 19945 21217
= 21218 20001
= 21217 1
+ 8562 21191
+ 19943 21221
+ 19989 21198
+ 19945 21223
= 21224 20001
= 21223 1
+ 8562 21190
+ 19943 21227
+ 19989 21197
+ 19945 21229
= 21230 20001
+ 19989 20001
+ 19945 20072
= 21232 21233
spec 20296 19943 20297
spec 21234 19974 21235
refl 21228
law 21237
subst 21231 21227 20732 21236 21238
spec 21234 21190 21235
subst 21226 21228 20733 21239 21240
refl 21222
law 21242
subst 21225 21221 20733 21241 21243
spec 21234 21191 21235
subst 21220 21222 20734 21244 21245
refl 21216
law 21247
subst 21219 21215 20734 21246 21248
spec 21234 21192 21235
subst 21214 21216 20735 21249 21250
refl 21210
law 21252
subst 21213 21209 20735 21251 21253
+ 21195 1
= 21255 21233
spec 20211 8562 20212
spec 21256 21193 21257
subst 21208 21210 20736 21254 21258
refl 21204
law 21260
subst 21207 21203 20736 21259 21261
+ 21196 1
+ 19945 21255
= 21263 21264
spec 20211 21188 20212
spec 21265 21193 21266
subst 21202 21204 20737 21262 21267
* 288 21181
* 6704 21181
+ 21269 21270
* 295 21185
* 15342 21185
+ 21272 21273
= 21274 1
+ 21189 21270
+ 21196 21273
= 21277 21263
= 21273 1
+ 21189 21189
+ 21196 21196
= 21281 1
+ 21188 21189
+ 19943 21283
+ 21195 21196
+ 19945 21285
= 21286 20001
= 21285 1
+ 8562 21189
+ 19943 21289
+ 19989 21196
+ 19945 21291
= 21292 20001
= 21291 1
+ 8562 21188
+ 19943 21295
+ 19989 21195
+ 19945 21297
= 21298 20001
spec 21234 8562 21235
refl 21296
law 21301
subst 21299 21295 21190 21300 21302
spec 21234 21188 21235
subst 21294 21296 21191 21303 21304
refl 21290
law 21306
subst 21293 21289 21191 21305 21307
spec 21256 21189 21257
subst 21288 21290 21192 21308 21309
refl 21284
law 21311
subst 21287 21283 21192 21310 21312
spec 21265 21189 21266
subst 21282 21284 21193 21313 21314
+ 21269 21269
+ 21272 21272
= 21317 1
+ 21189 21269
+ 21196 21272
= 21320 21263
= 21272 1
* 288 21180
+ 16266 21323
* 295 21184
+ 17483 21325
= 21326 1
+ 19943 21323
+ 19945 21325
= 21329 20001
= 21325 1
+ 16266 19930
+ 17483 19962
= 21333 1
+ 19943 19930
+ 19945 19962
= 21336 20001
refl 21335
law 21338
subst 21337 19930 8562 20413 21339
= 21333 20417
refl 21332
law 21342
subst 21341 16266 19943 20691 21343
subst 21334 21335 21188 21340 21344
* 295 7635
+ 17483 1937
= 21346 21347
* 355 8
+ 3301 2651
= 21349 21350
all 21351
spec 74 288 3652
spec 21352 307 21353
spec 21348 314 21354
subst 21331 21332 21188 21345 21355
refl 21328
law 21357
subst 21330 21323 21188 21356 21358
+ 1 21325
= 21326 21360
refl 21324
law 21362
subst 21361 16266 19943 20691 21363
subst 21327 21328 21189 21359 21364
spec 21348 21180 21354
subst 21322 21324 21189 21365 21366
refl 21319
law 21368
subst 21321 21269 21189 21367 21369
+ 1 21272
= 21317 21371
refl 21316
law 21373
subst 21372 21269 21189 21367 21374
subst 21318 21319 21280 21370 21375
* 15342 1
+ 1937 1937
= 21377 21378
+ 355 5
* 21380 1
+ 2651 59
= 21381 21382
all 21383
spec 80 288 3652
spec 21384 288 21385
spec 21379 21181 21386
subst 21279 21316 21280 21376 21387
subst 21279 21280 21193 21315 21388
refl 21276
law 21390
subst 21278 21270 21193 21389 21391
+ 1 21273
= 21274 21393
refl 21271
law 21395
subst 21394 21269 21189 21367 21396
subst 21275 21276 21194 21392 21397
* 21183 1
+ 1937 21377
= 21399 21400
spec 21384 6704 21385
spec 21401 21181 21402
subst 21187 21271 21194 21398 21403
subst 21187 21194 20737 21268 21404
* 21179 2400
* 21183 18543
= 21407 21399
= 18543 1
+ 314 13995
+ 288 6697
= 21411 1
+ 314 307
+ 307 21413
+ 288 314
+ 314 21415
= 21416 7635
+ 1 288
= 6706 21418
spec 15 314 3652
spec 21419 307 21420
refl 21414
law 21422
subst 21417 21413 21180 21421 21423
+ 288 7635
+ 314 6706
= 21425 21426
+ 5 10190
= 6711 21428
all 21429
spec 34 314 3652
spec 21430 307 21431
spec 21427 307 21432
subst 21412 21414 21181 21424 21433
= 18543 6706
= 2385 1
= 6722 1
= 6726 1
= 6730 7635
spec 56 307 3652
refl 9267
law 21441
subst 21439 9263 307 21440 21442
+ 1 6725
= 6726 21444
refl 9264
law 21446
subst 21445 9263 307 21440 21447
subst 21438 9267 13995 21443 21448
spec 6745 307 6752
subst 21437 9264 13995 21449 21450
* 1 314
= 2385 21452
refl 2399
law 21454
subst 21453 246 6721 6772 21455
subst 21436 9259 13995 21451 21456
refl 2400
law 21458
subst 21435 2399 13995 21457 21459
subst 21409 21410 21181 21434 21460
refl 21406
law 21462
subst 21408 2400 21181 21461 21463
* 1 18543
= 19940 21465
= 18713 1
* 6788 295
= 21468 1
* 51 295
* 6721 295
+ 21470 21471
= 21472 1
+ 295 21471
= 21474 10190
= 21471 1
+ 21470 21470
= 21477 1
+ 295 21470
= 21479 10190
spec 56 288 3652
refl 6731
law 21482
subst 21480 6727 288 21481 21483
+ 1 21470
= 21477 21485
refl 6728
law 21487
subst 21486 6727 288 21481 21488
subst 21478 6731 6704 21484 21489
spec 6745 288 6752
subst 21476 6728 6704 21490 21491
refl 6806
law 21493
subst 21475 6723 6704 21492 21494
+ 1 21471
= 21472 21496
refl 6803
law 21498
subst 21497 6727 288 21481 21499
subst 21473 6806 21179 21495 21500
spec 6819 288 6820
subst 21469 6803 21179 21501 21502
= 18713 20410
refl 3074
law 21505
subst 21504 368 6788 6904 21506
subst 21467 6795 21179 21503 21507
refl 19937
law 21509
subst 21466 3074 21179 21508 21510
subst 21178 21406 21182 21464 21511
subst 21178 21182 20737 21405 21512
refl 21175
law 21514
subst 21177 19937 20737 21513 21515
+ 1 19940
= 19941 21517
= 19939 1
+ 307 6697
+ 307 21520
+ 307 21521
* 295 21522
+ 314 6704
+ 314 21524
+ 314 21525
* 355 21526
= 21527 1
* 295 21521
+ 17450 21529
* 355 21525
+ 3133 21531
= 21532 1
+ 19944 21529
+ 19988 21531
= 21535 20053
= 21531 1
* 295 21520
+ 17450 21538
* 355 21524
+ 3133 21540
= 21541 1
+ 19944 21538
+ 19988 21540
= 21544 20053
= 21540 1
* 295 6697
+ 17450 21547
* 355 6704
+ 3133 21549
= 21550 1
+ 19944 21547
+ 19988 21549
= 21553 20053
= 21549 1
+ 17483 17483
+ 3044 3044
= 21557 1
+ 19945 17483
+ 19980 3044
= 21560 20081
refl 21559
law 21562
subst 21561 17483 19945 20707 21563
+ 1 3044
= 21557 21565
refl 21556
law 21567
subst 21566 17483 19945 20707 21568
subst 21558 21559 19946 21564 21569
* 355 6706
+ 3044 2651
= 21571 21572
* 371 8
+ 372 374
= 21574 21575
all 21576
spec 74 295 3652
spec 21577 314 21578
spec 21573 314 21579
subst 21555 21556 19946 21570 21580
refl 21552
law 21582
subst 21554 21547 19946 21581 21583
+ 1 21549
= 21550 21585
refl 21548
law 21587
subst 21586 17450 19944 20422 21588
subst 21551 21552 20729 21584 21589
* 355 7635
+ 3133 2651
= 21591 21592
spec 21577 307 21578
spec 21593 6697 21594
subst 21546 21548 20729 21590 21595
refl 21543
law 21597
subst 21545 21538 20729 21596 21598
+ 1 21540
= 21541 21600
refl 21539
law 21602
subst 21601 17450 19944 20422 21603
subst 21542 21543 20730 21599 21604
spec 21593 21520 21594
subst 21537 21539 20730 21605 21606
refl 21534
law 21608
subst 21536 21529 20730 21607 21609
+ 1 21531
= 21532 21611
refl 21530
law 21613
subst 21612 17450 19944 20422 21614
subst 21533 21534 20731 21610 21615
spec 21593 21521 21594
subst 21528 21530 20731 21616 21617
= 19939 2651
= 18533 1
+ 307 13995
+ 6697 21621
+ 6704 6698
= 21623 1
+ 307 21181
+ 314 21625
+ 314 21185
+ 288 21627
= 21628 1
+ 314 21181
+ 307 21630
+ 288 21185
+ 314 21632
= 21633 7635
= 21632 1
+ 314 21180
+ 307 21636
+ 288 21184
+ 314 21638
= 21639 7635
spec 21427 314 21432
refl 21637
law 21642
subst 21640 21636 21520 21641 21643
spec 21427 21180 21432
subst 21635 21637 21521 21644 21645
refl 21631
law 21647
subst 21634 21630 21521 21646 21648
spec 21427 21181 21432
subst 21629 21631 21522 21649 21650
+ 314 21621
+ 314 21652
+ 288 6698
+ 288 21654
= 21655 6706
= 21654 1
+ 307 21410
+ 314 21411
= 21659 7635
refl 21658
law 21661
subst 21660 21410 21181 21434 21662
spec 21427 13995 21432
subst 21657 21658 21625 21663 21664
refl 21653
law 21666
subst 21656 21652 21625 21665 21667
spec 6708 21621 6715
subst 21624 21653 21626 21668 21669
subst 21624 21626 21522 21651 21670
+ 6697 2386
+ 6704 18532
= 21673 6705
= 18532 1
* 6788 307
= 6793 1
+ 9263 9259
= 6802 1
+ 307 9259
= 6805 7635
refl 21680
law 21682
subst 21681 9259 13995 21451 21683
+ 1 6722
= 6802 21685
refl 21678
law 21687
subst 21686 9263 307 21440 21688
subst 21679 21680 21621 21684 21689
spec 6819 307 6820
subst 21677 21678 21621 21690 21691
= 18532 21452
refl 2386
law 21694
subst 21693 368 6788 6904 21695
subst 21675 21676 21621 21692 21696
refl 21672
law 21698
subst 21674 2386 21621 21697 21699
+ 1 18532
= 18533 21701
refl 2387
law 21703
subst 21702 2385 6697 6776 21704
subst 21620 21672 21622 21700 21705
subst 21620 21622 21522 21671 21706
refl 19936
law 21708
subst 21619 2387 21522 21707 21709
subst 21519 21523 20731 21618 21710
refl 19938
law 21712
subst 21518 19936 20731 21711 21713
subst 19942 21175 20738 21516 21714
subst 19942 20738 19958 21174 21715
subst 19942 19958 19933 20728 21716
* 1393 18714
* 368 371
* 21719 18724
+ 21718 21720
+ 21721 2274
= 4837 21722
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
* 3074 142
+ 8710 21730
* 18713 279
+ 3121 21732
= 21733 1
* 142 288
* 279 295
+ 21735 21736
+ 21735 21737
+ 21735 21738
* 368 8710
+ 3121 21740
= 1 21741
= 21741 1
+ 21735 21735
+ 21735 21744
+ 21736 21745
* 307 355
+ 21736 21736
+ 21736 21748
+ 21747 21749
= 21750 1
+ 21736 21744
+ 21735 21752
+ 21747 21748
+ 21736 21754
+ 21736 1
= 21755 21756
= 21754 1
+ 21736 21735
+ 21735 21759
+ 21747 21736
+ 21736 21761
= 21762 21756
+ 21747 1
+ 1 21747
= 21764 21765
spec 15 21736 3652
spec 21766 21735 21767
refl 21760
law 21769
subst 21763 21759 21737 21768 21770
+ 21747 21756
+ 21736 21764
= 21772 21773
* 314 371
+ 21775 8
+ 21775 1
+ 5 21777
= 21776 21778
all 21779
spec 34 21736 3652
spec 21780 21735 21781
spec 21774 21735 21782
subst 21758 21760 21738 21771 21783
refl 21753
law 21785
subst 21757 21752 21738 21784 21786
spec 21774 21744 21782
subst 21751 21753 21739 21787 21788
+ 21736 8711
+ 21747 21740
= 21791 21764
= 21740 1
* 6788 21735
* 6788 21736
= 21795 1
* 51 21735
* 6721 21735
+ 21797 21798
* 51 21736
* 6721 21736
+ 21800 21801
= 21802 1
+ 21735 21798
+ 21736 21801
= 21805 21756
= 21801 1
+ 21797 21797
+ 21800 21800
= 21809 1
+ 21735 21797
+ 21736 21800
= 21812 21756
spec 56 21735 3652
refl 21811
law 21815
subst 21813 21797 21735 21814 21816
+ 1 21800
= 21809 21818
refl 21808
law 21820
subst 21819 21797 21735 21814 21821
subst 21810 21811 21744 21817 21822
spec 6745 21735 6752
subst 21807 21808 21744 21823 21824
refl 21804
law 21826
subst 21806 21798 21744 21825 21827
+ 1 21801
= 21802 21829
refl 21799
law 21831
subst 21830 21797 21735 21814 21832
subst 21803 21804 21745 21828 21833
spec 6819 21735 6820
subst 21796 21799 21745 21834 21835
* 6788 3311
* 6788 8710
= 21838 6817
spec 20411 142 20412
refl 21837
law 21841
subst 21839 3311 21735 21840 21842
* 1 8710
= 21740 21844
refl 8711
law 21846
subst 21845 368 6788 6904 21847
subst 21793 21837 21794 21843 21848
subst 21793 21794 21745 21836 21849
refl 21790
law 21851
subst 21792 8711 21745 21850 21852
+ 1 21740
= 21741 21854
spec 20420 279 20421
refl 8712
law 21857
subst 21855 8710 21736 21856 21858
subst 21743 21790 21746 21853 21859
subst 21743 21746 21739 21789 21860
subst 21742 8712 21739 21861 21858
+ 21736 21730
+ 21747 21732
= 21864 21764
= 21732 1
* 21179 142
* 21183 279
= 21868 1
* 6704 142
+ 3311 21870
* 15342 279
+ 8710 21872
= 21873 1
+ 21735 21870
+ 21736 21872
= 21876 21756
= 21872 1
+ 3311 3311
+ 8710 8710
= 21880 1
+ 21735 3311
+ 21736 8710
= 21883 21756
refl 21882
law 21885
subst 21884 3311 21735 21840 21886
+ 1 8710
= 21880 21888
refl 21879
law 21890
subst 21889 3311 21735 21840 21891
subst 21881 21882 21744 21887 21892
spec 21379 142 21386
subst 21878 21879 21744 21893 21894
refl 21875
law 21896
subst 21877 21870 21744 21895 21897
+ 1 21872
= 21873 21899
refl 21871
law 21901
subst 21900 3311 21735 21840 21902
subst 21874 21875 21745 21898 21903
spec 21401 142 21402
subst 21869 21871 21745 21904 21905
* 1 279
= 21732 21907
refl 21730
law 21909
subst 21908 3074 21179 21508 21910
subst 21866 21867 21745 21906 21911
refl 21863
law 21913
subst 21865 21730 21745 21912 21914
+ 1 21732
= 21733 21916
refl 21731
law 21918
subst 21917 8710 21736 21856 21919
subst 21734 21863 21746 21915 21920
subst 21734 21746 21739 21789 21921
subst 21734 21739 8712 21862 21922
* 18797 307
+ 21924 3047
* 18797 3086
+ 21926 3049
= 21925 21927
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
all 21932
imp 21933 89
+ 3120 3047
* 371 3075
+ 21936 3049
= 21935 21937
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
+ 18282 2272
+ 21718 2274
= 21945 21946
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
* 21719 314
+ 21954 2272
= 21955 2284
imp 21956 89
all 21957
imp 21958 89
imp 21959 89
all 21960
imp 21961 89
+ 18282 21954
+ 21963 2272
+ 21718 17
+ 21965 2274
= 21964 21966
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
imp 21962 21973
imp 21953 21974
+ 18414 1410
* 1398 18798
+ 21977 1412
= 21976 21978
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
+ 18414 127
+ 21986 1410
+ 21977 17
+ 21988 1412
= 21987 21989
imp 21990 89
all 21991
imp 21992 89
imp 21993 89
all 21994
imp 21995 89
imp 4853 21996
imp 21985 21997
all 21998
+ 18488 4857
= 22000 17419
imp 22001 89
all 22002
imp 22003 89
imp 22004 89
all 22005
imp 22006 89
+ 18488 127
+ 22008 4857
+ 148 4859
= 22009 22010
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 4867 22017
imp 22007 22018
all 22019
all 22020
+ 279 1191
= 22022 7563
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
+ 2856 1191
+ 148 1193
= 22030 22031
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
imp 7250 22038
imp 22029 22039
all 22040
all 22041
all 22042
spec 2871 355 3652
spec 22043 8710 22044
spec 22021 19936 22045
spec 21999 21730 22046
spec 21975 19937 22047
+ 3075 3049
= 13891 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
+ 371 3047
+ 371 3049
= 22057 22058
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
+ 1393 2272
+ 1393 2274
= 22066 22067
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
= 7499 2284
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
all 22079
imp 22080 89
* 1393 17
+ 22082 2274
= 21945 22083
imp 22084 89
all 22085
imp 22086 89
imp 22087 89
all 22088
imp 22089 89
imp 22081 22090
imp 22074 22091
+ 1398 1410
+ 1398 1412
= 22093 22094
imp 22095 89
all 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
* 1398 127
+ 22102 1410
* 1398 17
+ 22104 1412
= 22103 22105
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
all 22110
imp 22111 89
imp 4853 22112
imp 22101 22113
all 22114
+ 1173 4857
= 22116 17419
imp 22117 89
all 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
* 1173 127
+ 22124 4857
+ 161 4859
= 22125 22126
imp 22127 89
all 22128
imp 22129 89
imp 22130 89
all 22131
imp 22132 89
imp 4867 22133
imp 22123 22134
all 22135
all 22136
+ 2070 1191
= 22138 7573
imp 22139 89
all 22140
imp 22141 89
imp 22142 89
all 22143
imp 22144 89
imp 7250 22145
imp 22029 22146
all 22147
all 22148
all 22149
spec 2085 355 3652
spec 22150 295 22151
spec 22137 295 22152
spec 22115 279 22153
spec 22092 2387 22154
= 4837 2284
imp 22156 89
all 22157
imp 22158 89
imp 22159 89
all 22160
imp 22161 89
spec 2095 355 3652
spec 22162 295 22163
mp 22065 22155 22164
+ 18714 2272
= 22166 2284
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
all 22171
imp 22172 89
+ 18714 2274
= 4837 22174
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
imp 22173 22181
imp 4853 4931
all 22183
spec 557 355 3652
spec 22184 2387 22185
spec 22182 279 22186
mp 3084 3652 3652
intro 22188
intro 22189
mp 3097 3652 22190
intro 22191
dne 22192
mp 3084 22187 22193
mp 22056 22165 22194
mp 21944 22048 22195
+ 307 3047
+ 3086 3049
= 22197 22198
imp 22199 89
all 22200
imp 22201 89
imp 22202 89
all 22203
imp 22204 89
+ 18797 3047
+ 18797 3049
= 22206 22207
imp 22208 89
all 22209
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
+ 21719 2272
+ 21719 2274
= 22215 22216
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
+ 314 2272
= 22224 2284
imp 22225 89
all 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
* 21719 17
+ 22232 2274
= 21955 22233
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 22231 22240
imp 22223 22241
* 368 1393
+ 22243 1410
+ 22243 1412
= 22244 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
* 22243 127
+ 22253 1410
* 22243 17
+ 22255 1412
= 22254 22256
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 4853 22263
imp 22252 22264
all 22265
* 368 1398
+ 22267 4857
= 22268 17419
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
* 22267 127
+ 22276 4857
= 22277 22126
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 4867 22284
imp 22275 22285
all 22286
all 22287
spec 22150 3074 22151
spec 22288 3074 22289
spec 22266 142 22290
spec 22242 2400 22291
spec 22162 3074 22163
mp 22214 22292 22293
+ 18724 2272
= 22295 2284
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
all 22300
imp 22301 89
+ 18724 2274
= 4837 22303
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 22302 22310
spec 22184 2400 22185
spec 22311 142 22312
mp 3095 3652 3652
intro 22314
intro 22315
mp 3097 3652 22316
intro 22317
dne 22318
mp 3095 22313 22319
mp 22205 22294 22320
mp 21934 22196 22321
subst 21729 21731 8712 21923 22322
subst 19838 19938 19933 21717 22323
mp 19901 19935 22324
+ 19884 3047
+ 369 3049
= 22326 22327
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
+ 19883 3047
+ 367 3049
= 22335 22336
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
+ 19904 2272
+ 2399 2274
= 22344 22345
imp 22346 89
all 22347
imp 22348 89
imp 22349 89
all 22350
imp 22351 89
+ 19907 2272
= 22353 2284
imp 22354 89
all 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
+ 2399 17
+ 22361 2274
= 19917 22362
imp 22363 89
all 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22360 22369
imp 22352 22370
* 368 18415
+ 18489 22372
* 246 22373
+ 22374 1410
+ 2385 1412
= 22375 22376
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
+ 22374 127
+ 22384 1410
+ 2385 17
+ 22386 1412
= 22385 22387
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 4853 22394
imp 22383 22395
all 22396
* 368 18489
+ 18589 22398
* 246 22399
+ 22400 4857
= 22401 17419
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
all 22406
imp 22407 89
+ 22400 127
+ 22409 4857
= 22410 22010
imp 22411 89
all 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 4867 22417
imp 22408 22418
all 22419
all 22420
spec 22043 19929 22044
spec 22421 2218 22422
spec 22397 19932 22423
spec 22371 2219 22424
+ 246 3047
+ 246 3049
= 22426 22427
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
+ 246 2272
+ 246 2274
= 22435 22436
imp 22437 89
all 22438
imp 22439 89
imp 22440 89
all 22441
imp 22442 89
+ 19903 2272
= 22444 2284
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
+ 2230 2274
= 22344 22452
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
all 22457
imp 22458 89
imp 22451 22459
imp 22443 22460
+ 246 1410
+ 246 1412
= 22462 22463
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
+ 2218 1410
+ 2230 1412
= 22471 22472
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 4853 22479
imp 22470 22480
all 22481
+ 246 4857
= 22483 17419
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
+ 2218 4857
= 22491 22126
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 4867 22498
imp 22490 22499
all 22500
all 22501
spec 22150 246 22151
spec 22502 246 22503
spec 22482 19928 22504
spec 22461 127 22505
spec 22162 246 22163
mp 22434 22506 22507
mp 3057 3652 3652
intro 22509
intro 22510
mp 3071 3652 22511
intro 22512
dne 22513
mp 3057 22508 22514
mp 22343 22425 22515
+ 368 3047
+ 368 3049
= 22517 22518
imp 22519 89
all 22520
imp 22521 89
imp 22522 89
all 22523
imp 22524 89
+ 368 2272
+ 368 2274
= 22526 22527
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
all 22532
imp 22533 89
+ 19906 2272
= 22535 2284
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
+ 2219 2274
= 22353 22543
imp 22544 89
all 22545
imp 22546 89
imp 22547 89
all 22548
imp 22549 89
imp 22542 22550
imp 22534 22551
+ 368 1410
+ 368 1412
= 22553 22554
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
all 22559
imp 22560 89
+ 18381 1410
+ 2219 1412
= 22562 22563
imp 22564 89
all 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
imp 4853 22570
imp 22561 22571
all 22572
+ 368 4857
= 22574 17419
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
all 22579
imp 22580 89
+ 18381 4857
= 22582 22126
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 4867 22589
imp 22581 22590
all 22591
all 22592
spec 22150 368 22151
spec 22593 368 22594
spec 22573 19931 22595
spec 22552 17 22596
spec 22162 368 22163
mp 22525 22597 22598
mp 3069 3652 3652
intro 22600
intro 22601
mp 3071 3652 22602
intro 22603
dne 22604
mp 3069 22599 22605
mp 22334 22516 22606
mp 19893 22325 22607
mp 19812 19882 22608
mp 3107 3652 3652
intro 22610
intro 22611
mp 3118 3652 22612
intro 22613
dne 22614
mp 3107 22609 22615
mp 3131 3652 22616
+ 384 3049
= 3135 22618
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
* 1393 314
+ 22626 3058
+ 22627 2272
+ 18368 2274
= 22628 22629
imp 22630 89
all 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
+ 18368 2272
= 22637 2284
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
all 22642
imp 22643 89
= 22628 2284
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22644 22651
imp 22636 22652
* 1398 288
+ 22654 18271
+ 22655 1410
= 22656 1413
imp 22657 89
all 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
= 22656 1422
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
all 22668
imp 22669 89
imp 4853 22670
imp 22663 22671
all 22672
spec 19878 8722 19879
spec 22673 2231 22674
spec 22653 1 22675
* 246 3060
+ 3046 22677
+ 22678 3047
= 22679 22618
imp 22680 89
all 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
+ 22678 3049
= 3135 22687
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
* 246 19906
+ 19903 22695
+ 22696 2274
= 22628 22697
imp 22698 89
all 22699
imp 22700 89
imp 22701 89
all 22702
imp 22703 89
+ 22696 2272
= 22705 2284
imp 22706 89
all 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
imp 22712 22651
imp 22704 22713
* 246 19931
+ 19928 22715
spec 22673 22716 22674
spec 22714 2231 22717
* 295 2400
* 288 2387
+ 22719 22720
* 355 18543
* 295 18533
+ 22722 22723
= 22724 1
+ 19944 20035
+ 19944 22726
+ 19943 22727
+ 19943 22728
+ 19943 22729
* 246 19963
+ 19960 22731
= 1 22732
= 22732 1
+ 20445 20271
+ 20449 20274
= 22736 1
+ 20444 20271
+ 19943 22738
+ 20448 20274
+ 19945 22740
= 22741 20001
= 22740 1
+ 20443 20271
+ 19943 22744
+ 20447 20274
+ 19945 22746
= 22747 20001
= 22746 1
+ 19945 20271
+ 19943 22750
+ 19980 20274
+ 19945 22752
= 22753 20001
= 22752 1
+ 19945 20270
+ 19944 22756
+ 19980 20273
+ 19988 22758
= 22759 20053
= 22758 1
+ 19944 20146
+ 19988 20148
= 22763 20053
refl 22762
law 22765
subst 22764 20146 20035 20165 22766
spec 20108 19974 20109
subst 22761 22762 22726 22767 22768
refl 22757
law 22770
subst 22760 22756 22726 22769 22771
spec 20108 20270 20109
subst 22755 22757 22727 22772 22773
refl 22751
law 22775
subst 22754 22750 22727 22774 22776
spec 20503 20271 20504
subst 22749 22751 22728 22777 22778
refl 22745
law 22780
subst 22748 22744 22728 22779 22781
spec 20512 20271 20513
subst 22743 22745 22729 22782 22783
refl 22739
law 22785
subst 22742 22738 22729 22784 22786
spec 20521 20271 20522
subst 22737 22739 22730 22787 22788
+ 20445 22715
+ 20449 22731
= 22791 20519
= 22731 1
* 6721 19931
* 6721 19963
= 22795 6743
refl 22794
law 22797
subst 22796 19931 20265 20426 22798
= 22731 20430
refl 22715
law 22801
subst 22800 246 6721 6772 22802
subst 22793 22794 20321 22799 22803
subst 22793 20321 20271 20390 22804
refl 22790
law 22806
subst 22792 22715 20271 22805 22807
+ 1 22731
= 22732 22809
refl 22716
law 22811
subst 22810 19928 20445 20712 22812
subst 22734 22790 22735 22808 22813
subst 22734 22735 22730 22789 22814
subst 22733 22716 22730 22815 22812
+ 19944 19945
+ 19944 22817
+ 22818 21192
+ 19988 19980
+ 19988 22820
+ 22821 21199
= 22822 1
+ 19943 22726
+ 19943 22824
+ 19943 22825
+ 19944 22826
+ 19988 20042
+ 19945 22828
+ 19945 22829
+ 19945 22830
+ 19988 22831
= 22832 1
+ 19944 22825
+ 19943 22834
+ 19988 22830
+ 19945 22836
= 22837 20001
= 22836 1
+ 19944 22824
+ 19943 22840
+ 19988 22829
+ 19945 22842
= 22843 20001
spec 20801 22726 20807
refl 22841
law 22846
subst 22844 22840 22728 22845 22847
spec 20801 22824 20807
subst 22839 22841 22729 22848 22849
refl 22835
law 22851
subst 22838 22834 22729 22850 22852
spec 20801 22825 20807
subst 22833 22835 22730 22853 22854
+ 22817 21192
+ 19944 22856
+ 22820 21199
+ 19988 22858
= 22859 20053
= 22858 1
+ 19943 20035
+ 19943 22862
+ 19943 22863
+ 19944 22864
+ 19945 20042
+ 19945 22866
+ 19945 22867
+ 19988 22868
= 22869 1
+ 19944 22863
+ 19943 22871
+ 19988 22867
+ 19945 22873
= 22874 20001
= 22873 1
+ 19944 22862
+ 19943 22877
+ 19988 22866
+ 19945 22879
= 22880 20001
spec 20801 20035 20807
refl 22878
law 22883
subst 22881 22877 22824 22882 22884
spec 20801 22862 20807
subst 22876 22878 22825 22885 22886
refl 22872
law 22888
subst 22875 22871 22825 22887 22889
spec 20801 22863 20807
subst 22870 22872 22826 22890 22891
+ 19945 21192
+ 19944 22893
+ 19980 21199
+ 19988 22895
= 22896 20053
= 22895 1
+ 19945 21191
+ 19943 22899
+ 19980 21198
+ 19945 22901
= 22902 20001
= 22901 1
+ 19945 21190
+ 19943 22905
+ 19980 21197
+ 19945 22907
= 22908 20001
= 22907 1
+ 19943 20146
+ 19945 20148
= 22912 20001
refl 22911
law 22914
subst 22913 20146 20035 20165 22915
spec 20486 19974 20487
subst 22910 22911 22862 22916 22917
refl 22906
law 22919
subst 22909 22905 22862 22918 22920
spec 20486 21190 20487
subst 22904 22906 22863 22921 22922
refl 22900
law 22924
subst 22903 22899 22863 22923 22925
spec 20486 21191 20487
subst 22898 22900 22864 22926 22927
refl 22894
law 22929
subst 22897 22893 22864 22928 22930
+ 22820 1
= 22932 20107
spec 20315 19945 20316
spec 22933 21192 22934
subst 22861 22894 22865 22931 22935
subst 22861 22865 22826 22892 22936
refl 22857
law 22938
subst 22860 22856 22826 22937 22939
+ 22821 1
+ 19988 22932
= 22941 22942
spec 20315 22817 20316
spec 22943 21192 22944
subst 22823 22857 22827 22940 22945
subst 22823 22827 22730 22855 22946
+ 22818 22720
+ 22821 22723
= 22949 22941
= 22723 1
* 288 21522
* 295 21526
= 22953 1
* 288 21521
+ 16266 22955
* 295 21525
+ 17483 22957
= 22958 1
+ 19943 22955
+ 19945 22957
= 22961 20001
= 22957 1
* 288 21520
+ 16266 22964
* 295 21524
+ 17483 22966
= 22967 1
+ 19943 22964
+ 19945 22966
= 22970 20001
= 22966 1
* 288 6697
+ 16266 22973
* 295 6704
+ 17483 22975
= 22976 1
+ 19943 22973
+ 19945 22975
= 22979 20001
= 22975 1
+ 19930 19930
+ 19962 19962
= 22983 1
+ 8562 19930
+ 19989 19962
= 22986 20072
refl 22985
law 22988
subst 22987 19930 8562 20413 22989
= 22983 20417
refl 22982
law 22992
subst 22991 19930 8562 20413 22993
subst 22984 22985 19974 22990 22994
* 295 6706
+ 19962 1937
= 22996 22997
spec 21352 314 21353
spec 22998 314 22999
subst 22981 22982 19974 22995 23000
refl 22978
law 23002
subst 22980 22973 19974 23001 23003
+ 1 22975
= 22976 23005
refl 22974
law 23007
subst 23006 16266 19943 20691 23008
subst 22977 22978 21190 23004 23009
spec 21348 6697 21354
subst 22972 22974 21190 23010 23011
refl 22969
law 23013
subst 22971 22964 21190 23012 23014
+ 1 22966
= 22967 23016
refl 22965
law 23018
subst 23017 16266 19943 20691 23019
subst 22968 22969 21191 23015 23020
spec 21348 21520 21354
subst 22963 22965 21191 23021 23022
refl 22960
law 23024
subst 22962 22955 21191 23023 23025
+ 1 22957
= 22958 23027
refl 22956
law 23029
subst 23028 16266 19943 20691 23030
subst 22959 22960 21192 23026 23031
spec 21348 21521 21354
subst 22954 22956 21192 23032 23033
= 22723 1937
refl 22720
law 23036
subst 23035 2387 21522 21707 23037
subst 22951 22952 21192 23034 23038
refl 22948
law 23040
subst 22950 22720 21192 23039 23041
+ 1 22723
= 22724 23043
= 22722 1
* 295 21181
* 355 21185
= 23047 1
* 295 21180
+ 17450 23049
* 355 21184
+ 3133 23051
= 23052 1
+ 19944 23049
+ 19988 23051
= 23055 20053
= 23051 1
+ 17450 17483
+ 3133 3044
= 23059 1
+ 19944 17483
+ 19988 3044
= 23062 20053
refl 23061
law 23064
subst 23063 17483 19945 20707 23065
= 23059 21565
refl 23058
law 23068
subst 23067 17450 19944 20422 23069
subst 23060 23061 22817 23066 23070
spec 21593 314 21594
subst 23057 23058 22817 23071 23072
refl 23054
law 23074
subst 23056 23049 22817 23073 23075
+ 1 23051
= 23052 23077
refl 23050
law 23079
subst 23078 17450 19944 20422 23080
subst 23053 23054 22818 23076 23081
spec 21593 21180 21594
subst 23048 23050 22818 23082 23083
= 22722 2651
refl 22719
law 23086
subst 23085 2400 21181 21461 23087
subst 23045 23046 22818 23084 23088
refl 22721
law 23090
subst 23044 22719 22818 23089 23091
subst 22725 22948 22819 23042 23092
subst 22725 22819 22730 22947 23093
subst 22725 22730 22716 22816 23094
* 1393 18724
* 371 18714
+ 23096 23097
+ 23098 2274
= 4837 23099
imp 23100 89
all 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
refl 8722
law 23107
+ 3133 3047
* 355 3075
+ 23110 3049
= 23109 23111
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
+ 3132 3047
* 371 3086
+ 23120 3049
= 23119 23121
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
all 23126
imp 23127 89
+ 22626 2272
+ 23096 2274
= 23129 23130
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
+ 3058 2272
= 23138 2284
imp 23139 89
all 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
+ 23096 17
+ 23146 2274
= 22628 23147
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
all 23152
imp 23153 89
imp 23145 23154
imp 23137 23155
+ 22654 1410
* 1398 18808
+ 23158 1412
= 23157 23159
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
+ 22654 127
+ 23167 1410
+ 23158 17
+ 23169 1412
= 23168 23170
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
all 23175
imp 23176 89
imp 4853 23177
imp 23166 23178
all 23179
* 1173 295
+ 23181 4857
= 23182 17419
imp 23183 89
all 23184
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
+ 23181 127
+ 23190 4857
= 23191 22010
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
imp 4867 23198
imp 23189 23199
all 23200
all 23201
spec 22043 8721 22044
spec 23202 22719 23203
spec 23180 3297 23204
spec 23156 22720 23205
= 23129 22083
imp 23207 89
all 23208
imp 23209 89
imp 23210 89
all 23211
imp 23212 89
imp 22231 23213
imp 22074 23214
spec 22115 142 22153
spec 23215 2400 23216
mp 22065 23217 22164
mp 22205 23218 22320
mp 23128 23206 23219
+ 355 3047
+ 355 3049
= 23221 23222
imp 23223 89
all 23224
imp 23225 89
imp 23226 89
all 23227
imp 23228 89
+ 371 2272
+ 371 2274
= 23230 23231
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
all 23236
imp 23237 89
* 371 17
+ 23239 2274
= 23138 23240
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
all 23245
imp 23246 89
imp 22081 23247
imp 23238 23248
+ 1393 1410
+ 1393 1412
= 23250 23251
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
* 1393 127
+ 23259 1410
+ 22082 1412
= 23260 23261
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 4853 23268
imp 23258 23269
all 23270
+ 1398 4857
= 23272 17419
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
+ 22102 4857
= 23280 22126
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 4867 23287
imp 23279 23288
all 23289
all 23290
spec 22150 288 22151
spec 23291 288 23292
spec 23271 279 23293
spec 23249 2387 23294
spec 22162 288 22163
mp 23229 23295 23296
mp 22056 23297 22194
mp 23118 23220 23298
subst 23106 8722 8722 23108 23299
subst 22651 22721 22716 23095 23300
mp 22694 22718 23301
+ 22677 3047
+ 383 3049
= 23303 23304
imp 23305 89
all 23306
imp 23307 89
imp 23308 89
all 23309
imp 23310 89
= 22444 15008
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
+ 22695 2272
= 23319 2284
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
+ 307 17
+ 23327 2274
= 22705 23328
imp 23329 89
all 23330
imp 23331 89
imp 23332 89
all 23333
imp 23334 89
imp 23326 23335
imp 23318 23336
+ 22373 1410
= 23338 17570
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
+ 22373 127
+ 23346 1410
+ 314 17
+ 23348 1412
= 23347 23349
imp 23350 89
all 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 4853 23356
imp 23345 23357
all 23358
+ 22399 4857
= 23360 17419
imp 23361 89
all 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
+ 22399 127
+ 23368 4857
= 23369 22010
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 4867 23376
imp 23367 23377
all 23378
all 23379
spec 22043 19928 22044
spec 23380 127 23381
spec 23359 22715 23382
spec 23337 2230 23383
mp 3057 23384 22514
= 23319 22452
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 22542 23392
imp 22443 23393
spec 22482 19931 22504
spec 23394 17 23395
mp 22434 23396 22507
mp 3069 23397 22605
mp 23311 23385 23398
mp 22686 23302 23399
mp 22625 22676 23400
mp 3116 3652 3652
intro 23402
intro 23403
mp 3118 3652 23404
intro 23405
dne 23406
mp 3116 23401 23407
mp 3142 22617 23408
intro 23409
intro 23410
intro 23411
intro 23412
gen 23413
gen 23414
gen 23415
gen 23416
gen 23417
gen 23418
gen 23419
gen 23420
gen 23421
gen 23422
gen 23423
mp 3159 19804 23424
intro 23425
* 368 3026
+ 15916 23427
+ 23428 1552
= 23429 1662
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
* 368 12770
+ 10253 23437
* 5 0
* 368 23439
+ 3027 23440
= 23441 1
+ 5 0
add0 5
law 23444
+ 5 23437
+ 17 23440
= 23447 25
= 23440 1
* 6788 12770
* 6788 23439
= 23451 6817
mul0 1
law 23453
refl 23450
law 23455
subst 23452 12770 0 23454 23456
* 1 23439
= 23440 23458
refl 23437
law 23460
subst 23459 368 6788 6904 23461
subst 23449 23450 7302 23457 23462
subst 23449 7302 0 7304 23463
refl 23446
law 23465
subst 23448 23437 0 23464 23466
+ 1 23440
= 23441 23468
refl 23438
law 23470
subst 23469 10253 5 10260 23471
subst 23442 23446 23443 23467 23472
subst 23442 23443 5 23445 23473
+ 17 1552
+ 23428 1555
= 23475 23476
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
= 23475 1662
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
spec 2095 17 3652
spec 23490 23438 23491
subst 23483 23438 23438 23471 23492
subst 23436 23438 5 23474 23493
mp 3025 3652 23494
+ 7942 3014
+ 23496 1552
= 23497 1662
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
+ 23439 52
+ 3015 10253
= 23506 1
spec 3 1 3652
+ 0 52
+ 0 10253
= 23510 2
spec 53 1 3652
refl 23509
law 23513
subst 23511 52 1 23512 23514
+ 1 10253
= 23506 23516
mul0 5
law 23518
refl 23505
law 23520
subst 23517 23439 0 23519 23521
subst 23507 23509 2 23515 23522
subst 23507 2 1 23508 23523
+ 23496 1555
= 23475 23525
imp 23526 89
all 23527
imp 23528 89
imp 23529 89
all 23530
imp 23531 89
spec 23490 23505 23491
subst 23532 23505 23505 23521 23533
subst 23504 23505 1 23524 23534
mp 3036 23495 23535
intro 23536
gen 23537
gen 23538
gen 23539
mp 3042 23426 23540
intro 23541
imp 2162 3008
all 23543
all 23544
imp 3011 23545
all 23546
+ 2910 535
+ 2984 537
= 23548 23549
imp 23550 89
all 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 2355 23556
all 23557
all 23558
ind 3011
+ 2930 1552
= 23561 3001
imp 23562 89
all 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
mp 2357 3652 12049
intro 23569
dne 23570
subst 11916 1 0 23571 4924
+ 1939 1552
+ 51 4960
+ 23574 1555
= 23573 23575
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
all 23580
imp 23581 89
mp 2357 3652 12059
intro 23583
dne 23584
subst 508 5 51 23585 7284
+ 12582 1552
= 23587 1662
imp 23588 89
all 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
= 12582 1
= 1 23574
= 23574 1
= 23574 263
refl 23574
law 23599
subst 23598 4960 0 7318 23600
subst 23597 6759 51 6763 23601
subst 23596 23574 51 23602 23600
subst 23595 51 23574 23603 12587
+ 12582 1555
= 23475 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
refl 12582
law 23613
spec 23490 12582 23491
subst 23612 12582 12582 23614 23615
subst 23594 12582 23574 23604 23616
subst 23582 51 5 23586 23617
subst 23568 0 1 23572 23618
intro 23619
imp 11922 11963
imp 23621 89
imp 23622 89
imp 278 23623
imp 23624 89
imp 23625 89
imp 262 23626
imp 23627 89
imp 23628 89
all 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 23640 11986
imp 11948 2335
imp 23642 89
imp 23643 89
imp 278 23644
imp 23645 89
imp 23646 89
imp 262 23647
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
imp 23661 2358
all 23662
spec 2361 17 3652
spec 23663 5 23664
spec 23641 1 23665
mp 2355 23666 3652
mp 2358 23620 23667
intro 23668
gen 23669
gen 23670
mp 23559 23560 23671
= 281 5332
imp 23673 89
all 23674
imp 23675 89
imp 23676 11475
all 23677
all 23678
all 23679
all 23680
all 23681
* 12127 127
s 23683
= 1246 23684
imp 23685 89
all 23686
imp 23687 89
* 1 23684
+ 23689 314
= 142 23690
imp 23691 89
all 23692
imp 23693 89
imp 23694 89
imp 23688 23695
imp 23696 89
= 281 12129
imp 23698 89
all 23699
imp 23700 89
+ 12134 279
= 17 23702
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
imp 23701 23707
imp 23708 89
imp 23709 89
imp 23697 23710
imp 23711 89
imp 23712 89
imp 23682 23713
imp 23714 89
imp 23715 89
imp 278 23716
imp 23717 89
imp 23718 89
imp 262 23719
imp 23720 89
imp 23721 89
all 23722
imp 23723 89
imp 23724 89
all 23725
imp 23726 89
imp 23727 89
all 23728
imp 23729 89
imp 23730 89
all 23731
imp 23732 89
imp 8047 3733
all 23734
all 23735
all 23736
all 23737
all 23738
imp 23739 10664
imp 23740 89
imp 23741 89
imp 278 23742
imp 23743 89
imp 23744 89
imp 262 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 11411 2371
imp 23760 89
= 11424 2402
imp 23762 89
all 23763
imp 23764 89
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 11423 23769
imp 23770 89
imp 23771 89
imp 23761 23772
imp 23773 89
imp 23774 89
imp 23759 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23733 23783
= 287 288
imp 23785 89
all 23786
imp 23787 89
imp 23788 11602
imp 23789 89
+ 279 1937
= 11605 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
all 23796
imp 23797 89
imp 23798 11623
imp 23799 89
imp 23800 89
imp 23790 23801
imp 23802 89
imp 23803 89
imp 16450 23804
imp 23805 89
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
imp 1383 23812
all 23813
all 11726
spec 2259 127 3652
spec 23815 17 23816
spec 23814 5 23817
spec 23784 1 23818
mp 2162 23819 3652
+ 2930 679
+ 15020 681
= 23821 23822
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
+ 2928 1293
+ 2932 1295
= 23830 23831
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
+ 2910 1293
+ 2984 1295
= 23839 23840
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
+ 2930 2388
+ 15020 2390
= 23848 23849
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
+ 18382 2388
= 23857 11416
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
all 23862
imp 23863 89
+ 18391 2388
= 23865 2421
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
imp 23864 23873
imp 23874 89
+ 7234 2388
+ 2984 2390
= 23876 23877
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
imp 23875 23884
imp 23856 23885
+ 2928 3581
+ 2932 1937
= 23887 23888
imp 23889 89
all 23890
imp 23891 89
imp 23892 89
all 23893
imp 23894 89
+ 370 3581
= 23896 16240
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
+ 384 3581
= 23904 12320
imp 23905 89
all 23906
imp 23907 89
imp 23908 89
all 23909
imp 23910 89
imp 23911 89
imp 23903 23912
imp 23913 89
+ 2910 3581
+ 2984 1937
= 23915 23916
imp 23917 89
all 23918
imp 23919 89
imp 23920 89
all 23921
imp 23922 89
imp 23914 23923
imp 23895 23924
all 23925
+ 7234 3301
+ 2932 2651
= 23927 23928
imp 23929 89
all 23930
imp 23931 89
imp 23932 89
all 23933
imp 23934 89
+ 18556 3301
= 23936 3303
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
+ 18565 3301
= 23944 3315
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
imp 23943 23952
imp 23953 89
+ 2910 3301
+ 2984 2651
= 23955 23956
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23954 23963
imp 23935 23964
all 23965
all 23966
+ 2928 372
= 23968 9804
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
all 23973
imp 23974 89
+ 2910 372
+ 2984 374
= 23976 23977
imp 23978 89
all 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 396 23984
imp 23975 23985
all 23986
all 23987
all 23988
spec 2998 279 3652
spec 23989 5 23990
spec 23967 1 23991
spec 23926 127 23992
spec 23886 17 23993
= 1246 8055
imp 23995 89
all 23996
imp 23997 89
+ 8060 314
= 142 23999
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
imp 23998 24004
imp 24005 89
imp 24006 10661
imp 24007 89
imp 24008 89
imp 23739 24009
imp 24010 89
imp 24011 89
imp 278 24012
imp 24013 89
imp 24014 89
imp 262 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 24026 89
all 24027
imp 24028 89
= 23848 23877
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24029 24036
imp 16450 23923
all 24038
spec 24039 5 3652
spec 24037 1 24040
mp 2210 24041 3652
mp 23847 23994 24042
mp 2243 24043 3652
intro 24044
mp 2243 3652 3652
intro 24046
intro 24047
mp 2245 3652 24048
intro 24049
dne 24050
mp 2243 24045 24051
intro 24052
mp 2217 3652 3652
intro 24054
intro 24055
mp 2245 3652 24056
intro 24057
dne 24058
mp 2217 24053 24059
intro 24060
mp 2246 3652 3652
intro 24062
intro 24063
mp 2248 3652 24064
intro 24065
dne 24066
mp 2246 24061 24067
intro 24068
mp 2210 3652 3652
intro 24070
intro 24071
mp 2248 3652 24072
intro 24073
dne 24074
mp 2210 24069 24075
intro 24076
mp 2249 24077 3652
mp 23838 3652 24078
intro 24079
gen 24080
mp 2251 3652 24081
intro 24082
dne 24083
mp 23829 3652 24084
intro 24085
gen 24086
mp 2254 23820 24087
intro 24088
dne 24089
intro 24090
gen 24091
gen 24092
intro 24093
gen 24094
mp 23547 23672 24095
gen 24096
mp 3013 23542 24097
intro 24098
* 370 370
+ 24100 679
= 24101 2985
imp 24102 89
all 24103
imp 24104 89
imp 24105 89
all 24106
imp 24107 89
+ 24100 681
= 2982 24109
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
all 24114
imp 24115 89
+ 2930 1293
* 18359 18359
+ 24118 1295
= 24117 24119
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
all 24124
imp 24125 89
+ 24118 1293
= 24127 1305
imp 24128 89
all 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
= 24117 1305
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 24134 24141
imp 24126 24142
* 368 2801
+ 51 24144
+ 2928 2388
= 24146 2413
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
all 24151
imp 24152 89
+ 127 2388
= 24154 2421
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
all 24159
imp 24160 89
= 24146 2421
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
imp 24161 24168
imp 24153 24169
all 24170
* 2220 2220
= 3582 16240
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
= 3582 12320
imp 24180 89
all 24181
imp 24182 89
imp 24183 89
all 24184
imp 24185 89
imp 12415 24186
imp 24179 24187
all 24188
all 24189
spec 1681 142 3652
spec 24190 802 24191
spec 24171 24172 24192
spec 24143 24145 24193
+ 370 681
= 2062 24195
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
+ 18359 1295
= 12386 24203
imp 24204 89
all 24205
imp 24206 89
imp 24207 89
all 24208
imp 24209 89
= 12386 1305
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
all 24215
imp 24216 89
* 18359 17
+ 24218 1295
= 24117 24219
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24217 24226
imp 24210 24227
+ 2387 2390
= 12399 24229
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
all 24234
imp 24235 89
+ 2070 2388
* 2387 17
+ 24238 2390
= 24237 24239
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
all 24244
imp 24245 89
imp 24161 24246
imp 24236 24247
all 24248
+ 307 3581
= 24250 11615
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
+ 14459 3581
+ 161 1937
= 24258 24259
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 12415 24266
imp 24257 24267
all 24268
all 24269
= 13514 11702
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
+ 2070 3301
+ 161 2651
= 24278 24279
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 12352 24286
imp 24277 24287
all 24288
all 24289
all 24290
spec 2085 142 3652
spec 24291 5 24292
spec 24270 2220 24293
spec 24249 5 24294
spec 24228 2220 24295
+ 18359 1293
= 24297 1305
imp 24298 89
all 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
+ 17 1293
= 24305 24203
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 24304 24312
= 12445 2413
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
imp 24161 24320
all 24321
spec 557 142 3652
spec 24322 2220 24323
spec 24313 5 24324
mp 689 3652 3652
intro 24326
intro 24327
mp 700 3652 24328
intro 24329
dne 24330
mp 689 24325 24331
mp 24202 24296 24332
mp 24202 24333 24332
mp 24116 24194 24334
* 384 384
* 368 24336
+ 51 24337
+ 24338 679
= 24339 2985
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
+ 24338 681
= 24101 24347
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
* 18368 18368
* 368 24355
+ 51 24356
+ 24357 1295
= 24127 24358
imp 24359 89
all 24360
imp 24361 89
imp 24362 89
all 24363
imp 24364 89
+ 24357 1293
= 24366 1305
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
imp 24373 24134
imp 24365 24374
* 2387 2387
+ 24376 2388
= 24377 2413
imp 24378 89
all 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
= 24377 2421
imp 24385 89
all 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
imp 24161 24391
imp 24384 24392
all 24393
* 2231 2231
* 368 24395
+ 51 24396
spec 24190 24172 24191
spec 24394 24397 24398
spec 24375 24145 24399
+ 2931 24100
+ 24401 679
+ 2931 24338
+ 24403 681
= 24402 24404
imp 24405 89
all 24406
imp 24407 89
imp 24408 89
all 24409
imp 24410 89
+ 17 24118
+ 24412 1293
+ 17 24357
+ 24414 1295
= 24413 24415
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
imp 24422 24365
+ 17 24376
+ 24424 2388
+ 1554 2390
= 24425 24426
imp 24427 89
all 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
imp 24433 24384
all 24434
+ 1551 3581
+ 1554 1937
= 24436 24437
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 24179
all 24445
all 24446
spec 1576 142 3652
spec 24447 24172 24448
spec 24435 24397 24449
spec 24423 2983 24450
+ 7954 24118
+ 24452 1293
= 24453 1305
imp 24454 89
all 24455
imp 24456 89
imp 24457 89
all 24458
imp 24459 89
+ 24396 2984
+ 2983 24397
* 18391 18391
* 368 24463
+ 24464 15020
= 24465 1
+ 2910 2910
+ 2910 24467
+ 1809 24468
+ 1809 24469
+ 1809 24470
+ 1809 24471
+ 1809 24472
+ 1809 24473
+ 1809 24474
+ 1809 24475
+ 1809 24476
+ 1809 24477
+ 1809 24478
+ 1809 24479
+ 1939 24480
+ 1939 24481
+ 1939 24482
+ 1939 24483
+ 1939 24484
+ 1939 24485
+ 1939 24486
+ 1939 24487
+ 1939 24488
+ 1939 24489
+ 1939 24490
+ 1939 24491
+ 1939 24492
+ 1939 24493
+ 1939 24494
+ 51 24495
+ 51 24464
+ 9590 24497
= 1 24498
= 24498 1
+ 51 24492
+ 9594 24501
+ 2930 2930
+ 2930 24503
+ 15039 24504
+ 15039 24505
+ 15039 24506
+ 15039 24507
+ 15039 24508
+ 15039 24509
+ 15039 24510
+ 15039 24511
+ 15039 24512
+ 15039 24513
+ 15039 24514
+ 15039 24515
+ 2910 24516
+ 2910 24517
+ 2910 24518
+ 2910 24519
+ 2910 24520
+ 2910 24521
+ 2910 24522
+ 2910 24523
+ 2910 24524
+ 2910 24525
+ 2910 24526
+ 2910 24527
+ 51 24528
+ 24468 24529
= 24530 1
+ 51 24494
+ 1939 24532
+ 2910 263
+ 51 9609
= 24534 24535
+ 2930 8
+ 2930 1
+ 5 24538
= 24537 24539
all 24540
spec 34 1939 3652
spec 24541 51 24542
spec 24536 24494 24543
+ 9593 24501
+ 1939 24545
+ 24467 24529
+ 2910 24547
= 24548 9609
= 24547 1
+ 51 24493
+ 1939 24551
spec 24536 24493 24543
+ 1939 24501
+ 1939 24554
+ 2910 24529
+ 2910 24556
= 24557 9609
spec 24536 24492 24543
refl 24555
law 24560
subst 24558 24554 24551 24559 24561
+ 24467 1
+ 2910 9609
= 24563 24564
+ 2930 5
+ 24566 1
= 24567 24537
all 24568
spec 23 1939 3652
spec 24569 1939 24570
spec 24565 24501 24571
subst 24550 24555 24552 24562 24572
subst 24550 24552 24532 24553 24573
refl 24546
law 24575
subst 24549 24545 24532 24574 24576
+ 24468 1
+ 2910 24563
= 24578 24579
spec 24569 9593 24570
spec 24580 24501 24581
subst 24531 24546 24533 24577 24582
subst 24531 24533 24496 24544 24583
+ 9594 24397
+ 24468 24497
= 24586 24578
= 24497 263
= 24464 1
+ 1809 2910
+ 1809 24590
+ 1809 24591
+ 1809 24592
+ 1939 24593
+ 1939 24594
+ 1939 24595
+ 1939 24596
* 6788 24597
+ 15039 2930
+ 15039 24599
+ 15039 24600
+ 15039 24601
+ 2910 24602
+ 2910 24603
+ 2910 24604
+ 2910 24605
* 6788 24606
= 24607 1
+ 1809 24467
+ 1809 24609
+ 1809 24610
+ 1809 24611
+ 1809 24612
+ 1809 24613
+ 1809 24614
+ 1809 24615
+ 1939 24616
+ 1939 24617
+ 1939 24618
+ 1939 24619
+ 1939 24620
+ 1939 24621
+ 1939 24622
+ 1939 24623
+ 24597 24624
+ 15039 24503
+ 15039 24626
+ 15039 24627
+ 15039 24628
+ 15039 24629
+ 15039 24630
+ 15039 24631
+ 15039 24632
+ 2910 24633
+ 2910 24634
+ 2910 24635
+ 2910 24636
+ 2910 24637
+ 2910 24638
+ 2910 24639
+ 2910 24640
+ 24606 24641
= 24642 1
+ 24596 24624
+ 1939 24644
+ 24605 24641
+ 2910 24646
= 24647 9609
= 24646 1
+ 24595 24624
+ 1939 24650
+ 24604 24641
+ 2910 24652
= 24653 9609
= 24652 1
+ 24594 24624
+ 1939 24656
+ 24603 24641
+ 2910 24658
= 24659 9609
= 24658 1
+ 24593 24624
+ 1939 24662
+ 24602 24641
+ 2910 24664
= 24665 9609
= 24664 1
+ 1939 24479
+ 1939 24668
+ 1939 24669
+ 1939 24670
+ 1939 24671
+ 1939 24672
+ 1939 24673
+ 1939 24674
+ 1809 24675
+ 2910 24515
+ 2910 24677
+ 2910 24678
+ 2910 24679
+ 2910 24680
+ 2910 24681
+ 2910 24682
+ 2910 24683
+ 15039 24684
= 24685 1
+ 1809 24674
+ 1939 24687
+ 15039 24683
+ 2910 24689
= 24690 9609
= 24689 1
+ 1809 24673
+ 1939 24693
+ 15039 24682
+ 2910 24695
= 24696 9609
= 24695 1
+ 1809 24672
+ 1939 24699
+ 15039 24681
+ 2910 24701
= 24702 9609
= 24701 1
+ 1809 24671
+ 1939 24705
+ 15039 24680
+ 2910 24707
= 24708 9609
= 24707 1
+ 1809 24670
+ 1939 24711
+ 15039 24679
+ 2910 24713
= 24714 9609
= 24713 1
+ 1809 24669
+ 1939 24717
+ 15039 24678
+ 2910 24719
= 24720 9609
= 24719 1
+ 1809 24668
+ 1939 24723
+ 15039 24677
+ 2910 24725
= 24726 9609
+ 15039 9609
+ 15039 1
+ 2910 24729
= 24728 24730
+ 2951 8
+ 2951 1
+ 5 24733
= 24732 24734
all 24735
spec 34 1809 3652
spec 24736 1939 24737
spec 24731 24479 24738
refl 24724
law 24740
subst 24727 24723 24481 24739 24741
spec 24731 24668 24738
subst 24722 24724 24482 24742 24743
refl 24718
law 24745
subst 24721 24717 24482 24744 24746
spec 24731 24669 24738
subst 24716 24718 24483 24747 24748
refl 24712
law 24750
subst 24715 24711 24483 24749 24751
spec 24731 24670 24738
subst 24710 24712 24484 24752 24753
refl 24706
law 24755
subst 24709 24705 24484 24754 24756
spec 24731 24671 24738
subst 24704 24706 24485 24757 24758
refl 24700
law 24760
subst 24703 24699 24485 24759 24761
spec 24731 24672 24738
subst 24698 24700 24486 24762 24763
refl 24694
law 24765
subst 24697 24693 24486 24764 24766
spec 24731 24673 24738
subst 24692 24694 24487 24767 24768
refl 24688
law 24770
subst 24691 24687 24487 24769 24771
spec 24731 24674 24738
subst 24686 24688 24488 24772 24773
+ 24592 24624
+ 1809 24775
+ 24601 24641
+ 15039 24777
= 24778 24729
= 24777 1
+ 1939 24478
+ 1939 24781
+ 1939 24782
+ 1939 24783
+ 1939 24784
+ 1939 24785
+ 1939 24786
+ 1939 24787
+ 1809 24788
+ 2910 24514
+ 2910 24790
+ 2910 24791
+ 2910 24792
+ 2910 24793
+ 2910 24794
+ 2910 24795
+ 2910 24796
+ 15039 24797
= 24798 1
+ 1809 24787
+ 1939 24800
+ 15039 24796
+ 2910 24802
= 24803 9609
= 24802 1
+ 1809 24786
+ 1939 24806
+ 15039 24795
+ 2910 24808
= 24809 9609
= 24808 1
+ 1809 24785
+ 1939 24812
+ 15039 24794
+ 2910 24814
= 24815 9609
= 24814 1
+ 1809 24784
+ 1939 24818
+ 15039 24793
+ 2910 24820
= 24821 9609
= 24820 1
+ 1809 24783
+ 1939 24824
+ 15039 24792
+ 2910 24826
= 24827 9609
= 24826 1
+ 1809 24782
+ 1939 24830
+ 15039 24791
+ 2910 24832
= 24833 9609
= 24832 1
+ 1809 24781
+ 1939 24836
+ 15039 24790
+ 2910 24838
= 24839 9609
spec 24731 24478 24738
refl 24837
law 24842
subst 24840 24836 24668 24841 24843
spec 24731 24781 24738
subst 24835 24837 24669 24844 24845
refl 24831
law 24847
subst 24834 24830 24669 24846 24848
spec 24731 24782 24738
subst 24829 24831 24670 24849 24850
refl 24825
law 24852
subst 24828 24824 24670 24851 24853
spec 24731 24783 24738
subst 24823 24825 24671 24854 24855
refl 24819
law 24857
subst 24822 24818 24671 24856 24858
spec 24731 24784 24738
subst 24817 24819 24672 24859 24860
refl 24813
law 24862
subst 24816 24812 24672 24861 24863
spec 24731 24785 24738
subst 24811 24813 24673 24864 24865
refl 24807
law 24867
subst 24810 24806 24673 24866 24868
spec 24731 24786 24738
subst 24805 24807 24674 24869 24870
refl 24801
law 24872
subst 24804 24800 24674 24871 24873
spec 24731 24787 24738
subst 24799 24801 24675 24874 24875
+ 24591 24624
+ 1809 24877
+ 24600 24641
+ 15039 24879
= 24880 24729
= 24879 1
+ 1939 24477
+ 1939 24883
+ 1939 24884
+ 1939 24885
+ 1939 24886
+ 1939 24887
+ 1939 24888
+ 1939 24889
+ 1809 24890
+ 2910 24513
+ 2910 24892
+ 2910 24893
+ 2910 24894
+ 2910 24895
+ 2910 24896
+ 2910 24897
+ 2910 24898
+ 15039 24899
= 24900 1
+ 1809 24889
+ 1939 24902
+ 15039 24898
+ 2910 24904
= 24905 9609
= 24904 1
+ 1809 24888
+ 1939 24908
+ 15039 24897
+ 2910 24910
= 24911 9609
= 24910 1
+ 1809 24887
+ 1939 24914
+ 15039 24896
+ 2910 24916
= 24917 9609
= 24916 1
+ 1809 24886
+ 1939 24920
+ 15039 24895
+ 2910 24922
= 24923 9609
= 24922 1
+ 1809 24885
+ 1939 24926
+ 15039 24894
+ 2910 24928
= 24929 9609
= 24928 1
+ 1809 24884
+ 1939 24932
+ 15039 24893
+ 2910 24934
= 24935 9609
= 24934 1
+ 1809 24883
+ 1939 24938
+ 15039 24892
+ 2910 24940
= 24941 9609
spec 24731 24477 24738
refl 24939
law 24944
subst 24942 24938 24781 24943 24945
spec 24731 24883 24738
subst 24937 24939 24782 24946 24947
refl 24933
law 24949
subst 24936 24932 24782 24948 24950
spec 24731 24884 24738
subst 24931 24933 24783 24951 24952
refl 24927
law 24954
subst 24930 24926 24783 24953 24955
spec 24731 24885 24738
subst 24925 24927 24784 24956 24957
refl 24921
law 24959
subst 24924 24920 24784 24958 24960
spec 24731 24886 24738
subst 24919 24921 24785 24961 24962
refl 24915
law 24964
subst 24918 24914 24785 24963 24965
spec 24731 24887 24738
subst 24913 24915 24786 24966 24967
refl 24909
law 24969
subst 24912 24908 24786 24968 24970
spec 24731 24888 24738
subst 24907 24909 24787 24971 24972
refl 24903
law 24974
subst 24906 24902 24787 24973 24975
spec 24731 24889 24738
subst 24901 24903 24788 24976 24977
+ 24590 24624
+ 1809 24979
+ 24599 24641
+ 15039 24981
= 24982 24729
= 24981 1
+ 1939 24476
+ 1939 24985
+ 1939 24986
+ 1939 24987
+ 1939 24988
+ 1939 24989
+ 1939 24990
+ 1939 24991
+ 1809 24992
+ 2910 24512
+ 2910 24994
+ 2910 24995
+ 2910 24996
+ 2910 24997
+ 2910 24998
+ 2910 24999
+ 2910 25000
+ 15039 25001
= 25002 1
+ 1809 24991
+ 1939 25004
+ 15039 25000
+ 2910 25006
= 25007 9609
= 25006 1
+ 1809 24990
+ 1939 25010
+ 15039 24999
+ 2910 25012
= 25013 9609
= 25012 1
+ 1809 24989
+ 1939 25016
+ 15039 24998
+ 2910 25018
= 25019 9609
= 25018 1
+ 1809 24988
+ 1939 25022
+ 15039 24997
+ 2910 25024
= 25025 9609
= 25024 1
+ 1809 24987
+ 1939 25028
+ 15039 24996
+ 2910 25030
= 25031 9609
= 25030 1
+ 1809 24986
+ 1939 25034
+ 15039 24995
+ 2910 25036
= 25037 9609
= 25036 1
+ 1809 24985
+ 1939 25040
+ 15039 24994
+ 2910 25042
= 25043 9609
spec 24731 24476 24738
refl 25041
law 25046
subst 25044 25040 24883 25045 25047
spec 24731 24985 24738
subst 25039 25041 24884 25048 25049
refl 25035
law 25051
subst 25038 25034 24884 25050 25052
spec 24731 24986 24738
subst 25033 25035 24885 25053 25054
refl 25029
law 25056
subst 25032 25028 24885 25055 25057
spec 24731 24987 24738
subst 25027 25029 24886 25058 25059
refl 25023
law 25061
subst 25026 25022 24886 25060 25062
spec 24731 24988 24738
subst 25021 25023 24887 25063 25064
refl 25017
law 25066
subst 25020 25016 24887 25065 25067
spec 24731 24989 24738
subst 25015 25017 24888 25068 25069
refl 25011
law 25071
subst 25014 25010 24888 25070 25072
spec 24731 24990 24738
subst 25009 25011 24889 25073 25074
refl 25005
law 25076
subst 25008 25004 24889 25075 25077
spec 24731 24991 24738
subst 25003 25005 24890 25078 25079
+ 2910 24624
+ 1809 25081
+ 2930 24641
+ 15039 25083
= 25084 24729
= 25083 1
+ 2910 24623
+ 1939 25087
+ 2930 24640
+ 2910 25089
= 25090 9609
= 25089 1
+ 2910 24622
+ 1939 25093
+ 2930 24639
+ 2910 25095
= 25096 9609
= 25095 1
+ 2910 24621
+ 1939 25099
+ 2930 24638
+ 2910 25101
= 25102 9609
= 25101 1
+ 2910 24620
+ 1939 25105
+ 2930 24637
+ 2910 25107
= 25108 9609
= 25107 1
+ 2910 24619
+ 1939 25111
+ 2930 24636
+ 2910 25113
= 25114 9609
= 25113 1
+ 2910 24618
+ 1939 25117
+ 2930 24635
+ 2910 25119
= 25120 9609
= 25119 1
+ 2910 24617
+ 1939 25123
+ 2930 24634
+ 2910 25125
= 25126 9609
= 25125 1
+ 2910 24616
+ 1939 25129
+ 2930 24633
+ 2910 25131
= 25132 9609
= 25131 1
+ 2910 24615
+ 1809 25135
+ 2930 24632
+ 15039 25137
= 25138 24729
= 25137 1
+ 2910 24614
+ 1809 25141
+ 2930 24631
+ 15039 25143
= 25144 24729
= 25143 1
+ 2910 24613
+ 1809 25147
+ 2930 24630
+ 15039 25149
= 25150 24729
= 25149 1
+ 2910 24612
+ 1809 25153
+ 2930 24629
+ 15039 25155
= 25156 24729
= 25155 1
+ 2910 24611
+ 1809 25159
+ 2930 24628
+ 15039 25161
= 25162 24729
= 25161 1
+ 2910 24610
+ 1809 25165
+ 2930 24627
+ 15039 25167
= 25168 24729
= 25167 1
+ 2910 24609
+ 1809 25171
+ 2930 24626
+ 15039 25173
= 25174 24729
+ 2930 24729
+ 15039 24538
= 25176 25177
+ 2928 8
+ 2928 1
+ 5 25180
= 25179 25181
all 25182
spec 34 2910 3652
spec 25183 1809 25184
spec 25178 24467 25185
refl 25172
law 25187
subst 25175 25171 24469 25186 25188
spec 25178 24609 25185
subst 25170 25172 24470 25189 25190
refl 25166
law 25192
subst 25169 25165 24470 25191 25193
spec 25178 24610 25185
subst 25164 25166 24471 25194 25195
refl 25160
law 25197
subst 25163 25159 24471 25196 25198
spec 25178 24611 25185
subst 25158 25160 24472 25199 25200
refl 25154
law 25202
subst 25157 25153 24472 25201 25203
spec 25178 24612 25185
subst 25152 25154 24473 25204 25205
refl 25148
law 25207
subst 25151 25147 24473 25206 25208
spec 25178 24613 25185
subst 25146 25148 24474 25209 25210
refl 25142
law 25212
subst 25145 25141 24474 25211 25213
spec 25178 24614 25185
subst 25140 25142 24475 25214 25215
refl 25136
law 25217
subst 25139 25135 24475 25216 25218
spec 25178 24615 25185
subst 25134 25136 24476 25219 25220
refl 25130
law 25222
subst 25133 25129 24476 25221 25223
+ 2930 9609
+ 2910 24538
= 25225 25226
spec 25183 1939 25184
spec 25227 24616 25228
subst 25128 25130 24985 25224 25229
refl 25124
law 25231
subst 25127 25123 24985 25230 25232
spec 25227 24617 25228
subst 25122 25124 24986 25233 25234
refl 25118
law 25236
subst 25121 25117 24986 25235 25237
spec 25227 24618 25228
subst 25116 25118 24987 25238 25239
refl 25112
law 25241
subst 25115 25111 24987 25240 25242
spec 25227 24619 25228
subst 25110 25112 24988 25243 25244
refl 25106
law 25246
subst 25109 25105 24988 25245 25247
spec 25227 24620 25228
subst 25104 25106 24989 25248 25249
refl 25100
law 25251
subst 25103 25099 24989 25250 25252
spec 25227 24621 25228
subst 25098 25100 24990 25253 25254
refl 25094
law 25256
subst 25097 25093 24990 25255 25257
spec 25227 24622 25228
subst 25092 25094 24991 25258 25259
refl 25088
law 25261
subst 25091 25087 24991 25260 25262
spec 25227 24623 25228
subst 25086 25088 24992 25263 25264
refl 25082
law 25266
subst 25085 25081 24992 25265 25267
+ 24599 1
= 25269 25177
+ 2951 5
+ 25271 1
= 25272 24732
all 25273
spec 23 1809 3652
spec 25274 2910 25275
spec 25270 24624 25276
subst 24984 25082 24993 25268 25277
subst 24984 24993 24890 25080 25278
refl 24980
law 25280
subst 24983 24979 24890 25279 25281
+ 24600 1
+ 15039 25269
= 25283 25284
spec 25274 24590 25275
spec 25285 24624 25286
subst 24882 24980 24891 25282 25287
subst 24882 24891 24788 24978 25288
refl 24878
law 25290
subst 24881 24877 24788 25289 25291
+ 24601 1
+ 15039 25283
= 25293 25294
spec 25274 24591 25275
spec 25295 24624 25296
subst 24780 24878 24789 25292 25297
subst 24780 24789 24675 24876 25298
refl 24776
law 25300
subst 24779 24775 24675 25299 25301
+ 24602 1
+ 15039 25293
= 25303 25304
spec 25274 24592 25275
spec 25305 24624 25306
subst 24667 24776 24676 25302 25307
subst 24667 24676 24488 24774 25308
refl 24663
law 25310
subst 24666 24662 24488 25309 25311
+ 24603 1
+ 2910 25303
= 25313 25314
spec 24569 24593 24570
spec 25315 24624 25316
subst 24661 24663 24489 25312 25317
refl 24657
law 25319
subst 24660 24656 24489 25318 25320
+ 24604 1
+ 2910 25313
= 25322 25323
spec 24569 24594 24570
spec 25324 24624 25325
subst 24655 24657 24490 25321 25326
refl 24651
law 25328
subst 24654 24650 24490 25327 25329
+ 24605 1
+ 2910 25322
= 25331 25332
spec 24569 24595 24570
spec 25333 24624 25334
subst 24649 24651 24491 25330 25335
refl 24645
law 25337
subst 24648 24644 24491 25336 25338
+ 24606 1
+ 2910 25331
= 25340 25341
spec 24569 24596 24570
spec 25342 24624 25343
subst 24643 24645 24492 25339 25344
* 51 24597
* 6721 24597
+ 25346 25347
* 51 24606
* 6721 24606
+ 25349 25350
= 25351 1
+ 24597 25347
+ 24606 25350
= 25354 25340
= 25350 1
+ 24597 24597
+ 24606 24606
= 25358 1
+ 24596 24597
+ 1939 25360
+ 24605 24606
+ 2910 25362
= 25363 9609
= 25362 1
+ 24595 24597
+ 1939 25366
+ 24604 24606
+ 2910 25368
= 25369 9609
= 25368 1
+ 24594 24597
+ 1939 25372
+ 24603 24606
+ 2910 25374
= 25375 9609
= 25374 1
+ 24593 24597
+ 1939 25378
+ 24602 24606
+ 2910 25380
= 25381 9609
= 25380 1
+ 1939 24615
+ 1939 25384
+ 1939 25385
+ 1939 25386
+ 1809 25387
+ 2910 24632
+ 2910 25389
+ 2910 25390
+ 2910 25391
+ 15039 25392
= 25393 1
+ 1809 25386
+ 1939 25395
+ 15039 25391
+ 2910 25397
= 25398 9609
= 25397 1
+ 1809 25385
+ 1939 25401
+ 15039 25390
+ 2910 25403
= 25404 9609
= 25403 1
+ 1809 25384
+ 1939 25407
+ 15039 25389
+ 2910 25409
= 25410 9609
spec 24731 24615 24738
refl 25408
law 25413
subst 25411 25407 24617 25412 25414
spec 24731 25384 24738
subst 25406 25408 24618 25415 25416
refl 25402
law 25418
subst 25405 25401 24618 25417 25419
spec 24731 25385 24738
subst 25400 25402 24619 25420 25421
refl 25396
law 25423
subst 25399 25395 24619 25422 25424
spec 24731 25386 24738
subst 25394 25396 24620 25425 25426
+ 24592 24597
+ 1809 25428
+ 24601 24606
+ 15039 25430
= 25431 24729
= 25430 1
+ 1939 24614
+ 1939 25434
+ 1939 25435
+ 1939 25436
+ 1809 25437
+ 2910 24631
+ 2910 25439
+ 2910 25440
+ 2910 25441
+ 15039 25442
= 25443 1
+ 1809 25436
+ 1939 25445
+ 15039 25441
+ 2910 25447
= 25448 9609
= 25447 1
+ 1809 25435
+ 1939 25451
+ 15039 25440
+ 2910 25453
= 25454 9609
= 25453 1
+ 1809 25434
+ 1939 25457
+ 15039 25439
+ 2910 25459
= 25460 9609
spec 24731 24614 24738
refl 25458
law 25463
subst 25461 25457 25384 25462 25464
spec 24731 25434 24738
subst 25456 25458 25385 25465 25466
refl 25452
law 25468
subst 25455 25451 25385 25467 25469
spec 24731 25435 24738
subst 25450 25452 25386 25470 25471
refl 25446
law 25473
subst 25449 25445 25386 25472 25474
spec 24731 25436 24738
subst 25444 25446 25387 25475 25476
+ 24591 24597
+ 1809 25478
+ 24600 24606
+ 15039 25480
= 25481 24729
= 25480 1
+ 1939 24613
+ 1939 25484
+ 1939 25485
+ 1939 25486
+ 1809 25487
+ 2910 24630
+ 2910 25489
+ 2910 25490
+ 2910 25491
+ 15039 25492
= 25493 1
+ 1809 25486
+ 1939 25495
+ 15039 25491
+ 2910 25497
= 25498 9609
= 25497 1
+ 1809 25485
+ 1939 25501
+ 15039 25490
+ 2910 25503
= 25504 9609
= 25503 1
+ 1809 25484
+ 1939 25507
+ 15039 25489
+ 2910 25509
= 25510 9609
spec 24731 24613 24738
refl 25508
law 25513
subst 25511 25507 25434 25512 25514
spec 24731 25484 24738
subst 25506 25508 25435 25515 25516
refl 25502
law 25518
subst 25505 25501 25435 25517 25519
spec 24731 25485 24738
subst 25500 25502 25436 25520 25521
refl 25496
law 25523
subst 25499 25495 25436 25522 25524
spec 24731 25486 24738
subst 25494 25496 25437 25525 25526
+ 24590 24597
+ 1809 25528
+ 24599 24606
+ 15039 25530
= 25531 24729
= 25530 1
+ 1939 24612
+ 1939 25534
+ 1939 25535
+ 1939 25536
+ 1809 25537
+ 2910 24629
+ 2910 25539
+ 2910 25540
+ 2910 25541
+ 15039 25542
= 25543 1
+ 1809 25536
+ 1939 25545
+ 15039 25541
+ 2910 25547
= 25548 9609
= 25547 1
+ 1809 25535
+ 1939 25551
+ 15039 25540
+ 2910 25553
= 25554 9609
= 25553 1
+ 1809 25534
+ 1939 25557
+ 15039 25539
+ 2910 25559
= 25560 9609
spec 24731 24612 24738
refl 25558
law 25563
subst 25561 25557 25484 25562 25564
spec 24731 25534 24738
subst 25556 25558 25485 25565 25566
refl 25552
law 25568
subst 25555 25551 25485 25567 25569
spec 24731 25535 24738
subst 25550 25552 25486 25570 25571
refl 25546
law 25573
subst 25549 25545 25486 25572 25574
spec 24731 25536 24738
subst 25544 25546 25487 25575 25576
+ 2910 24597
+ 1809 25578
+ 2930 24606
+ 15039 25580
= 25581 24729
= 25580 1
+ 2910 24596
+ 1939 25584
+ 2930 24605
+ 2910 25586
= 25587 9609
= 25586 1
+ 2910 24595
+ 1939 25590
+ 2930 24604
+ 2910 25592
= 25593 9609
= 25592 1
+ 2910 24594
+ 1939 25596
+ 2930 24603
+ 2910 25598
= 25599 9609
= 25598 1
+ 2910 24593
+ 1939 25602
+ 2930 24602
+ 2910 25604
= 25605 9609
= 25604 1
+ 2910 24592
+ 1809 25608
+ 2930 24601
+ 15039 25610
= 25611 24729
= 25610 1
+ 2910 24591
+ 1809 25614
+ 2930 24600
+ 15039 25616
= 25617 24729
= 25616 1
+ 2910 24590
+ 1809 25620
+ 2930 24599
+ 15039 25622
= 25623 24729
spec 25178 2910 25185
refl 25621
law 25626
subst 25624 25620 24609 25625 25627
spec 25178 24590 25185
subst 25619 25621 24610 25628 25629
refl 25615
law 25631
subst 25618 25614 24610 25630 25632
spec 25178 24591 25185
subst 25613 25615 24611 25633 25634
refl 25609
law 25636
subst 25612 25608 24611 25635 25637
spec 25178 24592 25185
subst 25607 25609 24612 25638 25639
refl 25603
law 25641
subst 25606 25602 24612 25640 25642
spec 25227 24593 25228
subst 25601 25603 25534 25643 25644
refl 25597
law 25646
subst 25600 25596 25534 25645 25647
spec 25227 24594 25228
subst 25595 25597 25535 25648 25649
refl 25591
law 25651
subst 25594 25590 25535 25650 25652
spec 25227 24595 25228
subst 25589 25591 25536 25653 25654
refl 25585
law 25656
subst 25588 25584 25536 25655 25657
spec 25227 24596 25228
subst 25583 25585 25537 25658 25659
refl 25579
law 25661
subst 25582 25578 25537 25660 25662
spec 25270 24597 25276
subst 25533 25579 25538 25663 25664
subst 25533 25538 25487 25577 25665
refl 25529
law 25667
subst 25532 25528 25487 25666 25668
spec 25285 24597 25286
subst 25483 25529 25488 25669 25670
subst 25483 25488 25437 25527 25671
refl 25479
law 25673
subst 25482 25478 25437 25672 25674
spec 25295 24597 25296
subst 25433 25479 25438 25675 25676
subst 25433 25438 25387 25477 25677
refl 25429
law 25679
subst 25432 25428 25387 25678 25680
spec 25305 24597 25306
subst 25383 25429 25388 25681 25682
subst 25383 25388 24620 25427 25683
refl 25379
law 25685
subst 25382 25378 24620 25684 25686
spec 25315 24597 25316
subst 25377 25379 24621 25687 25688
refl 25373
law 25690
subst 25376 25372 24621 25689 25691
spec 25324 24597 25325
subst 25371 25373 24622 25692 25693
refl 25367
law 25695
subst 25370 25366 24622 25694 25696
spec 25333 24597 25334
subst 25365 25367 24623 25697 25698
refl 25361
law 25700
subst 25364 25360 24623 25699 25701
spec 25342 24597 25343
subst 25359 25361 24624 25702 25703
+ 25346 25346
+ 25349 25349
= 25706 1
+ 24597 25346
+ 24606 25349
= 25709 25340
= 25349 1
* 51 24596
+ 9600 25712
* 51 24605
+ 9603 25714
= 25715 1
+ 1939 25712
+ 2910 25714
= 25718 9609
= 25714 1
* 51 24595
+ 9600 25721
* 51 24604
+ 9603 25723
= 25724 1
+ 1939 25721
+ 2910 25723
= 25727 9609
= 25723 1
* 51 24594
+ 9600 25730
* 51 24603
+ 9603 25732
= 25733 1
+ 1939 25730
+ 2910 25732
= 25736 9609
= 25732 1
* 51 24593
+ 9600 25739
* 51 24602
+ 9603 25741
= 25742 1
+ 1939 25739
+ 2910 25741
= 25745 9609
= 25741 1
* 51 1809
* 51 24592
+ 25748 25749
* 51 15039
* 51 24601
+ 25751 25752
= 25753 1
+ 1809 25749
+ 15039 25752
= 25756 24729
= 25752 1
* 51 24591
+ 25748 25759
* 51 24600
+ 25751 25761
= 25762 1
+ 1809 25759
+ 15039 25761
= 25765 24729
= 25761 1
* 51 24590
+ 25748 25768
* 51 24599
+ 25751 25770
= 25771 1
+ 1809 25768
+ 15039 25770
= 25774 24729
= 25770 1
+ 25748 9603
* 51 2930
+ 25751 25778
= 25779 1
+ 1809 9603
+ 15039 25778
= 25782 24729
spec 56 2910 3652
refl 25781
law 25785
subst 25783 9603 2910 25784 25786
+ 1 25778
= 25779 25788
spec 56 1809 3652
refl 25777
law 25791
subst 25789 25748 1809 25790 25792
subst 25780 25781 24590 25787 25793
* 51 24729
+ 25751 55
= 25795 25796
spec 12603 1809 12604
spec 25797 2910 25798
subst 25776 25777 24590 25794 25799
refl 25773
law 25801
subst 25775 25768 24590 25800 25802
+ 1 25770
= 25771 25804
refl 25769
law 25806
subst 25805 25748 1809 25790 25807
subst 25772 25773 24591 25803 25808
spec 25797 24590 25798
subst 25767 25769 24591 25809 25810
refl 25764
law 25812
subst 25766 25759 24591 25811 25813
+ 1 25761
= 25762 25815
refl 25760
law 25817
subst 25816 25748 1809 25790 25818
subst 25763 25764 24592 25814 25819
spec 25797 24591 25798
subst 25758 25760 24592 25820 25821
refl 25755
law 25823
subst 25757 25749 24592 25822 25824
+ 1 25752
= 25753 25826
refl 25750
law 25828
subst 25827 25748 1809 25790 25829
subst 25754 25755 24593 25825 25830
spec 25797 24592 25798
subst 25747 25750 24593 25831 25832
refl 25744
law 25834
subst 25746 25739 24593 25833 25835
+ 1 25741
= 25742 25837
refl 25740
law 25839
subst 25838 9600 1939 9618 25840
subst 25743 25744 24594 25836 25841
* 51 9609
+ 9603 55
= 25843 25844
spec 12603 1939 12604
spec 25845 24593 25846
subst 25738 25740 24594 25842 25847
refl 25735
law 25849
subst 25737 25730 24594 25848 25850
+ 1 25732
= 25733 25852
refl 25731
law 25854
subst 25853 9600 1939 9618 25855
subst 25734 25735 24595 25851 25856
spec 25845 24594 25846
subst 25729 25731 24595 25857 25858
refl 25726
law 25860
subst 25728 25721 24595 25859 25861
+ 1 25723
= 25724 25863
refl 25722
law 25865
subst 25864 9600 1939 9618 25866
subst 25725 25726 24596 25862 25867
spec 25845 24595 25846
subst 25720 25722 24596 25868 25869
refl 25717
law 25871
subst 25719 25712 24596 25870 25872
+ 1 25714
= 25715 25874
refl 25713
law 25876
subst 25875 9600 1939 9618 25877
subst 25716 25717 24597 25873 25878
spec 25845 24596 25846
subst 25711 25713 24597 25879 25880
refl 25708
law 25882
subst 25710 25346 24597 25881 25883
+ 1 25349
= 25706 25885
refl 25705
law 25887
subst 25886 25346 24597 25881 25888
subst 25707 25708 25357 25884 25889
spec 6745 24597 6752
subst 25356 25705 25357 25890 25891
subst 25356 25357 24624 25704 25892
refl 25353
law 25894
subst 25355 25347 24624 25893 25895
+ 1 25350
= 25351 25897
refl 25348
law 25899
subst 25898 25346 24597 25881 25900
subst 25352 25353 24625 25896 25901
spec 6819 24597 6820
subst 24608 25348 24625 25902 25903
subst 24608 24625 24492 25345 25904
* 6788 24395
* 6788 24463
= 25907 6817
= 24463 1
+ 17 1554
* 25910 25910
+ 127 142
+ 127 25912
* 25913 25913
= 25914 1
+ 1939 1809
+ 1939 25916
+ 1939 24592
+ 1939 25918
+ 25917 25919
+ 2910 15039
+ 2910 25921
+ 2910 24601
+ 2910 25923
+ 25922 25924
= 25925 1
+ 25916 25919
+ 1939 25927
+ 25921 25924
+ 2910 25929
= 25930 9609
= 25929 1
+ 1809 25919
+ 1939 25933
+ 15039 25924
+ 2910 25935
= 25936 9609
= 25935 1
+ 1809 25918
+ 1939 25939
+ 15039 25923
+ 2910 25941
= 25942 9609
spec 24731 24592 24738
refl 25940
law 25945
subst 25943 25939 24594 25944 25946
spec 24731 25918 24738
subst 25938 25940 24595 25947 25948
refl 25934
law 25950
subst 25937 25933 24595 25949 25951
+ 25921 1
= 25953 24730
spec 24569 1809 24570
spec 25954 25919 25955
subst 25932 25934 24596 25952 25956
refl 25928
law 25958
subst 25931 25927 24596 25957 25959
+ 25922 1
+ 2910 25953
= 25961 25962
spec 24569 25916 24570
spec 25963 25919 25964
subst 25926 25928 24597 25960 25965
* 17 25910
* 1554 25910
+ 25967 25968
* 127 25913
* 25912 25913
+ 25970 25971
= 25972 1
+ 25917 25968
+ 25922 25971
= 25975 25961
= 25971 1
+ 25917 24591
+ 25922 24600
= 25979 1
+ 25916 24591
+ 1939 25981
+ 25921 24600
+ 2910 25983
= 25984 9609
spec 25954 24591 25955
refl 25982
law 25987
subst 25985 25981 25918 25986 25988
spec 25963 24591 25964
subst 25980 25982 25919 25989 25990
* 127 25910
+ 25967 25992
* 142 25913
+ 25970 25994
= 25995 1
+ 25917 25992
+ 25922 25994
= 25998 25961
= 25994 1
* 127 1554
+ 564 26001
* 142 25912
+ 618 26003
= 26004 1
+ 1809 26001
+ 15039 26003
= 26007 24729
= 26003 1
+ 564 2910
+ 618 2930
+ 1 2930
= 26011 26012
* 1 142
= 537 26014
spec 66 127 3652
spec 26015 17 26016
refl 26010
law 26018
subst 26013 564 1809 26017 26019
* 142 128
+ 618 537
= 26021 26022
spec 15938 17 15939
spec 26023 127 26024
subst 26009 26010 24590 26020 26025
refl 26006
law 26027
subst 26008 26001 24590 26026 26028
+ 1 26003
= 26004 26030
refl 26002
law 26032
subst 26031 564 1809 26017 26033
subst 26005 26006 24591 26029 26034
spec 26023 1554 26024
subst 26000 26002 24591 26035 26036
refl 25997
law 26038
subst 25999 25992 24591 26037 26039
+ 1 25994
= 25995 26041
= 25970 1
* 17 1554
+ 1939 26044
* 127 25912
+ 2910 26046
= 26047 9609
* 127 128
+ 2910 489
= 26049 26050
* 142 8
+ 535 537
= 26052 26053
all 26054
spec 74 17 3652
spec 26055 17 26056
spec 26051 127 26057
refl 26045
law 26059
subst 26048 26044 25916 26058 26060
spec 26051 1554 26057
subst 26043 26045 25917 26061 26062
refl 25993
law 26064
subst 26042 25967 25917 26063 26065
subst 25996 25997 25978 26040 26066
* 25912 1
+ 489 537
= 26068 26069
+ 142 5
* 26071 1
+ 537 59
= 26072 26073
all 26074
spec 80 17 3652
spec 26075 127 26076
spec 26070 25910 26077
subst 25977 25993 25978 26067 26078
subst 25977 25978 25919 25991 26079
refl 25974
law 26081
subst 25976 25968 25919 26080 26082
+ 1 25971
= 25972 26084
refl 25969
law 26086
subst 26085 25967 25917 26063 26087
subst 25973 25974 25920 26083 26088
* 25913 1
+ 489 26068
= 26090 26091
spec 26075 1554 26076
spec 26092 25910 26093
subst 25915 25969 25920 26089 26094
subst 25915 25920 24597 25966 26095
* 25910 2231
* 25913 18391
= 26098 26090
= 18391 1
+ 17 17
+ 127 26101
+ 142 15908
= 26103 1
+ 17 1586
+ 142 127
+ 127 26106
= 26107 128
+ 1 142
= 143 26109
spec 15 127 3652
spec 26110 17 26111
refl 26105
law 26113
subst 26108 1586 1554 26112 26114
+ 142 128
+ 127 143
= 26116 26117
+ 279 8
+ 5 9905
= 26119 26120
all 26121
spec 34 127 3652
spec 26122 17 26123
spec 26118 17 26124
subst 26104 26105 25910 26115 26125
= 18391 143
= 2218 1
* 6721 127
= 26129 1
+ 248 248
= 26131 1
+ 127 248
= 26133 128
spec 56 17 3652
refl 10295
law 26136
subst 26134 10291 17 26135 26137
+ 1 248
= 26131 26139
refl 10292
law 26141
subst 26140 10291 17 26135 26142
subst 26132 10295 26101 26138 26143
spec 6745 17 6752
subst 26130 10292 26101 26144 26145
= 2218 2609
refl 2230
law 26148
subst 26147 246 6721 6772 26149
subst 26128 10288 26101 26146 26150
refl 2231
law 26152
subst 26127 2230 26101 26151 26153
subst 26100 26102 25910 26126 26154
refl 26097
law 26156
subst 26099 2231 25910 26155 26157
* 1 18391
= 24463 26159
refl 24395
law 26161
subst 26160 2231 25910 26155 26162
subst 25909 26097 25911 26158 26163
subst 25909 25911 24597 26096 26164
refl 25906
law 26166
subst 25908 24395 24597 26165 26167
* 1 24463
= 24464 26169
refl 24396
law 26171
subst 26170 368 6788 6904 26172
subst 24589 25906 24598 26168 26173
subst 24589 24598 24492 25905 26174
refl 24397
law 26176
subst 24588 24396 24492 26175 26177
refl 24585
law 26179
subst 24587 24397 24501 26178 26180
+ 1 24497
= 24498 26182
refl 24462
law 26184
subst 26183 2983 9594 9646 26185
subst 24500 24585 24502 26181 26186
subst 24500 24502 24496 24584 26187
subst 24499 24462 24496 26188 26185
+ 51 9594
+ 24492 26190
+ 51 24468
+ 24528 26192
= 26193 1
+ 24491 26190
+ 1939 26195
+ 24527 26192
+ 2910 26197
= 26198 9609
= 26197 1
+ 24490 26190
+ 1939 26201
+ 24526 26192
+ 2910 26203
= 26204 9609
= 26203 1
+ 24489 26190
+ 1939 26207
+ 24525 26192
+ 2910 26209
= 26210 9609
= 26209 1
+ 51 24491
+ 1939 26213
spec 24536 24491 24543
+ 24488 26190
+ 1939 26216
+ 24524 26192
+ 2910 26218
= 26219 9609
= 26218 1
+ 51 24490
+ 1939 26222
spec 24536 24490 24543
+ 24487 26190
+ 1939 26225
+ 24523 26192
+ 2910 26227
= 26228 9609
= 26227 1
+ 51 24489
+ 1939 26231
spec 24536 24489 24543
+ 24486 26190
+ 1939 26234
+ 24522 26192
+ 2910 26236
= 26237 9609
= 26236 1
+ 51 24488
+ 1939 26240
spec 24536 24488 24543
+ 24485 26190
+ 1939 26243
+ 24521 26192
+ 2910 26245
= 26246 9609
= 26245 1
+ 51 24487
+ 1939 26249
spec 24536 24487 24543
+ 24484 26190
+ 1939 26252
+ 24520 26192
+ 2910 26254
= 26255 9609
= 26254 1
+ 51 24486
+ 1939 26258
spec 24536 24486 24543
+ 24483 26190
+ 1939 26261
+ 24519 26192
+ 2910 26263
= 26264 9609
= 26263 1
+ 51 24485
+ 1939 26267
spec 24536 24485 24543
+ 24482 26190
+ 1939 26270
+ 24518 26192
+ 2910 26272
= 26273 9609
= 26272 1
+ 51 24484
+ 1939 26276
spec 24536 24484 24543
+ 24481 26190
+ 1939 26279
+ 24517 26192
+ 2910 26281
= 26282 9609
= 26281 1
+ 51 24483
+ 1939 26285
spec 24536 24483 24543
+ 24480 26190
+ 1939 26288
+ 24516 26192
+ 2910 26290
= 26291 9609
= 26290 1
+ 51 24670
+ 1809 26294
+ 51 24679
+ 15039 26296
= 26297 1
+ 51 24711
+ 51 24713
= 26300 263
refl 26299
law 26302
subst 26301 24711 24483 24749 26303
+ 15039 263
+ 51 24729
= 26305 26306
spec 24736 51 24737
spec 26307 24670 26308
subst 26298 26299 26285 26304 26309
+ 24479 26190
+ 1809 26311
+ 24515 26192
+ 15039 26313
= 26314 24729
= 26313 1
+ 51 24783
+ 1809 26317
+ 51 24792
+ 15039 26319
= 26320 1
+ 51 24824
+ 51 24826
= 26323 263
refl 26322
law 26325
subst 26324 24824 24670 24851 26326
spec 26307 24783 26308
subst 26321 26322 26294 26327 26328
+ 24478 26190
+ 1809 26330
+ 24514 26192
+ 15039 26332
= 26333 24729
= 26332 1
+ 51 24885
+ 1809 26336
+ 51 24894
+ 15039 26338
= 26339 1
+ 51 24926
+ 51 24928
= 26342 263
refl 26341
law 26344
subst 26343 24926 24783 24953 26345
spec 26307 24885 26308
subst 26340 26341 26317 26346 26347
+ 24477 26190
+ 1809 26349
+ 24513 26192
+ 15039 26351
= 26352 24729
= 26351 1
+ 51 24987
+ 1809 26355
+ 51 24996
+ 15039 26357
= 26358 1
+ 51 25028
+ 51 25030
= 26361 263
refl 26360
law 26363
subst 26362 25028 24885 25055 26364
spec 26307 24987 26308
subst 26359 26360 26336 26365 26366
+ 24476 26190
+ 1809 26368
+ 24512 26192
+ 15039 26370
= 26371 24729
= 26370 1
+ 1939 24475
+ 1939 26374
+ 1939 26375
+ 51 26376
+ 1809 26377
+ 2910 24511
+ 2910 26379
+ 2910 26380
+ 51 26381
+ 15039 26382
= 26383 1
+ 1809 26376
+ 51 26385
+ 15039 26381
+ 51 26387
= 26388 263
= 26387 1
+ 1809 26375
+ 1939 26391
+ 15039 26380
+ 2910 26393
= 26394 9609
= 26393 1
+ 1809 26374
+ 1939 26397
+ 15039 26379
+ 2910 26399
= 26400 9609
spec 24731 24475 24738
refl 26398
law 26403
subst 26401 26397 24985 26402 26404
spec 24731 26374 24738
subst 26396 26398 24986 26405 26406
refl 26392
law 26408
subst 26395 26391 24986 26407 26409
spec 24731 26375 24738
subst 26390 26392 24987 26410 26411
refl 26386
law 26413
subst 26389 26385 24987 26412 26414
spec 26307 26376 26308
subst 26384 26386 26355 26415 26416
+ 24475 26190
+ 1809 26418
+ 24511 26192
+ 15039 26420
= 26421 24729
= 26420 1
+ 1939 24474
+ 1939 26424
+ 1939 26425
+ 51 26426
+ 1809 26427
+ 2910 24510
+ 2910 26429
+ 2910 26430
+ 51 26431
+ 15039 26432
= 26433 1
+ 1809 26426
+ 51 26435
+ 15039 26431
+ 51 26437
= 26438 263
= 26437 1
+ 1809 26425
+ 1939 26441
+ 15039 26430
+ 2910 26443
= 26444 9609
= 26443 1
+ 1809 26424
+ 1939 26447
+ 15039 26429
+ 2910 26449
= 26450 9609
spec 24731 24474 24738
refl 26448
law 26453
subst 26451 26447 26374 26452 26454
spec 24731 26424 24738
subst 26446 26448 26375 26455 26456
refl 26442
law 26458
subst 26445 26441 26375 26457 26459
spec 24731 26425 24738
subst 26440 26442 26376 26460 26461
refl 26436
law 26463
subst 26439 26435 26376 26462 26464
spec 26307 26426 26308
subst 26434 26436 26377 26465 26466
+ 24474 26190
+ 1809 26468
+ 24510 26192
+ 15039 26470
= 26471 24729
= 26470 1
+ 1939 24473
+ 1939 26474
+ 1939 26475
+ 51 26476
+ 1809 26477
+ 2910 24509
+ 2910 26479
+ 2910 26480
+ 51 26481
+ 15039 26482
= 26483 1
+ 1809 26476
+ 51 26485
+ 15039 26481
+ 51 26487
= 26488 263
= 26487 1
+ 1809 26475
+ 1939 26491
+ 15039 26480
+ 2910 26493
= 26494 9609
= 26493 1
+ 1809 26474
+ 1939 26497
+ 15039 26479
+ 2910 26499
= 26500 9609
spec 24731 24473 24738
refl 26498
law 26503
subst 26501 26497 26424 26502 26504
spec 24731 26474 24738
subst 26496 26498 26425 26505 26506
refl 26492
law 26508
subst 26495 26491 26425 26507 26509
spec 24731 26475 24738
subst 26490 26492 26426 26510 26511
refl 26486
law 26513
subst 26489 26485 26426 26512 26514
spec 26307 26476 26308
subst 26484 26486 26427 26515 26516
+ 24473 26190
+ 1809 26518
+ 24509 26192
+ 15039 26520
= 26521 24729
= 26520 1
+ 1939 24472
+ 1939 26524
+ 1939 26525
+ 51 26526
+ 1809 26527
+ 2910 24508
+ 2910 26529
+ 2910 26530
+ 51 26531
+ 15039 26532
= 26533 1
+ 1809 26526
+ 51 26535
+ 15039 26531
+ 51 26537
= 26538 263
= 26537 1
+ 1809 26525
+ 1939 26541
+ 15039 26530
+ 2910 26543
= 26544 9609
= 26543 1
+ 1809 26524
+ 1939 26547
+ 15039 26529
+ 2910 26549
= 26550 9609
spec 24731 24472 24738
refl 26548
law 26553
subst 26551 26547 26474 26552 26554
spec 24731 26524 24738
subst 26546 26548 26475 26555 26556
refl 26542
law 26558
subst 26545 26541 26475 26557 26559
spec 24731 26525 24738
subst 26540 26542 26476 26560 26561
refl 26536
law 26563
subst 26539 26535 26476 26562 26564
spec 26307 26526 26308
subst 26534 26536 26477 26565 26566
+ 24472 26190
+ 1809 26568
+ 24508 26192
+ 15039 26570
= 26571 24729
= 26570 1
+ 1939 24471
+ 1939 26574
+ 1939 26575
+ 51 26576
+ 1809 26577
+ 2910 24507
+ 2910 26579
+ 2910 26580
+ 51 26581
+ 15039 26582
= 26583 1
+ 1809 26576
+ 51 26585
+ 15039 26581
+ 51 26587
= 26588 263
= 26587 1
+ 1809 26575
+ 1939 26591
+ 15039 26580
+ 2910 26593
= 26594 9609
= 26593 1
+ 1809 26574
+ 1939 26597
+ 15039 26579
+ 2910 26599
= 26600 9609
spec 24731 24471 24738
refl 26598
law 26603
subst 26601 26597 26524 26602 26604
spec 24731 26574 24738
subst 26596 26598 26525 26605 26606
refl 26592
law 26608
subst 26595 26591 26525 26607 26609
spec 24731 26575 24738
subst 26590 26592 26526 26610 26611
refl 26586
law 26613
subst 26589 26585 26526 26612 26614
spec 26307 26576 26308
subst 26584 26586 26527 26615 26616
+ 24471 26190
+ 1809 26618
+ 24507 26192
+ 15039 26620
= 26621 24729
= 26620 1
+ 1939 24470
+ 1939 26624
+ 1939 26625
+ 51 26626
+ 1809 26627
+ 2910 24506
+ 2910 26629
+ 2910 26630
+ 51 26631
+ 15039 26632
= 26633 1
+ 1809 26626
+ 51 26635
+ 15039 26631
+ 51 26637
= 26638 263
= 26637 1
+ 1809 26625
+ 1939 26641
+ 15039 26630
+ 2910 26643
= 26644 9609
= 26643 1
+ 1809 26624
+ 1939 26647
+ 15039 26629
+ 2910 26649
= 26650 9609
spec 24731 24470 24738
refl 26648
law 26653
subst 26651 26647 26574 26652 26654
spec 24731 26624 24738
subst 26646 26648 26575 26655 26656
refl 26642
law 26658
subst 26645 26641 26575 26657 26659
spec 24731 26625 24738
subst 26640 26642 26576 26660 26661
refl 26636
law 26663
subst 26639 26635 26576 26662 26664
spec 26307 26626 26308
subst 26634 26636 26577 26665 26666
+ 24470 26190
+ 1809 26668
+ 24506 26192
+ 15039 26670
= 26671 24729
= 26670 1
+ 1939 24469
+ 1939 26674
+ 1939 26675
+ 51 26676
+ 1809 26677
+ 2910 24505
+ 2910 26679
+ 2910 26680
+ 51 26681
+ 15039 26682
= 26683 1
+ 1809 26676
+ 51 26685
+ 15039 26681
+ 51 26687
= 26688 263
= 26687 1
+ 1809 26675
+ 1939 26691
+ 15039 26680
+ 2910 26693
= 26694 9609
= 26693 1
+ 1809 26674
+ 1939 26697
+ 15039 26679
+ 2910 26699
= 26700 9609
spec 24731 24469 24738
refl 26698
law 26703
subst 26701 26697 26624 26702 26704
spec 24731 26674 24738
subst 26696 26698 26625 26705 26706
refl 26692
law 26708
subst 26695 26691 26625 26707 26709
spec 24731 26675 24738
subst 26690 26692 26626 26710 26711
refl 26686
law 26713
subst 26689 26685 26626 26712 26714
spec 26307 26676 26308
subst 26684 26686 26627 26715 26716
+ 24469 26190
+ 1809 26718
+ 24505 26192
+ 15039 26720
= 26721 24729
= 26720 1
+ 1939 24468
+ 1939 26724
+ 1939 26725
+ 51 26726
+ 1809 26727
+ 2910 24504
+ 2910 26729
+ 2910 26730
+ 51 26731
+ 15039 26732
= 26733 1
+ 1809 26726
+ 51 26735
+ 15039 26731
+ 51 26737
= 26738 263
= 26737 1
+ 1809 26725
+ 1939 26741
+ 15039 26730
+ 2910 26743
= 26744 9609
= 26743 1
+ 1809 26724
+ 1939 26747
+ 15039 26729
+ 2910 26749
= 26750 9609
spec 24731 24468 24738
refl 26748
law 26753
subst 26751 26747 26674 26752 26754
spec 24731 26724 24738
subst 26746 26748 26675 26755 26756
refl 26742
law 26758
subst 26745 26741 26675 26757 26759
spec 24731 26725 24738
subst 26740 26742 26676 26760 26761
refl 26736
law 26763
subst 26739 26735 26676 26762 26764
spec 26307 26726 26308
subst 26734 26736 26677 26765 26766
+ 24468 26190
+ 1809 26768
+ 24504 26192
+ 15039 26770
= 26771 24729
= 26770 1
+ 1939 24467
+ 1939 26774
+ 1939 26775
+ 51 26776
+ 2910 26777
+ 2910 24503
+ 2910 26779
+ 2910 26780
+ 51 26781
+ 2930 26782
= 26783 1
+ 2910 26776
+ 51 26785
+ 2930 26781
+ 51 26787
= 26788 263
= 26787 1
+ 2910 26775
+ 1939 26791
+ 2930 26780
+ 2910 26793
= 26794 9609
= 26793 1
+ 2910 26774
+ 1939 26797
+ 2930 26779
+ 2910 26799
= 26800 9609
spec 25227 24467 25228
refl 26798
law 26803
subst 26801 26797 26724 26802 26804
spec 25227 26774 25228
subst 26796 26798 26725 26805 26806
refl 26792
law 26808
subst 26795 26791 26725 26807 26809
spec 25227 26775 25228
subst 26790 26792 26726 26810 26811
refl 26786
law 26813
subst 26789 26785 26726 26812 26814
+ 2930 263
+ 51 24538
= 26816 26817
spec 25183 51 25184
spec 26818 26776 26819
subst 26784 26786 26727 26815 26820
+ 24467 26190
+ 2910 26822
+ 24503 26192
+ 2930 26824
= 26825 24538
= 26824 1
+ 1939 2910
+ 1939 26828
+ 1939 26829
+ 51 26830
+ 2910 26831
+ 2910 2930
+ 2910 26833
+ 2910 26834
+ 51 26835
+ 2930 26836
= 26837 1
+ 2910 26830
+ 51 26839
+ 2930 26835
+ 51 26841
= 26842 263
= 26841 1
+ 2910 26829
+ 1939 26845
+ 2930 26834
+ 2910 26847
= 26848 9609
= 26847 1
+ 2910 26828
+ 1939 26851
+ 2930 26833
+ 2910 26853
= 26854 9609
spec 25227 2910 25228
refl 26852
law 26857
subst 26855 26851 26774 26856 26858
spec 25227 26828 25228
subst 26850 26852 26775 26859 26860
refl 26846
law 26862
subst 26849 26845 26775 26861 26863
spec 25227 26829 25228
subst 26844 26846 26776 26864 26865
refl 26840
law 26867
subst 26843 26839 26776 26866 26868
spec 26818 26830 26819
subst 26838 26840 26777 26869 26870
+ 2910 26190
+ 2910 26872
+ 2930 26192
+ 2930 26874
= 26875 24538
= 26874 1
+ 2910 9594
+ 51 26878
+ 2930 24468
+ 51 26880
= 26881 263
= 26880 1
+ 2910 9593
+ 1939 26884
+ 2930 24467
+ 2910 26886
= 26887 9609
= 26886 1
+ 2910 1939
+ 1939 26890
+ 2930 2910
+ 2910 26892
= 26893 9609
= 24538 26012
spec 15 2910 3652
spec 26895 1939 26896
refl 26891
law 26898
subst 26894 26890 26828 26897 26899
spec 25227 1939 25228
subst 26889 26891 26829 26900 26901
refl 26885
law 26903
subst 26888 26884 26829 26902 26904
spec 25227 9593 25228
subst 26883 26885 26830 26905 26906
refl 26879
law 26908
subst 26882 26878 26830 26907 26909
spec 26818 9594 26819
subst 26877 26879 26831 26910 26911
refl 26873
law 26913
subst 26876 26872 26831 26912 26914
+ 24503 1
+ 2930 24538
= 26916 26917
+ 2928 5
+ 26919 1
= 26920 25179
all 26921
spec 23 2910 3652
spec 26922 2910 26923
spec 26918 26190 26924
subst 26827 26873 26832 26915 26925
subst 26827 26832 26777 26871 26926
refl 26823
law 26928
subst 26826 26822 26777 26927 26929
+ 24504 1
+ 2930 26916
= 26931 26932
spec 26922 24467 26923
spec 26933 26190 26934
subst 26773 26823 26778 26930 26935
subst 26773 26778 26727 26821 26936
refl 26769
law 26938
subst 26772 26768 26727 26937 26939
+ 24505 1
+ 15039 26931
= 26941 26942
spec 25274 24468 25275
spec 26943 26190 26944
subst 26723 26769 26728 26940 26945
subst 26723 26728 26677 26767 26946
refl 26719
law 26948
subst 26722 26718 26677 26947 26949
+ 24506 1
+ 15039 26941
= 26951 26952
spec 25274 24469 25275
spec 26953 26190 26954
subst 26673 26719 26678 26950 26955
subst 26673 26678 26627 26717 26956
refl 26669
law 26958
subst 26672 26668 26627 26957 26959
+ 24507 1
+ 15039 26951
= 26961 26962
spec 25274 24470 25275
spec 26963 26190 26964
subst 26623 26669 26628 26960 26965
subst 26623 26628 26577 26667 26966
refl 26619
law 26968
subst 26622 26618 26577 26967 26969
+ 24508 1
+ 15039 26961
= 26971 26972
spec 25274 24471 25275
spec 26973 26190 26974
subst 26573 26619 26578 26970 26975
subst 26573 26578 26527 26617 26976
refl 26569
law 26978
subst 26572 26568 26527 26977 26979
+ 24509 1
+ 15039 26971
= 26981 26982
spec 25274 24472 25275
spec 26983 26190 26984
subst 26523 26569 26528 26980 26985
subst 26523 26528 26477 26567 26986
refl 26519
law 26988
subst 26522 26518 26477 26987 26989
+ 24510 1
+ 15039 26981
= 26991 26992
spec 25274 24473 25275
spec 26993 26190 26994
subst 26473 26519 26478 26990 26995
subst 26473 26478 26427 26517 26996
refl 26469
law 26998
subst 26472 26468 26427 26997 26999
+ 24511 1
+ 15039 26991
= 27001 27002
spec 25274 24474 25275
spec 27003 26190 27004
subst 26423 26469 26428 27000 27005
subst 26423 26428 26377 26467 27006
refl 26419
law 27008
subst 26422 26418 26377 27007 27009
+ 24512 1
+ 15039 27001
= 27011 27012
spec 25274 24475 25275
spec 27013 26190 27014
subst 26373 26419 26378 27010 27015
subst 26373 26378 26355 26417 27016
refl 26369
law 27018
subst 26372 26368 26355 27017 27019
+ 24513 1
+ 15039 27011
= 27021 27022
spec 25274 24476 25275
spec 27023 26190 27024
subst 26354 26369 26356 27020 27025
subst 26354 26356 26336 26367 27026
refl 26350
law 27028
subst 26353 26349 26336 27027 27029
+ 24514 1
+ 15039 27021
= 27031 27032
spec 25274 24477 25275
spec 27033 26190 27034
subst 26335 26350 26337 27030 27035
subst 26335 26337 26317 26348 27036
refl 26331
law 27038
subst 26334 26330 26317 27037 27039
+ 24515 1
+ 15039 27031
= 27041 27042
spec 25274 24478 25275
spec 27043 26190 27044
subst 26316 26331 26318 27040 27045
subst 26316 26318 26294 26329 27046
refl 26312
law 27048
subst 26315 26311 26294 27047 27049
+ 24516 1
+ 15039 27041
= 27051 27052
spec 25274 24479 25275
spec 27053 26190 27054
subst 26293 26312 26295 27050 27055
subst 26293 26295 26285 26310 27056
refl 26289
law 27058
subst 26292 26288 26285 27057 27059
+ 24517 1
+ 2910 27051
= 27061 27062
spec 24569 24480 24570
spec 27063 26190 27064
subst 26284 26289 26286 27060 27065
subst 26284 26286 26276 26287 27066
refl 26280
law 27068
subst 26283 26279 26276 27067 27069
+ 24518 1
+ 2910 27061
= 27071 27072
spec 24569 24481 24570
spec 27073 26190 27074
subst 26275 26280 26277 27070 27075
subst 26275 26277 26267 26278 27076
refl 26271
law 27078
subst 26274 26270 26267 27077 27079
+ 24519 1
+ 2910 27071
= 27081 27082
spec 24569 24482 24570
spec 27083 26190 27084
subst 26266 26271 26268 27080 27085
subst 26266 26268 26258 26269 27086
refl 26262
law 27088
subst 26265 26261 26258 27087 27089
+ 24520 1
+ 2910 27081
= 27091 27092
spec 24569 24483 24570
spec 27093 26190 27094
subst 26257 26262 26259 27090 27095
subst 26257 26259 26249 26260 27096
refl 26253
law 27098
subst 26256 26252 26249 27097 27099
+ 24521 1
+ 2910 27091
= 27101 27102
spec 24569 24484 24570
spec 27103 26190 27104
subst 26248 26253 26250 27100 27105
subst 26248 26250 26240 26251 27106
refl 26244
law 27108
subst 26247 26243 26240 27107 27109
+ 24522 1
+ 2910 27101
= 27111 27112
spec 24569 24485 24570
spec 27113 26190 27114
subst 26239 26244 26241 27110 27115
subst 26239 26241 26231 26242 27116
refl 26235
law 27118
subst 26238 26234 26231 27117 27119
+ 24523 1
+ 2910 27111
= 27121 27122
spec 24569 24486 24570
spec 27123 26190 27124
subst 26230 26235 26232 27120 27125
subst 26230 26232 26222 26233 27126
refl 26226
law 27128
subst 26229 26225 26222 27127 27129
+ 24524 1
+ 2910 27121
= 27131 27132
spec 24569 24487 24570
spec 27133 26190 27134
subst 26221 26226 26223 27130 27135
subst 26221 26223 26213 26224 27136
refl 26217
law 27138
subst 26220 26216 26213 27137 27139
+ 24525 1
+ 2910 27131
= 27141 27142
spec 24569 24488 24570
spec 27143 26190 27144
subst 26212 26217 26214 27140 27145
subst 26212 26214 24501 26215 27146
refl 26208
law 27148
subst 26211 26207 24501 27147 27149
+ 24526 1
+ 2910 27141
= 27151 27152
spec 24569 24489 24570
spec 27153 26190 27154
subst 26206 26208 24554 27150 27155
subst 26206 24554 24551 24559 27156
refl 26202
law 27158
subst 26205 26201 24551 27157 27159
+ 24527 1
+ 2910 27151
= 27161 27162
spec 24569 24490 24570
spec 27163 26190 27164
subst 26200 26202 24552 27160 27165
subst 26200 24552 24532 24553 27166
refl 26196
law 27168
subst 26199 26195 24532 27167 27169
+ 24528 1
+ 2910 27161
= 27171 27172
spec 24569 24491 24570
spec 27173 26190 27174
subst 26194 26196 24533 27170 27175
subst 26194 24533 24496 24544 27176
+ 24492 2984
+ 24528 15020
= 27179 27171
= 15020 263
subst 27181 2983 9594 9646 9802
refl 27178
law 27183
subst 27180 2984 26190 27182 27184
+ 1 15020
= 24465 27186
refl 24461
law 27188
subst 27187 24396 24492 26175 27189
subst 24466 27178 26191 27185 27190
subst 24466 26191 24496 27177 27191
subst 24466 24496 24462 26189 27192
+ 24356 9752
+ 27194 1295
= 24305 27195
imp 27196 89
all 27197
imp 27198 89
imp 27199 89
all 27200
imp 27201 89
+ 24396 2910
+ 2983 24172
+ 24464 2930
= 27205 1
+ 2910 24468
+ 1809 27207
+ 1809 27208
+ 1809 27209
+ 1809 27210
+ 1809 27211
+ 1809 27212
+ 1809 27213
+ 1809 27214
+ 1809 27215
+ 1809 27216
+ 1809 27217
+ 1809 27218
+ 1939 27219
+ 1939 27220
+ 1939 27221
+ 1939 27222
+ 1939 27223
+ 1939 27224
+ 1939 27225
+ 1939 27226
+ 1939 27227
+ 1939 27228
+ 1939 27229
+ 1939 27230
* 18382 18382
+ 9590 27232
= 1 27233
= 27233 1
+ 9594 27228
+ 2930 24504
+ 15039 27237
+ 15039 27238
+ 15039 27239
+ 15039 27240
+ 15039 27241
+ 15039 27242
+ 15039 27243
+ 15039 27244
+ 15039 27245
+ 15039 27246
+ 15039 27247
+ 15039 27248
+ 2910 27249
+ 2910 27250
+ 2910 27251
+ 2910 27252
+ 2910 27253
+ 2910 27254
+ 2910 27255
+ 2910 27256
+ 2910 27257
+ 24468 27258
= 27259 1
+ 9593 27228
+ 1939 27261
+ 24467 27258
+ 2910 27263
= 27264 9609
spec 24565 27228 24571
refl 27262
law 27267
subst 27265 27261 27230 27266 27268
spec 24580 27228 24581
subst 27260 27262 27231 27269 27270
+ 9594 24172
+ 24468 27232
= 27273 24578
= 27232 1
+ 17 15908
+ 17 27276
+ 17 27277
* 27278 27278
+ 142 142
+ 127 27280
+ 127 27281
+ 127 27282
* 27283 27283
= 27284 1
+ 1809 1809
+ 1939 27286
+ 1939 27287
+ 1939 27288
+ 1939 27217
+ 1939 27290
+ 1939 27291
+ 1939 27292
+ 1939 27293
+ 1939 27294
+ 27289 27295
+ 15039 15039
+ 2910 27297
+ 2910 27298
+ 2910 27299
+ 2910 27247
+ 2910 27301
+ 2910 27302
+ 2910 27303
+ 2910 27304
+ 2910 27305
+ 27300 27306
= 27307 1
+ 27288 27295
+ 1939 27309
+ 27299 27306
+ 2910 27311
= 27312 9609
= 27311 1
+ 27287 27295
+ 1939 27315
+ 27298 27306
+ 2910 27317
= 27318 9609
= 27317 1
+ 27286 27295
+ 1939 27321
+ 27297 27306
+ 2910 27323
= 27324 9609
= 27323 1
+ 1939 27218
+ 1939 27327
+ 1939 27328
+ 1939 27329
+ 1939 27330
+ 1939 27331
+ 1809 27332
+ 2910 27248
+ 2910 27334
+ 2910 27335
+ 2910 27336
+ 2910 27337
+ 2910 27338
+ 15039 27339
= 27340 1
+ 1809 27331
+ 1939 27342
+ 15039 27338
+ 2910 27344
= 27345 9609
= 27344 1
+ 1809 27330
+ 1939 27348
+ 15039 27337
+ 2910 27350
= 27351 9609
= 27350 1
+ 1809 27329
+ 1939 27354
+ 15039 27336
+ 2910 27356
= 27357 9609
= 27356 1
+ 1809 27328
+ 1939 27360
+ 15039 27335
+ 2910 27362
= 27363 9609
= 27362 1
+ 1809 27327
+ 1939 27366
+ 15039 27334
+ 2910 27368
= 27369 9609
spec 24731 27218 24738
refl 27367
law 27372
subst 27370 27366 27220 27371 27373
spec 24731 27327 24738
subst 27365 27367 27221 27374 27375
refl 27361
law 27377
subst 27364 27360 27221 27376 27378
spec 24731 27328 24738
subst 27359 27361 27222 27379 27380
refl 27355
law 27382
subst 27358 27354 27222 27381 27383
spec 24731 27329 24738
subst 27353 27355 27223 27384 27385
refl 27349
law 27387
subst 27352 27348 27223 27386 27388
spec 24731 27330 24738
subst 27347 27349 27224 27389 27390
refl 27343
law 27392
subst 27346 27342 27224 27391 27393
spec 24731 27331 24738
subst 27341 27343 27225 27394 27395
+ 1809 27295
+ 1809 27397
+ 15039 27306
+ 15039 27399
= 27400 24729
= 27399 1
+ 1809 27294
+ 1939 27403
+ 15039 27305
+ 2910 27405
= 27406 9609
= 27405 1
+ 1809 27293
+ 1939 27409
+ 15039 27304
+ 2910 27411
= 27412 9609
= 27411 1
+ 1809 27292
+ 1939 27415
+ 15039 27303
+ 2910 27417
= 27418 9609
= 27417 1
+ 1809 27291
+ 1939 27421
+ 15039 27302
+ 2910 27423
= 27424 9609
= 27423 1
+ 1809 27290
+ 1939 27427
+ 15039 27301
+ 2910 27429
= 27430 9609
spec 24731 27217 24738
refl 27428
law 27433
subst 27431 27427 27327 27432 27434
spec 24731 27290 24738
subst 27426 27428 27328 27435 27436
refl 27422
law 27438
subst 27425 27421 27328 27437 27439
spec 24731 27291 24738
subst 27420 27422 27329 27440 27441
refl 27416
law 27443
subst 27419 27415 27329 27442 27444
spec 24731 27292 24738
subst 27414 27416 27330 27445 27446
refl 27410
law 27448
subst 27413 27409 27330 27447 27449
spec 24731 27293 24738
subst 27408 27410 27331 27450 27451
refl 27404
law 27453
subst 27407 27403 27331 27452 27454
spec 24731 27294 24738
subst 27402 27404 27332 27455 27456
refl 27398
law 27458
subst 27401 27397 27332 27457 27459
+ 27297 1
+ 15039 24729
= 27461 27462
spec 25274 1809 25275
spec 27463 27295 27464
subst 27326 27398 27333 27460 27465
subst 27326 27333 27225 27396 27466
refl 27322
law 27468
subst 27325 27321 27225 27467 27469
+ 27298 1
+ 2910 27461
= 27471 27472
spec 24569 27286 24570
spec 27473 27295 27474
subst 27320 27322 27226 27470 27475
refl 27316
law 27477
subst 27319 27315 27226 27476 27478
+ 27299 1
+ 2910 27471
= 27480 27481
spec 24569 27287 24570
spec 27482 27295 27483
subst 27314 27316 27227 27479 27484
refl 27310
law 27486
subst 27313 27309 27227 27485 27487
+ 27300 1
+ 2910 27480
= 27489 27490
spec 24569 27288 24570
spec 27491 27295 27492
subst 27308 27310 27228 27488 27493
* 17 27278
* 27277 27278
+ 27495 27496
* 127 27283
* 27282 27283
+ 27498 27499
= 27500 1
+ 27289 27496
+ 27300 27499
= 27503 27489
= 27499 1
+ 1939 27215
+ 1939 27506
+ 1939 27507
+ 27289 27508
+ 2910 27245
+ 2910 27510
+ 2910 27511
+ 27300 27512
= 27513 1
+ 27288 27508
+ 1939 27515
+ 27299 27512
+ 2910 27517
= 27518 9609
= 27517 1
+ 27287 27508
+ 1939 27521
+ 27298 27512
+ 2910 27523
= 27524 9609
= 27523 1
+ 27286 27508
+ 1939 27527
+ 27297 27512
+ 2910 27529
= 27530 9609
= 27529 1
+ 1939 27216
+ 1939 27533
+ 1939 27534
+ 1809 27535
+ 2910 27246
+ 2910 27537
+ 2910 27538
+ 15039 27539
= 27540 1
+ 1809 27534
+ 1939 27542
+ 15039 27538
+ 2910 27544
= 27545 9609
= 27544 1
+ 1809 27533
+ 1939 27548
+ 15039 27537
+ 2910 27550
= 27551 9609
spec 24731 27216 24738
refl 27549
law 27554
subst 27552 27548 27290 27553 27555
spec 24731 27533 24738
subst 27547 27549 27291 27556 27557
refl 27543
law 27559
subst 27546 27542 27291 27558 27560
spec 24731 27534 24738
subst 27541 27543 27292 27561 27562
+ 1809 27508
+ 1809 27564
+ 15039 27512
+ 15039 27566
= 27567 24729
= 27566 1
+ 1809 27507
+ 1939 27570
+ 15039 27511
+ 2910 27572
= 27573 9609
= 27572 1
+ 1809 27506
+ 1939 27576
+ 15039 27510
+ 2910 27578
= 27579 9609
spec 24731 27215 24738
refl 27577
law 27582
subst 27580 27576 27533 27581 27583
spec 24731 27506 24738
subst 27575 27577 27534 27584 27585
refl 27571
law 27587
subst 27574 27570 27534 27586 27588
spec 24731 27507 24738
subst 27569 27571 27535 27589 27590
refl 27565
law 27592
subst 27568 27564 27535 27591 27593
spec 27463 27508 27464
subst 27532 27565 27536 27594 27595
subst 27532 27536 27292 27563 27596
refl 27528
law 27598
subst 27531 27527 27292 27597 27599
spec 27473 27508 27474
subst 27526 27528 27293 27600 27601
refl 27522
law 27603
subst 27525 27521 27293 27602 27604
spec 27482 27508 27483
subst 27520 27522 27294 27605 27606
refl 27516
law 27608
subst 27519 27515 27294 27607 27609
spec 27491 27508 27492
subst 27514 27516 27295 27610 27611
* 27276 27278
+ 27495 27613
* 27281 27283
+ 27498 27615
= 27616 1
+ 27289 27613
+ 27300 27615
= 27619 27489
= 27615 1
+ 27289 27213
+ 27300 27243
= 27623 1
+ 27288 27213
+ 1939 27625
+ 27299 27243
+ 2910 27627
= 27628 9609
= 27627 1
+ 27287 27213
+ 1939 27631
+ 27298 27243
+ 2910 27633
= 27634 9609
= 27633 1
+ 27286 27213
+ 1939 27637
+ 27297 27243
+ 2910 27639
= 27640 9609
spec 27463 27213 27464
refl 27638
law 27643
subst 27641 27637 27215 27642 27644
spec 27473 27213 27474
subst 27636 27638 27506 27645 27646
refl 27632
law 27648
subst 27635 27631 27506 27647 27649
spec 27482 27213 27483
subst 27630 27632 27507 27650 27651
refl 27626
law 27653
subst 27629 27625 27507 27652 27654
spec 27491 27213 27492
subst 27624 27626 27508 27655 27656
* 15908 27278
+ 27495 27658
* 27280 27283
+ 27498 27660
= 27661 1
+ 27289 27658
+ 27300 27660
= 27664 27489
= 27660 1
+ 24611 24611
+ 24628 24628
= 27668 1
+ 24610 24611
+ 1809 27670
+ 24627 24628
+ 15039 27672
= 27673 24729
= 27672 1
+ 24609 24611
+ 1809 27676
+ 24626 24628
+ 15039 27678
= 27679 24729
= 27678 1
+ 24467 24611
+ 1809 27682
+ 24503 24628
+ 15039 27684
= 27685 24729
= 27684 1
+ 2910 24471
+ 2930 24507
= 27689 1
+ 2910 24470
+ 1809 27691
+ 2930 24506
+ 15039 27693
= 27694 24729
= 27693 1
+ 2910 24469
+ 1809 27697
+ 2930 24505
+ 15039 27699
= 27700 24729
spec 25178 24468 25185
refl 27698
law 27703
subst 27701 27697 27208 27702 27704
spec 25178 24469 25185
subst 27696 27698 27209 27705 27706
refl 27692
law 27708
subst 27695 27691 27209 27707 27709
spec 25178 24470 25185
subst 27690 27692 27210 27710 27711
+ 2910 25159
+ 2930 25161
= 27714 24538
refl 27713
law 27716
subst 27715 25159 24471 25196 27717
spec 26918 24611 26924
subst 27687 27713 27688 27718 27719
subst 27687 27688 27210 27712 27720
refl 27683
law 27722
subst 27686 27682 27210 27721 27723
+ 24626 1
+ 15039 26916
= 27725 27726
spec 25274 24467 25275
spec 27727 24611 27728
subst 27681 27683 27211 27724 27729
refl 27677
law 27731
subst 27680 27676 27211 27730 27732
+ 24627 1
+ 15039 27725
= 27734 27735
spec 25274 24609 25275
spec 27736 24611 27737
subst 27675 27677 27212 27733 27738
refl 27671
law 27740
subst 27674 27670 27212 27739 27741
+ 24628 1
+ 15039 27734
= 27743 27744
spec 25274 24610 25275
spec 27745 24611 27746
subst 27669 27671 27213 27742 27747
* 127 27278
+ 27749 27749
* 142 27283
+ 27751 27751
= 27752 1
+ 24611 27749
+ 24628 27751
= 27755 27743
= 27751 1
* 127 27277
+ 564 27758
* 142 27282
+ 618 27760
= 27761 1
+ 1809 27758
+ 15039 27760
= 27764 24729
= 27760 1
* 127 27276
+ 564 27767
* 142 27281
+ 618 27769
= 27770 1
+ 1809 27767
+ 15039 27769
= 27773 24729
= 27769 1
* 127 15908
+ 564 27776
* 142 27280
+ 618 27778
= 27779 1
+ 1809 27776
+ 15039 27778
= 27782 24729
* 142 143
+ 2930 537
= 27784 27785
spec 15938 127 15939
spec 27786 127 27787
refl 27781
law 27789
subst 27783 27776 24467 27788 27790
+ 1 27778
= 27779 27792
refl 27777
law 27794
subst 27793 564 1809 26017 27795
subst 27780 27781 24609 27791 27796
spec 26023 15908 26024
subst 27775 27777 24609 27797 27798
refl 27772
law 27800
subst 27774 27767 24609 27799 27801
+ 1 27769
= 27770 27803
refl 27768
law 27805
subst 27804 564 1809 26017 27806
subst 27771 27772 24610 27802 27807
spec 26023 27276 26024
subst 27766 27768 24610 27808 27809
refl 27763
law 27811
subst 27765 27758 24610 27810 27812
+ 1 27760
= 27761 27814
refl 27759
law 27816
subst 27815 564 1809 26017 27817
subst 27762 27763 24611 27813 27818
spec 26023 27277 26024
subst 27757 27759 24611 27819 27820
refl 27754
law 27822
subst 27756 27749 24611 27821 27823
+ 1 27751
= 27752 27825
refl 27750
law 27827
subst 27826 27749 24611 27821 27828
subst 27753 27754 27667 27824 27829
* 27280 1
+ 537 537
= 27831 27832
* 928 1
+ 1555 59
= 27834 27835
all 27836
spec 80 127 3652
spec 27837 127 27838
spec 27833 27278 27839
subst 27666 27750 27667 27830 27840
subst 27666 27667 27213 27748 27841
refl 27663
law 27843
subst 27665 27658 27213 27842 27844
+ 1 27660
= 27661 27846
= 27498 1
* 17 27277
+ 1939 27849
* 127 27282
+ 2910 27851
= 27852 9609
= 27851 1
* 17 27276
+ 1939 27855
* 127 27281
+ 2910 27857
= 27858 9609
= 27857 1
* 17 15908
+ 1939 27861
* 127 27280
+ 2910 27863
= 27864 9609
* 127 143
+ 15039 489
= 27866 27867
spec 26055 127 26056
spec 27868 127 27869
refl 27862
law 27871
subst 27865 27861 27286 27870 27872
spec 26051 15908 26057
subst 27860 27862 27287 27873 27874
refl 27856
law 27876
subst 27859 27855 27287 27875 27877
spec 26051 27276 26057
subst 27854 27856 27288 27878 27879
refl 27850
law 27881
subst 27853 27849 27288 27880 27882
spec 26051 27277 26057
subst 27848 27850 27289 27883 27884
refl 27659
law 27886
subst 27847 27495 27289 27885 27887
subst 27662 27663 27622 27845 27888
* 27281 1
+ 489 27831
= 27890 27891
spec 26075 15908 26076
spec 27892 27278 27893
subst 27621 27659 27622 27889 27894
subst 27621 27622 27508 27657 27895
refl 27618
law 27897
subst 27620 27613 27508 27896 27898
+ 1 27615
= 27616 27900
refl 27614
law 27902
subst 27901 27495 27289 27885 27903
subst 27617 27618 27509 27899 27904
* 27282 1
+ 489 27890
= 27906 27907
spec 26075 27276 26076
spec 27908 27278 27909
subst 27505 27614 27509 27905 27910
subst 27505 27509 27295 27612 27911
refl 27502
law 27913
subst 27504 27496 27295 27912 27914
+ 1 27499
= 27500 27916
refl 27497
law 27918
subst 27917 27495 27289 27885 27919
subst 27501 27502 27296 27915 27920
* 27283 1
+ 489 27906
= 27922 27923
spec 26075 27277 26076
spec 27924 27278 27925
subst 27285 27497 27296 27921 27926
subst 27285 27296 27228 27494 27927
* 27278 2220
* 27283 18382
= 27930 27922
= 18382 1
+ 17 26101
+ 15908 27933
+ 127 15908
+ 27280 27935
= 27936 1
+ 17 25910
+ 127 27938
+ 127 25913
+ 142 27940
= 27941 1
+ 127 25910
+ 17 27943
+ 142 25913
+ 127 27945
= 27946 128
= 27945 1
+ 127 1554
+ 17 27949
+ 142 25912
+ 127 27951
= 27952 128
spec 26118 127 26124
refl 27950
law 27955
subst 27953 27949 27276 27954 27956
spec 26118 1554 26124
subst 27948 27950 27277 27957 27958
refl 27944
law 27960
subst 27947 27943 27277 27959 27961
spec 26118 25910 26124
subst 27942 27944 27278 27962 27963
+ 127 27933
+ 127 27965
+ 142 27935
+ 142 27967
= 27968 143
= 27967 1
+ 17 26102
+ 127 26103
= 27972 128
refl 27971
law 27974
subst 27973 26102 25910 26126 27975
spec 26118 26101 26124
subst 27970 27971 27938 27976 27977
refl 27966
law 27979
subst 27969 27965 27938 27978 27980
+ 27280 1
+ 142 143
= 27982 27983
+ 928 1
= 27985 26119
all 27986
spec 23 127 3652
spec 27987 127 27988
spec 27984 27933 27989
subst 27937 27966 27939 27981 27990
subst 27937 27939 27278 27964 27991
+ 15908 2219
+ 27280 18381
= 27994 27982
= 18381 1
* 6788 17
* 6788 127
= 27998 1
+ 10291 10288
+ 248 26129
= 28001 1
+ 17 10288
+ 127 26129
= 28004 128
refl 28003
law 28006
subst 28005 10288 26101 26146 28007
+ 1 26129
= 28001 28009
refl 28000
law 28011
subst 28010 10291 17 26135 28012
subst 28002 28003 27933 28008 28013
spec 6819 17 6820
subst 27999 28000 27933 28014 28015
= 18381 2609
refl 2219
law 28018
subst 28017 368 6788 6904 28019
subst 27996 27997 27933 28016 28020
refl 27993
law 28022
subst 27995 2219 27933 28021 28023
+ 1 18381
= 18382 28025
= 383 1
* 6721 142
= 28028 1
* 51 142
+ 28030 28030
= 28031 1
+ 142 28030
= 28033 143
spec 56 127 3652
refl 26133
law 28036
subst 28034 248 127 28035 28037
+ 1 28030
= 28031 28039
refl 26131
law 28041
subst 28040 248 127 28035 28042
subst 28032 26133 15908 28038 28043
spec 6745 127 6752
subst 28029 26131 15908 28044 28045
= 383 26014
refl 2218
law 28048
subst 28047 246 6721 6772 28049
subst 28027 26129 15908 28046 28050
refl 2220
law 28052
subst 28026 2218 15908 28051 28053
subst 27932 27993 27934 28024 28054
subst 27932 27934 27278 27992 28055
refl 27929
law 28057
subst 27931 2220 27278 28056 28058
* 1 18382
= 27232 28060
refl 24172
law 28062
subst 28061 2220 27278 28056 28063
subst 27275 27929 27279 28059 28064
subst 27275 27279 27228 27928 28065
refl 27272
law 28067
subst 27274 24172 27228 28066 28068
+ 1 27232
= 27233 28070
refl 27204
law 28072
subst 28071 2983 9594 9646 28073
subst 27235 27272 27236 28069 28074
subst 27235 27236 27231 27271 28075
subst 27234 27204 27231 28076 28073
+ 24492 2910
+ 24528 2930
= 28079 1
+ 24491 2910
+ 1939 28081
+ 24527 2930
+ 2910 28083
= 28084 9609
= 28083 1
+ 24490 2910
+ 1939 28087
+ 24526 2930
+ 2910 28089
= 28090 9609
= 28089 1
+ 24489 2910
+ 1939 28093
+ 24525 2930
+ 2910 28095
= 28096 9609
= 28095 1
+ 24488 2910
+ 1939 28099
+ 24524 2930
+ 2910 28101
= 28102 9609
= 28101 1
+ 24487 2910
+ 1939 28105
+ 24523 2930
+ 2910 28107
= 28108 9609
= 28107 1
+ 24486 2910
+ 1939 28111
+ 24522 2930
+ 2910 28113
= 28114 9609
= 28113 1
+ 24485 2910
+ 1939 28117
+ 24521 2930
+ 2910 28119
= 28120 9609
= 28119 1
+ 24484 2910
+ 1939 28123
+ 24520 2930
+ 2910 28125
= 28126 9609
= 28125 1
+ 24483 2910
+ 1939 28129
+ 24519 2930
+ 2910 28131
= 28132 9609
= 28131 1
+ 24482 2910
+ 1939 28135
+ 24518 2930
+ 2910 28137
= 28138 9609
= 28137 1
+ 24481 2910
+ 1939 28141
+ 24517 2930
+ 2910 28143
= 28144 9609
= 28143 1
+ 24480 2910
+ 1939 28147
+ 24516 2930
+ 2910 28149
= 28150 9609
= 28149 1
+ 24479 2910
+ 1809 28153
+ 24515 2930
+ 15039 28155
= 28156 24729
= 28155 1
+ 24478 2910
+ 1809 28159
+ 24514 2930
+ 15039 28161
= 28162 24729
= 28161 1
+ 24477 2910
+ 1809 28165
+ 24513 2930
+ 15039 28167
= 28168 24729
= 28167 1
+ 24476 2910
+ 1809 28171
+ 24512 2930
+ 15039 28173
= 28174 24729
= 28173 1
+ 24475 2910
+ 1809 28177
+ 24511 2930
+ 15039 28179
= 28180 24729
= 28179 1
+ 24474 2910
+ 1809 28183
+ 24510 2930
+ 15039 28185
= 28186 24729
= 28185 1
+ 24473 2910
+ 1809 28189
+ 24509 2930
+ 15039 28191
= 28192 24729
= 28191 1
+ 24472 2910
+ 1809 28195
+ 24508 2930
+ 15039 28197
= 28198 24729
= 28197 1
+ 24471 2910
+ 1809 28201
+ 24507 2930
+ 15039 28203
= 28204 24729
= 28203 1
+ 24470 2910
+ 1809 28207
+ 24506 2930
+ 15039 28209
= 28210 24729
= 28209 1
+ 24469 2910
+ 1809 28213
+ 24505 2930
+ 15039 28215
= 28216 24729
= 28215 1
+ 24468 2910
+ 1809 28219
+ 24504 2930
+ 15039 28221
= 28222 24729
= 28221 1
+ 24467 2910
+ 2910 28225
+ 24503 2930
+ 2930 28227
= 28228 24538
spec 26918 2910 26924
refl 28226
law 28231
subst 28229 28225 24468 28230 28232
spec 26933 2910 26934
subst 28224 28226 27207 28233 28234
refl 28220
law 28236
subst 28223 28219 27207 28235 28237
spec 26943 2910 26944
subst 28218 28220 27208 28238 28239
refl 28214
law 28241
subst 28217 28213 27208 28240 28242
spec 26953 2910 26954
subst 28212 28214 27209 28243 28244
refl 28208
law 28246
subst 28211 28207 27209 28245 28247
spec 26963 2910 26964
subst 28206 28208 27210 28248 28249
refl 28202
law 28251
subst 28205 28201 27210 28250 28252
spec 26973 2910 26974
subst 28200 28202 27211 28253 28254
refl 28196
law 28256
subst 28199 28195 27211 28255 28257
spec 26983 2910 26984
subst 28194 28196 27212 28258 28259
refl 28190
law 28261
subst 28193 28189 27212 28260 28262
spec 26993 2910 26994
subst 28188 28190 27213 28263 28264
refl 28184
law 28266
subst 28187 28183 27213 28265 28267
spec 27003 2910 27004
subst 28182 28184 27214 28268 28269
refl 28178
law 28271
subst 28181 28177 27214 28270 28272
spec 27013 2910 27014
subst 28176 28178 27215 28273 28274
refl 28172
law 28276
subst 28175 28171 27215 28275 28277
spec 27023 2910 27024
subst 28170 28172 27216 28278 28279
refl 28166
law 28281
subst 28169 28165 27216 28280 28282
spec 27033 2910 27034
subst 28164 28166 27217 28283 28284
refl 28160
law 28286
subst 28163 28159 27217 28285 28287
spec 27043 2910 27044
subst 28158 28160 27218 28288 28289
refl 28154
law 28291
subst 28157 28153 27218 28290 28292
spec 27053 2910 27054
subst 28152 28154 27219 28293 28294
refl 28148
law 28296
subst 28151 28147 27219 28295 28297
spec 27063 2910 27064
subst 28146 28148 27220 28298 28299
refl 28142
law 28301
subst 28145 28141 27220 28300 28302
spec 27073 2910 27074
subst 28140 28142 27221 28303 28304
refl 28136
law 28306
subst 28139 28135 27221 28305 28307
spec 27083 2910 27084
subst 28134 28136 27222 28308 28309
refl 28130
law 28311
subst 28133 28129 27222 28310 28312
spec 27093 2910 27094
subst 28128 28130 27223 28313 28314
refl 28124
law 28316
subst 28127 28123 27223 28315 28317
spec 27103 2910 27104
subst 28122 28124 27224 28318 28319
refl 28118
law 28321
subst 28121 28117 27224 28320 28322
spec 27113 2910 27114
subst 28116 28118 27225 28323 28324
refl 28112
law 28326
subst 28115 28111 27225 28325 28327
spec 27123 2910 27124
subst 28110 28112 27226 28328 28329
refl 28106
law 28331
subst 28109 28105 27226 28330 28332
spec 27133 2910 27134
subst 28104 28106 27227 28333 28334
refl 28100
law 28336
subst 28103 28099 27227 28335 28337
spec 27143 2910 27144
subst 28098 28100 27228 28338 28339
refl 28094
law 28341
subst 28097 28093 27228 28340 28342
spec 27153 2910 27154
subst 28092 28094 27229 28343 28344
refl 28088
law 28346
subst 28091 28087 27229 28345 28347
spec 27163 2910 27164
subst 28086 28088 27230 28348 28349
refl 28082
law 28351
subst 28085 28081 27230 28350 28352
spec 27173 2910 27174
subst 28080 28082 27231 28353 28354
= 27205 26012
refl 27203
law 28357
subst 28356 24396 24492 26175 28358
subst 27206 28078 27231 28355 28359
subst 27206 27231 27204 28077 28360
+ 24337 679
+ 24337 681
= 28362 28363
imp 28364 89
all 28365
imp 28366 89
imp 28367 89
all 28368
imp 28369 89
+ 24356 1293
+ 24356 1295
= 28371 28372
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
all 28377
imp 28378 89
+ 7234 1293
= 28380 1305
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
all 28385
imp 28386 89
+ 24356 7234
+ 28388 1293
+ 24356 17
+ 28390 1295
= 28389 28391
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
all 28396
imp 28397 89
imp 28387 28398
imp 28379 28399
* 2400 2400
* 368 28401
+ 28402 2388
+ 28402 2390
= 28403 28404
imp 28405 89
all 28406
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
+ 28402 127
+ 28412 2388
+ 28402 17
+ 28414 2390
= 28413 28415
imp 28416 89
all 28417
imp 28418 89
imp 28419 89
all 28420
imp 28421 89
imp 24161 28422
imp 28411 28423
all 28424
* 18543 18543
* 368 28426
+ 28427 3581
= 28428 11615
imp 28429 89
all 28430
imp 28431 89
imp 28432 89
all 28433
imp 28434 89
+ 28427 127
+ 28436 3581
+ 148 1937
= 28437 28438
imp 28439 89
all 28440
imp 28441 89
imp 28442 89
all 28443
imp 28444 89
imp 12415 28445
imp 28435 28446
all 28447
all 28448
+ 2856 3301
+ 148 2651
= 28450 28451
imp 28452 89
all 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
imp 12352 28458
imp 24277 28459
all 28460
all 28461
all 28462
spec 2871 142 3652
spec 28463 24396 28464
spec 28449 24396 28465
spec 28425 2910 28466
spec 28400 2984 28467
= 24305 1305
imp 28469 89
all 28470
imp 28471 89
imp 28472 89
all 28473
imp 28474 89
spec 2095 142 3652
spec 28475 24396 28476
mp 28370 28468 28477
mp 2940 28478 3652
subst 27202 27203 27204 28361 28479
subst 24460 24461 24462 27193 28480
mp 24411 24451 28481
mp 24354 24400 28482
+ 2983 681
= 28362 28484
imp 28485 89
all 28486
imp 28487 89
imp 28488 89
all 28489
imp 28490 89
+ 51 679
+ 51 681
= 28492 28493
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
+ 51 1293
+ 51 1295
= 28501 28502
imp 28503 89
all 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
= 28371 1305
imp 28510 89
all 28511
imp 28512 89
imp 28513 89
all 28514
imp 28515 89
+ 51 17
+ 28517 1295
= 24366 28518
imp 28519 89
all 28520
imp 28521 89
imp 28522 89
all 28523
imp 28524 89
imp 28516 28525
imp 28509 28526
+ 51 2388
+ 51 2390
= 28528 28529
imp 28530 89
all 28531
imp 28532 89
imp 28533 89
all 28534
imp 28535 89
+ 51 127
+ 28537 2388
+ 28517 2390
= 28538 28539
imp 28540 89
all 28541
imp 28542 89
imp 28543 89
all 28544
imp 28545 89
imp 24161 28546
imp 28536 28547
all 28548
+ 51 3581
= 28550 11615
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
+ 28537 3581
= 28558 28438
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 12415 28565
imp 28557 28566
all 28567
all 28568
spec 28463 51 28464
spec 28569 51 28570
spec 28549 24396 28571
spec 28527 24144 28572
spec 28475 51 28476
mp 28500 28573 28574
+ 24336 679
+ 1939 681
= 28576 28577
imp 28578 89
all 28579
imp 28580 89
imp 28581 89
all 28582
imp 28583 89
+ 368 679
+ 368 681
= 28585 28586
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
all 28591
imp 28592 89
+ 368 1293
+ 368 1295
= 28594 28595
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
+ 24355 1293
= 28603 1305
imp 28604 89
all 28605
imp 28606 89
imp 28607 89
all 28608
imp 28609 89
+ 2219 1295
= 28371 28611
imp 28612 89
all 28613
imp 28614 89
imp 28615 89
all 28616
imp 28617 89
imp 28610 28618
imp 28602 28619
+ 368 2388
+ 368 2390
= 28621 28622
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
+ 18381 2388
+ 2219 2390
= 28630 28631
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
all 28636
imp 28637 89
imp 24161 28638
imp 28629 28639
all 28640
+ 368 3581
= 28642 11615
imp 28643 89
all 28644
imp 28645 89
imp 28646 89
all 28647
imp 28648 89
+ 18381 3581
= 28650 24259
imp 28651 89
all 28652
imp 28653 89
imp 28654 89
all 28655
imp 28656 89
imp 12415 28657
imp 28649 28658
all 28659
all 28660
spec 24291 368 24292
spec 28661 368 28662
spec 28641 24395 28663
spec 28620 2801 28664
spec 28475 368 28476
mp 28593 28665 28666
+ 18368 1293
= 28668 1296
imp 28669 89
all 28670
imp 28671 89
imp 28672 89
all 28673
imp 28674 89
= 28668 1305
imp 28676 89
all 28677
imp 28678 89
imp 28679 89
all 28680
imp 28681 89
+ 564 1295
= 28603 28683
imp 28684 89
all 28685
imp 28686 89
imp 28687 89
all 28688
imp 28689 89
imp 28682 28690
imp 28675 28691
* 2400 127
+ 28693 2388
+ 161 2390
= 28694 28695
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
imp 24161 28702
imp 2409 28703
all 28704
+ 18543 3581
= 28706 11615
imp 28707 89
all 28708
imp 28709 89
imp 28710 89
all 28711
imp 28712 89
* 18543 127
+ 28714 3581
= 28715 24259
imp 28716 89
all 28717
imp 28718 89
imp 28719 89
all 28720
imp 28721 89
imp 12415 28722
imp 28713 28723
all 28724
all 28725
spec 24291 2231 24292
spec 28726 1 28727
spec 28705 2231 28728
spec 28692 1 28729
mp 698 3652 3652
intro 28731
intro 28732
mp 700 3652 28733
intro 28734
dne 28735
mp 698 28730 28736
mp 698 28737 28736
mp 28584 28667 28738
mp 28491 28575 28739
mp 24346 28483 28740
mp 24108 24335 28741
intro 28742
intro 28743
gen 28744
gen 28745
gen 28746
gen 28747
gen 28748
mp 2999 24099 28749
intro 28750
* 246 2941
+ 28752 246
+ 28753 679
= 28754 2967
imp 28755 89
all 28756
imp 28757 89
imp 28758 89
all 28759
imp 28760 89
+ 28753 681
= 2965 28762
imp 28763 89
all 28764
imp 28765 89
imp 28766 89
all 28767
imp 28768 89
+ 383 246
+ 28770 1293
* 246 8239
+ 28772 246
+ 28773 1295
= 28771 28774
imp 28775 89
all 28776
imp 28777 89
imp 28778 89
all 28779
imp 28780 89
+ 28773 1293
= 28782 1305
imp 28783 89
all 28784
imp 28785 89
imp 28786 89
all 28787
imp 28788 89
= 28771 1305
imp 28790 89
all 28791
imp 28792 89
imp 28793 89
all 28794
imp 28795 89
imp 28789 28796
imp 28781 28797
+ 13969 2388
= 28799 2413
imp 28800 89
all 28801
imp 28802 89
imp 28803 89
all 28804
imp 28805 89
= 28799 2421
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
imp 24161 28813
imp 28806 28814
all 28815
* 246 14996
+ 28817 246
+ 10245 246
spec 24190 28819 24191
spec 28816 28818 28820
spec 28798 14365 28821
+ 246 679
+ 246 681
= 28823 28824
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
+ 2218 679
+ 28752 681
= 28832 28833
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
+ 383 1293
+ 28772 1295
= 28841 28842
imp 28843 89
all 28844
imp 28845 89
imp 28846 89
all 28847
imp 28848 89
+ 246 1293
= 28850 1305
imp 28851 89
all 28852
imp 28853 89
imp 28854 89
all 28855
imp 28856 89
+ 28772 17
+ 28858 1295
= 28771 28859
imp 28860 89
all 28861
imp 28862 89
imp 28863 89
all 28864
imp 28865 89
imp 28857 28866
imp 28849 28867
+ 367 2388
* 246 8396
+ 28870 2390
= 28869 28871
imp 28872 89
all 28873
imp 28874 89
imp 28875 89
all 28876
imp 28877 89
+ 367 127
+ 28879 2388
+ 28870 17
+ 28881 2390
= 28880 28882
imp 28883 89
all 28884
imp 28885 89
imp 28886 89
all 28887
imp 28888 89
imp 24161 28889
imp 28878 28890
all 28891
+ 2399 3581
= 28893 11615
imp 28894 89
all 28895
imp 28896 89
imp 28897 89
all 28898
imp 28899 89
+ 2399 127
+ 28901 3581
= 28902 28438
imp 28903 89
all 28904
imp 28905 89
imp 28906 89
all 28907
imp 28908 89
imp 12415 28909
imp 28900 28910
all 28911
all 28912
spec 28463 10245 28464
spec 28913 28817 28914
spec 28892 246 28915
spec 28868 246 28916
+ 2941 681
= 2062 28918
imp 28919 89
all 28920
imp 28921 89
imp 28922 89
all 28923
imp 28924 89
+ 246 1295
= 28850 28926
imp 28927 89
all 28928
imp 28929 89
imp 28930 89
all 28931
imp 28932 89
+ 2230 1295
= 28841 28934
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
all 28939
imp 28940 89
imp 24217 28941
imp 28933 28942
+ 2218 2388
+ 2230 2390
= 28944 28945
imp 28946 89
all 28947
imp 28948 89
imp 28949 89
all 28950
imp 28951 89
imp 24161 28952
imp 12648 28953
all 28954
= 12649 11615
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
all 28960
imp 28961 89
= 10316 24259
imp 28963 89
all 28964
imp 28965 89
imp 28966 89
all 28967
imp 28968 89
imp 12415 28969
imp 28962 28970
all 28971
all 28972
spec 24291 246 24292
spec 28973 246 28974
spec 28955 5 28975
spec 28943 14996 28976
spec 28475 246 28476
mp 28831 28977 28978
+ 8239 1293
= 28980 1305
imp 28981 89
all 28982
imp 28983 89
imp 28984 89
all 28985
imp 28986 89
+ 8239 1295
= 24305 28988
imp 28989 89
all 28990
imp 28991 89
imp 28992 89
all 28993
imp 28994 89
imp 28987 28995
spec 24322 14996 24323
spec 28996 5 28997
mp 2949 3652 3652
intro 28999
intro 29000
mp 2962 3652 29001
intro 29002
dne 29003
mp 2949 28998 29004
mp 28925 28979 29005
mp 28840 28917 29006
mp 28831 29007 28978
mp 28769 28822 29008
* 246 2910
+ 29010 29010
* 246 2930
+ 29012 29012
= 29013 1
= 1 14382
= 14382 1
* 15908 15908
* 27280 27280
= 29018 1
+ 24467 24467
spec 26918 24467 26924
+ 27776 27776
+ 27778 27778
= 29023 1
+ 24467 27776
+ 24503 27778
= 29026 26916
refl 29025
law 29028
subst 29027 27776 24467 27788 29029
= 29023 27792
refl 29022
law 29032
subst 29031 27776 24467 27788 29033
subst 29024 29025 29020 29030 29034
spec 27833 15908 27839
subst 29019 29022 29020 29035 29036
subst 29019 29020 27207 29021 29037
* 15908 2218
* 27280 383
= 29040 27831
refl 29039
law 29042
subst 29041 2218 15908 28051 29043
* 1 383
= 14382 29045
refl 14365
law 29047
subst 29046 2218 15908 28051 29048
subst 29016 29039 29017 29044 29049
subst 29016 29017 27207 29038 29050
subst 29015 14365 27207 29051 29048
+ 24467 29010
+ 24503 29012
= 29054 26916
= 29012 1
* 6721 2930
= 29057 1
+ 25778 25778
= 29059 1
+ 2930 25778
= 29061 24538
refl 9616
law 29063
subst 29062 9603 2910 25784 29064
= 29059 25788
refl 9613
law 29067
subst 29066 9603 2910 25784 29068
subst 29060 9616 24467 29065 29069
spec 6745 2910 6752
subst 29058 9613 24467 29070 29071
* 1 2930
= 29012 29073
refl 29010
law 29075
subst 29074 246 6721 6772 29076
subst 29056 9604 24467 29072 29077
refl 29053
law 29079
subst 29055 29010 24467 29078 29080
+ 1 29012
= 29013 29082
refl 29011
law 29084
subst 29083 29010 24467 29078 29085
subst 29014 29053 29020 29081 29086
subst 29014 29020 27207 29021 29087
subst 29014 27207 14365 29052 29088
* 246 7234
+ 29090 29090
+ 29091 1295
= 24305 29092
imp 29093 89
all 29094
imp 29095 89
imp 29096 89
all 29097
imp 29098 89
* 246 2984
+ 29010 29100
* 246 15020
+ 29012 29102
= 29103 1
+ 1939 26776
+ 1939 29105
+ 1939 29106
+ 51 29107
+ 51 29108
* 246 15029
+ 29110 246
= 1 29111
= 29111 1
+ 29107 6721
+ 2910 26781
+ 2910 29115
+ 2910 29116
+ 29117 6721
= 29118 1
+ 51 29106
+ 51 29120
+ 1939 29121
+ 51 29116
+ 51 29123
+ 2910 29124
= 29125 1
+ 1939 29120
+ 51 29127
+ 2910 29123
+ 51 29129
= 29130 263
spec 24536 29106 24543
refl 29128
law 29133
subst 29131 29127 29108 29132 29134
spec 24536 29120 24543
subst 29126 29128 29109 29135 29136
+ 29106 6721
+ 1939 29138
+ 29116 6721
+ 2910 29140
= 29141 9609
= 29140 1
+ 51 29105
+ 51 29144
+ 1939 29145
+ 51 29115
+ 51 29147
+ 2910 29148
= 29149 1
+ 1939 29144
+ 51 29151
+ 2910 29147
+ 51 29153
= 29154 263
spec 24536 29105 24543
refl 29152
law 29157
subst 29155 29151 29120 29156 29158
spec 24536 29144 24543
subst 29150 29152 29121 29159 29160
+ 29105 6721
+ 1939 29162
+ 29115 6721
+ 2910 29164
= 29165 9609
= 29164 1
+ 51 26777
+ 1939 29168
+ 51 26782
+ 2910 29170
= 29171 1
+ 1939 26777
+ 51 29173
+ 2910 26782
+ 51 29175
= 29176 263
spec 24536 26776 24543
refl 29174
law 29179
subst 29177 29173 29144 29178 29180
spec 24536 26777 24543
subst 29172 29174 29145 29181 29182
+ 26776 6721
+ 1939 29184
+ 26781 6721
+ 2910 29186
= 29187 9609
= 29186 1
+ 51 26775
+ 51 29190
+ 1939 29191
+ 51 26780
+ 51 29193
+ 2910 29194
= 29195 1
+ 1939 29190
+ 51 29197
+ 2910 29193
+ 51 29199
= 29200 263
spec 24536 26775 24543
refl 29198
law 29203
subst 29201 29197 26777 29202 29204
spec 24536 29190 24543
subst 29196 29198 29168 29205 29206
+ 26775 6721
+ 1939 29208
+ 26780 6721
+ 2910 29210
= 29211 9609
= 29210 1
+ 51 26774
+ 51 29214
+ 1939 29215
+ 51 26779
+ 51 29217
+ 2910 29218
= 29219 1
+ 1939 29214
+ 51 29221
+ 2910 29217
+ 51 29223
= 29224 263
spec 24536 26774 24543
refl 29222
law 29227
subst 29225 29221 29190 29226 29228
spec 24536 29214 24543
subst 29220 29222 29191 29229 29230
+ 26774 6721
+ 1939 29232
+ 26779 6721
+ 2910 29234
= 29235 9609
= 29234 1
+ 51 24467
+ 51 29238
+ 1939 29239
+ 51 24503
+ 51 29241
+ 2910 29242
= 29243 1
+ 1939 29238
+ 51 29245
+ 2910 29241
+ 51 29247
= 29248 263
spec 24536 24467 24543
refl 29246
law 29251
subst 29249 29245 29214 29250 29252
spec 24536 29238 24543
subst 29244 29246 29215 29253 29254
+ 24467 6721
+ 1939 29256
+ 24503 6721
+ 2910 29258
= 29259 9609
= 29258 1
+ 51 2910
+ 51 29262
+ 2910 29263
+ 51 2930
+ 51 29265
+ 2930 29266
= 29267 1
+ 2910 29262
+ 51 29269
+ 2930 29265
+ 51 29271
= 29272 263
spec 26818 2910 26819
refl 29270
law 29275
subst 29273 29269 29238 29274 29276
spec 26818 29262 26819
subst 29268 29270 29239 29277 29278
+ 2910 6721
+ 2910 29280
+ 2930 6721
+ 2930 29282
= 29283 24538
= 29282 1
+ 2910 51
+ 51 29286
+ 2930 51
+ 51 29288
= 29289 263
spec 26895 51 26896
refl 29287
law 29292
subst 29290 29286 29262 29291 29293
spec 26818 51 26819
subst 29285 29287 29263 29294 29295
refl 29281
law 29297
subst 29284 29280 29263 29296 29298
spec 26918 6721 26924
subst 29261 29281 29264 29299 29300
subst 29261 29264 29239 29279 29301
refl 29257
law 29303
subst 29260 29256 29239 29302 29304
+ 26779 1
+ 2910 26916
= 29306 29307
spec 24569 24467 24570
spec 29308 6721 29309
subst 29237 29257 29240 29305 29310
subst 29237 29240 29215 29255 29311
refl 29233
law 29313
subst 29236 29232 29215 29312 29314
+ 26780 1
+ 2910 29306
= 29316 29317
spec 24569 26774 24570
spec 29318 6721 29319
subst 29213 29233 29216 29315 29320
subst 29213 29216 29191 29231 29321
refl 29209
law 29323
subst 29212 29208 29191 29322 29324
+ 26781 1
+ 2910 29316
= 29326 29327
spec 24569 26775 24570
spec 29328 6721 29329
subst 29189 29209 29192 29325 29330
subst 29189 29192 29168 29207 29331
refl 29185
law 29333
subst 29188 29184 29168 29332 29334
+ 29115 1
+ 2910 29326
= 29336 29337
spec 24569 26776 24570
spec 29338 6721 29339
subst 29167 29185 29169 29335 29340
subst 29167 29169 29145 29183 29341
refl 29163
law 29343
subst 29166 29162 29145 29342 29344
+ 29116 1
+ 2910 29336
= 29346 29347
spec 24569 29105 24570
spec 29348 6721 29349
subst 29143 29163 29146 29345 29350
subst 29143 29146 29121 29161 29351
refl 29139
law 29353
subst 29142 29138 29121 29352 29354
+ 29117 1
+ 2910 29346
= 29356 29357
spec 24569 29106 24570
spec 29358 6721 29359
subst 29119 29139 29122 29355 29360
subst 29119 29122 29109 29137 29361
+ 29107 246
+ 29117 246
= 29364 29356
refl 29363
law 29366
subst 29365 246 6721 6772 29367
= 29111 14063
= 29110 1
* 6721 26830
* 6721 26835
= 29372 1
+ 26830 26830
+ 26835 26835
= 29375 1
+ 26829 26830
+ 1939 29377
+ 26834 26835
+ 2910 29379
= 29380 9609
= 29379 1
+ 26828 26830
+ 1939 29383
+ 26833 26835
+ 2910 29385
= 29386 9609
= 29385 1
+ 1939 26839
+ 2910 26841
= 29390 9609
refl 29389
law 29392
subst 29391 26839 26776 26866 29393
+ 26833 1
= 29395 25226
spec 24569 2910 24570
spec 29396 26830 29397
subst 29388 29389 29105 29394 29398
refl 29384
law 29400
subst 29387 29383 29105 29399 29401
+ 26834 1
+ 2910 29395
= 29403 29404
spec 24569 26828 24570
spec 29405 26830 29406
subst 29382 29384 29106 29402 29407
refl 29378
law 29409
subst 29381 29377 29106 29408 29410
+ 26835 1
+ 2910 29403
= 29412 29413
spec 24569 26829 24570
spec 29414 26830 29415
subst 29376 29378 29107 29411 29416
* 51 26830
+ 29418 29418
* 51 26835
+ 29420 29420
= 29421 1
+ 26830 29418
+ 26835 29420
= 29424 29412
= 29420 1
* 51 26829
+ 9600 29427
* 51 26834
+ 9603 29429
= 29430 1
+ 1939 29427
+ 2910 29429
= 29433 9609
= 29429 1
* 51 26828
+ 9600 29436
* 51 26833
+ 9603 29438
= 29439 1
+ 1939 29436
+ 2910 29438
= 29442 9609
= 29438 1
+ 9600 9603
+ 9603 25778
= 29446 1
+ 1939 9603
+ 2910 25778
= 29449 9609
refl 29448
law 29451
subst 29450 9603 2910 25784 29452
= 29446 25788
refl 29445
law 29455
subst 29454 9600 1939 9618 29456
subst 29447 29448 26828 29453 29457
spec 25845 2910 25846
subst 29444 29445 26828 29458 29459
refl 29441
law 29461
subst 29443 29436 26828 29460 29462
+ 1 29438
= 29439 29464
refl 29437
law 29466
subst 29465 9600 1939 9618 29467
subst 29440 29441 26829 29463 29468
spec 25845 26828 25846
subst 29435 29437 26829 29469 29470
refl 29432
law 29472
subst 29434 29427 26829 29471 29473
+ 1 29429
= 29430 29475
refl 29428
law 29477
subst 29476 9600 1939 9618 29478
subst 29431 29432 26830 29474 29479
spec 25845 26829 25846
subst 29426 29428 26830 29480 29481
refl 29423
law 29483
subst 29425 29418 26830 29482 29484
+ 1 29420
= 29421 29486
refl 29419
law 29488
subst 29487 29418 26830 29482 29489
subst 29422 29423 29374 29485 29490
spec 6745 26830 6752
subst 29373 29419 29374 29491 29492
subst 29373 29374 29107 29417 29493
* 6721 14996
* 6721 15029
= 29496 6743
= 15029 1
= 15029 24538
refl 14996
law 29500
subst 29499 2983 9594 9646 29501
subst 29498 26878 26830 26907 29502
refl 29495
law 29504
subst 29497 14996 26830 29503 29505
* 1 15029
= 29110 29507
refl 28817
law 29509
subst 29508 246 6721 6772 29510
subst 29370 29495 29371 29506 29511
subst 29370 29371 29107 29494 29512
refl 28818
law 29514
subst 29369 28817 29107 29513 29515
subst 29113 29363 29114 29368 29516
subst 29113 29114 29109 29362 29517
subst 29112 28818 29109 29518 29515
+ 1939 9594
+ 1939 29520
+ 1939 29521
+ 51 29522
+ 51 29523
+ 24467 29524
+ 2910 27207
+ 2910 29526
+ 51 29527
+ 51 29528
+ 24503 29529
= 29530 1
+ 1939 26830
+ 1939 29532
+ 1939 29533
+ 51 29534
+ 51 29535
+ 2910 29536
+ 2910 26835
+ 2910 29538
+ 2910 29539
+ 51 29540
+ 51 29541
+ 2930 29542
= 29543 1
+ 2910 29535
+ 51 29545
+ 2930 29541
+ 51 29547
= 29548 263
= 29547 1
+ 2910 29534
+ 51 29551
+ 2930 29540
+ 51 29553
= 29554 263
= 29553 1
+ 2910 29533
+ 1939 29557
+ 2930 29539
+ 2910 29559
= 29560 9609
= 29559 1
+ 2910 29532
+ 1939 29563
+ 2930 29538
+ 2910 29565
= 29566 9609
= 29565 1
spec 25227 26830 25228
subst 29568 29389 29105 29394 29569
refl 29564
law 29571
subst 29567 29563 29105 29570 29572
spec 25227 29532 25228
subst 29562 29564 29106 29573 29574
refl 29558
law 29576
subst 29561 29557 29106 29575 29577
spec 25227 29533 25228
subst 29556 29558 29107 29578 29579
refl 29552
law 29581
subst 29555 29551 29107 29580 29582
spec 26818 29534 26819
subst 29550 29552 29108 29583 29584
refl 29546
law 29586
subst 29549 29545 29108 29585 29587
spec 26818 29535 26819
subst 29544 29546 29109 29588 29589
+ 2910 29524
+ 2910 29591
+ 2930 29529
+ 2930 29593
= 29594 24538
= 29593 1
+ 2910 29523
+ 51 29597
+ 2930 29528
+ 51 29599
= 29600 263
= 29599 1
+ 2910 29522
+ 51 29603
+ 2930 29527
+ 51 29605
= 29606 263
= 29605 1
+ 2910 29521
+ 1939 29609
+ 2930 29526
+ 2910 29611
= 29612 9609
= 29611 1
+ 2910 29520
+ 1939 29615
+ 2930 27207
+ 2910 29617
= 29618 9609
= 29617 1
+ 1939 26878
+ 2910 26880
= 29622 9609
refl 29621
law 29624
subst 29623 26878 26830 26907 29625
spec 25227 9594 25228
subst 29620 29621 29532 29626 29627
refl 29616
law 29629
subst 29619 29615 29532 29628 29630
spec 25227 29520 25228
subst 29614 29616 29533 29631 29632
refl 29610
law 29634
subst 29613 29609 29533 29633 29635
spec 25227 29521 25228
subst 29608 29610 29534 29636 29637
refl 29604
law 29639
subst 29607 29603 29534 29638 29640
spec 26818 29522 26819
subst 29602 29604 29535 29641 29642
refl 29598
law 29644
subst 29601 29597 29535 29643 29645
spec 26818 29523 26819
subst 29596 29598 29536 29646 29647
refl 29592
law 29649
subst 29595 29591 29536 29648 29650
spec 26918 29524 26924
subst 29531 29592 29537 29651 29652
subst 29531 29537 29109 29590 29653
+ 24467 29100
+ 24503 29102
= 29656 26916
= 29102 1
* 6721 26190
* 6721 26192
= 29660 1
+ 26190 26190
+ 26192 26192
= 29663 1
+ 9594 26190
+ 51 29665
+ 24468 26192
+ 51 29667
= 29668 263
= 29667 1
+ 51 29521
+ 1939 29671
spec 24536 29521 24543
+ 9593 26190
+ 1939 29674
+ 24467 26192
+ 2910 29676
= 29677 9609
= 29676 1
+ 51 29520
+ 1939 29680
spec 24536 29520 24543
+ 1939 26190
+ 1939 29683
+ 2910 26192
+ 2910 29685
= 29686 9609
spec 24536 9594 24543
refl 29684
law 29689
subst 29687 29683 29680 29688 29690
spec 24565 26190 24571
subst 29679 29684 29681 29691 29692
subst 29679 29681 29671 29682 29693
refl 29675
law 29695
subst 29678 29674 29671 29694 29696
spec 24580 26190 24581
subst 29670 29675 29672 29697 29698
subst 29670 29672 29523 29673 29699
refl 29666
law 29701
subst 29669 29665 29523 29700 29702
+ 26192 1
+ 51 24578
= 29704 29705
spec 6851 9594 6852
spec 29706 26190 29707
subst 29664 29666 29524 29703 29708
* 51 26190
+ 29710 29710
* 51 26192
+ 29712 29712
= 29713 1
+ 26190 29710
+ 26192 29712
= 29716 29704
= 29712 1
* 51 9594
+ 12582 29719
* 51 24468
+ 12582 29721
= 29722 1
+ 51 29719
+ 51 29721
= 29725 263
= 29721 1
* 51 9593
+ 9600 29728
* 51 24467
+ 9603 29730
= 29731 1
+ 1939 29728
+ 2910 29730
= 29734 9609
= 29730 1
spec 25845 1939 25846
subst 29736 9612 9593 9627 29737
refl 29733
law 29739
subst 29735 29728 9593 29738 29740
+ 1 29730
= 29731 29742
refl 29729
law 29744
subst 29743 9600 1939 9618 29745
subst 29732 29733 9594 29741 29746
spec 25845 9593 25846
subst 29727 29729 9594 29747 29748
refl 29724
law 29750
subst 29726 29719 9594 29749 29751
+ 1 29721
= 29722 29753
refl 29720
law 29755
subst 29754 12582 51 12587 29756
subst 29723 29724 26190 29752 29757
spec 12599 9594 12605
subst 29718 29720 26190 29758 29759
refl 29715
law 29761
subst 29717 29710 26190 29760 29762
+ 1 29712
= 29713 29764
refl 29711
law 29766
subst 29765 29710 26190 29760 29767
subst 29714 29715 29662 29763 29768
spec 6745 26190 6752
subst 29661 29711 29662 29769 29770
subst 29661 29662 29524 29709 29771
* 6721 2984
* 6721 15020
= 29774 6743
refl 29773
law 29776
subst 29775 2984 26190 27182 29777
* 1 15020
= 29102 29779
refl 29100
law 29781
subst 29780 246 6721 6772 29782
subst 29658 29773 29659 29778 29783
subst 29658 29659 29524 29772 29784
refl 29655
law 29786
subst 29657 29100 29524 29785 29787
+ 1 29102
= 29103 29789
refl 29101
law 29791
subst 29790 29010 24467 29078 29792
subst 29104 29655 29525 29788 29793
subst 29104 29525 29109 29654 29794
subst 29104 29109 28818 29519 29795
* 246 2932
+ 29797 679
* 246 2928
+ 29799 681
= 29798 29800
imp 29801 89
all 29802
imp 29803 89
imp 29804 89
all 29805
imp 29806 89
+ 29799 679
= 29808 29800
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
all 29813
imp 29814 89
+ 29090 1293
+ 29090 1295
= 29816 29817
imp 29818 89
all 29819
imp 29820 89
imp 29821 89
all 29822
imp 29823 89
* 246 9752
+ 29825 1293
= 29826 1305
imp 29827 89
all 29828
imp 29829 89
imp 29830 89
all 29831
imp 29832 89
+ 29090 29825
+ 29834 1293
+ 29090 17
+ 29836 1295
= 29835 29837
imp 29838 89
all 29839
imp 29840 89
imp 29841 89
all 29842
imp 29843 89
imp 29833 29844
imp 29824 29845
* 246 7293
+ 29847 2388
+ 29847 2390
= 29848 29849
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
all 29854
imp 29855 89
+ 29847 127
+ 29857 2388
+ 29847 17
+ 29859 2390
= 29858 29860
imp 29861 89
all 29862
imp 29863 89
imp 29864 89
all 29865
imp 29866 89
imp 24161 29867
imp 29856 29868
all 29869
* 246 4958
+ 29871 3581
= 29872 11615
imp 29873 89
all 29874
imp 29875 89
imp 29876 89
all 29877
imp 29878 89
+ 29871 127
+ 29880 3581
= 29881 28438
imp 29882 89
all 29883
imp 29884 89
imp 29885 89
all 29886
imp 29887 89
imp 12415 29888
imp 29879 29889
all 29890
all 29891
spec 28463 29010 28464
spec 29892 29010 29893
spec 29870 29100 29894
spec 29846 29010 29895
spec 28475 29010 28476
mp 29815 29896 29897
+ 2932 679
+ 2928 681
= 29899 29900
imp 29901 89
all 29902
imp 29903 89
imp 29904 89
all 29905
imp 29906 89
+ 9752 1293
= 29908 1305
imp 29909 89
all 29910
imp 29911 89
imp 29912 89
all 29913
imp 29914 89
= 29826 28934
imp 29916 89
all 29917
imp 29918 89
imp 29919 89
all 29920
imp 29921 89
imp 29915 29922
imp 28933 29923
spec 28955 2984 28975
spec 29924 2910 29925
mp 28831 29926 28978
+ 7234 1295
= 24305 29928
imp 29929 89
all 29930
imp 29931 89
imp 29932 89
all 29933
imp 29934 89
imp 28387 29935
spec 24322 2910 24323
spec 29936 2984 29937
mp 2940 29938 3652
mp 29907 29927 29939
mp 29807 29898 29940
subst 29099 29101 28818 29796 29941
subst 28789 29011 14365 29089 29942
mp 28761 29009 29943
intro 29944
intro 29945
gen 29946
gen 29947
gen 29948
gen 29949
gen 29950
mp 2981 28751 29951
intro 29952
+ 2908 1552
+ 2910 1555
= 29954 29955
imp 29956 89
all 29957
imp 29958 89
imp 29959 89
all 29960
imp 29961 89
= 681 279
imp 29963 89
all 29964
imp 29965 89
+ 127 246
+ 29967 679
= 29968 691
imp 29969 89
all 29970
imp 29971 89
imp 29972 89
all 29973
imp 29974 89
+ 29967 1293
= 29976 1305
imp 29977 89
all 29978
imp 29979 89
imp 29980 89
all 29981
imp 29982 89
imp 29975 29983
imp 29966 29984
+ 127 1293
= 29986 1305
imp 29987 89
all 29988
imp 29989 89
imp 29990 89
all 29991
imp 29992 89
imp 29993 24161
imp 12398 29994
all 29995
= 2390 127
imp 29997 89
all 29998
imp 29999 89
imp 545 12415
imp 30000 30001
all 30002
all 30003
spec 1691 142 3652
spec 30004 127 30005
spec 29996 14063 30006
spec 29985 802 30007
mp 2876 30008 3652
+ 2910 279
+ 30010 1552
= 30011 29955
imp 30012 89
all 30013
imp 30014 89
imp 30015 89
all 30016
imp 30017 89
+ 30010 1555
= 29954 30019
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
all 30024
imp 30025 89
+ 2930 307
+ 30027 681
= 29968 30028
imp 30029 89
all 30030
imp 30031 89
imp 30032 89
all 30033
imp 30034 89
+ 30027 679
= 30036 691
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
all 30041
imp 30042 89
imp 30043 29975
imp 30035 30044
+ 142 246
+ 30046 1293
= 30047 1296
imp 30048 89
all 30049
imp 30050 89
imp 30051 89
all 30052
imp 30053 89
= 30047 1305
imp 30055 89
all 30056
imp 30057 89
imp 30058 89
all 30059
imp 30060 89
imp 29993 30061
imp 30054 30062
all 30063
+ 802 127
= 12277 2413
imp 30066 89
all 30067
imp 30068 89
imp 30069 89
all 30070
imp 30071 89
= 12277 2421
imp 30073 89
all 30074
imp 30075 89
imp 30076 89
all 30077
imp 30078 89
imp 24161 30079
imp 30072 30080
all 30081
all 30082
spec 1681 127 3652
spec 30083 14063 30084
spec 30064 30065 30085
spec 30045 802 30086
+ 2892 246
+ 2896 246
= 30089 1
+ 802 2881
+ 246 127
+ 1939 30092
= 30093 1
refl 30065
law 30095
+ 1939 1
= 30093 30097
= 247 279
imp 30099 89
all 30100
imp 30101 89
imp 30102 2877
= 9905 246
imp 30104 89
all 30105
imp 30106 89
imp 30107 206
imp 30108 89
imp 30103 30109
imp 30110 89
imp 30111 30103
= 25 307
imp 30113 89
all 30114
imp 30115 89
= 8 279
imp 30116 30117
= 9268 17
imp 30119 89
all 30120
imp 30121 89
imp 30122 206
imp 30123 89
imp 30118 30124
imp 30125 89
imp 30126 30118
all 30127
spec 2840 127 3652
spec 30128 246 30129
spec 30112 17 30130
mp 2891 30131 3652
mp 2880 30132 3652
refl 30091
law 30134
subst 30098 2881 127 30133 30135
subst 30094 30065 30065 30096 30136
+ 51 2892
+ 51 30138
= 1 30093
+ 51 28517
+ 802 30141
+ 51 28537
+ 1939 30143
= 30144 1
+ 802 28517
+ 51 30146
+ 1939 28537
+ 51 30148
= 30149 263
+ 1939 263
+ 51 30097
= 30151 30152
+ 2910 8
+ 5 9609
= 30154 30155
all 30156
spec 34 802 3652
spec 30157 51 30158
spec 30153 17 30159
refl 30147
law 30161
subst 30150 30146 30138 30160 30162
spec 30153 28517 30159
subst 30145 30147 30139 30163 30164
= 30092 1
+ 6721 17
spec 6847 17 6853
+ 1 127
= 30092 30169
refl 2881
law 30171
subst 30170 246 6721 6772 30172
subst 30166 30167 30141 30168 30173
subst 30098 2881 30141 30174 30135
subst 30094 30142 30139 30165 30175
subst 30140 30091 30139 30176 30135
+ 2892 6721
+ 2896 6721
= 30179 1
+ 17 6721
+ 802 30181
+ 127 6721
+ 1939 30183
= 30184 30097
= 30183 1
+ 51 7346
+ 127 51
+ 51 30188
= 30189 263
= 128 30169
spec 15 17 3652
spec 30191 51 30192
refl 30187
law 30194
subst 30190 7346 28517 30193 30195
+ 127 263
+ 51 128
= 30197 30198
+ 142 8
+ 5 143
= 30200 30201
all 30202
spec 34 17 3652
spec 30203 51 30204
spec 30199 51 30205
subst 30186 30187 30141 30196 30206
refl 30182
law 30208
subst 30185 30181 30141 30207 30209
+ 2896 1
+ 1939 128
= 30211 30212
+ 2910 5
+ 30214 1
= 30215 30154
all 30216
spec 23 802 3652
spec 30217 17 30218
spec 30213 6721 30219
subst 30180 30182 30142 30210 30220
subst 30180 30142 30139 30165 30221
= 30089 30211
refl 30088
law 30224
subst 30223 246 6721 6772 30225
subst 30090 30178 30139 30222 30226
subst 30090 30139 30091 30177 30227
subst 30090 30091 30065 30137 30228
+ 17 679
+ 2930 279
+ 30231 246
+ 30232 681
= 30230 30233
imp 30234 89
all 30235
imp 30236 89
imp 30237 89
all 30238
imp 30239 89
refl 14063
law 30241
+ 246 1552
+ 246 1555
= 30243 30244
imp 30245 89
all 30246
imp 30247 89
imp 30248 89
all 30249
imp 30250 89
+ 2910 142
+ 30252 1555
= 23475 30253
imp 30254 89
all 30255
imp 30256 89
imp 30257 89
all 30258
imp 30259 89
+ 30231 681
= 2062 30261
imp 30262 89
all 30263
imp 30264 89
imp 30265 89
all 30266
imp 30267 89
= 28823 691
imp 30269 89
all 30270
imp 30271 89
imp 30272 89
all 30273
imp 30274 89
+ 30231 17
+ 30276 681
= 29968 30277
imp 30278 89
all 30279
imp 30280 89
imp 30281 89
all 30282
imp 30283 89
imp 30275 30284
imp 30268 30285
+ 2928 307
+ 30287 1295
= 12386 30288
imp 30289 89
all 30290
imp 30291 89
imp 30292 89
all 30293
imp 30294 89
+ 26106 1293
+ 30287 17
+ 30297 1295
= 30296 30298
imp 30299 89
all 30300
imp 30301 89
imp 30302 89
all 30303
imp 30304 89
imp 29993 30305
imp 30295 30306
all 30307
= 12399 2402
imp 30309 89
all 30310
imp 30311 89
imp 30312 89
all 30313
imp 30314 89
+ 2856 2388
+ 148 2390
= 30316 30317
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
all 30322
imp 30323 89
imp 24161 30324
imp 30315 30325
all 30326
all 30327
= 12310 11615
imp 30329 89
all 30330
imp 30331 89
imp 30332 89
all 30333
imp 30334 89
+ 2856 3581
= 30336 28438
imp 30337 89
all 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
imp 12415 30343
imp 30335 30344
all 30345
all 30346
all 30347
spec 2871 127 3652
spec 30348 1 30349
spec 30328 2892 30350
spec 30308 246 30351
spec 30286 246 30352
= 1 2896
imp 2800 30354
+ 1555 5
= 30356 30252
imp 30357 89
all 30358
imp 30359 89
imp 30360 89
imp 627 30361
imp 30362 89
imp 2808 30363
imp 30364 89
imp 30355 30365
imp 30366 89
= 30230 30261
imp 30368 89
all 30369
imp 30370 89
imp 30371 89
all 30372
imp 30373 89
imp 30367 30374
= 1 30252
imp 507 30376
= 518 30231
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
imp 517 30382
imp 30383 89
imp 513 30384
imp 30385 89
imp 30377 30386
imp 30387 89
+ 30287 489
= 659 30389
imp 30390 89
all 30391
imp 30392 89
imp 30393 89
all 30394
imp 30395 89
imp 30388 30396
all 30397
spec 670 2892 3652
spec 30398 127 30399
spec 30375 1 30400
mp 2907 30401 3652
mp 30260 30353 30402
= 30230 691
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
all 30408
imp 30409 89
spec 2095 127 3652
spec 30410 246 30411
mp 30251 30403 30412
subst 30240 14063 14063 30242 30413
subst 29975 30088 30065 30229 30414
mp 30026 30087 30415
+ 1939 142
+ 30417 7942
+ 1939 537
= 30418 30419
imp 30420 89
all 30421
imp 30422 89
spec 30016 0 3652
+ 30065 3026
+ 802 3014
= 30425 30426
spec 30421 51 3652
= 30418 1
+ 1939 15916
= 1 30430
= 30430 30097
refl 30426
law 30433
subst 30432 3014 127 15922 30434
subst 30431 30426 30065 30435 30434
+ 30065 0
add0 30065
law 30438
+ 30417 1
= 30418 30440
mul0 127
law 30442
refl 30425
law 30444
subst 30441 3026 0 30443 30445
subst 30429 30437 30065 30439 30446
subst 30429 30065 30426 30436 30447
mp 30427 30428 30448
intro 30449
mp 30423 30424 30450
intro 30451
mp 30018 30416 30452
mp 29962 30009 30453
intro 30454
intro 30455
intro 30456
intro 30457
gen 30458
gen 30459
gen 30460
gen 30461
gen 30462
mp 2927 29953 30463
intro 30464
+ 26106 679
= 30466 2858
imp 30467 89
all 30468
imp 30469 89
imp 30470 89
all 30471
imp 30472 89
+ 26106 681
= 2857 30474
imp 30475 89
all 30476
imp 30477 89
imp 30478 89
all 30479
imp 30480 89
+ 307 142
+ 30482 1293
+ 279 142
+ 30484 1295
= 30483 30485
imp 30486 89
all 30487
imp 30488 89
imp 30489 89
all 30490
imp 30491 89
+ 30484 1293
= 30493 1305
imp 30494 89
all 30495
imp 30496 89
imp 30497 89
all 30498
imp 30499 89
= 30483 1305
imp 30501 89
all 30502
imp 30503 89
imp 30504 89
all 30505
imp 30506 89
imp 30500 30507
imp 30492 30508
+ 314 279
+ 30510 2388
= 30511 2413
imp 30512 89
all 30513
imp 30514 89
imp 30515 89
all 30516
imp 30517 89
= 30511 2421
imp 30519 89
all 30520
imp 30521 89
imp 30522 89
all 30523
imp 30524 89
imp 24161 30525
imp 30518 30526
all 30527
spec 24190 150 24191
spec 30528 18 30529
spec 30509 25 30530
+ 307 1293
= 30532 2222
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
all 30537
imp 30538 89
+ 23327 1293
+ 279 17
+ 30541 1295
= 30540 30542
imp 30543 89
all 30544
imp 30545 89
imp 30546 89
all 30547
imp 30548 89
imp 30539 30549
+ 314 2388
= 30551 2413
imp 30552 89
all 30553
imp 30554 89
imp 30555 89
all 30556
imp 30557 89
+ 23348 2388
+ 1586 2390
= 30559 30560
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
all 30565
imp 30566 89
imp 30558 30567
all 30568
+ 148 3581
+ 1586 1937
= 30570 30571
imp 30572 89
all 30573
imp 30574 89
imp 30575 89
all 30576
imp 30577 89
imp 24179 30578
all 30579
all 30580
spec 2854 142 3652
spec 30581 127 30582
spec 30569 17 30583
spec 30550 5 30584
mp 2061 30585 3652
mp 30481 30531 30586
= 12386 1296
imp 30588 89
all 30589
imp 30590 89
imp 30591 89
all 30592
imp 30593 89
+ 1551 1293
+ 1554 1295
= 30595 30596
imp 30597 89
all 30598
imp 30599 89
imp 30600 89
all 30601
imp 30602 89
imp 30594 30603
= 12399 2413
imp 30605 89
all 30606
imp 30607 89
imp 30608 89
all 30609
imp 30610 89
+ 17 279
+ 30612 2388
= 30613 24426
imp 30614 89
all 30615
imp 30616 89
imp 30617 89
all 30618
imp 30619 89
imp 30611 30620
all 30621
imp 24179 24444
all 30623
all 30624
spec 1581 142 3652
spec 30625 5 30626
spec 30622 1 30627
spec 30604 17 30628
mp 2069 30629 3652
mp 30473 30587 30630
intro 30631
intro 30632
gen 30633
gen 30634
gen 30635
gen 30636
gen 30637
mp 2872 30465 30638
intro 30639
* 307 17
+ 2856 30641
= 30642 30474
imp 30643 89
all 30644
imp 30645 89
spec 30490 5 3652
spec 30644 1 3652
= 30642 1
+ 1564 17
+ 279 30641
+ 30651 127
= 30652 1
+ 1565 17
+ 142 679
+ 30655 127
= 30656 1
+ 21907 1554
= 1 30466
= 30466 1
+ 1554 21907
+ 25912 2474
= 30662 1
+ 21907 127
+ 17 30664
+ 2474 1
+ 127 30666
+ 2474 128
= 30667 30668
spec 30203 21907 30204
spec 30669 127 30670
+ 127 21907
+ 17 30672
+ 142 2474
+ 127 30674
= 30675 128
spec 26110 21907 26111
refl 30673
law 30678
subst 30676 30672 30664 30677 30679
+ 25912 1
= 30681 26117
+ 26071 1
= 30683 30200
all 30684
spec 23 17 3652
spec 30685 127 30686
spec 30682 21907 30687
subst 30663 30673 30665 30680 30688
subst 30663 30665 30658 30671 30689
+ 25912 679
= 30691 30681
= 681 9282
spec 66 279 3652
spec 30693 1 30694
refl 1556
law 30696
subst 30692 1555 21907 30695 30697
+ 1 679
= 30466 30699
refl 2843
law 30701
subst 30700 1586 1554 26112 30702
subst 30660 1556 30661 30698 30703
subst 30660 30661 30658 30690 30704
subst 30659 2843 30658 30705 30702
+ 30664 17
+ 2474 142
+ 30708 127
= 30709 1
+ 21907 1586
+ 2474 26106
= 30712 30666
refl 30711
law 30714
subst 30713 1586 1554 26112 30715
+ 30708 1
+ 2474 143
= 30717 30718
* 17 314
+ 30720 5
+ 30721 1
+ 30720 8
= 30722 30723
all 30724
spec 23 21907 3652
spec 30725 127 30726
spec 30719 17 30727
subst 30710 30711 30658 30716 30728
= 30656 30169
= 30655 1
= 30655 143
refl 1565
law 30733
subst 30732 1555 21907 30695 30734
subst 30731 30672 30664 30677 30735
refl 30654
law 30737
subst 30730 1565 30664 30736 30738
subst 30657 30707 30658 30729 30739
subst 30657 30658 2843 30706 30740
= 30652 30169
refl 30650
law 30743
subst 30742 1564 1565 3652 30744
subst 30653 30654 2843 30741 30745
* 5 279
+ 30747 1551
= 1 30652
+ 30747 142
+ 30750 17
* 17 307
+ 30752 279
+ 30753 127
= 30754 1
+ 30747 148
+ 30752 2856
+ 30752 1
= 30757 30758
spec 9907 17 9908
refl 30756
law 30761
subst 30759 148 1551 30760 30762
+ 30753 1
+ 30752 9905
= 30764 30765
* 127 314
+ 30767 5
+ 30768 1
+ 30767 8
= 30769 30770
all 30771
spec 23 30747 3652
spec 30772 142 30773
spec 30766 17 30774
subst 30755 30756 30748 30763 30775
= 30651 1
+ 142 30747
spec 9907 30747 9908
= 30651 9905
spec 30693 5 30694
refl 1564
law 30782
subst 30780 1552 30747 30781 30783
subst 30777 30778 30750 30779 30784
subst 30742 1564 30750 30785 30744
subst 30653 30751 30748 30776 30786
subst 30749 30650 30748 30787 30744
+ 1551 30747
+ 127 279
+ 30790 30752
= 30791 1
+ 17 30750
+ 127 30758
+ 30752 128
= 30794 30795
spec 30203 30747 30204
spec 30796 142 30797
+ 17 30778
+ 279 30752
+ 127 30800
= 30801 128
refl 30799
law 30803
subst 30802 30778 30750 30779 30804
+ 30790 1
+ 127 9905
= 30806 30807
spec 30685 142 30686
spec 30808 30747 30809
subst 30792 30799 30793 30805 30810
subst 30792 30793 30748 30798 30811
+ 30790 30641
= 30813 30806
refl 1553
law 30815
subst 30814 1552 30747 30781 30816
+ 1 30641
= 30642 30818
refl 2842
law 30820
subst 30819 148 1551 30760 30821
subst 30649 1553 30789 30817 30822
subst 30649 30789 30748 30812 30823
subst 30649 30748 30650 30788 30824
subst 30649 30650 2843 30746 30825
mp 2844 30648 30826
intro 30827
mp 30646 30647 30828
intro 30829
mp 30492 3652 30830
intro 30831
gen 30832
mp 1568 3652 30833
intro 30834
dne 30835
mp 30481 3652 30836
intro 30837
gen 30838
mp 1571 3652 30839
intro 30840
dne 30841
intro 30842
gen 30843
gen 30844
gen 30845
gen 30846
mp 2855 30640 30847
intro 30848
mp 2833 3652 3652
intro 30850
intro 30851
mp 2836 3652 30852
intro 30853
dne 30854
mp 836 30855 3652
intro 30856
intro 30857
gen 30858
gen 30859
gen 30860
mp 2841 30849 30861
intro 30862
imp 3355 12230
all 30864
all 30865
= 287 1462
imp 30867 89
all 30868
imp 30869 89
+ 1467 142
= 17 30871
imp 30872 89
all 30873
imp 30874 89
imp 30875 89
imp 30870 30876
imp 30877 89
imp 30878 89
imp 30866 30879
imp 30880 89
imp 30881 89
imp 1920 30882
imp 30883 89
imp 30884 89
imp 12208 30885
imp 30886 89
imp 30887 89
all 30888
imp 30889 89
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
all 30894
imp 30895 89
+ 2801 142
= 17 30897
imp 1885 30898
+ 802 279
= 1897 30900
imp 30901 89
all 30902
imp 30903 89
imp 30904 89
imp 1896 30905
imp 30906 89
imp 1892 30907
imp 30908 89
imp 30899 30909
imp 30910 89
imp 30911 89
imp 30896 30912
imp 30913 89
imp 30914 89
all 30915
imp 30916 89
= 287 3447
imp 30918 89
all 30919
imp 30920 89
+ 3452 142
= 17 30922
imp 30923 89
all 30924
imp 30925 89
imp 30926 89
imp 30921 30927
imp 30928 89
imp 30929 89
imp 3445 30930
imp 30931 89
imp 30932 89
imp 1920 30933
imp 30934 89
imp 30935 89
imp 3415 30936
imp 30937 89
imp 30938 89
all 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
+ 2801 279
= 127 30948
imp 2621 30949
+ 1295 142
+ 802 307
= 30951 30952
imp 30953 89
all 30954
imp 30955 89
imp 30956 89
imp 2366 30957
imp 30958 89
imp 2626 30959
imp 30960 89
imp 30950 30961
imp 30962 89
imp 30963 89
imp 30947 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
= 287 1248
imp 30970 89
all 30971
imp 30972 89
+ 1253 142
= 17 30974
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
imp 30973 30979
imp 30980 89
imp 30981 89
imp 10455 30982
imp 30983 89
imp 30984 89
imp 1920 30985
imp 30986 89
imp 30987 89
imp 10425 30988
imp 30989 89
imp 30990 89
all 30991
imp 30992 89
imp 30993 89
all 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
+ 2801 307
= 142 31000
imp 2707 31001
= 281 288
imp 31003 89
all 31004
imp 31005 89
+ 2390 279
= 31007 1926
imp 31008 89
all 31009
imp 31010 89
imp 31011 89
imp 31006 31012
imp 31013 89
imp 2712 31014
imp 31015 89
imp 31002 31016
imp 31017 89
imp 31018 89
imp 30999 31019
imp 31020 89
imp 31021 89
all 31022
imp 31023 89
* 1327 17
s 31025
= 7 31026
imp 31027 89
all 31028
imp 31029 89
* 1 31026
+ 31031 5
= 127 31032
imp 31033 89
all 31034
imp 31035 89
imp 31036 89
imp 31030 31037
imp 31038 89
imp 31039 89
all 31040
= 279 783
imp 31042 89
all 31043
imp 31044 89
imp 31045 89
imp 772 31046
imp 31047 89
imp 31048 89
all 31049
imp 31050 89
all 31051
spec 800 5 3652
spec 31052 1 31053
spec 798 142 31054
= 279 13552
imp 1925 31056
= 1328 295
imp 31058 89
all 31059
imp 31060 89
+ 1937 307
= 31062 2644
imp 31063 89
all 31064
imp 31065 89
imp 31066 89
imp 31061 31067
imp 31068 89
imp 1932 31069
imp 31070 89
imp 31057 31071
imp 31072 89
imp 31073 89
imp 13551 31074
imp 31075 89
imp 31076 89
all 31077
imp 31078 89
= 7 2110
imp 31080 89
all 31081
imp 31082 89
+ 2115 5
= 142 31084
imp 31085 89
all 31086
imp 31087 89
imp 31088 89
imp 31083 31089
imp 31090 89
imp 31091 89
imp 1951 31092
imp 31093 89
imp 31094 89
all 31095
= 1328 1327
imp 31097 89
all 31098
imp 31099 89
= 1246 1245
imp 31101 89
all 31102
imp 31103 89
= 7 1447
imp 31105 89
all 31106
imp 31107 89
+ 1452 5
= 142 31109
imp 31110 89
all 31111
imp 31112 89
imp 31113 89
imp 31108 31114
imp 31115 89
* 12127 142
s 31117
= 7 31118
imp 31119 89
all 31120
imp 31121 89
* 1 31118
+ 31123 5
= 279 31124
imp 31125 89
all 31126
imp 31127 89
imp 31128 89
imp 31122 31129
imp 31130 89
imp 31131 89
imp 2664 31132
imp 31133 89
imp 31134 89
all 31135
imp 31136 89
imp 31116 31137
imp 31104 31138
= 184 1227
imp 31140 89
all 31141
imp 31142 89
* 1952 279
s 31144
= 7 31145
imp 31146 89
all 31147
imp 31148 89
* 1 31145
+ 31150 5
= 307 31151
imp 31152 89
all 31153
imp 31154 89
imp 31155 89
imp 31149 31156
imp 31157 89
imp 31158 89
imp 2757 31159
imp 31160 89
imp 31161 89
all 31162
imp 31163 89
imp 1162 31164
imp 31143 31165
all 31166
spec 31167 279 3652
spec 31139 1 31168
spec 107 280 3652
mp 31100 31169 31170
mp 31039 31171 3652
= 307 13684
imp 2643 31173
= 1246 355
imp 31175 89
all 31176
imp 31177 89
+ 2651 314
= 31179 2734
imp 31180 89
all 31181
imp 31182 89
imp 31183 89
imp 31178 31184
imp 31185 89
imp 2650 31186
imp 31187 89
imp 31174 31188
imp 31189 89
imp 31190 89
imp 13683 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 10606 10661
imp 31197 89
imp 31198 89
imp 1920 31199
imp 31200 89
imp 31201 89
imp 10576 31202
imp 31203 89
imp 31204 89
all 31205
imp 31206 89
imp 31207 89
all 31208
imp 31209 89
imp 31210 89
all 31211
imp 31212 89
= 279 1926
imp 1925 31214
= 31062 1940
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
imp 31061 31220
imp 31221 89
imp 1932 31222
imp 31223 89
imp 31215 31224
imp 31225 89
imp 31226 89
imp 31213 31227
imp 31228 89
spec 31194 5 3652
= 307 1886
imp 2733 31231
= 14194 1886
imp 31233 89
all 31234
imp 31235 89
imp 31236 89
imp 14193 31237
imp 31238 89
imp 2740 31239
imp 31240 89
imp 31232 31241
imp 31242 89
imp 13097 30985
imp 31244 89
imp 31245 89
imp 31243 31246
imp 31247 89
imp 31248 89
all 31249
imp 31250 89
imp 31251 89
all 31252
imp 31253 89
spec 31211 142 3652
= 279 1886
imp 2643 31256
= 1328 355
imp 31258 89
all 31259
imp 31260 89
+ 2651 307
= 31262 1886
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
imp 31261 31267
imp 31268 89
imp 2650 31269
imp 31270 89
imp 31257 31271
imp 31272 89
= 279 12176
imp 31274 89
all 31275
imp 31276 89
imp 31277 89
imp 12175 31278
imp 31279 89
= 314 783
imp 31281 89
all 31282
imp 31283 89
imp 31284 89
imp 772 31285
imp 31286 89
= 288 1960
imp 31288 89
all 31289
imp 31290 89
imp 31291 89
imp 1958 31292
imp 31293 89
imp 31294 89
imp 3436 31295
imp 31296 89
imp 31297 89
all 31298
imp 31299 89
imp 31287 31300
imp 359 31301
all 31302
all 31303
= 279 13390
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
imp 13389 31309
imp 31310 89
imp 31311 89
imp 31304 31312
imp 31313 89
imp 31314 89
imp 31280 31315
imp 31316 89
imp 31317 89
imp 31273 31318
imp 31319 89
imp 31320 89
all 31321
imp 31322 89
spec 31252 127 3652
= 142 1886
imp 1925 31325
= 13559 1886
imp 31327 89
all 31328
imp 31329 89
imp 31330 89
imp 13558 31331
imp 31332 89
imp 1932 31333
imp 31334 89
imp 31326 31335
imp 31336 89
= 281 249
imp 31338 89
all 31339
imp 31340 89
+ 254 279
= 142 31342
imp 31343 89
all 31344
imp 31345 89
imp 31346 89
imp 31341 31347
imp 31348 89
= 7 838
imp 31350 89
all 31351
imp 31352 89
* 1 838
+ 31354 5
= 307 31355
imp 31356 89
all 31357
imp 31358 89
imp 31359 89
imp 31353 31360
imp 31361 89
* 1952 307
s 31363
= 7 31364
imp 31365 89
all 31366
imp 31367 89
* 1 31364
+ 31369 5
= 314 31370
imp 31371 89
all 31372
imp 31373 89
imp 31374 89
imp 31368 31375
imp 31376 89
imp 31377 89
imp 12224 31378
imp 31379 89
imp 31380 89
all 31381
imp 31382 89
imp 31362 31383
imp 3355 31384
all 31385
all 31386
= 184 1447
imp 31388 89
all 31389
imp 31390 89
+ 1452 17
= 142 31392
imp 31393 89
all 31394
imp 31395 89
imp 31396 89
imp 31391 31397
imp 31398 89
imp 31399 89
imp 31387 31400
imp 31401 89
imp 31402 89
imp 31349 31403
imp 31404 89
imp 31405 89
imp 31337 31406
imp 31407 89
spec 31321 17 3652
mp 31337 3652 3652
mp 31349 3652 3652
= 306 7772
imp 31412 89
all 31413
imp 31414 89
* 305 307
s 31416
= 7 31417
imp 31418 89
all 31419
imp 31420 89
* 1 31417
+ 31422 5
= 314 31423
imp 31424 89
all 31425
imp 31426 89
imp 31427 89
imp 31421 31428
imp 31429 89
* 2535 314
s 31431
= 7 31432
imp 31433 89
all 31434
imp 31435 89
* 1 31432
+ 31437 5
= 288 31438
imp 31439 89
all 31440
imp 31441 89
imp 31442 89
imp 31436 31443
imp 31444 89
imp 31445 89
imp 3436 31446
imp 31447 89
imp 31448 89
all 31449
imp 31450 89
imp 31430 31451
imp 31415 31452
* 1952 288
s 31454
= 7 31455
imp 31456 89
all 31457
imp 31458 89
* 1 31455
+ 31460 5
= 295 31461
imp 31462 89
all 31463
imp 31464 89
imp 31465 89
imp 31459 31466
imp 31467 89
imp 31468 89
imp 10446 31469
imp 31470 89
imp 31471 89
all 31472
imp 31473 89
imp 1115 31474
imp 13579 31475
all 31476
spec 31477 5 3652
spec 31453 1 31478
= 10190 1229
imp 31480 89
all 31481
imp 31482 89
= 9966 5
imp 31484 89
all 31485
imp 31486 89
= 306 5
imp 31488 89
all 31489
imp 31490 89
imp 31487 31491
imp 3403 31492
= 287 17
imp 31494 89
all 31495
imp 31496 89
= 287 5
imp 31498 89
all 31499
imp 31500 89
imp 123 31501
imp 31497 31502
all 31503
spec 140 6 3652
spec 31504 288 31505
spec 31493 1227 31506
mp 3355 31507 3652
spec 117 288 3652
mp 31483 31508 31509
mp 12092 31479 31510
mp 31362 31511 3652
intro 31512
intro 31513
gen 31514
gen 31515
mp 31387 3652 31516
mp 31399 31517 3652
intro 31518
mp 31402 31411 31519
intro 31520
mp 31405 31410 31521
intro 31522
mp 31408 31409 31523
intro 31524
mp 31323 31324 31525
intro 31526
mp 31254 31255 31527
intro 31528
mp 31213 3652 31529
= 1 1940
imp 2643 31531
+ 2910 295
= 2652 31533
imp 31534 89
all 31535
imp 31536 89
imp 31537 89
imp 363 31538
imp 31539 89
imp 2650 31540
imp 31541 89
imp 31532 31542
imp 31543 89
= 184 31118
imp 31545 89
all 31546
imp 31547 89
+ 31123 17
= 279 31549
imp 31550 89
all 31551
imp 31552 89
imp 31553 89
imp 31548 31554
imp 31555 89
imp 31131 119
imp 31556 31557
* 1329 279
s 31559
= 184 31560
imp 31561 89
all 31562
imp 31563 89
* 1 31560
+ 31565 17
= 307 31566
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
imp 31564 31571
imp 31572 89
= 7 31560
imp 31574 89
all 31575
imp 31576 89
+ 31565 5
= 307 31578
imp 31579 89
all 31580
imp 31581 89
imp 31582 89
imp 31577 31583
imp 31584 89
imp 31585 119
imp 31573 31586
all 31587
= 184 31417
imp 31589 89
all 31590
imp 31591 89
+ 31422 17
= 314 31593
imp 31594 89
all 31595
imp 31596 89
imp 31597 89
imp 31592 31598
imp 31599 89
imp 31430 119
imp 31600 31601
all 31602
all 31603
= 288 915
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
imp 913 31609
imp 31610 89
= 288 1035
imp 31612 89
all 31613
imp 31614 89
imp 31615 89
imp 1034 31616
imp 31617 89
imp 31618 119
imp 31611 31619
all 31620
all 31621
all 31622
spec 1048 127 3652
spec 31623 17 31624
spec 31604 1327 31625
spec 31588 1 31626
spec 31558 279 31627
mp 31091 31628 3652
mp 2123 31629 3652
subst 31544 1 279 31630 3652
mp 31226 31530 31631
intro 31632
mp 31229 31230 31633
intro 31634
intro 31635
mp 31091 3652 3652
intro 31637
intro 31638
mp 31093 3652 31639
intro 31640
dne 31641
mp 31091 31636 31642
intro 31643
mp 1951 3652 3652
intro 31645
intro 31646
mp 31093 3652 31647
intro 31648
dne 31649
mp 1951 31644 31650
intro 31651
mp 31094 31652 3652
mp 31196 3652 31653
intro 31654
gen 31655
mp 31096 31172 31656
intro 31657
dne 31658
mp 31079 3652 31659
intro 31660
gen 31661
mp 31041 31055 31662
intro 31663
dne 31664
intro 31665
mp 2688 3652 3652
intro 31667
intro 31668
mp 2690 3652 31669
intro 31670
dne 31671
mp 2688 31666 31672
intro 31673
mp 2673 3652 3652
intro 31675
intro 31676
mp 2690 3652 31677
intro 31678
dne 31679
mp 2673 31674 31680
intro 31681
mp 2691 3652 3652
intro 31683
intro 31684
mp 2693 3652 31685
intro 31686
dne 31687
mp 2691 31682 31688
intro 31689
mp 1920 3652 3652
intro 31691
intro 31692
mp 2693 3652 31693
intro 31694
dne 31695
mp 1920 31690 31696
intro 31697
mp 2694 3652 3652
intro 31699
intro 31700
mp 2696 3652 31701
intro 31702
dne 31703
mp 2694 31698 31704
intro 31705
mp 2638 3652 3652
intro 31707
intro 31708
mp 2696 3652 31709
intro 31710
dne 31711
mp 2638 31706 31712
intro 31713
mp 2697 31714 3652
mp 31024 3652 31715
intro 31716
gen 31717
mp 2699 3652 31718
intro 31719
dne 31720
mp 30969 3652 31721
intro 31722
gen 31723
mp 2702 3652 31724
intro 31725
dne 31726
mp 30917 3652 31727
intro 31728
gen 31729
mp 2705 3652 31730
intro 31731
dne 31732
intro 31733
gen 31734
gen 31735
gen 31736
gen 31737
mp 2832 30863 31738
intro 31739
* 5 295
s 31741
+ 31742 1
= 31743 2479
imp 31744 89
all 31745
imp 31746 89
+ 2484 31741
= 142 31748
imp 31749 89
all 31750
imp 31751 89
imp 31752 89
imp 31747 31753
imp 31754 89
imp 790 31755
imp 2732 31756
all 31757
all 31758
= 306 2768
imp 31760 89
all 31761
imp 31762 89
+ 2773 127
= 17 31764
imp 31765 89
all 31766
imp 31767 89
imp 31768 89
imp 31763 31769
imp 31770 89
imp 31771 89
imp 31759 31772
imp 31773 89
imp 31774 89
imp 2473 31775
imp 31776 89
imp 31777 89
all 31778
imp 31779 89
imp 31780 89
all 31781
imp 31782 89
= 17 26014
imp 31784 89
imp 31783 31785
imp 31786 89
imp 31787 89
all 31788
imp 31789 89
* 5 355
s 31791
+ 31792 1
= 31793 2479
imp 31794 89
all 31795
imp 31796 89
+ 2484 31791
= 142 31798
imp 31799 89
all 31800
imp 31801 89
imp 31802 89
imp 31797 31803
imp 31804 89
imp 790 31805
imp 3355 31806
all 31807
all 31808
= 306 1462
imp 31810 89
all 31811
imp 31812 89
+ 1467 127
= 17 31814
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
imp 31813 31819
imp 31820 89
imp 31821 89
imp 31809 31822
imp 31823 89
imp 31824 89
imp 2473 31825
imp 31826 89
imp 31827 89
all 31828
imp 31829 89
imp 31830 89
all 31831
imp 31832 89
= 127 21907
imp 31834 89
imp 31833 31835
imp 31836 89
imp 31837 89
all 31838
imp 31839 89
* 280 17
s 31841
= 7 31842
imp 31843 89
all 31844
imp 31845 89
* 1 31842
+ 31847 5
= 127 31848
imp 31849 89
all 31850
imp 31851 89
imp 31852 89
imp 31846 31853
imp 31854 89
imp 31855 89
all 31856
spec 798 127 31054
* 5 371
s 31859
+ 31860 1
= 31861 2479
imp 31862 89
all 31863
imp 31864 89
+ 2484 31859
= 142 31866
imp 31867 89
all 31868
imp 31869 89
imp 31870 89
imp 31865 31871
imp 31872 89
imp 790 31873
imp 359 31874
all 31875
all 31876
imp 31877 13398
imp 31878 89
imp 31879 89
imp 2473 31880
imp 31881 89
imp 31882 89
all 31883
imp 31884 89
imp 31885 89
all 31886
imp 31887 89
= 142 9282
imp 31889 89
imp 31888 31890
imp 31891 89
imp 31892 89
all 31893
imp 31894 89
spec 31893 1 3652
= 142 2466
imp 31897 89
all 31898
imp 31899 89
imp 31900 89
imp 2465 31901
imp 31902 89
= 307 783
imp 31904 89
all 31905
imp 31906 89
imp 31907 89
imp 772 31908
imp 31909 89
= 307 31748
imp 31911 89
all 31912
imp 31913 89
imp 31914 89
imp 31747 31915
imp 31916 89
imp 31910 31917
imp 2732 31918
all 31919
all 31920
= 184 2768
imp 31922 89
all 31923
imp 31924 89
+ 2773 17
= 142 31926
imp 31927 89
all 31928
imp 31929 89
imp 31930 89
imp 31925 31931
imp 31932 89
imp 31933 89
imp 31921 31934
imp 31935 89
imp 31936 89
imp 31903 31937
imp 31938 89
imp 31939 89
all 31940
imp 31941 89
spec 31831 17 3652
s 10291
= 247 31944
imp 31945 89
all 31946
imp 31947 89
* 1 31944
+ 31949 51
= 127 31950
imp 31951 89
all 31952
imp 31953 89
imp 31954 89
imp 31948 31955
imp 31956 89
* 2477 142
s 31958
= 2565 31959
imp 31960 89
all 31961
imp 31962 89
* 1 31959
+ 31964 2563
= 279 31965
imp 31966 89
all 31967
imp 31968 89
imp 31969 89
imp 31963 31970
imp 31971 89
imp 1162 31972
imp 2377 31973
all 31974
all 31975
imp 31976 31856
imp 31977 89
imp 31978 89
imp 31957 31979
imp 31980 89
spec 31940 5 3652
mp 31957 3652 3652
= 306 1227
imp 31984 89
all 31985
imp 31986 89
= 7 841
imp 31988 89
all 31989
imp 31990 89
* 1 841
+ 31992 5
= 307 31993
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
imp 31991 31998
imp 31999 89
= 31743 31145
imp 32001 89
all 32002
imp 32003 89
+ 31150 31741
= 307 32005
imp 32006 89
all 32007
imp 32008 89
imp 32009 89
imp 32004 32010
imp 32011 89
imp 32000 32012
imp 31987 32013
* 2477 307
s 32015
= 31793 32016
imp 32017 89
all 32018
imp 32019 89
* 1 32016
+ 32021 31791
= 314 32022
imp 32023 89
all 32024
imp 32025 89
imp 32026 89
imp 32020 32027
imp 32028 89
imp 971 32029
imp 12092 32030
all 32031
spec 32032 5 3652
spec 32014 1 32033
= 7635 1245
imp 32035 89
all 32036
imp 32037 89
= 6706 5
imp 32039 89
all 32040
imp 32041 89
imp 32042 31491
imp 2716 32043
spec 31504 307 31505
spec 32044 1327 32045
mp 2377 32046 3652
spec 117 307 3652
mp 32038 32047 32048
mp 2642 32034 32049
mp 1162 32050 3652
intro 32051
intro 32052
gen 32053
gen 32054
mp 31976 3652 32055
mp 31855 32056 3652
intro 32057
mp 31978 31983 32058
intro 32059
mp 31981 31982 32060
intro 32061
mp 31942 31943 32062
intro 32063
mp 31833 3652 32064
* 324 17
s 32066
= 2476 32067
imp 32068 89
all 32069
imp 32070 89
* 1 32067
+ 32072 2474
= 127 32073
imp 32074 89
all 32075
imp 32076 89
imp 32077 89
imp 32071 32078
imp 32079 89
= 287 32067
imp 32081 89
all 32082
imp 32083 89
+ 32072 142
= 127 32085
imp 32086 89
all 32087
imp 32088 89
imp 32089 89
imp 32084 32090
imp 32091 89
= 281 11545
imp 32093 89
all 32094
imp 32095 89
+ 11550 279
= 142 32097
imp 32098 89
all 32099
imp 32100 89
imp 32101 89
imp 32096 32102
imp 32103 89
= 7 11545
imp 32105 89
all 32106
imp 32107 89
+ 11550 5
= 142 32109
imp 32110 89
all 32111
imp 32112 89
imp 32113 89
imp 32108 32114
imp 32115 89
imp 32116 16422
imp 32104 32117
* 2108 142
s 32119
= 184 32120
imp 32121 89
all 32122
imp 32123 89
* 1 32120
+ 32125 17
= 279 32126
imp 32127 89
all 32128
imp 32129 89
imp 32130 89
imp 32124 32131
imp 32132 89
= 7 32120
imp 32134 89
all 32135
imp 32136 89
+ 32125 5
= 279 32138
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
imp 32137 32143
imp 32144 89
imp 32145 119
imp 32133 32146
all 32147
= 184 841
imp 32149 89
all 32150
imp 32151 89
+ 31992 17
= 307 32153
imp 32154 89
all 32155
imp 32156 89
imp 32157 89
imp 32152 32158
imp 32159 89
imp 32000 119
imp 32160 32161
all 32162
all 32163
= 314 915
imp 32165 89
all 32166
imp 32167 89
imp 32168 89
imp 913 32169
imp 32170 89
= 314 1035
imp 32172 89
all 32173
imp 32174 89
imp 32175 89
imp 1034 32176
imp 32177 89
imp 32178 119
imp 32171 32179
all 32180
all 32181
all 32182
spec 1048 17 3652
spec 32183 5 32184
spec 32164 286 32185
spec 32148 127 32186
spec 32118 21907 32187
mp 32092 32188 3652
= 281 280
imp 32190 89
all 32191
imp 32192 89
* 1327 127
s 32194
= 7 32195
imp 32196 89
all 32197
imp 32198 89
* 1 32195
+ 32200 5
= 142 32201
imp 32202 89
all 32203
imp 32204 89
imp 32205 89
imp 32199 32206
imp 32207 89
= 2518 11545
imp 32209 89
all 32210
imp 32211 89
+ 11550 2516
= 142 32213
imp 32214 89
all 32215
imp 32216 89
imp 32217 89
imp 32212 32218
imp 32219 89
imp 32208 32220
imp 31100 32221
imp 2642 31973
all 32223
spec 32224 142 3652
spec 32222 1 32225
mp 32193 32226 10001
mp 31855 32227 3652
mp 32080 32189 32228
mp 31834 32065 32229
intro 32230
mp 31837 31896 32231
intro 32232
mp 31895 3652 32233
intro 32234
gen 32235
mp 31857 31858 32236
intro 32237
dne 32238
intro 32239
mp 2550 3652 3652
intro 32241
intro 32242
mp 2552 3652 32243
intro 32244
dne 32245
mp 2550 32240 32246
intro 32247
mp 2534 3652 3652
intro 32249
intro 32250
mp 2552 3652 32251
intro 32252
dne 32253
mp 2534 32248 32254
intro 32255
mp 2553 3652 3652
intro 32257
intro 32258
mp 2555 3652 32259
intro 32260
dne 32261
mp 2553 32256 32262
intro 32263
mp 2473 3652 3652
intro 32265
intro 32266
mp 2555 3652 32267
intro 32268
dne 32269
mp 2473 32264 32270
intro 32271
mp 2556 32272 3652
mp 31840 3652 32273
intro 32274
gen 32275
mp 2558 3652 32276
intro 32277
dne 32278
mp 31790 3652 32279
intro 32280
gen 32281
mp 2561 3652 32282
intro 32283
dne 32284
intro 32285
gen 32286
gen 32287
gen 32288
mp 2620 31740 32289
intro 32290
= 287 31944
imp 32292 89
all 32293
imp 32294 89
+ 31949 142
= 127 32296
imp 32297 89
all 32298
imp 32299 89
imp 32300 89
imp 32295 32301
imp 32302 89
= 7 31944
imp 32304 89
all 32305
imp 32306 89
+ 31949 5
= 127 32308
imp 32309 89
all 32310
imp 32311 89
imp 32312 89
imp 32307 32313
imp 32314 89
= 127 1
imp 32315 32316
imp 32303 32317
= 184 249
imp 32319 89
all 32320
imp 32321 89
+ 254 17
= 142 32323
imp 32324 89
all 32325
imp 32326 89
imp 32327 89
imp 32322 32328
imp 32329 89
= 7 249
imp 32331 89
all 32332
imp 32333 89
+ 254 5
= 142 32335
imp 32336 89
all 32337
imp 32338 89
imp 32339 89
imp 32334 32340
imp 32341 89
imp 32342 119
imp 32330 32343
all 32344
= 307 915
imp 32346 89
all 32347
imp 32348 89
imp 32349 89
imp 913 32350
imp 32351 89
= 307 1035
imp 32353 89
all 32354
imp 32355 89
imp 32356 89
imp 1034 32357
imp 32358 89
imp 32359 119
imp 32352 32360
all 32361
all 32362
all 32363
spec 1048 5 3652
spec 32364 1 32365
spec 1046 0 32366
spec 32345 17 32367
spec 32318 51 32368
mp 1920 32369 3652
mp 2473 32370 3652
intro 32371
mp 2498 3652 31693
intro 32373
dne 32374
mp 1920 32372 32375
intro 32376
mp 2496 3652 3652
intro 32378
intro 32379
mp 2498 3652 32380
intro 32381
dne 32382
mp 2496 32377 32383
intro 32384
mp 2499 3652 3652
intro 32386
intro 32387
mp 2501 3652 32388
intro 32389
dne 32390
mp 2499 32385 32391
intro 32392
mp 2501 3652 32267
intro 32394
dne 32395
mp 2473 32393 32396
intro 32397
mp 2502 32398 3652
mp 11984 3652 32399
intro 32400
gen 32401
mp 2504 3652 32402
intro 32403
dne 32404
mp 2356 3652 32405
intro 32406
gen 32407
mp 2507 3652 32408
intro 32409
dne 32410
intro 32411
gen 32412
gen 32413
mp 2511 32291 32414
intro 32415
imp 17126 3733
all 32417
all 32418
all 32419
all 32420
all 32421
= 1246 17134
imp 32423 89
all 32424
imp 32425 89
+ 17139 314
= 142 32427
imp 32428 89
all 32429
imp 32430 89
imp 32431 89
imp 32426 32432
imp 32433 89
imp 32434 17160
imp 32435 89
imp 32436 89
imp 32422 32437
imp 32438 89
imp 32439 89
imp 278 32440
imp 32441 89
imp 32442 89
imp 262 32443
imp 32444 89
imp 32445 89
all 32446
imp 32447 89
imp 32448 89
all 32449
imp 32450 89
imp 32451 89
all 32452
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
imp 16504 9048
imp 32458 89
imp 32459 89
imp 278 32460
imp 32461 89
imp 32462 89
imp 262 32463
imp 32464 89
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
all 32469
imp 32470 89
imp 32471 89
all 32472
imp 32473 89
imp 32474 89
all 32475
imp 32476 89
imp 13558 11689
imp 32478 89
+ 307 2651
= 11692 32480
imp 32481 89
all 32482
imp 32483 89
imp 32484 89
all 32485
imp 32486 89
imp 32487 11710
imp 32488 89
imp 32489 89
imp 32479 32490
imp 32491 89
imp 32492 89
imp 32477 32493
imp 32494 89
imp 32495 89
all 32496
imp 32497 89
imp 32498 89
all 32499
imp 32500 89
imp 32457 32501
imp 17227 3523
all 32503
all 32504
all 32505
all 32506
all 32507
imp 32508 17268
imp 32509 89
imp 32510 89
imp 278 32511
imp 32512 89
imp 32513 89
imp 262 32514
imp 32515 89
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
all 32526
imp 32527 89
imp 16696 11810
imp 32529 89
imp 32530 89
all 32531
imp 32532 89
imp 32533 89
all 32534
imp 32535 89
imp 32528 32536
all 32537
imp 2101 3202
all 32539
all 32540
all 32541
all 32542
all 32543
imp 32544 2142
imp 32545 89
imp 32546 89
imp 278 32547
imp 32548 89
imp 32549 89
imp 262 32550
imp 32551 89
imp 32552 89
all 32553
imp 32554 89
imp 32555 89
all 32556
imp 32557 89
imp 32558 89
all 32559
imp 32560 89
imp 32561 89
all 32562
imp 32563 89
imp 1177 4156
all 32565
all 32566
all 32567
all 32568
all 32569
imp 32570 2190
imp 32571 89
imp 32572 89
imp 278 32573
imp 32574 89
imp 32575 89
imp 262 32576
imp 32577 89
imp 32578 89
all 32579
imp 32580 89
imp 32581 89
all 32582
imp 32583 89
imp 32584 89
all 32585
imp 32586 89
imp 32587 89
all 32588
imp 32589 89
= 287 371
imp 32591 89
all 32592
imp 32593 89
imp 9347 89
imp 32594 32595
imp 32596 89
= 17093 3050
imp 32598 89
all 32599
imp 32600 89
imp 32601 89
all 32602
imp 32603 89
= 17101 3062
imp 32605 89
all 32606
imp 32607 89
imp 32608 89
all 32609
imp 32610 89
imp 32611 89
imp 32604 32612
imp 32613 89
imp 32614 89
imp 32597 32615
imp 32616 89
imp 32617 89
imp 32590 32618
imp 32619 89
imp 32620 89
all 32621
imp 32622 89
imp 32623 89
all 32624
imp 32625 89
imp 32564 32626
all 32627
all 32628
spec 2259 279 3652
spec 32629 142 32630
spec 32538 5 32631
spec 32502 1 32632
mp 1383 32633 3652
imp 2377 89
imp 2370 32635
imp 32636 89
+ 18359 2388
= 32638 2402
imp 32639 89
all 32640
imp 32641 89
imp 32642 89
all 32643
imp 32644 89
+ 18368 2388
= 32646 2413
imp 32647 89
all 32648
imp 32649 89
imp 32650 89
all 32651
imp 32652 89
imp 32653 89
imp 32645 32654
imp 32655 89
imp 32656 89
imp 32637 32657
imp 32658 89
+ 2387 3581
= 32660 23791
imp 32661 89
all 32662
imp 32663 89
imp 32664 89
all 32665
imp 32666 89
+ 2400 3581
= 32668 11615
imp 32669 89
all 32670
imp 32671 89
imp 32672 89
all 32673
imp 32674 89
imp 32675 89
imp 32667 32676
imp 32677 89
imp 32678 89
imp 23790 32679
imp 32680 89
mp 23790 3652 3652
+ 2230 18532
+ 32683 3301
= 32684 32480
imp 32685 89
all 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
+ 17 2385
+ 32692 3301
= 32693 11693
imp 32694 89
all 32695
imp 32696 89
imp 32697 89
all 32698
imp 32699 89
imp 32700 89
imp 32691 32701
imp 32702 89
= 1 307
mp 16450 16967 3652
mp 16424 32705 17022
intro 32706
dne 32707
refl 279
law 32709
subst 32704 279 5 32708 32710
+ 383 2219
+ 32712 3301
= 32713 32480
imp 32714 89
all 32715
imp 32716 89
imp 32717 89
all 32718
imp 32719 89
+ 142 2230
+ 32721 3301
= 32722 11693
imp 32723 89
all 32724
imp 32725 89
imp 32726 89
all 32727
imp 32728 89
imp 32729 89
imp 32720 32730
imp 32731 89
= 1 279
mp 16424 32705 16998
intro 32734
dne 32735
refl 142
law 32737
subst 32733 142 1 32736 32738
subst 32732 1 142 32739 3652
subst 32703 5 279 32711 32740
mp 32678 32682 32741
intro 32742
intro 32743
mp 23800 3652 3652
intro 32745
intro 32746
mp 23802 3652 32747
intro 32748
dne 32749
mp 23800 32744 32750
intro 32751
intro 32682
intro 32753
mp 23802 3652 32754
intro 32755
dne 32756
mp 23790 32752 32757
intro 32758
mp 23803 3652 3652
intro 32760
intro 32761
mp 23805 3652 32762
intro 32763
dne 32764
mp 23803 32759 32765
intro 32766
mp 16450 3652 3652
intro 32768
intro 32769
mp 23805 3652 32770
intro 32771
dne 32772
mp 16450 32767 32773
intro 32774
mp 23806 32775 3652
mp 32681 3652 32776
intro 32777
gen 32778
mp 23808 3652 32779
intro 32780
dne 32781
mp 32659 3652 32782
intro 32783
gen 32784
mp 23811 32634 32785
intro 32786
dne 32787
intro 32788
intro 32789
gen 32790
gen 32791
gen 32792
gen 32793
gen 32794
gen 32795
mp 2461 32416 32796
intro 32797
imp 1326 16057
imp 32799 89
imp 32800 89
imp 278 32801
imp 32802 89
imp 32803 89
imp 262 32804
imp 32805 89
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
all 32810
imp 32811 89
imp 32812 89
all 32813
imp 32814 89
imp 32815 89
all 32816
imp 32817 89
imp 1383 637
imp 32818 32819
all 32820
all 32821
all 32822
all 32823
imp 2448 32824
all 32825
imp 11948 13196
imp 32827 89
imp 32828 89
imp 278 32829
imp 32830 89
imp 32831 89
imp 262 32832
imp 32833 89
imp 32834 89
all 32835
imp 32836 89
imp 32837 89
all 32838
imp 32839 89
imp 32840 89
all 32841
imp 32842 89
imp 32843 89
all 32844
imp 32845 89
imp 23661 637
imp 32846 32847
all 32848
all 32849
all 32850
all 32851
ind 2448
imp 11993 11963
imp 32854 89
imp 32855 89
imp 278 32856
imp 32857 89
imp 32858 89
imp 262 32859
imp 32860 89
imp 32861 89
all 32862
imp 32863 89
imp 32864 89
all 32865
imp 32866 89
imp 32867 89
all 32868
imp 32869 89
imp 32870 89
all 32871
imp 32872 89
imp 32873 11986
imp 12887 2335
imp 32875 89
imp 32876 89
imp 278 32877
imp 32878 89
imp 32879 89
imp 262 32880
imp 32881 89
imp 32882 89
all 32883
imp 32884 89
imp 32885 89
all 32886
imp 32887 89
imp 32888 89
all 32889
imp 32890 89
imp 32891 89
all 32892
imp 32893 89
imp 32894 2358
all 32895
spec 2361 142 3652
spec 32896 5 32897
spec 32874 1 32898
mp 23661 32899 3652
mp 2357 32900 12059
intro 32901
dne 32902
subst 508 5 51 32903 7284
imp 11993 16307
imp 32905 89
imp 32906 89
imp 278 32907
imp 32908 89
imp 32909 89
imp 262 32910
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
imp 32915 89
all 32916
imp 32917 89
imp 32918 89
all 32919
imp 32920 89
imp 32921 89
all 32922
imp 32923 89
imp 32924 16330
spec 32896 127 32897
spec 32925 17 32926
mp 32846 32927 3652
mp 16292 32928 16392
intro 32929
dne 32930
subst 16422 51 5 32904 32931
mp 633 3652 32932
mp 2357 32900 12049
intro 32934
dne 32935
subst 11916 1 0 32936 4924
mp 16292 32928 16360
intro 32938
dne 32939
subst 32316 0 1 32937 32940
mp 634 32933 32941
intro 32942
intro 32943
intro 32944
gen 32945
gen 32946
gen 32947
gen 32948
mp 32852 32853 32949
imp 31006 89
imp 11601 32951
imp 32952 89
+ 307 1937
= 11614 32954
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
all 32959
imp 32960 89
imp 32961 89
imp 11613 32962
imp 32963 89
imp 32964 89
imp 32953 32965
imp 32966 89
imp 32967 89
imp 16450 32968
imp 32969 89
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
all 32974
imp 32422 17163
imp 32976 89
imp 32977 89
imp 278 32978
imp 32979 89
imp 32980 89
imp 262 32981
imp 32982 89
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
all 32987
imp 32988 89
imp 32989 89
all 32990
imp 32991 89
imp 32992 89
all 32993
imp 32994 89
= 1246 295
imp 32996 89
all 32997
imp 32998 89
imp 32999 11689
imp 33000 89
= 11692 17028
imp 33002 89
all 33003
imp 33004 89
imp 33005 89
all 33006
imp 33007 89
imp 33008 11710
imp 33009 89
imp 33010 89
imp 33001 33011
imp 33012 89
imp 33013 89
imp 32477 33014
imp 33015 89
imp 33016 89
all 33017
imp 33018 89
imp 33019 89
all 33020
imp 33021 89
imp 32995 33022
spec 32538 127 32631
spec 33023 17 33024
mp 32818 33025 3652
= 142 17
imp 633 89
imp 33027 33028
imp 33029 89
= 279 127
imp 33027 89
imp 33031 33032
imp 33033 89
imp 6637 89
imp 31261 33035
imp 33036 89
+ 314 374
= 11786 33038
imp 33039 89
all 33040
imp 33041 89
imp 33042 89
all 33043
imp 33044 89
= 11795 9477
imp 33046 89
all 33047
imp 33048 89
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
imp 33045 33053
imp 33054 89
imp 33055 89
imp 33037 33056
imp 33057 89
imp 33058 89
imp 16696 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
imp 33064 89
all 33065
= 1228 17236
imp 33067 89
all 33068
imp 33069 89
+ 17241 288
= 142 33071
imp 33072 89
all 33073
imp 33074 89
imp 33075 89
imp 33070 33076
imp 33077 89
= 1246 17251
imp 33079 89
all 33080
imp 33081 89
+ 17256 314
= 17 33083
imp 33084 89
all 33085
imp 33086 89
imp 33087 89
imp 33082 33088
imp 33089 89
imp 33090 89
imp 33078 33091
imp 33092 89
imp 33093 89
imp 32508 33094
imp 33095 89
imp 33096 89
imp 278 33097
imp 33098 89
imp 33099 89
imp 262 33100
imp 33101 89
imp 33102 89
all 33103
imp 33104 89
imp 33105 89
all 33106
imp 33107 89
imp 33108 89
all 33109
imp 33110 89
imp 33111 89
all 33112
imp 33113 89
= 281 19538
imp 33115 89
all 33116
imp 33117 89
imp 33118 3202
all 33119
all 33120
all 33121
all 33122
all 33123
s 2097
* 33125 127
s 33126
= 4402 33127
imp 33128 89
all 33129
imp 33130 89
* 1 33127
+ 33132 295
= 142 33133
imp 33134 89
all 33135
imp 33136 89
imp 33137 89
imp 33131 33138
imp 33139 89
* 33125 5
s 33141
= 281 33142
imp 33143 89
all 33144
imp 33145 89
* 1 33142
+ 33147 279
= 17 33148
imp 33149 89
all 33150
imp 33151 89
imp 33152 89
imp 33146 33153
imp 33154 89
imp 33155 89
imp 33140 33156
imp 33157 89
imp 33158 89
imp 33124 33159
imp 33160 89
imp 33161 89
imp 278 33162
imp 33163 89
imp 33164 89
imp 262 33165
imp 33166 89
imp 33167 89
all 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
imp 14193 32595
imp 33180 89
+ 288 3049
= 17093 33182
imp 33183 89
all 33184
imp 33185 89
imp 33186 89
all 33187
imp 33188 89
imp 33189 32612
imp 33190 89
imp 33191 89
imp 33181 33192
imp 33193 89
imp 33194 89
imp 16793 33195
imp 33196 89
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
all 33201
imp 33202 89
imp 33179 33203
s 3160
= 281 33205
imp 33206 89
all 33207
imp 33208 89
imp 33209 4047
all 33210
all 33211
all 33212
all 33213
all 33214
s 5332
* 33216 127
s 33217
= 1328 33218
imp 33219 89
all 33220
imp 33221 89
* 1 33218
+ 33223 307
= 142 33224
imp 33225 89
all 33226
imp 33227 89
imp 33228 89
imp 33222 33229
imp 33230 89
* 33216 5
s 33232
= 281 33233
imp 33234 89
all 33235
imp 33236 89
* 1 33233
+ 33238 279
= 17 33239
imp 33240 89
all 33241
imp 33242 89
imp 33243 89
imp 33237 33244
imp 33245 89
imp 33246 89
imp 33231 33247
imp 33248 89
imp 33249 89
imp 33215 33250
imp 33251 89
imp 33252 89
imp 278 33253
imp 33254 89
imp 33255 89
imp 262 33256
imp 33257 89
imp 33258 89
all 33259
imp 33260 89
imp 33261 89
all 33262
imp 33263 89
imp 33264 89
all 33265
imp 33266 89
imp 33267 89
all 33268
imp 33269 89
= 287 1393
imp 33271 89
all 33272
imp 33273 89
imp 33274 17188
imp 33275 89
= 17191 18260
imp 33277 89
all 33278
imp 33279 89
imp 33280 89
all 33281
imp 33282 89
imp 33283 17208
imp 33284 89
imp 33285 89
imp 33276 33286
imp 33287 89
imp 33288 89
imp 16909 33289
imp 33290 89
imp 33291 89
all 33292
imp 33293 89
imp 33294 89
all 33295
imp 33296 89
imp 33270 33297
all 33298
imp 2101 4156
all 33300
all 33301
all 33302
all 33303
all 33304
imp 33305 2142
imp 33306 89
imp 33307 89
imp 278 33308
imp 33309 89
imp 33310 89
imp 262 33311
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
imp 33322 89
all 33323
imp 33324 89
imp 16954 17339
imp 33326 89
imp 33327 89
all 33328
imp 33329 89
imp 33330 89
all 33331
imp 33332 89
imp 33325 33333
all 33334
all 33335
spec 2259 314 3652
spec 33336 307 33337
spec 33299 127 33338
spec 33204 17 33339
mp 33114 33340 3652
= 307 142
imp 33031 89
imp 33342 33343
imp 33344 89
= 314 279
imp 33342 89
imp 33346 33347
imp 33348 89
= 373 33038
imp 33350 89
all 33351
imp 33352 89
imp 33353 89
all 33354
imp 33355 89
= 385 9477
imp 33357 89
all 33358
imp 33359 89
imp 33360 89
all 33361
imp 33362 89
imp 33363 89
imp 33356 33364
imp 33365 89
+ 295 374
= 373 33367
imp 33368 89
all 33369
imp 33370 89
imp 33371 89
all 33372
imp 33373 89
+ 288 374
= 385 33375
imp 33376 89
all 33377
imp 33378 89
imp 33379 89
all 33380
imp 33381 89
imp 33382 89
imp 33374 33383
imp 33384 89
= 1228 355
imp 33386 89
all 33387
imp 33388 89
imp 31178 89
imp 33389 33390
imp 33391 89
= 4402 371
imp 33393 89
all 33394
imp 33395 89
= 1228 371
imp 33397 89
all 33398
imp 33399 89
imp 33400 89
imp 33396 33401
imp 33402 89
imp 14193 9348
imp 33404 89
+ 18359 3047
= 33406 23222
imp 33407 89
all 33408
imp 33409 89
imp 33410 89
all 33411
imp 33412 89
+ 18368 3047
+ 295 3049
= 33414 33415
imp 33416 89
all 33417
imp 33418 89
imp 33419 89
all 33420
imp 33421 89
imp 33422 89
imp 33413 33423
imp 33424 89
= 33406 33182
imp 33426 89
all 33427
imp 33428 89
imp 33429 89
all 33430
imp 33431 89
= 33414 3109
imp 33433 89
all 33434
imp 33435 89
imp 33436 89
all 33437
imp 33438 89
imp 33439 89
imp 33432 33440
imp 33441 89
= 288 307
= 314 1
imp 33444 89
imp 33443 33445
imp 33446 89
imp 33442 33447
imp 33425 33448
imp 33405 33449
imp 33403 33450
= 7773 1393
imp 33452 89
all 33453
imp 33454 89
= 4402 1393
imp 33456 89
all 33457
imp 33458 89
imp 33459 89
imp 33455 33460
imp 33461 89
+ 2387 2272
= 33463 23231
imp 33464 89
all 33465
imp 33466 89
imp 33467 89
all 33468
imp 33469 89
+ 2400 2272
+ 355 2274
= 33471 33472
imp 33473 89
all 33474
imp 33475 89
imp 33476 89
all 33477
imp 33478 89
imp 33479 89
imp 33470 33480
imp 33481 89
= 33463 2275
imp 33483 89
all 33484
imp 33485 89
imp 33486 89
all 33487
imp 33488 89
= 33471 2284
imp 33490 89
all 33491
imp 33492 89
imp 33493 89
all 33494
imp 33495 89
imp 33496 89
imp 33489 33497
imp 33498 89
= 295 5
imp 15909 89
imp 33500 33501
imp 33502 89
imp 33499 33503
imp 33482 33504
imp 2271 33505
imp 33462 33506
all 33507
= 5062 1398
imp 33509 89
all 33510
imp 33511 89
imp 33512 17313
imp 33513 89
+ 18533 1410
= 33515 23251
imp 33516 89
all 33517
imp 33518 89
imp 33519 89
all 33520
imp 33521 89
+ 18543 1410
= 33523 5255
imp 33524 89
all 33525
imp 33526 89
imp 33527 89
all 33528
imp 33529 89
imp 33530 89
imp 33522 33531
imp 33532 89
= 33515 1413
imp 33534 89
all 33535
imp 33536 89
imp 33537 89
all 33538
imp 33539 89
= 33523 1422
imp 33541 89
all 33542
imp 33543 89
imp 33544 89
all 33545
imp 33546 89
imp 33547 89
imp 33540 33548
imp 33549 89
= 355 5
imp 33551 635
imp 33552 89
imp 33550 33553
imp 33533 33554
imp 1409 33555
imp 33514 33556
all 33557
all 33558
+ 3075 4857
= 33560 17410
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
all 33565
imp 33566 89
+ 3086 4857
= 33568 17419
imp 33569 89
all 33570
imp 33571 89
imp 33572 89
all 33573
imp 33574 89
imp 33575 89
imp 33567 33576
imp 33577 89
= 33560 4910
imp 33579 89
all 33580
imp 33581 89
imp 33582 89
all 33583
imp 33584 89
= 33568 4860
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
imp 33585 33593
imp 33594 89
imp 33595 637
imp 33578 33596
imp 7050 33597
imp 17408 33598
all 33599
all 33600
all 33601
+ 4054 2386
+ 33603 1191
= 33604 17974
imp 33605 89
all 33606
imp 33607 89
imp 33608 89
all 33609
imp 33610 89
+ 355 2399
+ 33612 1191
= 33613 7563
imp 33614 89
all 33615
imp 33616 89
imp 33617 89
all 33618
imp 33619 89
imp 33620 89
imp 33611 33621
imp 33622 89
= 33604 1194
imp 33624 89
all 33625
imp 33626 89
imp 33627 89
all 33628
imp 33629 89
= 33613 1203
imp 33631 89
all 33632
imp 33633 89
imp 33634 89
all 33635
imp 33636 89
imp 33637 89
imp 33630 33638
imp 33639 89
imp 33640 637
imp 33623 33641
imp 1189 33642
imp 17972 33643
all 33644
all 33645
all 33646
all 33647
+ 2387 3704
= 33649 18061
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
all 33654
imp 33655 89
+ 2400 3704
= 33657 7586
imp 33658 89
all 33659
imp 33660 89
imp 33661 89
all 33662
imp 33663 89
imp 33664 89
imp 33656 33665
imp 33666 89
= 33649 3707
imp 33668 89
all 33669
imp 33670 89
imp 33671 89
all 33672
imp 33673 89
= 33657 3716
imp 33675 89
all 33676
imp 33677 89
imp 33678 89
all 33679
imp 33680 89
imp 33681 89
imp 33674 33682
imp 33683 89
imp 33684 637
imp 33667 33685
imp 3703 33686
imp 18059 33687
all 33688
all 33689
all 33690
all 33691
all 33692
spec 2441 295 3652
spec 33693 127 33694
spec 33648 17 33695
spec 33602 314 33696
spec 33559 307 33697
spec 33508 279 33698
spec 33451 142 33699
mp 33392 33700 3652
mp 33037 33701 3652
mp 33385 33702 3652
+ 2230 18358
+ 33704 3047
= 33705 33182
imp 33706 89
all 33707
imp 33708 89
imp 33709 89
all 33710
imp 33711 89
+ 17 367
+ 33713 3047
= 33714 3077
imp 33715 89
all 33716
imp 33717 89
imp 33718 89
all 33719
imp 33720 89
imp 33721 89
imp 33712 33722
imp 33723 89
imp 16600 19198
imp 33725 89
imp 33726 89
imp 278 33727
imp 33728 89
imp 33729 89
imp 262 33730
imp 33731 89
imp 33732 89
all 33733
imp 33734 89
imp 33735 89
all 33736
imp 33737 89
imp 33738 89
all 33739
imp 33740 89
imp 33741 89
all 33742
imp 33743 89
imp 16710 19233
imp 33745 89
imp 33746 89
imp 278 33747
imp 33748 89
imp 33749 89
imp 262 33750
imp 33751 89
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
all 33756
imp 33757 89
imp 33758 89
all 33759
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
= 1246 8590
imp 33765 89
all 33766
imp 33767 89
+ 8595 314
= 142 33769
imp 33770 89
all 33771
imp 33772 89
imp 33773 89
imp 33768 33774
imp 33775 89
imp 33776 16770
imp 33777 89
imp 33778 89
imp 16710 33779
imp 33780 89
imp 33781 89
imp 278 33782
imp 33783 89
imp 33784 89
imp 262 33785
imp 33786 89
imp 33787 89
all 33788
imp 33789 89
imp 33790 89
all 33791
imp 33792 89
imp 33793 89
all 33794
imp 33795 89
imp 33796 89
all 33797
imp 33798 89
imp 32316 89
imp 33027 33800
imp 33801 89
imp 33799 33802
imp 33764 33803
imp 16810 19334
imp 33805 89
imp 33806 89
imp 278 33807
imp 33808 89
imp 33809 89
imp 262 33810
imp 33811 89
imp 33812 89
all 33813
imp 33814 89
imp 33815 89
all 33816
imp 33817 89
imp 33818 89
all 33819
imp 33820 89
imp 33821 89
all 33822
imp 33823 89
imp 16424 89
imp 16909 33825
imp 33824 33826
all 33827
imp 19378 4608
all 33829
all 33830
all 33831
all 33832
all 33833
imp 33834 19415
imp 33835 89
imp 33836 89
imp 278 33837
imp 33838 89
imp 33839 89
imp 262 33840
imp 33841 89
imp 33842 89
all 33843
imp 33844 89
imp 33845 89
all 33846
imp 33847 89
imp 33848 89
all 33849
imp 33850 89
imp 33851 89
all 33852
imp 33853 89
= 1328 19386
imp 33855 89
all 33856
imp 33857 89
+ 19391 307
= 142 33859
imp 33860 89
all 33861
imp 33862 89
imp 33863 89
imp 33858 33864
imp 33865 89
= 281 14894
imp 33867 89
all 33868
imp 33869 89
+ 14899 279
= 17 33871
imp 33872 89
all 33873
imp 33874 89
imp 33875 89
imp 33870 33876
imp 33877 89
imp 33878 89
imp 33866 33879
imp 33880 89
imp 33881 89
imp 33834 33882
imp 33883 89
imp 33884 89
imp 278 33885
imp 33886 89
imp 33887 89
imp 262 33888
imp 33889 89
imp 33890 89
all 33891
imp 33892 89
imp 33893 89
all 33894
imp 33895 89
imp 33896 89
all 33897
imp 33898 89
imp 33899 89
all 33900
imp 33901 89
= 307 5
imp 33903 635
imp 33904 89
imp 33902 33905
imp 33854 33906
all 33907
all 33908
imp 19531 5325
all 33910
all 33911
all 33912
all 33913
all 33914
imp 33915 19572
imp 33916 89
imp 33917 89
imp 278 33918
imp 33919 89
imp 33920 89
imp 262 33921
imp 33922 89
imp 33923 89
all 33924
imp 33925 89
imp 33926 89
all 33927
imp 33928 89
imp 33929 89
all 33930
imp 33931 89
imp 33932 89
all 33933
imp 33934 89
= 1328 19540
imp 33936 89
all 33937
imp 33938 89
+ 19545 307
= 142 33940
imp 33941 89
all 33942
imp 33943 89
imp 33944 89
imp 33939 33945
imp 33946 89
= 281 19555
imp 33948 89
all 33949
imp 33950 89
+ 19560 279
= 17 33952
imp 33953 89
all 33954
imp 33955 89
imp 33956 89
imp 33951 33957
imp 33958 89
imp 33959 89
imp 33947 33960
imp 33961 89
imp 33962 89
imp 33915 33963
imp 33964 89
imp 33965 89
imp 278 33966
imp 33967 89
imp 33968 89
imp 262 33969
imp 33970 89
imp 33971 89
all 33972
imp 33973 89
imp 33974 89
all 33975
imp 33976 89
imp 33977 89
all 33978
imp 33979 89
imp 33980 89
all 33981
imp 33982 89
imp 33983 637
imp 33935 33984
all 33985
all 33986
all 33987
spec 33988 127 3652
spec 33909 17 33989
spec 33828 5 33990
spec 33804 1 33991
mp 33744 33992 3652
mp 16696 33993 3652
mp 633 3652 3652
intro 33995
intro 33996
mp 636 33994 33997
intro 33998
dne 33999
subst 16389 127 5 34000 16397
+ 32712 3047
= 34002 33182
imp 34003 89
all 34004
imp 34005 89
imp 34006 89
all 34007
imp 34008 89
+ 32721 3047
= 34010 3077
imp 34011 89
all 34012
imp 34013 89
imp 34014 89
all 34015
imp 34016 89
imp 34017 89
imp 34009 34018
imp 34019 89
mp 634 3652 3652
intro 34021
intro 34022
mp 636 33994 34023
intro 34024
dne 34025
subst 483 17 1 34026 16365
subst 34020 1 17 34027 3652
subst 33724 5 127 34001 34028
mp 33366 33703 34029
intro 34030
mp 33055 3652 3652
intro 34032
intro 34033
mp 33057 3652 34034
intro 34035
dne 34036
mp 33055 34031 34037
intro 34038
mp 33037 3652 3652
intro 34040
intro 34041
mp 33057 3652 34042
intro 34043
dne 34044
mp 33037 34039 34045
intro 34046
mp 33058 3652 3652
intro 34048
intro 34049
mp 33060 3652 34050
intro 34051
dne 34052
mp 33058 34047 34053
intro 34054
mp 16696 3652 3652
intro 34056
intro 34057
mp 33060 3652 34058
intro 34059
dne 34060
mp 16696 34055 34061
intro 34062
mp 33061 34063 3652
mp 33349 3652 34064
intro 34065
gen 34066
mp 33063 3652 34067
intro 34068
dne 34069
mp 33345 3652 34070
intro 34071
gen 34072
mp 33066 33341 34073
intro 34074
dne 34075
intro 34076
mp 32964 3652 3652
intro 34078
intro 34079
mp 32966 3652 34080
intro 34081
dne 34082
mp 32964 34077 34083
intro 34084
mp 32953 3652 3652
intro 34086
intro 34087
mp 32966 3652 34088
intro 34089
dne 34090
mp 32953 34085 34091
intro 34092
mp 32967 3652 3652
intro 34094
intro 34095
mp 32969 3652 34096
intro 34097
dne 34098
mp 32967 34093 34099
intro 34100
mp 32969 3652 32770
intro 34102
dne 34103
mp 16450 34101 34104
intro 34105
mp 32970 34106 3652
mp 33034 3652 34107
intro 34108
gen 34109
mp 32972 3652 34110
intro 34111
dne 34112
mp 33030 3652 34113
intro 34114
gen 34115
mp 32975 33026 34116
intro 34117
dne 34118
intro 34119
intro 34120
gen 34121
gen 34122
gen 34123
gen 34124
intro 34125
gen 34126
mp 32826 32950 34127
gen 34128
mp 2450 32798 34129
intro 34130
= 24250 12320
imp 34132 89
all 34133
imp 34134 89
imp 34135 89
all 34136
imp 34137 89
imp 11299 16422
imp 31006 34139
imp 34138 34140
imp 1936 119
imp 3355 34142
imp 12352 34143
all 34144
spec 1627 307 3652
spec 34145 127 34146
spec 34141 5 34147
+ 18533 1937
= 24250 34149
imp 34150 89
all 34151
imp 34152 89
imp 34153 89
all 34154
imp 34155 89
+ 18533 3581
= 34157 12320
imp 34158 89
all 34159
imp 34160 89
imp 34161 89
all 34162
imp 34163 89
imp 34164 34138
imp 34156 34165
+ 314 3301
= 34167 3303
imp 34168 89
all 34169
imp 34170 89
imp 34171 89
all 34172
imp 34173 89
= 34167 3315
imp 34175 89
all 34176
imp 34177 89
imp 34178 89
all 34179
imp 34180 89
imp 12352 34181
imp 34174 34182
all 34183
spec 12381 127 12382
spec 34184 370 34185
spec 34166 5 34186
= 12560 34149
imp 34188 89
all 34189
imp 34190 89
imp 34191 89
all 34192
imp 34193 89
imp 34164 34194
= 10066 3303
imp 34196 89
all 34197
imp 34198 89
imp 34199 89
all 34200
imp 34201 89
imp 12352 34202
all 34203
spec 557 307 3652
spec 34204 370 34205
spec 34195 127 34206
mp 2398 3652 3652
intro 34208
intro 34209
mp 2411 3652 34210
intro 34211
dne 34212
mp 2398 34207 34213
mp 24236 34187 34214
mp 2420 3652 3652
intro 34216
intro 34217
mp 2430 3652 34218
intro 34219
dne 34220
mp 2420 34215 34221
mp 30611 34148 34222
mp 2366 3652 3652
intro 34224
intro 34225
mp 2372 3652 34226
intro 34227
dne 34228
mp 2366 34223 34229
mp 2377 3652 3652
intro 34231
intro 34232
mp 2383 3652 34233
intro 34234
dne 34235
mp 2377 34230 34236
mp 633 3652 34237
imp 11299 32316
imp 23788 34239
imp 12334 34240
spec 34145 17 34146
spec 34241 1 34242
+ 2400 2390
= 12277 34244
imp 34245 89
all 34246
imp 34247 89
imp 34248 89
all 34249
imp 34250 89
+ 18543 1937
= 12310 34252
imp 34253 89
all 34254
imp 34255 89
imp 34256 89
all 34257
imp 34258 89
= 28706 12320
imp 34260 89
all 34261
imp 34262 89
imp 34263 89
all 34264
imp 34265 89
imp 34266 12334
imp 34259 34267
spec 12362 384 12383
spec 34268 1 34269
= 12560 34252
imp 34271 89
all 34272
imp 34273 89
imp 34274 89
all 34275
imp 34276 89
imp 34266 34277
spec 34204 384 34205
spec 34278 17 34279
mp 2409 3652 3652
intro 34281
intro 34282
mp 2411 3652 34283
intro 34284
dne 34285
mp 2409 34280 34286
mp 34251 34270 34287
mp 2428 3652 3652
intro 34289
intro 34290
mp 2430 3652 34291
intro 34292
dne 34293
mp 2428 34288 34294
mp 30079 34243 34295
mp 2370 3652 3652
intro 34297
intro 34298
mp 2372 3652 34299
intro 34300
dne 34301
mp 2370 34296 34302
mp 2381 3652 3652
intro 34304
intro 34305
mp 2383 3652 34306
intro 34307
dne 34308
mp 2381 34303 34309
mp 634 34238 34310
intro 34311
intro 34312
intro 34313
intro 34314
intro 34315
gen 34316
gen 34317
gen 34318
gen 34319
gen 34320
gen 34321
gen 34322
mp 2442 34131 34323
intro 34324
imp 507 89
imp 11984 34326
imp 34327 89
imp 16292 89
imp 1716 89
imp 16328 34330
imp 34331 89
= 279 51
imp 2800 89
imp 34333 34334
imp 34335 89
s 28030
= 1246 34337
imp 34338 89
all 34339
imp 34340 89
* 1 34337
+ 34342 314
= 279 34343
imp 34344 89
all 34345
imp 34346 89
imp 34347 89
imp 34341 34348
imp 34349 89
= 7 34337
imp 34351 89
all 34352
imp 34353 89
+ 34342 5
= 279 34355
imp 34356 89
all 34357
imp 34358 89
imp 34359 89
imp 34354 34360
imp 34361 89
imp 34362 16698
imp 34350 34363
s 9261
= 184 34365
imp 34366 89
all 34367
imp 34368 89
* 1 34365
+ 34370 17
= 307 34371
imp 34372 89
all 34373
imp 34374 89
imp 34375 89
imp 34369 34376
imp 34377 89
= 7 34365
imp 34379 89
all 34380
imp 34381 89
+ 34370 5
= 307 34383
imp 34384 89
all 34385
imp 34386 89
imp 34387 89
imp 34382 34388
imp 34389 89
imp 34390 119
imp 34378 34391
all 34392
spec 31604 0 31625
spec 34393 279 34394
spec 34364 51 34395
mp 2319 34396 3652
mp 262 34397 3652
mp 34333 3652 34398
= 1328 31944
imp 34400 89
all 34401
imp 34402 89
+ 31949 307
= 127 34404
imp 34405 89
all 34406
imp 34407 89
imp 34408 89
imp 34403 34409
imp 34410 89
imp 32315 16589
imp 34411 34412
spec 32345 142 32367
spec 34413 0 34414
mp 2331 34415 3652
mp 278 34416 3652
mp 2800 34399 34417
intro 34418
intro 34419
mp 2331 3652 3652
intro 34421
intro 34422
mp 2333 3652 34423
intro 34424
dne 34425
mp 2331 34420 34426
intro 34427
mp 2319 3652 3652
intro 34429
intro 34430
mp 2333 3652 34431
intro 34432
dne 34433
mp 2319 34428 34434
intro 34435
mp 2334 3652 3652
intro 34437
intro 34438
mp 2336 3652 34439
intro 34440
dne 34441
mp 2334 34436 34442
intro 34443
mp 2307 3652 3652
intro 34445
intro 34446
mp 2336 3652 34447
intro 34448
dne 34449
mp 2307 34444 34450
intro 34451
mp 2337 3652 3652
intro 34453
intro 34454
mp 2339 3652 34455
intro 34456
dne 34457
mp 2337 34452 34458
intro 34459
mp 278 3652 3652
intro 34461
intro 34462
mp 2339 3652 34463
intro 34464
dne 34465
mp 278 34460 34466
intro 34467
mp 2340 3652 3652
intro 34469
intro 34470
mp 2342 3652 34471
intro 34472
dne 34473
mp 2340 34468 34474
intro 34475
mp 262 3652 3652
intro 34477
intro 34478
mp 2342 3652 34479
intro 34480
dne 34481
mp 262 34476 34482
intro 34483
mp 2343 34484 3652
mp 34336 3652 34485
intro 34486
gen 34487
mp 2345 3652 34488
intro 34489
dne 34490
mp 34332 3652 34491
intro 34492
gen 34493
mp 2348 3652 34494
intro 34495
dne 34496
mp 34329 3652 34497
intro 34498
gen 34499
mp 2351 3652 34500
intro 34501
dne 34502
mp 34328 3652 34503
intro 34504
gen 34505
mp 2354 3652 34506
intro 34507
dne 34508
intro 34509
gen 34510
gen 34511
gen 34512
mp 2362 34325 34513
intro 34514
imp 23759 11438
imp 34516 89
imp 34517 89
all 34518
imp 34519 89
imp 34520 89
all 34521
imp 34522 89
imp 32975 89
imp 31061 89
imp 32999 34525
imp 34526 89
= 11701 17009
imp 34528 89
all 34529
imp 34530 89
imp 34531 89
all 34532
imp 34533 89
imp 34534 89
imp 33008 34535
imp 34536 89
imp 34537 89
imp 34527 34538
imp 34539 89
imp 34540 89
imp 32477 34541
imp 34542 89
imp 34543 89
all 34544
imp 34545 89
imp 34546 89
all 34547
imp 34548 89
= 11786 33367
imp 34550 89
all 34551
imp 34552 89
imp 34553 89
all 34554
imp 34555 89
= 11795 33375
imp 34557 89
all 34558
imp 34559 89
imp 34560 89
all 34561
imp 34562 89
imp 34563 89
imp 34556 34564
imp 34565 89
imp 34566 89
imp 33392 34567
imp 34568 89
imp 34569 89
imp 16696 34570
imp 34571 89
imp 34572 89
all 34573
imp 34574 89
imp 34575 89
all 34576
imp 34577 89
* 1227 142
s 34579
= 7 34580
imp 34581 89
all 34582
imp 34583 89
* 1 34580
+ 34585 5
= 279 34586
imp 34587 89
all 34588
imp 34589 89
imp 34590 89
imp 34584 34591
imp 34592 89
imp 34593 89
all 34594
imp 31362 89
all 34596
imp 34597 89
imp 31287 89
all 34599
imp 34600 89
all 34601
spec 800 127 3652
spec 34602 17 34603
spec 34598 307 34604
= 17093 23222
imp 34606 89
all 34607
imp 34608 89
imp 34609 89
all 34610
imp 34611 89
= 17101 33415
imp 34613 89
all 34614
imp 34615 89
imp 34616 89
all 34617
imp 34618 89
imp 34619 89
imp 34612 34620
imp 34621 89
imp 34622 89
imp 33403 34623
imp 34624 89
imp 34625 89
imp 16793 34626
imp 34627 89
imp 34628 89
all 34629
imp 34630 89
imp 34631 89
all 34632
imp 34633 89
= 7 1231
imp 34635 89
all 34636
imp 34637 89
+ 1236 5
= 142 34639
imp 34640 89
all 34641
imp 34642 89
imp 34643 89
imp 34638 34644
imp 34645 89
imp 34646 89
all 34647
imp 1162 89
all 34649
imp 34650 89
imp 31910 89
all 34652
imp 34653 89
all 34654
spec 800 17 3652
spec 34655 5 34656
spec 34651 314 34657
= 17191 23231
imp 34659 89
all 34660
imp 34661 89
imp 34662 89
all 34663
imp 34664 89
= 17199 33472
imp 34666 89
all 34667
imp 34668 89
imp 34669 89
all 34670
imp 34671 89
imp 34672 89
imp 34665 34673
imp 34674 89
imp 34675 89
imp 33462 34676
imp 34677 89
imp 34678 89
imp 16909 34679
imp 34680 89
imp 34681 89
all 34682
imp 34683 89
imp 34684 89
all 34685
imp 34686 89
= 34002 23222
imp 34688 89
all 34689
imp 34690 89
imp 34691 89
all 34692
imp 34693 89
= 34010 33415
imp 34695 89
all 34696
imp 34697 89
imp 34698 89
all 34699
imp 34700 89
imp 34701 89
imp 34694 34702
imp 34703 89
imp 34704 89
imp 33403 34705
imp 34706 89
imp 34707 89
imp 33799 34708
imp 34709 89
imp 34710 89
all 34711
imp 34712 89
spec 34685 5 3652
spec 34711 1 3652
= 295 255
imp 34716 89
all 34717
imp 34718 89
imp 34719 89
imp 253 34720
imp 34721 89
= 1173 297
imp 34723 89
all 34724
imp 34725 89
imp 34726 89
imp 294 34727
imp 34728 89
= 1173 332
imp 34730 89
all 34731
imp 34732 89
imp 34733 89
imp 330 34734
imp 34735 89
imp 34736 3199
imp 323 34737
imp 34729 34738
imp 8267 34739
all 34740
all 34741
all 34742
all 34743
all 34744
= 281 8275
imp 34746 89
all 34747
imp 34748 89
+ 8280 279
= 295 34750
imp 34751 89
all 34752
imp 34753 89
imp 34754 89
imp 34749 34755
imp 34756 89
= 287 8290
imp 34758 89
all 34759
imp 34760 89
+ 8295 142
= 17 34762
imp 34763 89
all 34764
imp 34765 89
imp 34766 89
imp 34761 34767
imp 34768 89
imp 34769 89
imp 34757 34770
imp 34771 89
imp 34772 89
imp 34745 34773
imp 34774 89
imp 34775 89
imp 278 34776
imp 34777 89
imp 34778 89
imp 34722 34779
imp 34780 89
imp 34781 89
all 34782
imp 34783 89
imp 34784 89
all 34785
imp 34786 89
imp 34787 89
all 34788
imp 34789 89
spec 16694 279 3652
s 6725
= 247 34792
imp 34793 89
all 34794
imp 34795 89
* 1 34792
+ 34797 51
= 288 34798
imp 34799 89
all 34800
imp 34801 89
imp 34802 89
imp 34796 34803
imp 34804 89
* 280 1393
s 34806
= 287 34807
imp 34808 89
all 34809
imp 34810 89
* 1 34807
+ 34812 142
= 1398 34813
imp 34814 89
all 34815
imp 34816 89
imp 34817 89
imp 34811 34818
imp 34819 89
* 324 1393
s 34821
= 184 34822
imp 34823 89
all 34824
imp 34825 89
* 1 34822
+ 34827 17
= 1398 34828
imp 34829 89
all 34830
imp 34831 89
imp 34832 89
imp 34826 34833
imp 34834 89
imp 34835 3520
imp 323 34836
imp 34820 34837
imp 8111 34838
all 34839
all 34840
all 34841
all 34842
all 34843
* 5061 314
s 34845
= 287 34846
imp 34847 89
all 34848
imp 34849 89
* 1 34846
+ 34851 142
= 288 34852
imp 34853 89
all 34854
imp 34855 89
imp 34856 89
imp 34850 34857
imp 34858 89
= 306 8134
imp 34860 89
all 34861
imp 34862 89
+ 8139 127
= 17 34864
imp 34865 89
all 34866
imp 34867 89
imp 34868 89
imp 34863 34869
imp 34870 89
imp 34871 89
imp 34859 34872
imp 34873 89
imp 34874 89
imp 34844 34875
imp 34876 89
imp 34877 89
imp 278 34878
imp 34879 89
imp 34880 89
imp 34805 34881
imp 34882 89
imp 34883 89
all 34884
imp 34885 89
imp 34886 89
all 34887
imp 34888 89
spec 34788 142 3652
s 9263
= 247 34891
imp 34892 89
all 34893
imp 34894 89
* 1 34891
+ 34896 51
= 314 34897
imp 34898 89
all 34899
imp 34900 89
imp 34901 89
imp 34895 34902
imp 34903 89
= 279 271
imp 34905 89
all 34906
imp 34907 89
imp 34908 89
imp 269 34909
imp 34910 89
* 280 371
s 34912
= 287 34913
imp 34914 89
all 34915
imp 34916 89
* 1 34913
+ 34918 142
= 1393 34919
imp 34920 89
all 34921
imp 34922 89
imp 34923 89
imp 34917 34924
imp 34925 89
= 355 316
imp 34927 89
all 34928
imp 34929 89
imp 34930 89
imp 313 34931
imp 34932 89
* 324 371
s 34934
= 184 34935
imp 34936 89
all 34937
imp 34938 89
* 1 34935
+ 34940 17
= 1393 34941
imp 34942 89
all 34943
imp 34944 89
imp 34945 89
imp 34939 34946
imp 34947 89
= 355 347
imp 34949 89
all 34950
imp 34951 89
imp 34952 89
imp 345 34953
imp 34954 89
imp 34955 3729
imp 34948 34956
imp 34933 34957
imp 34926 34958
imp 8047 34959
all 34960
all 34961
all 34962
all 34963
all 34964
* 7772 307
s 34966
= 306 34967
imp 34968 89
all 34969
imp 34970 89
* 1 34967
+ 34972 127
= 314 34973
imp 34974 89
all 34975
imp 34976 89
imp 34977 89
imp 34971 34978
imp 34979 89
= 184 8070
imp 34981 89
all 34982
imp 34983 89
+ 8075 17
= 279 34985
imp 34986 89
all 34987
imp 34988 89
imp 34989 89
imp 34984 34990
imp 34991 89
imp 34992 89
imp 34980 34993
imp 34994 89
imp 34995 89
imp 34965 34996
imp 34997 89
imp 34998 89
imp 34911 34999
imp 35000 89
imp 35001 89
imp 34904 35002
imp 35003 89
imp 35004 89
all 35005
imp 35006 89
spec 34887 127 3652
= 247 34365
imp 35009 89
all 35010
imp 35011 89
+ 34370 51
= 307 35013
imp 35014 89
all 35015
imp 35016 89
imp 35017 89
imp 35012 35018
imp 35019 89
= 263 249
imp 35021 89
all 35022
imp 35023 89
+ 254 0
= 142 35025
imp 35026 89
all 35027
imp 35028 89
imp 35029 89
imp 35024 35030
imp 35031 89
* 280 355
s 35033
= 287 35034
imp 35035 89
all 35036
imp 35037 89
* 1 35034
+ 35039 142
= 371 35040
imp 35041 89
all 35042
imp 35043 89
imp 35044 89
imp 35038 35045
imp 35046 89
= 306 290
imp 35048 89
all 35049
imp 35050 89
+ 296 127
= 295 35052
imp 35053 89
all 35054
imp 35055 89
imp 35056 89
imp 35051 35057
imp 35058 89
* 324 355
s 35060
= 184 35061
imp 35062 89
all 35063
imp 35064 89
* 1 35061
+ 35066 17
= 371 35067
imp 35068 89
all 35069
imp 35070 89
imp 35071 89
imp 35065 35072
imp 35073 89
= 7 326
imp 35075 89
all 35076
imp 35077 89
+ 331 5
= 295 35079
imp 35080 89
all 35081
imp 35082 89
imp 35083 89
imp 35078 35084
imp 35085 89
imp 35086 1216
imp 35074 35087
imp 35059 35088
imp 35047 35089
imp 1177 35090
all 35091
all 35092
all 35093
all 35094
all 35095
* 1229 279
s 35097
= 184 35098
imp 35099 89
all 35100
imp 35101 89
* 1 35098
+ 35103 17
= 307 35104
imp 35105 89
all 35106
imp 35107 89
imp 35108 89
imp 35102 35109
imp 35110 89
imp 35111 34647
imp 35112 89
imp 35113 89
imp 35096 35114
imp 35115 89
imp 35116 89
imp 35032 35117
imp 35118 89
imp 35119 89
imp 35020 35120
imp 35121 89
spec 35005 17 3652
mp 35020 3652 3652
mp 35032 3652 3652
= 1328 14766
imp 35126 89
all 35127
imp 35128 89
* 1327 371
s 35130
= 281 35131
imp 35132 89
all 35133
imp 35134 89
* 1 35131
+ 35136 279
= 1393 35137
imp 35138 89
all 35139
imp 35140 89
imp 35141 89
imp 35135 35142
imp 35143 89
* 1327 295
s 35145
= 287 35146
imp 35147 89
all 35148
imp 35149 89
* 1 35146
+ 35151 142
= 355 35152
imp 35153 89
all 35154
imp 35155 89
imp 35156 89
imp 35150 35157
imp 35158 89
* 11543 371
s 35160
= 306 35161
imp 35162 89
all 35163
imp 35164 89
* 1 35161
+ 35166 127
= 1393 35167
imp 35168 89
all 35169
imp 35170 89
imp 35171 89
imp 35165 35172
imp 35173 89
* 11543 295
s 35175
= 7 35176
imp 35177 89
all 35178
imp 35179 89
* 1 35176
+ 35181 5
= 355 35182
imp 35183 89
all 35184
imp 35185 89
imp 35186 89
imp 35180 35187
imp 35188 89
imp 11114 3701
imp 35190 89
+ 18359 3704
= 35192 7586
imp 35193 89
all 35194
imp 35195 89
imp 35196 89
all 35197
imp 35198 89
+ 18368 3704
= 35200 3716
imp 35201 89
all 35202
imp 35203 89
imp 35204 89
all 35205
imp 35206 89
imp 35207 89
imp 35199 35208
imp 35209 89
imp 35210 89
imp 35191 35211
imp 35212 89
imp 35189 35213
imp 35174 35214
imp 35159 35215
imp 35144 35216
imp 35129 35217
= 1246 14892
imp 35219 89
all 35220
imp 35221 89
* 1245 1393
s 35223
= 1328 35224
imp 35225 89
all 35226
imp 35227 89
* 1 35224
+ 35229 307
= 1398 35230
imp 35231 89
all 35232
imp 35233 89
imp 35234 89
imp 35228 35235
imp 35236 89
* 1245 355
s 35238
= 281 35239
imp 35240 89
all 35241
imp 35242 89
* 1 35239
+ 35244 279
= 371 35245
imp 35246 89
all 35247
imp 35248 89
imp 35249 89
imp 35243 35250
imp 35251 89
* 2108 1393
s 35253
= 184 35254
imp 35255 89
all 35256
imp 35257 89
* 1 35254
+ 35259 17
= 1398 35260
imp 35261 89
all 35262
imp 35263 89
imp 35264 89
imp 35258 35265
imp 35266 89
* 2108 355
s 35268
= 7 35269
imp 35270 89
all 35271
imp 35272 89
* 1 35269
+ 35274 5
= 371 35275
imp 35276 89
all 35277
imp 35278 89
imp 35279 89
imp 35273 35280
imp 35281 89
+ 2387 3494
= 35283 3497
imp 35284 89
all 35285
imp 35286 89
imp 35287 89
all 35288
imp 35289 89
+ 2400 3494
= 35291 3506
imp 35292 89
all 35293
imp 35294 89
imp 35295 89
all 35296
imp 35297 89
imp 35298 89
imp 35290 35299
imp 35300 89
imp 35301 89
imp 3493 35302
imp 35303 89
imp 35282 35304
imp 35267 35305
imp 35252 35306
imp 35237 35307
imp 35222 35308
all 35309
= 1228 19538
imp 35311 89
all 35312
imp 35313 89
* 1227 1398
s 35315
= 1246 35316
imp 35317 89
all 35318
imp 35319 89
* 1 35316
+ 35321 314
= 1173 35322
imp 35323 89
all 35324
imp 35325 89
imp 35326 89
imp 35320 35327
imp 35328 89
* 1227 371
s 35330
= 306 35331
imp 35332 89
all 35333
imp 35334 89
* 1 35331
+ 35336 127
= 1393 35337
imp 35338 89
all 35339
imp 35340 89
imp 35341 89
imp 35335 35342
imp 35343 89
* 12127 1398
s 35345
= 184 35346
imp 35347 89
all 35348
imp 35349 89
* 1 35346
+ 35351 17
= 1173 35352
imp 35353 89
all 35354
imp 35355 89
imp 35356 89
imp 35350 35357
imp 35358 89
* 12127 371
s 35360
= 7 35361
imp 35362 89
all 35363
imp 35364 89
* 1 35361
+ 35366 5
= 1393 35367
imp 35368 89
all 35369
imp 35370 89
imp 35371 89
imp 35365 35372
imp 35373 89
+ 3085 369
+ 35375 3173
= 35376 3176
imp 35377 89
all 35378
imp 35379 89
imp 35380 89
all 35381
imp 35382 89
+ 288 383
+ 35384 3173
= 35385 3185
imp 35386 89
all 35387
imp 35388 89
imp 35389 89
all 35390
imp 35391 89
imp 35392 89
imp 35383 35393
imp 35394 89
imp 35395 89
imp 3171 35396
imp 35397 89
imp 35374 35398
imp 35359 35399
imp 35344 35400
imp 35329 35401
imp 35314 35402
all 35403
all 35404
= 4402 33205
imp 35406 89
all 35407
imp 35408 89
* 1229 1173
s 35410
= 287 35411
imp 35412 89
all 35413
imp 35414 89
* 1 35411
+ 35416 142
= 1178 35417
imp 35418 89
all 35419
imp 35420 89
imp 35421 89
imp 35415 35422
imp 35423 89
* 1229 1393
s 35425
= 306 35426
imp 35427 89
all 35428
imp 35429 89
* 1 35426
+ 35431 127
= 1398 35432
imp 35433 89
all 35434
imp 35435 89
imp 35436 89
imp 35430 35437
imp 35438 89
* 1329 1173
s 35440
= 184 35441
imp 35442 89
all 35443
imp 35444 89
* 1 35441
+ 35446 17
= 1178 35447
imp 35448 89
all 35449
imp 35450 89
imp 35451 89
imp 35445 35452
imp 35453 89
* 1329 1393
s 35455
= 7 35456
imp 35457 89
all 35458
imp 35459 89
* 1 35456
+ 35461 5
= 1398 35462
imp 35463 89
all 35464
imp 35465 89
imp 35466 89
imp 35460 35467
imp 35468 89
imp 35469 4043
imp 35454 35470
imp 35439 35471
imp 35424 35472
imp 35409 35473
all 35474
all 35475
all 35476
s 3172
= 281 35478
imp 35479 89
all 35480
imp 35481 89
* 280 1178
s 35483
= 287 35484
imp 35485 89
all 35486
imp 35487 89
* 1 35484
+ 35489 142
= 1190 35490
imp 35491 89
all 35492
imp 35493 89
imp 35494 89
imp 35488 35495
imp 35496 89
* 280 1398
s 35498
= 306 35499
imp 35500 89
all 35501
imp 35502 89
* 1 35499
+ 35504 127
= 1173 35505
imp 35506 89
all 35507
imp 35508 89
imp 35509 89
imp 35503 35510
imp 35511 89
* 324 1178
s 35513
= 184 35514
imp 35515 89
all 35516
imp 35517 89
* 1 35514
+ 35519 17
= 1190 35520
imp 35521 89
all 35522
imp 35523 89
imp 35524 89
imp 35518 35525
imp 35526 89
* 324 1398
s 35528
= 7 35529
imp 35530 89
all 35531
imp 35532 89
* 1 35529
+ 35534 5
= 1173 35535
imp 35536 89
all 35537
imp 35538 89
imp 35539 89
imp 35533 35540
imp 35541 89
imp 35542 4152
imp 35527 35543
imp 35512 35544
imp 35497 35545
imp 35482 35546
all 35547
all 35548
all 35549
all 35550
spec 35551 142 3652
spec 35477 127 35552
spec 35405 17 35553
spec 35310 5 35554
spec 35218 1 35555
= 14299 1316
imp 35557 89
all 35558
imp 35559 89
= 1328 1178
imp 35561 89
all 35562
imp 35563 89
+ 1178 1
= 35565 5
imp 35566 89
all 35567
imp 35568 89
imp 35569 9996
imp 35564 35570
= 1246 17
imp 35572 89
all 35573
imp 35574 89
= 1246 5
imp 35576 89
all 35577
imp 35578 89
imp 123 35579
imp 35575 35580
all 35581
spec 140 286 3652
spec 35582 1398 35583
spec 35571 5332 35584
mp 1177 35585 3652
spec 117 1398 3652
mp 35560 35586 35587
mp 1320 35556 35588
mp 35047 35589 3652
mp 35059 35590 3652
mp 35074 35591 3652
mp 35086 35592 3652
intro 35593
intro 35594
intro 35595
intro 35596
intro 35597
gen 35598
gen 35599
gen 35600
gen 35601
gen 35602
mp 35096 3652 35603
mp 35111 3652 3652
mp 34646 35605 3652
intro 35606
mp 35113 35604 35607
intro 35608
mp 35116 35125 35609
intro 35610
mp 35119 35124 35611
intro 35612
mp 35122 35123 35613
intro 35614
mp 35007 35008 35615
intro 35616
mp 34889 34890 35617
intro 35618
mp 34790 34791 35619
intro 35620
mp 16696 3652 35621
= 1246 1331
imp 35623 89
all 35624
imp 35625 89
+ 1336 314
= 142 35627
imp 35628 89
all 35629
imp 35630 89
imp 35631 89
imp 35626 35632
imp 35633 89
= 1228 31560
imp 35635 89
all 35636
imp 35637 89
+ 31565 288
= 307 35639
imp 35640 89
all 35641
imp 35642 89
imp 35643 89
imp 35638 35644
imp 35645 89
= 4402 1229
imp 35647 89
all 35648
imp 35649 89
= 7773 7772
imp 35651 89
all 35652
imp 35653 89
* 7772 142
s 35655
= 184 35656
imp 35657 89
all 35658
imp 35659 89
* 1 35656
+ 35661 17
= 279 35662
imp 35663 89
all 35664
imp 35665 89
imp 35666 89
imp 35660 35667
imp 35668 89
* 13620 307
s 35670
= 4402 35671
imp 35672 89
all 35673
imp 35674 89
* 1 35671
+ 35676 295
= 314 35677
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
imp 35675 35682
imp 35683 89
* 13620 142
s 35685
= 7 35686
imp 35687 89
all 35688
imp 35689 89
* 1 35686
+ 35691 5
= 279 35692
imp 35693 89
all 35694
imp 35695 89
imp 35696 89
imp 35690 35697
imp 35698 89
imp 33396 9348
imp 35700 89
+ 18382 3047
= 35702 23222
imp 35703 89
all 35704
imp 35705 89
imp 35706 89
all 35707
imp 35708 89
+ 18391 3047
= 35710 3109
imp 35711 89
all 35712
imp 35713 89
imp 35714 89
all 35715
imp 35716 89
imp 35717 89
imp 35709 35718
imp 35719 89
imp 35720 89
imp 35701 35721
imp 35722 89
imp 35699 35723
imp 35684 35724
imp 35669 35725
imp 34980 35726
imp 35654 35727
= 5062 5061
imp 35729 89
all 35730
imp 35731 89
* 5061 279
s 35733
= 306 35734
imp 35735 89
all 35736
imp 35737 89
* 1 35734
+ 35739 127
= 307 35740
imp 35741 89
all 35742
imp 35743 89
imp 35744 89
imp 35738 35745
imp 35746 89
* 17234 314
s 35748
= 184 35749
imp 35750 89
all 35751
imp 35752 89
* 1 35749
+ 35754 17
= 288 35755
imp 35756 89
all 35757
imp 35758 89
imp 35759 89
imp 35753 35760
imp 35761 89
* 17234 279
s 35763
= 7 35764
imp 35765 89
all 35766
imp 35767 89
* 1 35764
+ 35769 5
= 307 35770
imp 35771 89
all 35772
imp 35773 89
imp 35774 89
imp 35768 35775
imp 35776 89
imp 35777 2297
imp 35762 35778
imp 35747 35779
imp 34859 35780
imp 35732 35781
all 35782
= 5129 2097
imp 35784 89
all 35785
imp 35786 89
* 2097 288
s 35788
= 281 35789
imp 35790 89
all 35791
imp 35792 89
* 1 35789
+ 35794 279
= 295 35795
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
imp 35793 35800
imp 35801 89
* 2097 307
s 35803
= 306 35804
imp 35805 89
all 35806
imp 35807 89
* 1 35804
+ 35809 127
= 314 35810
imp 35811 89
all 35812
imp 35813 89
imp 35814 89
imp 35808 35815
imp 35816 89
* 33125 288
s 35818
= 184 35819
imp 35820 89
all 35821
imp 35822 89
* 1 35819
+ 35824 17
= 295 35825
imp 35826 89
all 35827
imp 35828 89
imp 35829 89
imp 35823 35830
imp 35831 89
* 33125 307
s 35833
= 7 35834
imp 35835 89
all 35836
imp 35837 89
* 1 35834
+ 35839 5
= 314 35840
imp 35841 89
all 35842
imp 35843 89
imp 35844 89
imp 35838 35845
imp 35846 89
+ 18556 1410
= 35848 1413
imp 35849 89
all 35850
imp 35851 89
imp 35852 89
all 35853
imp 35854 89
+ 18565 1410
= 35856 1422
imp 35857 89
all 35858
imp 35859 89
imp 35860 89
all 35861
imp 35862 89
imp 35863 89
imp 35855 35864
imp 35865 89
imp 35866 89
imp 1409 35867
imp 35868 89
imp 35847 35869
imp 35832 35870
imp 35817 35871
imp 35802 35872
imp 35787 35873
all 35874
all 35875
= 5333 5332
imp 35877 89
all 35878
imp 35879 89
* 5332 295
s 35881
= 287 35882
imp 35883 89
all 35884
imp 35885 89
* 1 35882
+ 35887 142
= 355 35888
imp 35889 89
all 35890
imp 35891 89
imp 35892 89
imp 35886 35893
imp 35894 89
* 5332 314
s 35896
= 306 35897
imp 35898 89
all 35899
imp 35900 89
* 1 35897
+ 35902 127
= 288 35903
imp 35904 89
all 35905
imp 35906 89
imp 35907 89
imp 35901 35908
imp 35909 89
* 33216 295
s 35911
= 184 35912
imp 35913 89
all 35914
imp 35915 89
* 1 35912
+ 35917 17
= 355 35918
imp 35919 89
all 35920
imp 35921 89
imp 35922 89
imp 35916 35923
imp 35924 89
* 33216 314
s 35926
= 7 35927
imp 35928 89
all 35929
imp 35930 89
* 1 35927
+ 35932 5
= 288 35933
imp 35934 89
all 35935
imp 35936 89
imp 35937 89
imp 35931 35938
imp 35939 89
imp 35940 11471
imp 35925 35941
imp 35910 35942
imp 35895 35943
imp 35880 35944
all 35945
all 35946
all 35947
imp 1320 35090
all 35949
all 35950
all 35951
all 35952
spec 35953 288 3652
spec 35948 5 35954
spec 35876 1 35955
spec 35783 314 35956
spec 35728 307 35957
spec 107 1227 3652
mp 35650 35958 35959
mp 35111 35960 3652
mp 34646 35961 3652
mp 35646 35962 3652
mp 35634 35963 3652
mp 34569 35622 35964
intro 35965
mp 34572 34715 35966
intro 35967
mp 34713 34714 35968
intro 35969
mp 34687 3652 35970
intro 35971
gen 35972
mp 34648 34658 35973
intro 35974
dne 35975
mp 34634 3652 35976
intro 35977
gen 35978
mp 34595 34605 35979
intro 35980
dne 35981
intro 35982
mp 2138 3652 3652
intro 35984
intro 35985
mp 2140 3652 35986
intro 35987
dne 35988
mp 2138 35983 35989
intro 35990
mp 2123 3652 3652
intro 35992
intro 35993
mp 2140 3652 35994
intro 35995
dne 35996
mp 2123 35991 35997
intro 35998
mp 2141 3652 3652
intro 36000
intro 36001
mp 2143 3652 36002
intro 36003
dne 36004
mp 2141 35999 36005
intro 36006
mp 2107 3652 3652
intro 36008
intro 36009
mp 2143 3652 36010
intro 36011
dne 36012
mp 2107 36007 36013
intro 36014
mp 2144 3652 3652
intro 36016
intro 36017
mp 2146 3652 36018
intro 36019
dne 36020
mp 2144 36015 36021
intro 36022
mp 2146 3652 34463
intro 36024
dne 36025
mp 278 36023 36026
intro 36027
mp 2147 3652 3652
intro 36029
intro 36030
mp 2149 3652 36031
intro 36032
dne 36033
mp 2147 36028 36034
intro 36035
mp 2149 3652 34479
intro 36037
dne 36038
mp 262 36036 36039
intro 36040
mp 2150 36041 3652
mp 34578 3652 36042
intro 36043
gen 36044
mp 2152 3652 36045
intro 36046
dne 36047
mp 34549 3652 36048
intro 36049
gen 36050
mp 2155 3652 36051
intro 36052
dne 36053
mp 34524 3652 36054
intro 36055
gen 36056
mp 2158 3652 36057
intro 36058
dne 36059
mp 34523 3652 36060
intro 36061
gen 36062
mp 2161 3652 36063
intro 36064
dne 36065
intro 36066
gen 36067
gen 36068
gen 36069
gen 36070
mp 2260 34515 36071
intro 36072
+ 5 3015
+ 5 70
= 36074 36075
imp 36076 89
all 36077
imp 36078 89
spec 2092 0 3652
+ 1 23439
= 36081 36081
spec 36077 0 3652
refl 36081
law 36084
mp 36082 36083 36085
intro 36086
mp 36079 36080 36087
intro 36088
gen 36089
gen 36090
mp 2096 36073 36091
intro 36092
+ 618 679
= 36094 2072
imp 36095 89
all 36096
imp 36097 89
imp 36098 89
all 36099
imp 36100 89
+ 618 681
= 2071 36102
imp 36103 89
all 36104
imp 36105 89
imp 36106 89
all 36107
imp 36108 89
+ 15119 1293
+ 2950 1295
= 36110 36111
imp 36112 89
all 36113
imp 36114 89
imp 36115 89
all 36116
imp 36117 89
+ 2950 1293
= 36119 1305
imp 36120 89
all 36121
imp 36122 89
imp 36123 89
all 36124
imp 36125 89
= 36110 1305
imp 36127 89
all 36128
imp 36129 89
imp 36130 89
all 36131
imp 36132 89
imp 36126 36133
imp 36118 36134
+ 3312 2388
= 36136 2413
imp 36137 89
all 36138
imp 36139 89
imp 36140 89
all 36141
imp 36142 89
= 36136 2421
imp 36144 89
all 36145
imp 36146 89
imp 36147 89
all 36148
imp 36149 89
imp 24161 36150
imp 36143 36151
all 36152
spec 24190 163 24191
spec 36153 69 36154
spec 36135 70 36155
+ 30641 1293
+ 7964 1295
= 36157 36158
imp 36159 89
all 36160
imp 36161 89
imp 36162 89
all 36163
imp 36164 89
imp 30539 36165
+ 16267 2388
+ 564 2390
= 36167 36168
imp 36169 89
all 36170
imp 36171 89
imp 36172 89
all 36173
imp 36174 89
imp 30558 36175
all 36176
+ 161 3581
+ 564 1937
= 36178 36179
imp 36180 89
all 36181
imp 36182 89
imp 36183 89
all 36184
imp 36185 89
imp 24179 36186
all 36187
all 36188
spec 2037 142 3652
spec 36189 127 36190
spec 36177 17 36191
spec 36166 5 36192
mp 2061 36193 3652
mp 36109 36156 36194
+ 1804 1293
+ 1809 1295
= 36196 36197
imp 36198 89
all 36199
imp 36200 89
imp 36201 89
all 36202
imp 36203 89
imp 30594 36204
+ 1799 2388
+ 1809 2390
= 36206 36207
imp 36208 89
all 36209
imp 36210 89
imp 36211 89
all 36212
imp 36213 89
imp 30611 36214
all 36215
+ 1804 3581
+ 1809 1937
= 36217 36218
imp 36219 89
all 36220
imp 36221 89
imp 36222 89
all 36223
imp 36224 89
imp 24179 36225
all 36226
all 36227
spec 2051 142 3652
spec 36228 5 36229
spec 36216 1 36230
spec 36205 17 36231
mp 2069 36232 3652
mp 36101 36195 36233
intro 36234
intro 36235
gen 36236
gen 36237
gen 36238
gen 36239
gen 36240
mp 2086 36093 36241
intro 36242
* 127 279
+ 36244 679
+ 15039 681
= 36245 36246
imp 36247 89
all 36248
imp 36249 89
imp 36250 89
all 36251
imp 36252 89
+ 15120 1293
+ 2951 1295
= 36254 36255
imp 36256 89
all 36257
imp 36258 89
imp 36259 89
all 36260
imp 36261 89
* 307 564
+ 36244 36263
= 36264 36246
imp 36265 89
all 36266
imp 36267 89
spec 36260 69 3652
* 279 69
+ 1804 36270
* 279 70
+ 1809 36272
= 36271 36273
spec 36266 70 3652
= 36264 1
* 17 1564
* 127 30651
= 36278 1
* 17 1565
* 127 30655
= 36281 1
* 1 1799
+ 36283 1809
* 307 163
+ 15039 36285
= 1 36286
= 36286 1
+ 1809 36283
+ 1 15039
= 24729 36290
spec 15 1809 3652
spec 36291 36283 36292
= 36286 24729
= 36285 1
* 279 10309
* 5 127
* 307 36297
= 36298 1
* 1 7964
* 5 14459
= 36301 59
spec 30693 17 30694
refl 36300
law 36304
subst 36302 7964 1799 36303 36305
* 21907 17
* 2474 1
* 5 681
= 36308 36309
spec 86 1 3652
spec 85 279 36311
spec 36310 17 36312
* 1555 17
* 679 127
= 36315 2609
refl 36314
law 36317
subst 36316 1555 21907 30695 36318
= 1 36315
* 679 1
* 307 59
= 36321 36322
* 1293 1
* 314 59
= 36324 36325
all 36326
spec 86 279 3652
spec 36327 1 36328
spec 36323 17 36329
subst 36320 36314 36296 36330 36318
subst 36299 36314 36307 36319 36331
subst 36299 36307 36300 36313 36332
subst 36299 36300 36283 36306 36333
= 36285 681
= 489 2609
spec 66 17 3652
spec 36336 1 36337
refl 36272
law 36339
subst 36335 70 10309 36338 36340
subst 36295 36296 36283 36334 36341
refl 36273
law 36343
subst 36294 36272 36283 36342 36344
subst 36288 36289 36284 36293 36345
subst 36287 36273 36284 36346 36344
* 17 30664
* 127 30708
= 36349 1
* 17 21907
+ 36351 1809
* 127 2474
+ 36353 15039
= 36354 36290
= 36353 1
* 10309 279
* 36297 1
* 5 489
= 36358 36359
spec 85 17 36311
spec 36360 279 36361
* 70 279
* 163 307
= 36364 9282
refl 36363
law 36366
subst 36365 70 10309 36338 36367
= 1 36364
* 163 1
* 127 59
= 36370 36371
* 535 1
* 142 59
= 36373 36374
all 36375
spec 86 17 3652
spec 36376 1 36377
spec 36372 279 36378
subst 36369 36363 36351 36379 36367
subst 36356 36363 36357 36368 36380
subst 36356 36357 36283 36362 36381
refl 36352
law 36383
subst 36355 36351 36283 36382 36384
* 127 30666
+ 36353 489
= 36386 36387
spec 26055 21907 26056
spec 36388 127 36389
subst 36350 36352 36284 36385 36390
= 36281 489
refl 36280
law 36393
subst 36392 1565 30664 30736 36394
subst 36282 36348 36284 36391 36395
subst 36282 36284 36273 36347 36396
= 36278 489
refl 36277
law 36399
subst 36398 1564 1565 3652 36400
subst 36279 36280 36273 36397 36401
* 5 1799
+ 36403 1804
= 1 36278
* 17 30750
* 127 30753
= 36407 1
* 17 30747
+ 36409 1804
* 127 30752
+ 36411 36244
+ 1 36244
= 36412 36413
= 36411 1
* 5 17
* 36416 279
* 1809 1
* 17 489
= 36418 36419
all 36372
spec 86 5 3652
spec 36421 17 36422
spec 36420 279 36423
* 69 279
* 564 307
= 36426 9282
spec 36336 5 36337
refl 36425
law 36429
subst 36427 69 36416 36428 36430
= 1 36426
* 127 70
= 1763 36433
spec 36376 5 36377
spec 36434 279 36435
subst 36432 36425 36409 36436 36430
subst 36415 36425 36417 36431 36437
subst 36415 36417 36403 36424 36438
refl 36410
law 36440
subst 36414 36409 36403 36439 36441
* 127 30758
+ 36411 489
= 36443 36444
spec 26055 30747 26056
spec 36445 142 36446
subst 36408 36410 36404 36442 36447
subst 36398 1564 30750 30785 36400
subst 36279 36406 36404 36448 36449
subst 36405 36277 36404 36450 36400
+ 1804 36403
+ 36244 1
= 36453 36413
spec 15 1804 3652
spec 36454 36403 36455
= 36264 36453
= 36263 1
* 279 36416
* 307 1809
= 36460 1
* 5 7964
* 17 14459
= 36463 70
refl 36462
law 36465
subst 36464 7964 1799 36303 36466
* 30747 17
* 30752 1
* 17 681
= 36469 36470
spec 36421 279 36422
spec 36471 17 36472
* 1552 17
* 30641 127
= 36475 2609
refl 36474
law 36477
subst 36476 1552 30747 30781 36478
= 1 36475
* 30641 1
* 307 70
= 36481 36482
spec 36327 5 36328
spec 36483 17 36484
subst 36480 36474 36459 36485 36478
subst 36461 36474 36468 36479 36486
subst 36461 36468 36462 36473 36487
subst 36461 36462 36403 36467 36488
= 36263 681
refl 36270
law 36491
subst 36490 69 36416 36428 36492
subst 36458 36459 36403 36489 36493
refl 36271
law 36495
subst 36457 36270 36403 36494 36496
subst 36276 36452 36404 36456 36497
subst 36276 36404 36277 36451 36498
subst 36276 36277 36273 36402 36499
mp 36274 36275 36500
intro 36501
mp 36268 36269 36502
intro 36503
mp 36262 3652 36504
intro 36505
gen 36506
mp 1568 3652 36507
intro 36508
dne 36509
mp 36253 3652 36510
intro 36511
gen 36512
mp 1571 3652 36513
intro 36514
dne 36515
intro 36516
gen 36517
gen 36518
gen 36519
gen 36520
mp 2052 36243 36521
intro 36522
+ 2070 36263
= 36524 36102
imp 36525 89
all 36526
imp 36527 89
spec 36116 69 3652
+ 161 36270
+ 564 36272
= 36530 36531
spec 36526 70 3652
= 36524 1
* 1564 17
* 30651 127
= 36536 1
* 1565 17
* 30655 127
= 36539 1
+ 618 36285
= 1 36541
= 36541 1
+ 1 36285
= 36541 36544
refl 36531
law 36546
subst 36545 564 1809 26017 36547
subst 36543 36273 36289 36345 36548
subst 36543 36289 36284 36293 36549
subst 36542 36531 36284 36550 36547
* 30664 17
* 30708 127
= 36553 1
+ 36307 564
* 2474 127
+ 36556 618
= 36557 1
+ 36283 564
* 127 307
* 5 36560
+ 36561 618
+ 36561 1
= 36562 36563
refl 36559
law 36565
subst 36564 564 1809 26017 36566
+ 1 618
= 36557 36568
= 36556 1
subst 36570 36300 36283 36306 36313
refl 36555
law 36572
subst 36569 36307 36283 36571 36573
subst 36558 36559 36284 36567 36574
* 30708 1
+ 36308 537
= 36576 36577
* 30721 1
* 30720 1
+ 36580 59
= 36579 36581
all 36582
spec 80 21907 3652
spec 36583 127 36584
spec 36578 17 36585
subst 36554 36555 36284 36575 36586
= 36539 2609
refl 36538
law 36589
subst 36588 1565 30664 30736 36590
subst 36540 36552 36284 36587 36591
subst 36540 36284 36531 36551 36592
= 36536 2609
refl 36535
law 36595
subst 36594 1564 1565 3652 36596
subst 36537 36538 36531 36593 36597
= 1 36536
* 30750 17
* 30753 127
= 36601 1
+ 36468 161
* 30752 127
+ 36604 2070
= 36605 1
+ 36403 161
* 17 36560
+ 36608 2070
+ 36608 1
= 36609 36610
= 1555 21907
spec 66 142 3652
spec 36612 17 36613
refl 36607
law 36615
subst 36611 161 1804 36614 36616
+ 1 2070
= 36605 36618
= 36604 1
subst 36620 36462 36403 36467 36473
refl 36603
law 36622
subst 36619 36468 36403 36621 36623
subst 36606 36607 36404 36617 36624
* 30753 1
+ 36469 1555
= 36626 36627
* 30768 1
* 30767 1
+ 36630 59
= 36629 36631
all 36632
spec 80 30747 3652
spec 36633 142 36634
spec 36628 17 36635
subst 36602 36603 36404 36625 36636
subst 36594 1564 30750 30785 36596
subst 36537 36600 36404 36637 36638
subst 36599 36535 36404 36639 36596
+ 1 36263
= 36524 36641
refl 36530
law 36643
subst 36642 161 1804 36614 36644
subst 36534 36271 36452 36497 36645
subst 36534 36452 36404 36456 36646
subst 36534 36404 36535 36640 36647
subst 36534 36535 36531 36598 36648
mp 36532 36533 36649
intro 36650
mp 36528 36529 36651
intro 36652
mp 36118 3652 36653
intro 36654
gen 36655
mp 1568 3652 36656
intro 36657
dne 36658
mp 36109 3652 36659
intro 36660
gen 36661
mp 1571 3652 36662
intro 36663
dne 36664
intro 36665
gen 36666
gen 36667
gen 36668
gen 36669
mp 2038 36523 36670
intro 36671
= 5 1886
imp 1716 36673
= 1723 1886
imp 36675 89
all 36676
imp 36677 89
imp 36678 89
imp 1722 36679
imp 36680 89
imp 821 36681
imp 36682 89
imp 36674 36683
imp 36684 89
imp 2800 1887
+ 1555 127
= 36687 1886
imp 36688 89
all 36689
imp 36690 89
imp 36691 89
imp 617 36692
imp 36693 89
imp 2808 36694
imp 36695 89
imp 36686 36696
imp 36697 89
= 127 1886
imp 1885 36699
+ 681 142
= 36701 1886
imp 36702 89
all 36703
imp 36704 89
imp 36705 89
imp 2214 36706
imp 36707 89
imp 1892 36708
imp 36709 89
imp 36700 36710
imp 36711 89
spec 32318 127 32368
mp 1920 36713 3652
mp 1989 36714 3652
subst 12444 17 127 36715 3652
intro 36716
mp 1989 3652 3652
intro 36718
intro 36719
mp 1991 3652 36720
intro 36721
dne 36722
mp 1989 36717 36723
intro 36724
mp 1977 3652 3652
intro 36726
intro 36727
mp 1991 3652 36728
intro 36729
dne 36730
mp 1977 36725 36731
intro 36732
mp 1992 3652 3652
intro 36734
intro 36735
mp 1994 3652 36736
intro 36737
dne 36738
mp 1992 36733 36739
intro 36740
mp 1994 3652 31693
intro 36742
dne 36743
mp 1920 36741 36744
intro 36745
mp 1995 3652 3652
intro 36747
intro 36748
mp 1997 3652 36749
intro 36750
dne 36751
mp 1995 36746 36752
intro 36753
mp 1908 3652 3652
intro 36755
intro 36756
mp 1997 3652 36757
intro 36758
dne 36759
mp 1908 36754 36760
intro 36761
mp 1998 36762 3652
mp 36712 3652 36763
intro 36764
gen 36765
mp 2000 3652 36766
intro 36767
dne 36768
mp 36698 3652 36769
intro 36770
gen 36771
mp 2003 3652 36772
intro 36773
dne 36774
mp 36685 3652 36775
intro 36776
gen 36777
mp 2006 3652 36778
intro 36779
dne 36780
intro 36781
gen 36782
gen 36783
gen 36784
mp 2024 36672 36785
intro 36786
= 51 5
= 51 1
imp 36789 89
imp 7072 36790
spec 204 51 3652
spec 36791 5 36792
mp 1868 3652 3652
intro 36794
intro 36795
mp 1874 3652 36796
intro 36797
dne 36798
mp 1868 36793 36799
subst 508 5 51 3652 7284
mp 36788 36800 36801
intro 36802
= 70 17
imp 36804 89
all 36805
imp 36806 89
spec 1827 5 3652
spec 92 5 3652
mp 36807 36808 36809
mp 1512 36810 3652
mp 2356 36803 36811
intro 36812
intro 36813
mp 1877 3652 36814
imp 1869 483
imp 946 36816
all 36817
imp 36818 89
imp 3341 36819
mp 36818 3652 3652
intro 36821
intro 36822
mp 36820 3652 36823
intro 36824
dne 36825
spec 36817 1 36826
mp 873 36827 3652
mp 1869 36828 3652
subst 873 1 17 36829 3652
mp 726 3652 36830
intro 36831
dne 36832
intro 36833
intro 36834
gen 36835
intro 36836
mp 1878 36815 36837
intro 36838
intro 36839
gen 36840
gen 36841
mp 1884 36787 36842
intro 36843
spec 53 17 3652
= 59 163
imp 36846 89
all 36847
imp 36848 89
imp 873 1836
imp 752 36850
all 36851
imp 36852 89
imp 1832 36853
imp 36854 89
imp 36855 89
imp 97 36856
imp 36857 89
= 55 127
imp 36859 89
all 36860
imp 36861 89
imp 946 1836
imp 873 36863
all 36864
imp 36865 89
imp 36862 36866
imp 36867 89
imp 36868 89
imp 1832 36869
imp 36870 89
= 59 618
imp 36872 89
all 36873
imp 36874 89
= 59 15916
imp 36876 89
all 36877
imp 36878 89
imp 36875 36879
imp 10113 36880
imp 36871 36881
= 55 142
imp 36883 89
all 36884
imp 36885 89
imp 829 1836
imp 946 36887
all 36888
imp 36889 89
imp 36886 36890
imp 36891 89
imp 36892 89
imp 36862 36893
imp 36894 89
= 59 3027
imp 36896 89
all 36897
imp 36898 89
imp 1808 36899
imp 1813 36900
imp 36895 36901
all 36902
imp 1789 946
imp 829 36904
all 36905
imp 36906 89
imp 1781 36907
imp 36908 89
imp 36909 89
imp 1785 36910
imp 36911 89
imp 1803 1813
imp 1808 36913
imp 36912 36914
all 36915
all 36916
spec 1820 1 3652
spec 1819 5 36918
spec 36917 51 36919
spec 36903 17 36920
spec 36882 1 36921
spec 1847 1 3652
spec 1846 5 36923
mp 1851 36924 3652
mp 36858 36922 36925
= 10309 70
spec 36847 17 3652
= 1 163
refl 70
law 36930
subst 36929 70 10309 36338 36931
mp 36927 36928 36932
intro 36933
mp 36849 36926 36934
mp 1855 36935 3652
subst 1512 3027 17 36845 36936
intro 36937
mp 1856 3652 36938
= 70 142
imp 36940 89
all 36941
imp 36942 89
= 70 535
imp 36944 89
all 36945
imp 36946 89
imp 36943 36947
spec 733 1 3652
spec 732 17 36949
spec 36948 5 36950
mp 873 36951 3652
intro 36952
mp 1857 36939 36953
intro 36954
intro 36955
gen 36956
gen 36957
gen 36958
mp 1864 36844 36959
intro 36960
spec 97 5 3652
mp 1832 3652 36962
spec 97 1 3652
mp 97 3652 36964
spec 1823 1 3652
spec 1822 51 36966
imp 946 1849
spec 36968 1 3652
mp 873 36969 3652
mp 752 36970 3652
mp 1825 36967 36971
intro 36972
intro 36973
gen 36974
mp 1839 36965 36975
intro 36976
mp 1842 36963 36977
intro 36978
intro 36979
gen 36980
gen 36981
mp 1848 36961 36982
intro 36983
subst 1529 5 1 3652 36809
intro 36985
gen 36986
gen 36987
mp 1824 36984 36988
intro 36989
= 59 36560
imp 36991 89
all 36992
imp 36993 89
= 59 36244
imp 36995 89
all 36996
imp 36997 89
* 142 314
= 59 36999
imp 37000 89
all 37001
imp 37002 89
= 59 15120
imp 37004 89
all 37005
imp 37006 89
imp 37007 752
imp 37003 37008
all 37009
imp 37010 89
imp 36998 37011
imp 37012 89
imp 37013 89
imp 36994 37014
imp 37015 89
imp 37016 89
all 37017
* 279 288
= 59 37019
imp 37020 89
all 37021
imp 37022 89
imp 37023 1639
all 37024
imp 37025 89
imp 752 37026
imp 37027 89
imp 37028 89
imp 37003 37029
imp 37030 89
imp 37031 89
all 37032
imp 37033 89
* 5 142
spec 1756 37035 3652
spec 37034 36297 37036
= 70 15039
imp 37038 89
all 37039
imp 37040 89
= 489 36244
imp 37042 89
all 37043
imp 37044 89
= 489 36560
imp 37046 89
all 37047
imp 37048 89
mp 37013 3652 3652
intro 37050
intro 37051
mp 37015 3652 37052
intro 37053
dne 37054
mp 37010 3652 3652
intro 37056
intro 37057
mp 37012 37055 37058
intro 37059
dne 37060
spec 37009 17 37061
= 1799 1799
spec 37047 279 3652
refl 1799
law 37065
mp 37063 37064 37066
intro 37067
mp 37049 37062 37068
= 1804 1804
spec 37043 142 3652
refl 1804
law 37072
mp 37070 37071 37073
intro 37074
mp 37045 37069 37075
= 489 2951
imp 37077 89
all 37078
imp 37079 89
= 70 2951
imp 37081 89
all 37082
imp 37083 89
= 537 5
imp 37085 89
all 37086
imp 37087 89
imp 1529 37088
imp 1686 37089
= 1555 17
imp 37091 89
all 37092
imp 37093 89
= 1555 5
imp 37095 89
all 37096
imp 37097 89
imp 1512 37098
imp 37094 37099
all 37100
spec 1761 17 3652
spec 37101 5 37102
spec 37090 15039 37103
= 489 15120
imp 37105 89
all 37106
imp 37107 89
= 489 36999
imp 37109 89
all 37110
imp 37111 89
* 279 314
= 59 37113
imp 37114 89
all 37115
imp 37116 89
imp 37117 873
imp 37023 37118
= 70 15120
imp 37120 89
all 37121
imp 37122 89
all 37119
imp 37124 89
imp 37123 37125
= 70 36999
imp 37127 89
all 37128
imp 37129 89
imp 37126 89
imp 37131 89
imp 37130 37132
mp 37131 3652 3652
intro 37134
intro 37135
mp 37133 3652 37136
intro 37137
dne 37138
mp 37124 3652 3652
intro 37140
intro 37141
mp 37126 37139 37142
intro 37143
dne 37144
spec 37119 17 37145
mp 37112 37146 3652
mp 37108 37147 3652
mp 726 37104 37148
= 59 8249
imp 37150 89
all 37151
imp 37152 89
* 7964 1
= 37154 1552
imp 37155 89
all 37156
imp 37157 89
imp 1512 37158
= 36481 679
imp 37160 89
all 37161
imp 37162 89
imp 1512 37163
all 37164
spec 1770 127 3652
spec 37165 1 37166
spec 37159 142 37167
= 59 314
imp 37169 89
all 37170
imp 37171 89
= 59 288
imp 37173 89
all 37174
imp 37175 89
imp 37172 1789
imp 37176 37177
= 1555 307
imp 37179 89
all 37180
imp 37181 89
all 37178
imp 37183 89
imp 37182 37184
= 1555 314
imp 37186 89
all 37187
imp 37188 89
imp 37185 89
imp 37190 89
imp 37189 37191
mp 37190 3652 3652
intro 37193
intro 37194
mp 37192 3652 37195
intro 37196
dne 37197
mp 37183 3652 3652
intro 37199
intro 37200
mp 37185 37198 37201
intro 37202
dne 37203
spec 37178 1 37204
= 36373 36999
imp 37206 89
all 37207
imp 37208 89
imp 37158 1512
imp 34334 37210
imp 1885 89
imp 37163 1512
imp 37212 37213
all 37214
spec 1776 127 3652
spec 37215 1 37216
spec 37211 307 37217
mp 34330 37218 3652
= 1 535
refl 489
law 37221
subst 37220 489 5 3652 37222
mp 37130 3652 3652
intro 37224
intro 37225
mp 37133 3652 37226
intro 37227
dne 37228
subst 37023 5 489 37223 37229
mp 37209 37219 37230
mp 37172 37205 37231
= 36373 15120
imp 37233 89
all 37234
imp 37235 89
spec 37211 279 37217
mp 34330 37237 3652
mp 37123 3652 3652
intro 37239
intro 37240
mp 37126 37139 37241
intro 37242
dne 37243
subst 37117 5 489 37223 37244
mp 37236 37238 37245
mp 1789 37232 37246
mp 829 37168 37247
subst 37153 489 5 3652 37248
mp 37084 37149 37249
mp 37080 3652 37250
intro 37251
gen 37252
mp 1528 37076 37253
intro 37254
dne 37255
mp 37041 3652 37256
intro 37257
gen 37258
mp 37018 37037 37259
intro 37260
dne 37261
mp 1813 3652 37262
intro 37263
= 1 1809
= 2609 0
subst 508 5 0 3652 7284
subst 37266 0 5 37267 7927
refl 36416
law 37269
subst 37265 36416 0 37268 37270
spec 102 1 3652
subst 1512 0 36416 37271 37272
mp 1813 3652 37273
intro 37274
mp 34326 37264 37275
intro 37276
dne 37277
intro 37278
intro 37279
intro 37280
gen 37281
gen 37282
gen 37283
gen 37284
gen 37285
mp 1821 36990 37286
intro 37287
spec 724 1 3652
= 142 208
imp 37290 89
all 37291
spec 213 127 3652
mp 34330 37293 3652
= 163 17
* 163 208
= 37296 235
* 161 208
* 127 208
= 37298 37299
= 161 127
imp 37300 37301
* 2070 208
= 37303 236
= 2070 5
imp 37304 37305
all 37306
spec 244 163 3652
spec 37307 17 37308
spec 37302 1 37309
* 161 1
= 37311 489
* 161 279
= 37313 1
* 618 5
* 2950 17
= 37316 1
subst 37317 161 1804 36614 3652
* 5 15039
= 1 37316
* 15039 5
* 2951 17
= 37322 1
* 127 37035
* 142 1799
= 37325 1
* 36297 142
* 1804 1
* 17 537
= 37328 37329
spec 36421 127 36422
spec 37330 142 37331
* 163 142
= 37313 21907
spec 26015 5 26016
refl 37333
law 37336
subst 37334 163 36297 37335 37337
= 1 37313
* 142 70
= 37311 37340
* 1552 1
* 279 59
= 37342 37343
all 37344
spec 86 127 3652
spec 37345 5 37346
spec 37341 142 37347
subst 37339 37333 37324 37348 37337
subst 37326 37333 37327 37338 37349
subst 37326 37327 37319 37332 37350
* 127 535
* 142 7964
= 37353 537
spec 36612 5 36613
refl 37352
law 37356
subst 37354 535 37035 37355 37357
* 2951 1
* 142 1555
= 37359 37360
spec 37345 142 37346
spec 37361 5 37362
subst 37323 37352 37324 37358 37363
subst 37323 37324 37319 37351 37364
= 37316 10309
spec 36612 127 36613
refl 37315
law 37368
subst 37366 618 15039 37367 37369
subst 37317 37321 37319 37365 37370
subst 37320 37315 37319 37371 37369
subst 37314 37327 37319 37332 37338
subst 37314 37319 37315 37372 37373
subst 37314 37315 1804 37318 37374
subst 37312 142 208 3652 37375
mp 37297 37310 37376
mp 37295 3652 37377
intro 37378
gen 37379
mp 37292 37294 37380
intro 37381
dne 37382
mp 1509 37289 37383
intro 37384
mp 726 3652 37385
intro 37386
gen 37387
mp 1766 3652 37388
intro 37389
dne 37390
intro 37391
intro 37392
gen 37393
gen 37394
gen 37395
mp 1777 37288 37396
intro 37397
* 618 1
= 37399 161
imp 37400 89
all 37401
imp 37402 89
spec 37401 1 3652
= 37315 1
* 142 163
= 37406 537
refl 36433
law 37408
subst 37407 70 5 3652 37409
* 1 1809
= 1 37406
= 37406 1
* 127 10309
* 142 36297
= 37415 1
* 1 564
* 5 618
= 37418 59
refl 37417
law 37420
subst 37419 564 1809 26017 37421
* 2609 17
* 37035 1
* 5 537
= 37424 37425
spec 85 127 36311
spec 37426 17 37427
* 489 17
* 535 127
= 37430 2609
spec 26015 1 26016
refl 37429
law 37433
subst 37431 489 2609 37432 37434
= 1 37430
spec 37345 1 37346
spec 36375 17 37437
subst 37436 37429 37414 37438 37434
subst 37416 37429 37423 37435 37439
subst 37416 37423 37417 37428 37440
subst 37416 37417 37411 37422 37441
subst 37407 70 10309 36338 37409
subst 37413 37414 37411 37442 37443
subst 37412 36433 37411 37444 37409
= 37321 1
* 17 2609
= 37324 1
* 10309 127
spec 36360 127 36361
* 70 127
= 37333 26014
refl 37451
law 37453
subst 37452 70 10309 36338 37454
= 1 37333
spec 36372 127 36378
subst 37456 37451 37447 37457 37454
subst 37448 37451 37449 37455 37458
subst 37448 37449 37411 37450 37459
= 37352 489
refl 36419
law 37462
subst 37461 489 2609 37432 37463
* 15039 1
* 127 537
= 37465 37466
spec 36376 127 36377
spec 37467 1 37468
subst 37446 36419 37447 37464 37469
subst 37446 37447 37411 37460 37470
= 37315 64
refl 1763
law 37473
subst 37472 564 1809 26017 37474
subst 37405 36418 37411 37471 37475
subst 37405 37411 36433 37445 37476
subst 37405 36433 163 37410 37477
mp 1764 37404 37478
intro 37479
mp 37403 3652 37480
intro 37481
gen 37482
mp 1511 3652 37483
intro 37484
dne 37485
intro 37486
gen 37487
gen 37488
gen 37489
mp 1771 37398 37490
intro 37491
= 537 17
imp 37493 89
all 37494
imp 37495 89
= 1555 127
imp 37497 89
all 37498
imp 37499 89
= 36374 17
spec 37498 59 3652
= 36270 1
* 7964 5
= 37504 1
= 37504 64
refl 36373
law 37507
subst 37506 535 127 3652 37508
subst 37505 489 17 3652 37509
= 1 37504
= 37154 36272
all 36323
spec 86 142 3652
spec 37513 5 37514
spec 37512 1 37515
subst 37511 36373 36374 37516 37508
subst 37503 36373 17 37510 37517
mp 37501 37502 37518
intro 37519
mp 37500 3652 37520
intro 37521
gen 37522
mp 725 3652 37523
intro 37524
dne 37525
mp 37496 3652 37526
intro 37527
gen 37528
mp 725 3652 37529
intro 37530
dne 37531
intro 37532
intro 37533
gen 37534
gen 37535
gen 37536
mp 1762 37492 37537
intro 37538
= 25 17
imp 37540 89
all 37541
imp 37542 89
= 128 127
imp 37544 89
all 37545
imp 37546 89
imp 829 1639
all 37548
imp 37549 89
imp 752 37550
imp 37551 89
imp 37552 89
imp 946 37553
imp 37554 89
imp 37555 89
all 37556
imp 37557 89
imp 37547 37558
= 25 142
imp 37560 89
all 37561
imp 37562 89
imp 37563 1751
all 37564
spec 1754 5 3652
spec 37565 5 37566
spec 37559 1 37567
spec 107 5 3652
mp 37543 37568 37569
gen 37570
gen 37571
mp 1757 37539 37572
intro 37573
= 25 305
imp 37575 89
all 37576
imp 37577 89
imp 37578 1751
all 37579
all 37580
imp 1754 37581
all 37582
= 25 0
imp 37584 89
all 37585
imp 37586 89
imp 37587 1751
all 37588
all 37589
ind 1754
imp 873 1629
all 37592
imp 37593 89
imp 92 37594
imp 37595 89
imp 37596 89
imp 752 37597
imp 37598 89
spec 1749 1 3652
imp 873 873
imp 752 37601
all 37602
imp 37603 89
imp 36807 37604
imp 37605 89
imp 37606 89
imp 1512 37607
imp 37608 89
spec 1520 5 3652
mp 37587 37610 3652
subst 508 5 0 37611 7284
spec 1637 1 3652
subst 37609 0 5 37612 37613
mp 37599 37600 37614
intro 37615
intro 37616
gen 37617
gen 37618
mp 37590 37591 37619
imp 482 11916
= 490 17
imp 37622 89
all 37623
imp 37624 89
imp 37625 89
imp 467 37626
imp 37627 89
imp 488 37628
imp 37629 89
imp 37621 37630
imp 37631 89
imp 37632 89
all 37633
spec 533 1 3652
spec 532 5 37635
imp 1742 89
all 37637
imp 37638 89
imp 1709 89
all 37640
= 25 279
imp 37642 89
all 37643
imp 37644 89
imp 37645 1751
imp 30116 1751
all 37647
spec 37648 1 3652
spec 37646 17 37649
= 7 286
imp 37651 89
all 37652
imp 37653 89
spec 736 1 3652
spec 735 127 37655
= 128 286
imp 37657 89
all 37658
imp 37659 89
imp 1053 201
imp 1722 37661
= 306 17
imp 37663 89
all 37664
imp 37665 89
imp 123 31491
imp 37666 37667
all 37668
spec 140 208 3652
spec 37669 17 37670
spec 37662 305 37671
mp 37629 3652 3652
intro 37673
intro 37674
mp 37631 3652 37675
intro 37676
dne 37677
mp 488 37678 11377
mp 467 3652 3652
intro 37680
intro 37681
mp 37627 37679 37682
intro 37683
dne 37684
mp 467 37672 37685
mp 37660 37686 3652
mp 37654 37656 37687
mp 825 37650 37688
imp 1789 1693
all 37690
imp 37691 89
imp 946 37692
imp 37693 89
imp 37694 89
imp 829 37695
imp 37696 89
imp 37697 89
all 37698
imp 37699 89
spec 37698 1 3652
= 17 127
imp 2800 37702
= 36687 142
imp 37704 89
all 37705
imp 37706 89
imp 37707 89
imp 617 37708
imp 37709 89
imp 2808 37710
imp 37711 89
imp 37703 37712
imp 37713 89
imp 1789 752
imp 946 37715
all 37716
imp 37717 89
imp 829 37718
imp 37719 89
imp 37720 89
imp 873 37721
imp 37722 89
imp 37723 37697
imp 37714 37724
= 5 142
imp 1885 37726
+ 681 17
= 37728 279
imp 37729 89
all 37730
imp 37731 89
imp 37732 89
imp 1100 37733
imp 37734 89
imp 1892 37735
imp 37736 89
imp 37727 37737
imp 37738 89
imp 37172 752
imp 873 37740
all 37741
imp 37742 89
imp 1789 37743
imp 37744 89
imp 37745 89
imp 752 37746
imp 37747 89
imp 37172 37715
all 37749
imp 37750 89
imp 829 37751
imp 37752 89
imp 37753 89
imp 1789 37754
imp 37755 89
imp 37748 37756
imp 37739 37757
all 37758
imp 2621 1717
+ 1295 17
= 37761 127
imp 37762 89
all 37763
imp 37764 89
imp 37765 89
imp 2377 37766
imp 37767 89
imp 2626 37768
imp 37769 89
imp 37760 37770
imp 37771 89
imp 37176 752
imp 873 37773
all 37774
imp 37775 89
imp 37172 37776
imp 37777 89
imp 37778 89
imp 752 37779
imp 37780 89
imp 37176 1648
all 37782
imp 37783 89
imp 873 37784
imp 37785 89
imp 37786 89
imp 37172 37787
imp 37788 89
imp 37781 37789
imp 37772 37790
all 37791
all 37792
spec 1747 127 3652
spec 37793 17 37794
spec 37759 5 37795
spec 37725 1 37796
mp 1734 37797 3652
mp 1709 37798 3652
mp 1742 37701 37799
intro 37800
mp 37700 3652 37801
intro 37802
gen 37803
mp 37641 37689 37804
intro 37805
dne 37806
mp 37639 3652 37807
intro 37808
gen 37809
mp 37634 37636 37810
intro 37811
dne 37812
mp 1751 3652 37813
intro 37814
subst 37609 0 5 37267 37613
mp 37599 37600 37816
intro 37817
mp 1751 3652 37818
intro 37819
mp 34326 37815 37820
intro 37821
dne 37822
intro 37823
gen 37824
gen 37825
intro 37826
gen 37827
mp 37583 37620 37828
mp 1755 37574 37829
intro 37830
imp 829 37715
all 37832
imp 37833 89
imp 829 37834
imp 37835 89
imp 37836 89
imp 946 37837
imp 37838 89
imp 37839 37697
imp 1789 1639
all 37841
imp 37842 89
imp 752 37843
imp 37844 89
imp 37845 89
imp 829 37846
imp 37847 89
imp 873 37715
all 37849
imp 37850 89
imp 829 37851
imp 37852 89
imp 37853 89
imp 752 37854
imp 37855 89
imp 37848 37856
all 37857
spec 1659 17 3652
spec 37858 127 37859
spec 37840 1 37860
+ 142 1555
= 1661 37862
imp 37863 89
all 37864
imp 37865 89
imp 37866 89
all 37867
imp 37868 89
+ 279 681
= 30655 37870
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
all 37875
imp 37876 89
imp 37723 37839
imp 37877 37878
+ 279 1293
= 37880 1296
imp 37881 89
all 37882
imp 37883 89
imp 37884 89
all 37885
imp 37886 89
imp 829 37740
all 37888
imp 37889 89
imp 1789 37890
imp 37891 89
imp 37892 89
imp 946 37893
imp 37894 89
imp 37895 37748
imp 37887 37896
all 37897
imp 946 37773
all 37899
imp 37900 89
imp 37172 37901
imp 37902 89
imp 37903 89
imp 873 37904
imp 37905 89
imp 37906 37781
imp 30072 37907
all 37908
all 37909
spec 1714 127 3652
spec 37910 5 37911
spec 37898 17 37912
spec 37879 1 37913
imp 2800 483
= 30356 142
imp 37916 89
all 37917
imp 37918 89
imp 37919 89
imp 627 37920
imp 37921 89
imp 2808 37922
imp 37923 89
imp 37915 37924
imp 37925 89
= 30230 37870
imp 37927 89
all 37928
imp 37929 89
imp 37930 89
all 37931
imp 37932 89
imp 37926 37933
imp 507 16389
= 518 279
imp 37936 89
all 37937
imp 37938 89
imp 37939 89
imp 517 37940
imp 37941 89
imp 513 37942
imp 37943 89
imp 37935 37944
imp 37945 89
+ 307 489
= 659 37947
imp 37948 89
all 37949
imp 37950 89
imp 37951 89
all 37952
imp 37953 89
imp 37946 37954
all 37955
spec 670 17 3652
spec 37956 127 37957
spec 37934 5 37958
mp 1734 37959 3652
mp 37869 37914 37960
mp 1709 37961 3652
mp 1701 37861 37962
intro 37963
intro 37964
gen 37965
gen 37966
gen 37967
gen 37968
mp 1748 37831 37969
intro 37970
+ 127 69
+ 0 70
= 37972 37973
imp 37974 89
all 37975
imp 37976 89
imp 37977 89
all 37978
imp 37979 89
spec 1549 1 3652
spec 1548 5 37981
+ 142 69
= 37983 37973
imp 37984 89
all 37985
imp 37986 89
imp 37987 89
all 37988
imp 37989 89
+ 142 70
= 37972 37991
imp 37992 89
all 37993
imp 37994 89
imp 37995 89
all 37996
imp 37997 89
+ 142 163
+ 279 489
= 37999 38000
imp 38001 89
all 38002
imp 38003 89
imp 38004 89
all 38005
imp 38006 89
+ 279 163
= 38008 2087
imp 38009 89
all 38010
imp 38011 89
imp 38012 89
all 38013
imp 38014 89
= 37999 2087
imp 38016 89
all 38017
imp 38018 89
imp 38019 89
all 38020
imp 38021 89
imp 38015 38022
imp 38007 38023
+ 279 535
= 38025 547
imp 38026 89
all 38027
imp 38028 89
imp 38029 89
all 38030
imp 38031 89
= 38025 538
imp 38033 89
all 38034
imp 38035 89
imp 38036 89
all 38037
imp 38038 89
imp 545 38039
imp 38032 38040
all 38041
spec 1681 1 3652
spec 1680 5 38043
spec 38042 17 38044
spec 38024 0 38045
+ 127 70
= 37983 38047
imp 38048 89
all 38049
imp 38050 89
imp 38051 89
all 38052
imp 38053 89
= 659 38000
imp 38055 89
all 38056
imp 38057 89
imp 38058 89
all 38059
imp 38060 89
imp 38015 38061
spec 557 1 3652
spec 556 17 38063
spec 38062 5 38064
= 70 279
imp 38066 89
all 38067
imp 38068 89
= 2053 691
imp 38070 89
all 38071
imp 38072 89
imp 38073 89
all 38074
imp 38075 89
imp 38076 38015
imp 38069 38077
= 489 307
imp 38079 89
all 38080
imp 38081 89
imp 29993 545
imp 38082 38083
all 38084
spec 1691 1 3652
spec 1690 127 38086
spec 38085 17 38087
spec 38078 5 38088
mp 1698 3652 3652
intro 38090
intro 38091
mp 1700 3652 38092
intro 38093
dne 38094
mp 946 3652 3652
intro 38096
intro 38097
mp 1697 38095 38098
intro 38099
dne 38100
mp 946 38089 38101
mp 1572 38102 3652
mp 38054 38065 38103
mp 37998 38046 38104
spec 1584 1 3652
spec 1583 17 38106
mp 873 3652 3652
intro 38108
intro 38109
mp 1700 3652 38110
intro 38111
dne 38112
mp 873 38107 38113
mp 37990 38105 38114
mp 37980 37982 38115
mp 752 3652 38116
mp 946 3652 38101
imp 1789 873
imp 829 38119
all 38120
imp 38121 89
imp 38069 38122
imp 38123 89
imp 38124 89
imp 36943 38125
mp 38124 3652 3652
intro 38127
intro 38128
mp 38126 3652 38129
intro 38130
dne 38131
mp 38121 3652 3652
intro 38133
intro 38134
mp 38123 38132 38135
intro 38136
dne 38137
spec 38120 1 38138
+ 279 69
= 38140 37973
imp 38141 89
all 38142
imp 38143 89
imp 38144 89
all 38145
imp 38146 89
spec 1548 127 37981
= 38140 37991
imp 38149 89
all 38150
imp 38151 89
imp 38152 89
all 38153
imp 38154 89
+ 307 163
= 38156 38000
imp 38157 89
all 38158
imp 38159 89
imp 38160 89
all 38161
imp 38162 89
= 38156 2087
imp 38164 89
all 38165
imp 38166 89
imp 38167 89
all 38168
imp 38169 89
imp 38015 38170
imp 38163 38171
+ 314 535
= 38173 547
imp 38174 89
all 38175
imp 38176 89
imp 38177 89
all 38178
imp 38179 89
= 38173 538
imp 38181 89
all 38182
imp 38183 89
imp 38184 89
all 38185
imp 38186 89
imp 545 38187
imp 38180 38188
all 38189
spec 1680 127 38043
spec 38190 17 38191
spec 38172 0 38192
+ 279 70
= 37983 38194
imp 38195 89
all 38196
imp 38197 89
imp 38198 89
all 38199
imp 38200 89
spec 38062 127 38064
= 70 307
imp 38203 89
all 38204
imp 38205 89
= 37880 1305
imp 38207 89
all 38208
imp 38209 89
imp 38210 89
all 38211
imp 38212 89
imp 38213 38015
imp 38206 38214
= 489 314
imp 38216 89
all 38217
imp 38218 89
imp 24161 545
imp 38219 38220
all 38221
spec 1690 142 38086
spec 38222 17 38223
spec 38215 127 38224
mp 829 38225 3652
= 30532 1305
imp 38227 89
all 38228
imp 38229 89
imp 38230 89
all 38231
imp 38232 89
+ 307 1295
= 24305 38234
imp 38235 89
all 38236
imp 38237 89
imp 38238 89
all 38239
imp 38240 89
imp 38233 38241
spec 24322 127 24323
spec 38242 17 38243
mp 2061 38244 3652
mp 37877 38226 38245
mp 38201 38202 38246
mp 38155 38193 38247
mp 873 38107 3652
mp 37990 38248 38249
mp 38147 38148 38250
mp 946 38139 38251
mp 829 38252 3652
intro 38253
intro 38254
gen 38255
mp 1703 38118 38256
intro 38257
mp 1706 38117 38258
intro 38259
intro 38260
intro 38261
gen 38262
gen 38263
gen 38264
gen 38265
mp 1715 37971 38266
intro 38267
= 30655 682
imp 38269 89
all 38270
imp 38271 89
imp 38272 89
all 38273
imp 38274 89
= 37880 2233
imp 38276 89
all 38277
imp 38278 89
imp 38279 89
all 38280
imp 38281 89
+ 307 2388
= 38283 2391
imp 38284 89
all 38285
imp 38286 89
imp 38287 89
all 38288
imp 38289 89
* 314 564
+ 279 38291
= 38292 2233
imp 38293 89
all 38294
imp 38295 89
spec 38288 69 3652
* 307 69
+ 142 38298
+ 127 36482
= 38299 38300
spec 38294 70 3652
= 38292 1
* 30641 5
+ 142 38304
* 14481 17
+ 279 38306
= 38307 1
+ 127 36481
* 14481 5
+ 142 38310
= 38311 1
* 1 30752
+ 38313 127
* 314 163
+ 142 38315
= 1 38316
= 38316 1
+ 127 38313
spec 26110 38313 26111
= 38316 143
= 38315 1
* 307 10309
* 314 36297
= 38324 1
* 1 30641
* 5 14481
= 38327 59
= 1295 21452
spec 66 307 3652
spec 38329 17 38330
refl 38326
law 38332
subst 38328 30641 30752 38331 38333
* 9282 17
* 2516 1
* 5 1295
= 38336 38337
spec 85 307 36311
spec 38338 17 38339
* 681 17
* 1293 127
= 38342 2609
spec 38329 1 38330
refl 38341
law 38345
subst 38343 681 9282 38344 38346
= 1 38342
* 2388 1
* 288 59
= 38349 38350
all 38351
spec 86 307 3652
spec 38352 1 38353
spec 36326 17 38354
subst 38348 38341 38323 38355 38346
subst 38325 38341 38335 38347 38356
subst 38325 38335 38326 38340 38357
subst 38325 38326 38313 38334 38358
= 38315 1295
refl 36482
law 38361
subst 38360 70 10309 36338 38362
subst 38322 38323 38313 38359 38363
refl 38300
law 38365
subst 38321 36482 38313 38364 38366
subst 38318 38319 38314 38320 38367
subst 38317 38300 38314 38368 38366
= 38311 143
= 38310 1
* 30767 5
= 38372 1
* 17 9282
* 127 2516
= 38375 1
* 10309 307
spec 36360 307 36361
* 70 307
* 163 314
= 38380 21452
refl 38379
law 38382
subst 38381 70 10309 36338 38383
= 1 38380
spec 36372 307 36378
subst 38385 38379 38374 38386 38383
subst 38376 38379 38377 38384 38387
subst 38376 38377 38313 38378 38388
* 127 1293
= 38390 489
refl 36470
law 38392
subst 38391 681 9282 38344 38393
* 127 1295
= 36630 38395
spec 36376 307 36377
spec 38396 1 38397
subst 38373 36470 38374 38394 38398
subst 38373 38374 38313 38389 38399
= 38310 64
refl 36481
law 38402
subst 38401 30641 30752 38331 38403
subst 38371 36469 38313 38400 38404
refl 38309
law 38406
subst 38370 36481 38313 38405 38407
subst 38312 38319 38314 38320 38408
subst 38312 38314 38300 38369 38409
+ 142 64
= 30655 38411
= 1 14481
refl 30641
law 38414
subst 38413 30641 279 3652 38415
subst 38412 279 30641 38416 30734
subst 30731 38309 38300 38410 38417
subst 30777 1565 38300 38418 3652
+ 279 10309
= 38307 38420
refl 38305
law 38422
subst 38421 30641 279 3652 38423
subst 38308 1564 38300 38419 38424
* 5 30752
+ 38426 142
= 1 38307
+ 142 38426
spec 9907 38426 9908
= 38307 9905
= 38306 1
* 30752 5
* 30767 17
= 38434 1
* 17 2474
* 127 30720
= 38437 1
* 36416 307
spec 36420 307 36423
* 69 307
* 564 314
= 38442 21452
refl 38441
law 38444
subst 38443 69 36416 36428 38445
= 1 38442
spec 36434 307 36435
subst 38447 38441 38436 38448 38445
subst 38438 38441 38439 38446 38449
subst 38438 38439 38426 38440 38450
* 17 679
* 127 16267
= 38453 489
spec 38329 5 38330
refl 38452
law 38456
subst 38454 679 2474 38455 38457
spec 38396 5 38397
subst 38435 38452 38436 38458 38459
subst 38435 38436 38426 38451 38460
= 38306 10309
refl 38304
law 38463
subst 38462 30641 30752 38331 38464
subst 38432 38433 38426 38461 38465
subst 38431 38304 38426 38466 38423
subst 38308 38429 38427 38430 38467
subst 38428 38305 38427 38468 38423
= 38292 9905
= 38291 1
* 307 36416
* 314 1809
= 38473 1
* 5 30641
* 17 14481
= 38476 70
refl 38475
law 38478
subst 38477 30641 30752 38331 38479
* 2474 17
* 17 1295
= 36580 38482
spec 36421 307 36422
spec 38483 17 38484
* 679 17
* 16267 127
= 38487 2609
refl 38486
law 38489
subst 38488 679 2474 38455 38490
= 1 38487
* 16267 1
* 314 70
= 38493 38494
spec 38352 5 38353
spec 38495 17 38496
subst 38492 38486 38472 38497 38490
subst 38474 38486 38481 38491 38498
subst 38474 38481 38475 38485 38499
subst 38474 38475 38426 38480 38500
= 38291 1295
refl 38298
law 38503
subst 38502 69 36416 36428 38504
subst 38471 38472 38426 38501 38505
refl 38299
law 38507
subst 38470 38298 38426 38506 38508
subst 38303 38429 38427 38430 38509
subst 38303 38427 38305 38469 38510
subst 38303 38305 38300 38425 38511
mp 38301 38302 38512
intro 38513
mp 38296 38297 38514
intro 38515
mp 38290 3652 38516
intro 38517
gen 38518
mp 1568 3652 38519
intro 38520
dne 38521
mp 38282 3652 38522
intro 38523
gen 38524
mp 1571 3652 38525
intro 38526
dne 38527
mp 38275 3652 38528
intro 38529
gen 38530
mp 1685 3652 38531
intro 38532
dne 38533
intro 38534
intro 38535
gen 38536
gen 38537
gen 38538
gen 38539
mp 1692 38268 38540
intro 38541
= 2053 682
imp 38543 89
all 38544
imp 38545 89
imp 38546 89
all 38547
imp 38548 89
= 30532 2233
imp 38550 89
all 38551
imp 38552 89
imp 38553 89
all 38554
imp 38555 89
= 30551 2391
imp 38557 89
all 38558
imp 38559 89
imp 38560 89
all 38561
imp 38562 89
+ 288 3581
= 38564 32954
imp 38565 89
all 38566
imp 38567 89
imp 38568 89
all 38569
imp 38570 89
* 288 148
+ 314 38572
= 38573 2391
imp 38574 89
all 38575
imp 38576 89
spec 38569 150 3652
* 314 150
+ 307 38579
* 314 25
+ 142 38581
= 38580 38582
spec 38575 25 3652
= 38573 1
+ 307 14481
+ 38586 1293
+ 314 3311
+ 38588 16278
= 38589 1
+ 279 16267
+ 38591 1293
* 288 127
+ 307 38593
+ 38594 16278
= 38595 1
+ 37880 16267
+ 307 16278
+ 38598 38593
= 38599 1
+ 2233 16267
+ 12399 38593
= 38602 1
+ 30720 142
+ 21452 38604
* 288 150
+ 279 38606
= 1 38607
= 38607 1
+ 21452 30720
+ 142 38610
* 127 288
+ 2563 38612
+ 279 38613
= 38614 1
+ 142 30720
+ 21452 38616
+ 279 38612
+ 2563 38618
+ 2563 1
= 38619 38620
spec 9907 30720 9908
refl 38617
law 38623
subst 38621 38616 38604 38622 38624
+ 279 38620
+ 2563 9905
= 38626 38627
+ 307 8
+ 5 9268
= 38629 38630
all 38631
spec 34 142 3652
spec 38632 21452 38633
spec 38628 30720 38634
subst 38615 38617 38605 38625 38635
= 38607 9905
= 38606 1
* 314 42
* 288 1613
= 38640 1
+ 1295 16267
+ 2388 38593
= 38643 1
+ 21452 16267
+ 2563 38593
= 38646 38620
= 2390 6755
spec 66 314 3652
spec 38648 17 38649
refl 38645
law 38651
subst 38647 16267 30720 38650 38652
+ 1 38593
= 38643 38654
spec 38648 1 38649
refl 38642
law 38657
subst 38655 1295 21452 38656 38658
subst 38644 38645 38610 38653 38659
* 295 8
+ 3581 1937
= 38661 38662
all 38663
spec 74 314 3652
spec 38664 1 38665
spec 7484 17 38666
subst 38641 38642 38610 38660 38667
= 38606 2390
spec 30191 1 30192
refl 38581
law 38671
subst 38669 25 42 38670 38672
subst 38638 38639 38610 38668 38673
refl 38582
law 38675
subst 38637 38581 38610 38674 38676
subst 38609 38611 38605 38636 38677
subst 38608 38582 38605 38678 38676
+ 21452 142
+ 38680 30720
+ 2563 279
+ 38682 38612
= 38683 1
+ 38682 1
= 38685 38627
* 17 295
+ 38687 5
+ 38688 1
+ 38687 8
= 38689 38690
all 38691
spec 23 21452 3652
spec 38692 142 38693
spec 38686 30720 38694
subst 38684 38617 38605 38625 38695
+ 38680 16267
+ 38682 38593
= 38698 38685
refl 38697
law 38700
subst 38699 16267 30720 38650 38701
= 38602 38654
= 12399 1
+ 142 21452
spec 9907 21452 9908
= 12399 9905
refl 2233
law 38708
subst 38707 1295 21452 38656 38709
subst 38704 38705 38680 38706 38710
refl 38601
law 38712
subst 38703 2233 38680 38711 38713
subst 38603 38697 38681 38702 38714
subst 38603 38681 38605 38696 38715
subst 38603 38605 38582 38679 38716
= 38599 38654
refl 38597
law 38719
subst 38718 37880 2233 3652 38720
subst 38600 38601 38582 38717 38721
+ 30720 279
+ 2516 38723
= 1 38599
+ 2516 279
+ 38726 30720
* 17 288
+ 38728 307
+ 38729 38612
= 38730 1
+ 279 30720
+ 2516 38732
+ 307 38612
+ 38728 38734
+ 38728 1
= 38735 38736
spec 14034 30720 14035
refl 38733
law 38739
subst 38737 38732 38723 38738 38740
+ 38729 1
+ 38728 9268
= 38742 38743
* 127 295
+ 38745 5
+ 38746 1
+ 38745 8
= 38747 38748
all 38749
spec 23 2516 3652
spec 38750 279 38751
spec 38744 30720 38752
subst 38731 38733 38724 38741 38753
+ 38726 16267
+ 38729 38593
= 38756 38742
refl 38755
law 38758
subst 38757 16267 30720 38650 38759
= 38598 1
+ 279 2516
spec 14034 2516 14035
= 38598 9268
spec 38648 5 38649
refl 37880
law 38766
subst 38764 1293 2516 38765 38767
subst 38761 38762 38726 38763 38768
subst 38718 37880 38726 38769 38720
subst 38600 38755 38727 38760 38770
subst 38600 38727 38724 38754 38771
subst 38725 38597 38724 38772 38720
+ 38723 2516
+ 38612 307
+ 38775 38728
= 38776 1
+ 30720 38726
+ 38612 38736
+ 38612 1
+ 38728 38780
= 38779 38781
* 142 295
+ 38783 8
+ 38783 1
+ 5 38785
= 38784 38786
all 38787
spec 34 30720 3652
spec 38788 2516 38789
spec 38782 279 38790
+ 30720 38762
+ 307 38728
+ 38612 38793
= 38794 38780
refl 38792
law 38796
subst 38795 38762 38726 38763 38797
+ 38775 1
+ 38612 9268
= 38799 38800
+ 38783 5
+ 38802 1
= 38803 38784
all 38804
spec 23 30720 3652
spec 38805 279 38806
spec 38801 2516 38807
subst 38777 38792 38778 38798 38808
subst 38777 38778 38724 38791 38809
+ 38723 1293
+ 38775 16278
= 38812 38799
refl 38811
law 38814
subst 38813 1293 2516 38765 38815
+ 1 16278
= 38595 38817
= 38594 1
= 38594 9268
refl 38591
law 38821
subst 38820 16267 30720 38650 38822
subst 38819 38732 38723 38738 38823
refl 38592
law 38825
subst 38818 38591 38723 38824 38826
subst 38596 38811 38774 38816 38827
subst 38596 38774 38724 38810 38828
subst 38596 38724 38597 38773 38829
subst 38596 38597 38582 38722 38830
= 38589 38817
refl 38587
law 38833
subst 38832 38586 38591 3652 38834
subst 38590 38592 38582 38831 38835
+ 30767 307
+ 2516 38837
= 1 38589
+ 38837 2516
+ 21735 314
+ 38841 38728
= 38842 1
+ 2516 307
+ 30767 38844
+ 21735 38736
+ 21735 1
+ 38728 38847
= 38846 38848
+ 21736 8
+ 5 21756
= 38850 38851
all 38852
spec 34 30767 3652
spec 38853 2516 38854
spec 38849 307 38855
+ 307 2516
+ 30767 38857
+ 314 38728
+ 21735 38859
= 38860 38847
spec 7637 2516 7638
refl 38858
law 38863
subst 38861 38857 38844 38862 38864
+ 38841 1
+ 21735 7635
= 38866 38867
+ 21736 5
+ 38869 1
= 38870 38850
all 38871
spec 23 30767 3652
spec 38872 307 38873
spec 38868 2516 38874
subst 38843 38858 38845 38865 38875
subst 38843 38845 38838 38856 38876
+ 38837 1293
+ 38841 16278
= 38879 38866
refl 38878
law 38881
subst 38880 1293 2516 38765 38882
= 38588 1
+ 307 30767
spec 7637 30767 7638
= 38588 7635
spec 38648 127 38649
refl 38586
law 38889
subst 38887 14481 30767 38888 38890
subst 38884 38885 38837 38886 38891
subst 38832 38586 38837 38892 38834
subst 38590 38878 38840 38883 38893
subst 38590 38840 38838 38877 38894
subst 38839 38587 38838 38895 38834
+ 2516 30767
+ 307 38897
+ 38728 21735
+ 314 38899
= 38900 1
+ 2516 38885
+ 314 21735
+ 38728 38903
= 38904 38736
refl 38902
law 38906
subst 38905 38885 38837 38886 38907
+ 314 38736
+ 38728 7635
= 38909 38910
spec 14108 2516 14109
spec 38911 30767 38912
subst 38901 38902 38838 38908 38913
= 38573 7635
= 38572 1
* 314 1613
* 288 1551
= 38918 1
+ 1293 14481
+ 16278 3311
= 38921 1
+ 2516 14481
+ 38728 3311
= 38924 38736
refl 38923
law 38926
subst 38925 14481 30767 38888 38927
+ 1 3311
= 38921 38929
refl 38920
law 38931
subst 38930 1293 2516 38765 38932
subst 38922 38923 38897 38928 38933
* 288 25
+ 16278 2390
= 38935 38936
spec 38664 5 38665
spec 38937 127 38938
subst 38919 38920 38897 38934 38939
= 38572 2390
spec 26110 5 26111
refl 38579
law 38943
subst 38941 150 1613 38942 38944
subst 38916 38917 38897 38940 38945
refl 38580
law 38947
subst 38915 38579 38897 38946 38948
subst 38585 38898 38838 38914 38949
subst 38585 38838 38587 38896 38950
subst 38585 38587 38582 38836 38951
mp 38583 38584 38952
intro 38953
mp 38577 38578 38954
intro 38955
mp 38571 3652 38956
intro 38957
gen 38958
mp 38278 3652 38959
intro 38960
dne 38961
mp 38563 3652 38962
intro 38963
gen 38964
mp 38281 3652 38965
intro 38966
dne 38967
mp 38556 3652 38968
intro 38969
gen 38970
mp 1568 3652 38971
intro 38972
dne 38973
mp 38549 3652 38974
intro 38975
gen 38976
mp 1571 3652 38977
intro 38978
dne 38979
intro 38980
intro 38981
gen 38982
gen 38983
gen 38984
gen 38985
mp 1682 38542 38986
intro 38987
mp 1644 3652 3652
intro 38989
intro 38990
mp 1646 3652 38991
intro 38992
dne 38993
mp 752 3652 3652
intro 38995
intro 38996
mp 1643 38994 38997
intro 38998
dne 38999
mp 752 3652 39000
mp 1646 3652 38110
intro 39002
dne 39003
mp 873 3652 39004
imp 946 873
imp 829 39006
= 70 127
imp 39008 89
all 39009
imp 39010 89
all 39007
imp 39012 89
imp 39011 39013
imp 39014 89
imp 39015 89
imp 36943 39016
mp 39015 3652 3652
intro 39018
intro 39019
mp 39017 3652 39020
intro 39021
dne 39022
mp 39012 3652 3652
intro 39024
intro 39025
mp 39014 39023 39026
intro 39027
dne 39028
spec 39007 1 39029
mp 946 39030 3652
mp 873 39031 3652
intro 39032
intro 39033
gen 39034
mp 1650 39005 39035
intro 39036
mp 1653 39001 39037
intro 39038
intro 39039
gen 39040
gen 39041
gen 39042
mp 1660 38988 39043
intro 39044
mp 102 3652 37272
spec 92 1 3652
mp 92 3652 39047
intro 3652
intro 39049
gen 39050
mp 1631 39048 39051
intro 39052
mp 1634 39046 39053
intro 39054
gen 39055
mp 1638 39045 39056
intro 39057
imp 748 634
imp 136 39059
spec 229 5 3652
spec 39060 1 39061
+ 5 142
= 306 39063
imp 39064 89
all 39065
imp 39066 89
imp 39067 136
imp 1676 39068
+ 5 279
= 184 39070
imp 39071 89
all 39072
imp 39073 89
imp 39074 123
imp 2069 39075
all 39076
spec 1621 17 3652
spec 39077 5 39078
spec 39069 1 39079
mp 545 39080 3652
= 128 1613
imp 39082 89
all 39083
imp 39084 89
= 306 142
imp 39086 89
all 39087
imp 39088 89
imp 1053 31491
imp 39089 39090
spec 31504 17 31505
spec 39091 42 39092
mp 1155 39093 3652
= 25 42
spec 39083 1 3652
mp 39095 39096 38670
intro 39097
mp 39085 39094 39098
mp 1617 39081 39099
mp 123 39062 39100
= 7 1554
imp 39102 89
all 39103
imp 39104 89
= 184 39063
imp 39106 89
all 39107
imp 39108 89
imp 39109 123
imp 1669 39110
spec 39077 1 39078
spec 39111 5 39112
= 23475 37862
imp 39114 89
all 39115
imp 39116 89
imp 39117 89
all 39118
imp 39119 89
imp 1676 39120
= 30230 682
imp 39122 89
all 39123
imp 39124 89
imp 39125 89
all 39126
imp 39127 89
imp 2069 39128
all 39129
spec 557 17 3652
spec 39130 5 39131
spec 39121 1 39132
mp 545 39133 3652
mp 554 39113 39134
= 128 1554
imp 39136 89
all 39137
imp 39138 89
+ 5 17
spec 37662 39140 37671
mp 467 39141 3652
= 18 39140
spec 39137 5 3652
spec 30191 5 30192
mp 39143 39144 39145
intro 39146
mp 39139 39142 39147
mp 39105 39135 39148
mp 219 39101 39149
intro 39150
intro 39151
intro 39152
gen 39153
gen 39154
gen 39155
mp 1628 39058 39156
intro 39157
= 184 17
imp 39159 89
all 39160
imp 39161 89
spec 196 5 3652
+ 1613 1
= 39164 17
imp 39165 89
all 39166
imp 39167 89
= 306 1551
imp 39169 89
all 39170
imp 39171 89
+ 1551 1
= 39173 5
imp 39174 89
all 39175
imp 39176 89
imp 39177 31491
imp 39172 39178
spec 31504 42 31505
spec 39179 5 39180
mp 1617 39181 3652
imp 201 39177
imp 1669 39183
+ 30612 1
= 39185 5
imp 39186 89
all 39187
imp 39188 89
imp 201 39189
imp 2069 39190
all 39191
spec 1611 17 3652
spec 39192 1 39193
spec 39184 5 39194
mp 554 39195 39134
imp 756 467
spec 593 5 3652
spec 39197 1 39198
mp 215 39199 3652
mp 517 39196 39200
mp 39168 39182 39201
mp 39162 39163 39202
intro 39203
dne 39204
intro 39205
intro 39206
gen 39207
gen 39208
gen 39209
mp 1622 39158 39210
intro 39211
= 25 183
imp 39213 89
all 39214
imp 39215 89
= 128 305
imp 39217 89
all 39218
imp 39219 89
imp 31491 136
imp 39220 39221
= 143 17
imp 39223 89
all 39224
imp 39225 89
imp 123 1053
imp 39226 39227
all 39228
spec 140 5 3652
spec 39229 6 39230
spec 39222 1 39231
spec 117 5 3652
mp 39216 39232 39233
mp 201 39234 3652
= 30681 17
imp 39236 89
all 39237
imp 39238 89
= 174 17
imp 39240 89
all 39241
imp 39242 89
= 30681 150
imp 39244 89
all 39245
imp 39246 89
+ 142 279
+ 39248 1
= 39249 148
imp 39250 89
all 39251
imp 39252 89
= 149 5
imp 39254 89
all 39255
imp 39256 89
= 39249 5
imp 39258 89
all 39259
imp 39260 89
imp 39257 39261
imp 39253 39262
+ 279 307
+ 39264 1
= 39265 17
imp 39266 89
all 39267
imp 39268 89
= 39265 5
imp 39270 89
all 39271
imp 39272 89
imp 123 39273
imp 39269 39274
all 39275
spec 140 1554 3652
spec 39276 25 39277
spec 39263 5 39278
= 143 142
imp 39280 89
all 39281
imp 39282 89
= 9905 5
imp 39284 89
all 39285
imp 39286 89
= 39249 26071
imp 39288 89
all 39289
imp 39290 89
imp 39287 39291
imp 39283 39292
= 9905 279
imp 39294 89
all 39295
imp 39296 89
+ 30541 1
= 39298 928
imp 39299 89
all 39300
imp 39301 89
imp 123 39302
imp 39297 39303
all 39304
= 9268 127
imp 39306 89
all 39307
imp 39308 89
+ 23327 1
= 39310 150
imp 39311 89
all 39312
imp 39313 89
imp 123 39314
imp 39309 39315
all 39316
all 39317
spec 159 17 3652
spec 39318 17 39319
spec 39305 127 39320
spec 39293 1 39321
spec 107 17 3652
mp 37547 39322 39323
imp 207 39287
imp 37098 39325
spec 1515 127 3652
spec 39326 1 39327
+ 148 1555
= 1564 39329
imp 39330 89
all 39331
imp 39332 89
imp 39333 89
all 39334
imp 39335 89
imp 39336 37088
imp 37088 39336
imp 39338 89
imp 39337 39339
+ 30541 681
= 2053 39341
imp 39342 89
all 39343
imp 39344 89
imp 39345 89
all 39346
imp 39347 89
imp 39348 37098
imp 37098 39348
imp 39350 89
imp 39349 39351
imp 39352 89
+ 1586 1295
= 29986 39354
imp 39355 89
all 39356
imp 39357 89
imp 39358 89
all 39359
imp 39360 89
= 681 5
imp 39362 89
all 39363
imp 39364 89
imp 39361 39365
imp 39365 39361
imp 39367 89
imp 39366 39368
imp 39369 89
all 39370
spec 1601 127 3652
spec 39371 17 39372
spec 39353 1 39373
mp 39337 3652 3652
intro 39375
intro 39376
mp 39340 39374 39377
intro 39378
dne 39379
= 1 150
refl 25
law 39382
subst 39381 25 5 3652 39383
subst 38076 5 25 39384 3652
mp 39336 39380 39385
mp 37088 39328 39386
mp 207 39387 3652
mp 1053 39324 39388
mp 39247 39279 39389
= 150 1
imp 39391 39257
spec 125 25 3652
spec 39392 5 39393
mp 120 39394 3652
mp 39243 39390 39395
intro 39396
imp 31501 33800
spec 204 17 3652
spec 39398 5 39399
mp 37666 39400 3652
+ 17 0
+ 127 0
= 39403 1
= 39403 128
subst 11916 1 0 3652 4924
refl 39402
law 39407
subst 39405 0 1 39406 39408
subst 39404 25 5 3652 39409
= 1 39403
add0 17
law 39412
subst 39411 39402 17 39413 39408
subst 32316 39402 5 39410 39414
mp 37 39401 39415
intro 39416
mp 207 39397 39417
mp 39239 3652 39418
intro 39419
gen 39420
mp 122 39235 39421
intro 39422
dne 39423
intro 39424
intro 39425
gen 39426
gen 39427
gen 39428
mp 1612 39212 39429
intro 39430
+ 0 537
= 546 39432
imp 39433 89
all 39434
imp 39435 89
imp 39436 89
all 39437
imp 39438 89
+ 0 1555
= 23475 39440
imp 39441 89
all 39442
imp 39443 89
imp 39444 89
all 39445
imp 39446 89
imp 39447 37088
spec 1549 17 3652
spec 39448 1 39449
+ 1586 535
+ 39403 537
= 39451 39452
imp 39453 89
all 39454
imp 39455 89
imp 39456 89
all 39457
imp 39458 89
+ 1554 1552
+ 39402 1555
= 39460 39461
imp 39462 89
all 39463
imp 39464 89
imp 39465 89
all 39466
imp 39467 89
= 1661 39440
imp 39469 89
all 39470
imp 39471 89
imp 39472 89
all 39473
imp 39474 89
imp 39468 39475
+ 1551 679
+ 1554 681
= 39477 39478
imp 39479 89
all 39480
imp 39481 89
imp 39482 89
all 39483
imp 39484 89
imp 39485 38275
all 39486
imp 30603 30594
all 39488
all 39489
spec 1576 17 3652
spec 39490 1 39491
spec 39487 0 39492
spec 39476 5 39493
+ 26106 1552
= 39495 1662
imp 39496 89
all 39497
imp 39498 89
imp 39499 89
all 39500
imp 39501 89
= 1 39402
refl 23443
law 39504
subst 39503 23443 5 23445 39505
refl 8
law 39507
spec 39121 8 39132
mp 1594 39509 3652
subst 39120 8 8 39508 39510
subst 39502 5 23443 39506 39511
mp 39459 39494 39512
mp 39439 39450 39513
intro 39514
mp 1595 3652 39515
= 39451 547
imp 39517 89
all 39518
imp 39519 89
imp 39520 89
all 39521
imp 39522 89
+ 26106 1555
= 23475 39524
imp 39525 89
all 39526
imp 39527 89
imp 39528 89
all 39529
imp 39530 89
imp 39502 39531
spec 39130 8 39131
spec 39532 5 39533
+ 9913 1555
= 23475 39535
imp 39536 89
all 39537
imp 39538 89
imp 39539 89
all 39540
imp 39541 89
imp 39475 39468
imp 38275 39485
all 39544
all 30604
all 39546
spec 1581 17 3652
spec 39547 1 39548
spec 39545 0 39549
spec 39543 5 39550
imp 37088 39447
spec 1584 17 3652
spec 39552 1 39553
mp 1529 39554 3652
mp 39439 39551 39555
subst 39542 8 8 39508 39556
subst 39502 23443 5 23445 39557
mp 39523 39534 39558
intro 39559
mp 1596 39516 39560
intro 39561
gen 39562
gen 39563
gen 39564
mp 1602 39431 39565
intro 39566
= 536 39432
imp 39568 89
all 39569
imp 39570 89
imp 39571 89
all 39572
imp 39573 89
+ 17 3026
= 39575 1540
imp 39576 89
all 39577
imp 39578 89
spec 39572 0 3652
= 36074 37973
spec 39577 1 3652
= 39575 1
= 163 1
+ 0 163
= 1 39585
= 39585 1
+ 0 10309
spec 3 10309 3652
= 39585 2
refl 37973
law 39591
subst 39590 70 10309 36338 39592
subst 39587 39588 10309 39589 39593
subst 39586 37973 10309 39594 39592
subst 39584 10309 37973 39595 36338
subst 36929 70 5 3652 36931
subst 634 70 37973 39596 39597
= 39575 25
refl 36074
law 39600
subst 39599 3015 0 7921 39601
subst 39583 23443 5 23445 39602
subst 39583 5 37973 39598 39603
mp 39581 39582 39604
intro 39605
mp 39579 39580 39606
intro 39607
mp 39574 3652 39608
intro 39609
gen 39610
mp 1511 3652 39611
intro 39612
dne 39613
intro 39614
gen 39615
gen 39616
mp 1585 39567 39617
intro 39618
+ 30790 679
+ 25912 681
= 39620 39621
imp 39622 89
all 39623
imp 39624 89
imp 39625 89
all 39626
imp 39627 89
+ 142 307
+ 39629 1293
+ 39248 1295
= 39630 39631
imp 39632 89
all 39633
imp 39634 89
imp 39635 89
all 39636
imp 39637 89
= 30813 39621
imp 39639 89
all 39640
imp 39641 89
spec 39636 5 3652
spec 39640 1 3652
= 30813 1
+ 17 1564
+ 127 30651
= 39647 1
+ 17 1565
+ 127 30655
= 39650 1
= 1 30691
= 30691 1
subst 39653 30661 30658 30690 30698
subst 39652 1556 30658 39654 30697
= 39650 128
refl 39649
law 39657
subst 39656 1565 30664 30736 39658
subst 39651 30665 30658 30671 39659
subst 39651 30658 1556 39655 39660
= 39647 128
refl 39646
law 39663
subst 39662 1564 1565 3652 39664
subst 39648 39649 1556 39661 39665
= 1 39647
subst 39662 1564 30750 30785 39664
subst 39648 30793 30748 30798 39668
subst 39667 39646 30748 39669 39664
subst 39645 30789 30748 30812 30817
subst 39645 30748 39646 39670 39671
subst 39645 39646 1556 39666 39672
mp 1557 39644 39673
intro 39674
mp 39642 39643 39675
intro 39676
mp 39638 3652 39677
intro 39678
gen 39679
mp 1568 3652 39680
intro 39681
dne 39682
mp 39628 3652 39683
intro 39684
gen 39685
mp 1571 3652 39686
intro 39687
dne 39688
intro 39689
gen 39690
gen 39691
gen 39692
gen 39693
mp 1582 39619 39694
intro 39695
= 30651 2054
imp 39697 89
all 39698
imp 39699 89
spec 30537 5 3652
spec 39698 1 3652
= 39646 39649
+ 1 30651
+ 1 30655
= 39704 39705
= 30651 30655
imp 39706 39707
+ 1 38586
= 39709 13
= 38586 5
imp 39710 39711
all 39712
spec 46 1564 3652
spec 39713 1565 39714
spec 39708 17 39715
= 1 39650
subst 39717 39649 30658 39660 39658
subst 39653 30658 39649 39718 39654
subst 39645 1556 39649 39719 3652
= 1 30813
subst 39721 1553 30748 39671 30816
subst 39648 30748 1553 39722 39669
subst 39648 1553 39649 39720 39723
mp 39703 39716 39724
mp 1566 39702 39725
intro 39726
mp 39700 39701 39727
intro 39728
mp 30539 3652 39729
intro 39730
gen 39731
mp 1559 3652 39732
intro 39733
dne 39734
mp 2061 3652 39735
intro 39736
gen 39737
mp 1562 3652 39738
intro 39739
dne 39740
intro 39741
gen 39742
gen 39743
gen 39744
gen 39745
mp 1577 39696 39746
intro 39747
+ 127 161
= 537 39749
imp 39750 89
all 39751
imp 39752 89
= 537 161
imp 39754 89
all 39755
imp 39756 89
= 1555 26071
imp 39758 89
all 39759
imp 39760 89
imp 39761 2876
imp 37098 39762
= 681 18
imp 39764 89
all 39765
imp 39766 89
= 681 17
imp 39768 89
all 39769
imp 39770 89
imp 39767 39771
imp 39365 39772
all 39773
spec 1538 127 3652
spec 39774 17 39775
spec 39763 163 39776
= 163 163
spec 39755 5 3652
refl 163
law 39780
mp 39778 39779 39781
intro 39782
mp 39757 39777 39783
= 489 659
spec 39751 1 3652
= 535 1
= 1 39749
refl 659
law 39789
subst 39788 659 1540 3652 39790
+ 0 535
= 1 39792
= 39792 1
+ 0 2609
spec 3 2609 3652
= 39792 2
refl 1540
law 39798
subst 39797 489 2609 37432 39799
subst 39794 39795 2609 39796 39800
subst 39793 1540 2609 39801 39799
subst 39787 2609 1540 39802 37432
subst 39787 1540 659 39791 39803
mp 39785 39786 39804
intro 39805
mp 39753 39784 39806
mp 1686 3652 39807
intro 39808
gen 39809
mp 1543 3652 39810
intro 39811
dne 39812
mp 726 3652 39813
intro 39814
gen 39815
mp 1546 3652 39816
intro 39817
dne 39818
intro 39819
gen 39820
gen 39821
mp 1550 39748 39822
intro 39823
= 489 39140
imp 39825 89
all 39826
imp 39827 89
= 537 18
imp 39829 89
all 39830
imp 39831 89
imp 39832 37088
imp 37496 39833
= 1555 18
imp 39835 89
all 39836
imp 39837 89
imp 39838 37098
imp 37094 39839
all 39840
spec 1533 17 3652
spec 39841 1 39842
spec 39834 5 39843
mp 1529 39844 3652
spec 15 5 3652
spec 39095 1 39846
subst 37088 8 13 39847 3652
mp 39828 39845 39848
intro 39849
intro 39850
gen 39851
gen 39852
gen 39853
mp 1539 39824 39854
intro 39855
= 537 1586
imp 39857 89
all 39858
+ 26106 1
= 39860 142
imp 39861 89
all 39862
imp 39863 89
subst 483 17 0 3652 16365
spec 102 142 3652
subst 39365 0 17 39865 39866
intro 39867
= 128 0
imp 39869 89
all 39870
imp 39871 89
spec 1520 17 3652
+ 0 142
= 30681 39874
imp 39875 89
all 39876
imp 39877 89
+ 0 5
= 30683 39879
imp 39880 89
all 39881
imp 39882 89
= 143 0
imp 39884 89
all 39885
imp 39886 89
imp 39883 39887
= 27985 18
imp 39889 89
all 39890
imp 39891 89
= 9905 17
imp 39893 89
all 39894
imp 39895 89
imp 39892 39896
all 39897
spec 181 17 3652
spec 39898 0 39899
spec 39888 127 39900
= 39860 39874
imp 39902 89
all 39903
imp 39904 89
= 30681 26106
imp 39906 89
all 39907
imp 39908 89
= 39249 30484
imp 39910 89
all 39911
imp 39912 89
+ 30484 1
= 39914 5
imp 39915 89
all 39916
imp 39917 89
imp 39918 39261
imp 39913 39919
+ 0 127
spec 39276 1586 39277
spec 39920 39921 39922
= 1554 1586
= 25912 1
imp 39925 39261
spec 125 1554 3652
spec 39926 1586 39927
= 1 26106
refl 1586
law 39930
subst 39929 1586 1554 26112 39931
mp 39924 39928 39932
mp 39909 39923 39933
= 143 39874
imp 39935 89
all 39936
imp 39937 89
= 39914 279
imp 39939 89
all 39940
imp 39941 89
imp 39287 39918
imp 39942 39943
+ 307 279
+ 39945 1
= 39946 17
imp 39947 89
all 39948
imp 39949 89
= 39946 5
imp 39951 89
all 39952
imp 39953 89
imp 123 39954
imp 39950 39955
all 39956
spec 140 1586 3652
spec 39957 127 39958
spec 39944 39921 39959
mp 39864 39960 3652
= 127 39921
imp 16422 39287
spec 125 127 3652
spec 39963 39921 39964
= 1 39874
spec 3 127 3652
refl 39921
law 39968
subst 39966 39921 127 39967 39969
mp 39962 39965 39970
mp 39938 39961 39971
mp 39905 39934 39972
mp 39878 39901 39973
mp 39872 39873 39974
mp 482 39868 39975
intro 39976
+ 1552 1
= 39978 142
imp 39979 89
all 39980
imp 39981 89
= 39860 1552
imp 39983 89
all 39984
imp 39985 89
= 39914 30641
imp 39987 89
all 39988
imp 39989 89
+ 30641 1
= 39991 5
imp 39992 89
all 39993
imp 39994 89
imp 39995 39918
imp 39990 39996
spec 39957 537 39958
spec 39997 127 39998
= 1586 537
= 26106 1
imp 40001 39918
spec 125 1586 3652
spec 40002 537 40003
= 1 1552
refl 537
law 40006
subst 40005 537 1586 3652 40007
mp 40000 40004 40008
mp 39986 39999 40009
+ 7964 1
= 40011 142
imp 40012 89
all 40013
imp 40014 89
= 39978 7964
imp 40016 89
all 40017
imp 40018 89
= 39991 14459
imp 40020 89
all 40021
imp 40022 89
+ 14459 1
= 40024 5
imp 40025 89
all 40026
imp 40027 89
imp 40028 39995
imp 40023 40029
+ 14481 1
= 40031 17
imp 40032 89
all 40033
imp 40034 89
= 40031 5
imp 40036 89
all 40037
imp 40038 89
imp 123 40039
imp 40035 40040
all 40041
spec 140 537 3652
spec 40042 535 40043
spec 40030 127 40044
= 9268 307
imp 40046 89
all 40047
imp 40048 89
= 39991 679
imp 40050 89
all 40051
imp 40052 89
imp 123 40053
imp 40049 40054
= 7635 314
imp 40056 89
all 40057
imp 40058 89
+ 16267 1
= 40060 1293
imp 40061 89
all 40062
imp 40063 89
imp 123 40064
imp 40059 40065
all 40066
= 6706 127
imp 40068 89
all 40069
imp 40070 89
+ 16278 1
= 40072 163
imp 40073 89
all 40074
imp 40075 89
imp 123 40076
imp 40071 40077
all 40078
all 40079
spec 172 142 3652
spec 40080 142 40081
spec 40067 1 40082
spec 40055 5 40083
spec 107 142 3652
mp 39297 40084 40085
imp 756 748
spec 221 5 3652
spec 40087 1 40088
mp 215 40089 3652
mp 219 40086 40090
mp 40019 40045 40091
= 535 127
= 7964 1
imp 40094 40028
spec 125 535 3652
spec 40095 127 40096
mp 40093 40097 3652
mp 40015 40092 40098
mp 39982 40010 40099
mp 39864 39977 40100
mp 37500 3652 40101
intro 40102
= 681 142
imp 40104 89
all 40105
imp 40106 89
spec 40105 1 3652
= 37862 26106
= 30699 26109
= 679 142
imp 40110 40111
+ 1 16267
= 40113 13
= 16267 5
imp 40114 40115
all 40116
spec 46 1555 3652
spec 40117 127 40118
spec 40112 142 40119
= 2053 1
+ 7964 1555
+ 14459 679
= 40123 1
* 279 25
* 307 150
= 40126 1
= 40126 681
refl 40125
law 40129
subst 40128 25 5 3652 40130
subst 40127 1552 26106 3652 40131
= 1 40126
* 307 128
+ 14459 681
= 40134 40135
* 314 8
+ 1293 1295
= 40137 40138
all 40139
spec 74 279 3652
spec 40140 17 40141
spec 40136 1 40142
subst 40133 40125 40122 40143 40130
subst 40124 40125 26106 40132 40144
= 2053 30699
= 1 14459
refl 7964
law 40148
subst 40147 7964 142 3652 40149
refl 37862
law 40151
subst 40146 142 7964 40150 40152
subst 40121 40122 26106 40145 40153
mp 40109 40120 40154
mp 37497 40108 40155
intro 40156
mp 40107 3652 40157
intro 40158
gen 40159
mp 122 3652 40160
intro 40161
dne 40162
mp 37500 3652 40163
intro 40164
mp 215 40103 40165
intro 40166
dne 40167
mp 37500 3652 40168
intro 40169
gen 40170
mp 39859 3652 40171
intro 40172
dne 40173
mp 37496 3652 40174
intro 40175
gen 40176
mp 725 3652 40177
intro 40178
dne 40179
intro 40180
intro 40181
gen 40182
gen 40183
gen 40184
mp 1534 39856 40185
intro 40186
spec 229 1 3652
spec 228 0 40188
mp 1519 40189 3652
spec 112 1 3652
mp 112 40190 40191
intro 40192
gen 40193
mp 1521 40187 40194
intro 40195
+ 163 1
= 40197 17
imp 40198 89
all 40199
imp 40200 89
= 128 163
imp 40202 89
all 40203
imp 40204 89
= 143 161
imp 40206 89
all 40207
imp 40208 89
= 162 5
imp 40210 89
all 40211
imp 40212 89
imp 40213 1053
imp 40209 40214
imp 123 39287
imp 39896 40216
all 40217
spec 140 17 3652
spec 40218 70 40219
spec 40215 5 40220
= 143 535
imp 40222 89
all 40223
imp 40224 89
imp 438 40225
spec 743 17 3652
spec 40226 1 40227
spec 11369 1 11370
mp 112 40229 40191
subst 206 0 1 3652 7632
mp 206 3652 40231
intro 40232
mp 10221 40230 40233
mp 438 40228 40234
mp 40205 40221 40235
imp 39584 40213
spec 125 70 3652
spec 40237 5 40238
mp 1509 40239 3652
mp 40201 40236 40240
intro 40241
= 163 489
subst 40243 1 0 3652 36931
subst 39584 3015 0 7921 40244
subst 634 70 0 40245 39597
mp 507 3652 40246
intro 40247
mp 207 40242 40248
mp 132 3652 40249
intro 40250
gen 40251
mp 1511 3652 40252
intro 40253
dne 40254
intro 40255
intro 40256
gen 40257
gen 40258
mp 1516 40196 40259
intro 40260
imp 2162 89
all 40262
imp 40263 89
imp 40264 89
all 40265
imp 40266 89
imp 1505 40267
all 40268
imp 2355 89
all 40270
imp 40271 89
imp 40272 89
all 40273
imp 40274 89
ind 1505
imp 354 13245
imp 339 40277
imp 323 40278
imp 304 40279
imp 285 40280
all 40281
all 40282
all 40283
all 40284
all 40285
imp 262 2332
imp 40287 89
imp 40288 89
imp 40286 40289
imp 40290 89
imp 40291 89
imp 278 40292
imp 40293 89
imp 40294 89
imp 262 40295
imp 40296 89
imp 40297 89
all 40298
imp 40299 89
imp 40300 89
all 40301
imp 40302 89
imp 40303 89
all 40304
imp 40305 89
imp 40306 89
all 40307
imp 40308 89
imp 40309 89
all 40310
imp 40311 89
spec 40273 51 3652
spec 40310 0 3652
spec 433 1 3652
mp 433 40314 40315
intro 40316
mp 40312 40313 40317
intro 40318
mp 40275 40276 40319
= 1328 23684
imp 40321 89
all 40322
imp 40323 89
+ 23689 307
= 142 40325
imp 40326 89
all 40327
imp 40328 89
imp 40329 89
imp 40324 40330
imp 40331 89
imp 40332 23710
imp 40333 89
imp 40334 89
imp 23682 40335
imp 40336 89
imp 40337 89
imp 278 40338
imp 40339 89
imp 40340 89
imp 262 40341
imp 40342 89
imp 40343 89
all 40344
imp 40345 89
imp 40346 89
all 40347
imp 40348 89
imp 40349 89
all 40350
imp 40351 89
imp 40352 89
all 40353
imp 40354 89
imp 40355 89
all 40356
imp 40357 89
imp 40358 89
all 40359
imp 40360 89
imp 1383 89
all 40362
imp 40363 89
imp 40364 89
all 40365
imp 40366 89
imp 2453 89
all 40368
imp 40369 89
imp 40370 89
all 40371
+ 18556 2388
= 40373 2413
imp 40374 89
all 40375
imp 40376 89
imp 40377 89
all 40378
imp 40379 89
+ 18565 2388
= 40381 2421
imp 40382 89
all 40383
imp 40384 89
imp 40385 89
all 40386
imp 40387 89
imp 40388 89
imp 40380 40389
imp 40390 89
imp 40391 89
imp 2384 40392
imp 40393 89
imp 40394 89
all 40395
imp 40396 89
imp 40397 89
all 40398
imp 40399 89
imp 2808 40400
imp 11301 89
imp 23914 89
imp 40402 40403
imp 40404 89
imp 40405 89
all 40406
imp 40407 89
imp 40408 89
all 40409
imp 40410 89
imp 1892 40411
all 40412
spec 713 127 3652
spec 40413 5 40414
spec 40401 1 40415
mp 821 40416 3652
= 1328 17134
imp 40418 89
all 40419
imp 40420 89
+ 17139 307
= 142 40422
imp 40423 89
all 40424
imp 40425 89
imp 40426 89
imp 40421 40427
imp 40428 89
imp 40429 17160
imp 40430 89
imp 40431 89
imp 32422 40432
imp 40433 89
imp 40434 89
imp 278 40435
imp 40436 89
imp 40437 89
imp 262 40438
imp 40439 89
imp 40440 89
all 40441
imp 40442 89
imp 40443 89
all 40444
imp 40445 89
imp 40446 89
all 40447
imp 40448 89
imp 40449 89
all 40450
imp 40451 89
imp 40452 89
all 40453
imp 40454 89
imp 40455 89
all 40456
imp 40457 89
imp 32528 89
all 40459
imp 40460 89
imp 40461 89
all 40462
imp 40463 89
imp 32457 89
all 40465
imp 40466 89
spec 40462 5 3652
spec 40465 1 3652
= 4402 8055
imp 40470 89
all 40471
imp 40472 89
+ 8060 295
= 142 40474
imp 40475 89
all 40476
imp 40477 89
imp 40478 89
imp 40473 40479
imp 40480 89
= 1228 8070
imp 40482 89
all 40483
imp 40484 89
+ 8075 288
= 17 40486
imp 40487 89
all 40488
imp 40489 89
imp 40490 89
imp 40485 40491
imp 40492 89
imp 40493 89
imp 40481 40494
imp 40495 89
imp 40496 89
imp 23739 40497
imp 40498 89
imp 40499 89
imp 278 40500
imp 40501 89
imp 40502 89
imp 262 40503
imp 40504 89
imp 40505 89
all 40506
imp 40507 89
imp 40508 89
all 40509
imp 40510 89
imp 40511 89
all 40512
imp 40513 89
imp 40514 89
all 40515
imp 40516 89
imp 2370 2382
imp 40518 89
= 32646 2421
imp 40520 89
all 40521
imp 40522 89
imp 40523 89
all 40524
imp 40525 89
imp 40526 89
imp 32645 40527
imp 40528 89
imp 40529 32457
imp 40519 40530
imp 40517 40531
= 32660 16240
imp 40533 89
all 40534
imp 40535 89
imp 40536 89
all 40537
imp 40538 89
= 32668 12320
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
all 40544
imp 40545 89
imp 40546 89
imp 40539 40547
imp 40548 89
imp 40549 32528
imp 40402 40550
imp 16498 40551
all 40552
imp 16516 14513
imp 40554 89
imp 40555 89
imp 16504 40556
imp 40557 89
imp 40558 89
imp 278 40559
imp 40560 89
imp 40561 89
imp 262 40562
imp 40563 89
imp 40564 89
all 40565
imp 40566 89
imp 40567 89
all 40568
imp 40569 89
imp 40570 89
all 40571
imp 40572 89
imp 40573 89
all 40574
imp 40575 89
+ 35375 3301
= 40577 3303
imp 40578 89
all 40579
imp 40580 89
imp 40581 89
all 40582
imp 40583 89
+ 35384 3301
= 40585 3315
imp 40586 89
all 40587
imp 40588 89
imp 40589 89
all 40590
imp 40591 89
imp 40592 89
imp 40584 40593
imp 40594 89
= 1328 33127
imp 40596 89
all 40597
imp 40598 89
+ 33132 307
= 142 40600
imp 40601 89
all 40602
imp 40603 89
imp 40604 89
imp 40599 40605
imp 40606 89
imp 40607 33156
imp 40608 89
imp 40609 89
imp 33124 40610
imp 40611 89
imp 40612 89
imp 278 40613
imp 40614 89
imp 40615 89
imp 262 40616
imp 40617 89
imp 40618 89
all 40619
imp 40620 89
imp 40621 89
all 40622
imp 40623 89
imp 40624 89
all 40625
imp 40626 89
imp 40627 89
all 40628
imp 40629 89
imp 40595 40630
imp 13054 40631
imp 40576 40632
all 40633
all 40634
imp 396 33270
imp 366 40636
imp 33744 40637
all 40638
all 40639
all 40640
imp 32570 1265
imp 40642 89
imp 40643 89
imp 278 40644
imp 40645 89
imp 40646 89
imp 262 40647
imp 40648 89
imp 40649 89
all 40650
imp 40651 89
imp 40652 89
all 40653
imp 40654 89
imp 40655 89
all 40656
imp 40657 89
imp 40658 89
all 40659
imp 40660 89
imp 1320 4156
all 40662
all 40663
all 40664
all 40665
all 40666
imp 40667 1363
imp 40668 89
imp 40669 89
imp 278 40670
imp 40671 89
imp 40672 89
imp 262 40673
imp 40674 89
imp 40675 89
all 40676
imp 40677 89
imp 40678 89
all 40679
imp 40680 89
imp 40681 89
all 40682
imp 40683 89
imp 40684 89
all 40685
imp 40686 89
imp 3119 40687
imp 11311 40688
imp 40661 40689
all 40690
all 40691
all 40692
all 40693
spec 1391 279 3652
spec 40694 142 40695
spec 40641 127 40696
spec 40635 17 40697
spec 40553 5 40698
spec 40532 1 40699
mp 1285 40700 3652
mp 1292 40701 3652
mp 1315 40702 3652
mp 1383 40469 40703
intro 40704
mp 40467 40468 40705
intro 40706
intro 40707
mp 1315 3652 3652
intro 40709
intro 40710
mp 2452 3652 40711
intro 40712
dne 40713
mp 1315 40708 40714
intro 40715
mp 1292 3652 3652
intro 40717
intro 40718
mp 2452 3652 40719
intro 40720
dne 40721
mp 1292 40716 40722
intro 40723
mp 2453 40724 3652
mp 40464 3652 40725
intro 40726
gen 40727
mp 40369 3652 40728
intro 40729
dne 40730
mp 40458 3652 40731
intro 40732
gen 40733
mp 40372 40417 40734
intro 40735
dne 40736
mp 40367 3652 40737
intro 40738
gen 40739
mp 1501 3652 40740
intro 40741
dne 40742
mp 40361 3652 40743
intro 40744
gen 40745
mp 1504 3652 40746
intro 40747
dne 40748
intro 40749
gen 40750
mp 40269 40320 40751
intro 40752
gen 40753
mp 1508 40261 40754
intro 40755
= 1328 13622
imp 40757 89
all 40758
imp 40759 89
+ 13627 307
= 17 40761
imp 40762 89
all 40763
imp 40764 89
imp 40765 89
imp 40760 40766
imp 40767 89
imp 40768 89
imp 32434 40769
imp 40770 89
imp 40771 89
imp 32422 40772
imp 40773 89
imp 40774 89
imp 278 40775
imp 40776 89
imp 40777 89
imp 262 40778
imp 40779 89
imp 40780 89
all 40781
imp 40782 89
imp 40783 89
all 40784
imp 40785 89
imp 40786 89
all 40787
imp 40788 89
imp 40789 89
all 40790
imp 40791 89
= 1228 33142
imp 40793 89
all 40794
imp 40795 89
+ 33147 288
= 17 40797
imp 40798 89
all 40799
imp 40800 89
imp 40801 89
imp 40796 40802
imp 40803 89
imp 40804 89
imp 33140 40805
imp 40806 89
imp 40807 89
imp 33124 40808
imp 40809 89
imp 40810 89
imp 278 40811
imp 40812 89
imp 40813 89
imp 262 40814
imp 40815 89
imp 40816 89
all 40817
imp 40818 89
imp 40819 89
all 40820
imp 40821 89
imp 40822 89
all 40823
imp 40824 89
imp 40825 89
all 40826
imp 40827 89
= 7773 33218
imp 40829 89
all 40830
imp 40831 89
+ 33223 355
= 142 40833
imp 40834 89
all 40835
imp 40836 89
imp 40837 89
imp 40832 40838
imp 40839 89
= 4402 33233
imp 40841 89
all 40842
imp 40843 89
+ 33238 295
= 17 40845
imp 40846 89
all 40847
imp 40848 89
imp 40849 89
imp 40844 40850
imp 40851 89
imp 40852 89
imp 40840 40853
imp 40854 89
imp 40855 89
imp 33215 40856
imp 40857 89
imp 40858 89
imp 278 40859
imp 40860 89
imp 40861 89
imp 262 40862
imp 40863 89
imp 40864 89
all 40865
imp 40866 89
imp 40867 89
all 40868
imp 40869 89
imp 40870 89
all 40871
imp 40872 89
imp 40873 89
all 40874
imp 40875 89
= 1228 17251
imp 40877 89
all 40878
imp 40879 89
+ 17256 288
= 17 40881
imp 40882 89
all 40883
imp 40884 89
imp 40885 89
imp 40880 40886
imp 40887 89
= 184 5332
imp 40889 89
all 40890
imp 40891 89
imp 40892 1116
all 40893
all 40894
imp 40895 89
imp 40888 40896
imp 40897 89
imp 40898 89
all 40899
imp 40900 89
imp 40901 89
all 40902
= 306 33142
imp 40904 89
all 40905
imp 40906 89
+ 33147 127
= 17 40908
imp 40909 89
all 40910
imp 40911 89
imp 40912 89
imp 40907 40913
imp 40914 89
= 184 1316
imp 40916 89
all 40917
imp 40918 89
imp 1147 790
imp 40919 40920
all 40921
all 40922
imp 40923 89
imp 40915 40924
imp 40925 89
imp 40926 89
all 40927
imp 40928 89
imp 40929 89
all 40930
imp 40931 89
* 183 295
s 40933
= 7 40934
imp 40935 89
all 40936
imp 40937 89
* 1 40934
+ 40939 5
= 355 40940
imp 40941 89
all 40942
imp 40943 89
imp 40944 89
imp 40938 40945
imp 40946 89
imp 40947 790
imp 1100 40948
all 40949
all 40950
imp 40951 89
imp 1096 40952
imp 40953 89
imp 40954 89
all 40955
imp 40956 89
imp 40957 89
all 40958
imp 40959 89
all 40960
= 371 1108
imp 40962 89
all 40963
imp 40964 89
imp 40965 89
imp 1106 40966
imp 40967 89
imp 40968 790
imp 1100 40969
all 40970
all 40971
imp 40972 89
imp 1096 40973
imp 40974 89
imp 40975 89
all 40976
imp 40977 89
imp 40978 89
all 40979
imp 40980 89
all 40981
all 40982
spec 1131 127 3652
spec 40983 17 40984
spec 40961 1227 40985
spec 40932 279 40986
imp 35482 4156
all 40988
all 40989
all 40990
all 40991
all 40992
s 1316
* 40994 127
s 40995
= 5062 40996
imp 40997 89
all 40998
imp 40999 89
* 1 40996
+ 41001 371
= 142 41002
imp 41003 89
all 41004
imp 41005 89
imp 41006 89
imp 41000 41007
imp 41008 89
* 40994 5
s 41010
= 7773 41011
imp 41012 89
all 41013
imp 41014 89
* 1 41011
+ 41016 355
= 17 41017
imp 41018 89
all 41019
imp 41020 89
imp 41021 89
imp 41015 41022
imp 41023 89
imp 41024 89
imp 41009 41025
imp 41026 89
imp 41027 89
imp 40993 41028
imp 41029 89
imp 41030 89
imp 278 41031
imp 41032 89
imp 41033 89
imp 262 41034
imp 41035 89
imp 41036 89
all 41037
imp 41038 89
imp 41039 89
all 41040
imp 41041 89
imp 41042 89
all 41043
imp 41044 89
imp 41045 89
all 41046
imp 41047 89
s 4017
= 281 41049
imp 41050 89
all 41051
imp 41052 89
imp 41053 4500
all 41054
all 41055
all 41056
all 41057
all 41058
s 14766
* 41060 127
s 41061
= 5129 41062
imp 41063 89
all 41064
imp 41065 89
* 1 41062
+ 41067 1393
= 142 41068
imp 41069 89
all 41070
imp 41071 89
imp 41072 89
imp 41066 41073
imp 41074 89
* 41060 5
s 41076
= 5062 41077
imp 41078 89
all 41079
imp 41080 89
* 1 41077
+ 41082 371
= 17 41083
imp 41084 89
all 41085
imp 41086 89
imp 41087 89
imp 41081 41088
imp 41089 89
imp 41090 89
imp 41075 41091
imp 41092 89
imp 41093 89
imp 41059 41094
imp 41095 89
imp 41096 89
imp 278 41097
imp 41098 89
imp 41099 89
imp 262 41100
imp 41101 89
imp 41102 89
all 41103
imp 41104 89
imp 41105 89
all 41106
imp 41107 89
imp 41108 89
all 41109
imp 41110 89
imp 41111 89
all 41112
imp 41113 89
= 184 14766
imp 41115 89
all 41116
imp 41117 89
imp 41118 1116
all 41119
all 41120
imp 41121 89
imp 40852 41122
imp 41123 89
imp 41124 89
all 41125
imp 41126 89
imp 41127 89
all 41128
= 306 41011
imp 41130 89
all 41131
imp 41132 89
+ 41016 127
= 17 41134
imp 41135 89
all 41136
imp 41137 89
imp 41138 89
imp 41133 41139
imp 41140 89
= 184 14892
imp 41142 89
all 41143
imp 41144 89
imp 41145 40920
all 41146
all 41147
imp 41148 89
imp 41141 41149
imp 41150 89
imp 41151 89
all 41152
imp 41153 89
imp 41154 89
all 41155
imp 41156 89
spec 40961 7772 40985
spec 41157 307 41158
s 4126
= 281 41160
imp 41161 89
all 41162
imp 41163 89
imp 41164 4608
all 41165
all 41166
all 41167
all 41168
all 41169
s 14892
* 41171 127
s 41172
= 5333 41173
imp 41174 89
all 41175
imp 41176 89
* 1 41173
+ 41178 1398
= 142 41179
imp 41180 89
all 41181
imp 41182 89
imp 41183 89
imp 41177 41184
imp 41185 89
* 41171 5
s 41187
= 5129 41188
imp 41189 89
all 41190
imp 41191 89
* 1 41188
+ 41193 1393
= 17 41194
imp 41195 89
all 41196
imp 41197 89
imp 41198 89
imp 41192 41199
imp 41200 89
imp 41201 89
imp 41186 41202
imp 41203 89
imp 41204 89
imp 41170 41205
imp 41206 89
imp 41207 89
imp 278 41208
imp 41209 89
imp 41210 89
imp 262 41211
imp 41212 89
imp 41213 89
all 41214
imp 41215 89
imp 41216 89
all 41217
imp 41218 89
imp 41219 89
all 41220
imp 41221 89
imp 41222 89
all 41223
imp 41224 89
s 4470
= 281 41226
imp 41227 89
all 41228
imp 41229 89
imp 41230 5325
all 41231
all 41232
all 41233
all 41234
all 41235
s 19538
* 41237 127
s 41238
= 5536 41239
imp 41240 89
all 41241
imp 41242 89
* 1 41239
+ 41244 1173
= 142 41245
imp 41246 89
all 41247
imp 41248 89
imp 41249 89
imp 41243 41250
imp 41251 89
* 41237 5
s 41253
= 5333 41254
imp 41255 89
all 41256
imp 41257 89
* 1 41254
+ 41259 1398
= 17 41260
imp 41261 89
all 41262
imp 41263 89
imp 41264 89
imp 41258 41265
imp 41266 89
imp 41267 89
imp 41252 41268
imp 41269 89
imp 41270 89
imp 41236 41271
imp 41272 89
imp 41273 89
imp 278 41274
imp 41275 89
imp 41276 89
imp 262 41277
imp 41278 89
imp 41279 89
all 41280
imp 41281 89
imp 41282 89
all 41283
imp 41284 89
imp 41285 89
all 41286
imp 41287 89
imp 41288 89
all 41289
imp 41290 89
= 314 255
imp 41292 89
all 41293
imp 41294 89
imp 41295 89
imp 253 41296
imp 41297 89
= 1393 297
imp 41299 89
all 41300
imp 41301 89
imp 41302 89
imp 294 41303
imp 41304 89
= 1393 332
imp 41306 89
all 41307
imp 41308 89
imp 41309 89
imp 330 41310
imp 41311 89
imp 41312 4605
imp 323 41313
imp 41305 41314
imp 41164 41315
all 41316
all 41317
all 41318
all 41319
all 41320
= 314 41179
imp 41322 89
all 41323
imp 41324 89
imp 41325 89
imp 41177 41326
imp 41327 89
imp 41328 41202
imp 41329 89
imp 41330 89
imp 41321 41331
imp 41332 89
imp 41333 89
imp 278 41334
imp 41335 89
imp 41336 89
imp 41298 41337
imp 41338 89
imp 41339 89
all 41340
imp 41341 89
imp 41342 89
all 41343
imp 41344 89
imp 41345 89
all 41346
imp 41347 89
spec 41289 127 3652
imp 35074 4497
imp 323 41350
imp 35047 41351
imp 41053 41352
all 41353
all 41354
all 41355
all 41356
all 41357
* 41060 279
s 41359
= 5129 41360
imp 41361 89
all 41362
imp 41363 89
* 1 41360
+ 41365 1393
= 307 41366
imp 41367 89
all 41368
imp 41369 89
imp 41370 89
imp 41364 41371
imp 41372 89
imp 41373 41091
imp 41374 89
imp 41375 89
imp 41358 41376
imp 41377 89
imp 41378 89
imp 278 41379
imp 41380 89
imp 41381 89
imp 35020 41382
imp 41383 89
imp 41384 89
all 41385
imp 41386 89
imp 41387 89
all 41388
imp 41389 89
spec 41346 17 3652
= 247 34337
imp 41392 89
all 41393
imp 41394 89
+ 34342 51
= 279 41396
imp 41397 89
all 41398
imp 41399 89
imp 41400 89
imp 41395 41401
imp 41402 89
= 127 271
imp 41404 89
all 41405
imp 41406 89
imp 41407 89
imp 269 41408
imp 41409 89
* 280 295
s 41411
= 287 41412
imp 41413 89
all 41414
imp 41415 89
* 1 41412
+ 41417 142
= 355 41418
imp 41419 89
all 41420
imp 41421 89
imp 41422 89
imp 41416 41423
imp 41424 89
= 288 316
imp 41426 89
all 41427
imp 41428 89
imp 41429 89
imp 313 41430
imp 41431 89
* 324 295
s 41433
= 184 41434
imp 41435 89
all 41436
imp 41437 89
* 1 41434
+ 41439 17
= 355 41440
imp 41441 89
all 41442
imp 41443 89
imp 41444 89
imp 41438 41445
imp 41446 89
= 288 347
imp 41448 89
all 41449
imp 41450 89
imp 41451 89
imp 345 41452
imp 41453 89
imp 41454 4152
imp 41447 41455
imp 41432 41456
imp 41425 41457
imp 35482 41458
all 41459
all 41460
all 41461
all 41462
all 41463
* 40994 142
s 41465
= 5062 41466
imp 41467 89
all 41468
imp 41469 89
* 1 41466
+ 41471 371
= 279 41472
imp 41473 89
all 41474
imp 41475 89
imp 41476 89
imp 41470 41477
imp 41478 89
= 127 41017
imp 41480 89
all 41481
imp 41482 89
imp 41483 89
imp 41015 41484
imp 41485 89
imp 41486 89
imp 41479 41487
imp 41488 89
imp 41489 89
imp 41464 41490
imp 41491 89
imp 41492 89
imp 41410 41493
imp 41494 89
imp 41495 89
imp 41403 41496
imp 41497 89
imp 41498 89
all 41499
imp 41500 89
spec 41388 5 3652
spec 41499 1 3652
= 263 5332
imp 41504 89
all 41505
imp 41506 89
= 263 1316
imp 41508 89
all 41509
imp 41510 89
s 6727
= 7 41512
imp 41513 89
all 41514
imp 41515 89
* 1 41512
+ 41517 5
= 295 41518
imp 41519 89
all 41520
imp 41521 89
imp 41522 89
imp 41516 41523
imp 41524 89
imp 41525 34362
imp 41511 41526
imp 40947 31362
imp 41118 41528
all 41529
spec 41530 0 3652
spec 41527 51 41531
spec 444 1393 3652
mp 41507 41532 41533
mp 34805 41534 3652
mp 262 3652 41535
= 263 34365
imp 41537 89
all 41538
imp 41539 89
+ 34370 0
= 307 41541
imp 41542 89
all 41543
imp 41544 89
imp 41545 89
imp 41540 41546
imp 41547 89
= 7 34891
imp 41549 89
all 41550
imp 41551 89
+ 34896 5
= 314 41553
imp 41554 89
all 41555
imp 41556 89
imp 41557 89
imp 41552 41558
imp 41559 89
imp 41560 32315
imp 41511 41561
spec 41120 0 3652
spec 41562 0 41563
mp 41507 41564 41533
mp 41548 41565 3652
mp 278 3652 41566
= 142 3229
imp 41568 89
= 7 35061
imp 41570 89
all 41571
imp 41572 89
+ 35066 5
= 371 41574
imp 41575 89
all 41576
imp 41577 89
imp 41578 89
imp 41573 41579
imp 41580 89
= 306 35034
imp 41582 89
all 41583
imp 41584 89
+ 35039 127
= 371 41586
imp 41587 89
all 41588
imp 41589 89
imp 41590 89
imp 41585 41591
imp 41592 89
= 1328 3172
imp 41594 89
all 41595
imp 41596 89
* 1327 1398
s 41598
= 281 41599
imp 41600 89
all 41601
imp 41602 89
* 1 41599
+ 41604 279
= 1173 41605
imp 41606 89
all 41607
imp 41608 89
imp 41609 89
imp 41603 41610
imp 41611 89
= 287 35131
imp 41613 89
all 41614
imp 41615 89
+ 35136 142
= 1393 41617
imp 41618 89
all 41619
imp 41620 89
imp 41621 89
imp 41616 41622
imp 41623 89
* 11543 1398
s 41625
= 306 41626
imp 41627 89
all 41628
imp 41629 89
* 1 41626
+ 41631 127
= 1173 41632
imp 41633 89
all 41634
imp 41635 89
imp 41636 89
imp 41630 41637
imp 41638 89
= 7 35161
imp 41640 89
all 41641
imp 41642 89
+ 35166 5
= 1393 41644
imp 41645 89
all 41646
imp 41647 89
imp 41648 89
imp 41643 41649
imp 41650 89
= 306 4017
imp 41652 89
all 41653
imp 41654 89
imp 41655 4123
imp 41656 89
+ 18359 4127
= 41658 18871
imp 41659 89
all 41660
imp 41661 89
imp 41662 89
all 41663
imp 41664 89
+ 18368 4127
= 41666 4139
imp 41667 89
all 41668
imp 41669 89
imp 41670 89
all 41671
imp 41672 89
imp 41673 89
imp 41665 41674
imp 41675 89
imp 41676 89
imp 41657 41677
imp 41678 89
imp 41651 41679
imp 41639 41680
imp 41624 41681
imp 41612 41682
imp 41597 41683
= 1246 4017
imp 41685 89
all 41686
imp 41687 89
* 1245 1173
s 41689
= 1328 41690
imp 41691 89
all 41692
imp 41693 89
* 1 41690
+ 41695 307
= 1178 41696
imp 41697 89
all 41698
imp 41699 89
imp 41700 89
imp 41694 41701
imp 41702 89
= 281 35224
imp 41704 89
all 41705
imp 41706 89
+ 35229 279
= 1398 41708
imp 41709 89
all 41710
imp 41711 89
imp 41712 89
imp 41707 41713
imp 41714 89
* 2108 1173
s 41716
= 184 41717
imp 41718 89
all 41719
imp 41720 89
* 1 41717
+ 41722 17
= 1178 41723
imp 41724 89
all 41725
imp 41726 89
imp 41727 89
imp 41721 41728
imp 41729 89
= 7 35254
imp 41731 89
all 41732
imp 41733 89
+ 35259 5
= 1398 41735
imp 41736 89
all 41737
imp 41738 89
imp 41739 89
imp 41734 41740
imp 41741 89
+ 2387 4471
= 41743 4474
imp 41744 89
all 41745
imp 41746 89
imp 41747 89
all 41748
imp 41749 89
+ 2400 4471
= 41751 4483
imp 41752 89
all 41753
imp 41754 89
imp 41755 89
all 41756
imp 41757 89
imp 41758 89
imp 41750 41759
imp 41760 89
imp 41761 89
imp 4469 41762
imp 41763 89
imp 41742 41764
imp 41730 41765
imp 41715 41766
imp 41703 41767
imp 41688 41768
all 41769
= 1228 4126
imp 41771 89
all 41772
imp 41773 89
* 1227 1178
s 41775
= 1246 41776
imp 41777 89
all 41778
imp 41779 89
* 1 41776
+ 41781 314
= 1190 41782
imp 41783 89
all 41784
imp 41785 89
imp 41786 89
imp 41780 41787
imp 41788 89
= 306 35316
imp 41790 89
all 41791
imp 41792 89
+ 35321 127
= 1173 41794
imp 41795 89
all 41796
imp 41797 89
imp 41798 89
imp 41793 41799
imp 41800 89
* 12127 1178
s 41802
= 184 41803
imp 41804 89
all 41805
imp 41806 89
* 1 41803
+ 41808 17
= 1190 41809
imp 41810 89
all 41811
imp 41812 89
imp 41813 89
imp 41807 41814
imp 41815 89
= 7 35346
imp 41817 89
all 41818
imp 41819 89
+ 35351 5
= 1173 41821
imp 41822 89
all 41823
imp 41824 89
imp 41825 89
imp 41820 41826
imp 41827 89
+ 35375 4579
= 41829 4582
imp 41830 89
all 41831
imp 41832 89
imp 41833 89
all 41834
imp 41835 89
+ 35384 4579
= 41837 4591
imp 41838 89
all 41839
imp 41840 89
imp 41841 89
all 41842
imp 41843 89
imp 41844 89
imp 41836 41845
imp 41846 89
imp 41847 89
imp 4577 41848
imp 41849 89
imp 41828 41850
imp 41816 41851
imp 41801 41852
imp 41789 41853
imp 41774 41854
all 41855
all 41856
= 4402 4470
imp 41858 89
all 41859
imp 41860 89
* 1229 1190
s 41862
= 287 41863
imp 41864 89
all 41865
imp 41866 89
* 1 41863
+ 41868 142
= 3229 41869
imp 41870 89
all 41871
imp 41872 89
imp 41873 89
imp 41867 41874
imp 41875 89
= 306 35411
imp 41877 89
all 41878
imp 41879 89
+ 35416 127
= 1178 41881
imp 41882 89
all 41883
imp 41884 89
imp 41885 89
imp 41880 41886
imp 41887 89
* 1329 1190
s 41889
= 184 41890
imp 41891 89
all 41892
imp 41893 89
* 1 41890
+ 41895 17
= 3229 41896
imp 41897 89
all 41898
imp 41899 89
imp 41900 89
imp 41894 41901
imp 41902 89
= 7 35441
imp 41904 89
all 41905
imp 41906 89
+ 35446 5
= 1178 41908
imp 41909 89
all 41910
imp 41911 89
imp 41912 89
imp 41907 41913
imp 41914 89
imp 41915 5321
imp 41903 41916
imp 41888 41917
imp 41876 41918
imp 41861 41919
all 41920
all 41921
all 41922
= 281 4578
imp 41924 89
all 41925
imp 41926 89
* 280 3229
s 41928
= 287 41929
imp 41930 89
all 41931
imp 41932 89
* 1 41929
+ 41934 142
= 3160 41935
imp 41936 89
all 41937
imp 41938 89
imp 41939 89
imp 41933 41940
imp 41941 89
= 306 35484
imp 41943 89
all 41944
imp 41945 89
+ 35489 127
= 1190 41947
imp 41948 89
all 41949
imp 41950 89
imp 41951 89
imp 41946 41952
imp 41953 89
* 324 3229
s 41955
= 184 41956
imp 41957 89
all 41958
imp 41959 89
* 1 41956
+ 41961 17
= 3160 41962
imp 41963 89
all 41964
imp 41965 89
imp 41966 89
imp 41960 41967
imp 41968 89
= 7 35514
imp 41970 89
all 41971
imp 41972 89
+ 35519 5
= 1190 41974
imp 41975 89
all 41976
imp 41977 89
imp 41978 89
imp 41973 41979
imp 41980 89
imp 41981 5525
imp 41969 41982
imp 41954 41983
imp 41942 41984
imp 41927 41985
all 41986
all 41987
all 41988
all 41989
spec 41990 142 3652
spec 41923 127 41991
spec 41857 17 41992
spec 41770 5 41993
spec 41684 1 41994
mp 8425 41995 3652
= 184 41049
imp 41997 89
all 41998
imp 41999 89
* 183 1173
s 42001
= 7 42002
imp 42003 89
all 42004
imp 42005 89
* 1 42002
+ 42007 5
= 1178 42008
imp 42009 89
all 42010
imp 42011 89
imp 42012 89
imp 42006 42013
imp 42014 89
* 183 355
s 42016
= 7 42017
imp 42018 89
all 42019
imp 42020 89
* 1 42017
+ 42022 5
= 371 42023
imp 42024 89
all 42025
imp 42026 89
imp 42027 89
imp 42021 42028
imp 42029 89
imp 42015 42030
imp 42000 42031
all 42032
all 42033
= 184 41160
imp 42035 89
all 42036
imp 42037 89
* 183 1178
s 42039
= 7 42040
imp 42041 89
all 42042
imp 42043 89
* 1 42040
+ 42045 5
= 1190 42046
imp 42047 89
all 42048
imp 42049 89
imp 42050 89
imp 42044 42051
imp 42052 89
* 183 371
s 42054
= 7 42055
imp 42056 89
all 42057
imp 42058 89
* 1 42055
+ 42060 5
= 1393 42061
imp 42062 89
all 42063
imp 42064 89
imp 42065 89
imp 42059 42066
imp 42067 89
imp 42053 42068
imp 42038 42069
all 42070
all 42071
= 1328 35478
imp 42073 89
all 42074
imp 42075 89
= 7 35146
imp 42077 89
all 42078
imp 42079 89
+ 35151 5
= 355 42081
imp 42082 89
all 42083
imp 42084 89
imp 42085 89
imp 42080 42086
imp 42087 89
= 7 41599
imp 42089 89
all 42090
imp 42091 89
+ 41604 5
= 1173 42093
imp 42094 89
all 42095
imp 42096 89
imp 42097 89
imp 42092 42098
imp 42099 89
imp 42088 42100
imp 42076 42101
imp 42072 42102
= 184 41226
imp 42104 89
all 42105
imp 42106 89
* 183 1190
s 42108
= 7 42109
imp 42110 89
all 42111
imp 42112 89
* 1 42109
+ 42114 5
= 3229 42115
imp 42116 89
all 42117
imp 42118 89
imp 42119 89
imp 42113 42120
imp 42121 89
* 183 1393
s 42123
= 7 42124
imp 42125 89
all 42126
imp 42127 89
* 1 42124
+ 42129 5
= 1398 42130
imp 42131 89
all 42132
imp 42133 89
imp 42134 89
imp 42128 42135
imp 42136 89
imp 42122 42137
imp 42107 42138
all 42139
all 42140
imp 42030 42015
imp 42000 42142
imp 42141 42143
all 42144
* 183 3229
s 42146
= 7 42147
imp 42148 89
all 42149
imp 42150 89
* 1 42147
+ 42152 5
= 3160 42153
imp 42154 89
all 42155
imp 42156 89
imp 42157 89
imp 42151 42158
imp 42159 89
* 183 1398
s 42161
= 7 42162
imp 42163 89
all 42164
imp 42165 89
* 1 42162
+ 42167 5
= 1173 42168
imp 42169 89
all 42170
imp 42171 89
imp 42172 89
imp 42166 42173
imp 42174 89
imp 42160 42175
imp 675 42176
all 42177
all 42178
imp 42068 42053
imp 1155 42180
imp 42179 42181
all 42182
all 42183
* 183 3160
s 42185
= 7 42186
imp 42187 89
all 42188
imp 42189 89
* 1 42186
+ 42191 5
= 3172 42192
imp 42193 89
all 42194
imp 42195 89
imp 42196 89
imp 42190 42197
imp 42198 89
= 1178 964
imp 42200 89
all 42201
imp 42202 89
imp 42203 89
imp 962 42204
imp 42205 89
imp 42199 42206
imp 675 42207
all 42208
all 42209
= 1398 1061
imp 42211 89
all 42212
imp 42213 89
imp 42214 89
imp 1059 42215
imp 42216 89
imp 42217 42122
imp 1155 42218
imp 42210 42219
all 42220
all 42221
all 42222
* 183 3172
s 42224
= 7 42225
imp 42226 89
all 42227
imp 42228 89
* 1 42225
+ 42230 5
= 4017 42231
imp 42232 89
all 42233
imp 42234 89
imp 42235 89
imp 42229 42236
imp 42237 89
imp 42238 971
imp 675 42239
all 42240
all 42241
imp 1162 42160
imp 1155 42243
imp 42242 42244
all 42245
all 42246
all 42247
all 42248
= 4126 1140
imp 42250 89
all 42251
imp 42252 89
imp 42253 89
imp 1138 42254
imp 42255 89
imp 42256 971
imp 675 42257
all 42258
all 42259
= 3172 964
imp 42261 89
all 42262
imp 42263 89
imp 42264 89
imp 962 42265
imp 42266 89
imp 1162 42267
imp 1155 42268
imp 42260 42269
all 42270
all 42271
all 42272
all 42273
all 42274
spec 1171 1393 3652
spec 42275 371 42276
spec 42249 288 42277
spec 42223 314 42278
spec 42184 19538 42279
spec 42145 142 42280
spec 42103 127 42281
mp 42034 42282 3652
+ 3160 1
= 42284 33205
imp 42285 89
all 42286
imp 42287 89
+ 3172 1
= 42289 5
imp 42290 89
all 42291
imp 42292 89
imp 42293 9996
imp 41597 42294
spec 35582 3229 35583
spec 42295 19538 42296
mp 8425 42297 3652
spec 117 3229 3652
mp 42288 42298 42299
mp 33209 42283 42300
mp 304 42301 3652
mp 34820 41996 42302
imp 42137 1147
imp 42000 42304
all 42305
all 42306
imp 42175 40947
imp 42038 42308
all 42309
all 42310
* 1327 314
s 42312
= 7 42313
imp 42314 89
all 42315
imp 42316 89
* 1 42313
+ 42318 5
= 288 42319
imp 42320 89
all 42321
imp 42322 89
imp 42323 89
imp 42317 42324
imp 42325 89
= 7 35131
imp 42327 89
all 42328
imp 42329 89
+ 35136 5
= 1393 42331
imp 42332 89
all 42333
imp 42334 89
imp 42335 89
imp 42330 42336
imp 42337 89
imp 42326 42338
imp 42076 42339
imp 42311 42340
imp 42107 42031
all 42342
all 42343
imp 1147 42137
imp 42000 42345
imp 42344 42346
all 42347
imp 675 42069
all 42349
all 42350
imp 40947 42175
imp 1155 42352
imp 42351 42353
all 42354
all 42355
= 1398 964
imp 42357 89
all 42358
imp 42359 89
imp 42360 89
imp 962 42361
imp 42362 89
imp 42122 42363
imp 675 42364
all 42365
all 42366
= 371 1061
imp 42368 89
all 42369
imp 42370 89
imp 42371 89
imp 1059 42372
imp 42373 89
imp 42374 42015
imp 1155 42375
imp 42367 42376
all 42377
all 42378
all 42379
imp 42160 971
imp 675 42381
all 42382
all 42383
imp 1162 42053
imp 1155 42385
imp 42384 42386
all 42387
all 42388
all 42389
all 42390
= 3172 1140
imp 42392 89
all 42393
imp 42394 89
imp 42395 89
imp 1138 42396
imp 42397 89
imp 42398 971
imp 675 42399
all 42400
all 42401
= 3229 964
imp 42403 89
all 42404
imp 42405 89
imp 42406 89
imp 962 42407
imp 42408 89
imp 1162 42409
imp 1155 42410
imp 42402 42411
all 42412
all 42413
all 42414
all 42415
all 42416
spec 1171 355 3652
spec 42417 295 42418
spec 42391 307 42419
spec 42380 279 42420
spec 42356 19538 42421
spec 42348 142 42422
spec 42341 17 42423
mp 42307 42424 3652
mp 33209 42425 42300
mp 323 42426 3652
mp 41593 42303 42427
+ 324 1
= 42429 33205
imp 42430 89
all 42431
imp 42432 89
+ 11543 1
= 42434 35478
imp 42435 89
all 42436
imp 42437 89
= 7 41626
imp 42439 89
all 42440
imp 42441 89
+ 41631 5
= 1173 42443
imp 42444 89
all 42445
imp 42446 89
imp 42447 89
imp 42442 42448
imp 42449 89
imp 35189 42450
imp 42438 42451
imp 42072 42452
spec 42145 286 42280
spec 42453 5 42454
mp 42034 42455 3652
= 42434 6
imp 42457 89
all 42458
imp 42459 89
imp 9996 42460
spec 190 286 3652
spec 42461 3229 42462
mp 8425 42463 3652
mp 42433 42456 42464
mp 339 42465 3652
mp 34835 42428 42466
* 11543 314
s 42468
= 7 42469
imp 42470 89
all 42471
imp 42472 89
* 1 42469
+ 42474 5
= 288 42475
imp 42476 89
all 42477
imp 42478 89
imp 42479 89
imp 42473 42480
imp 42481 89
imp 42482 41651
imp 42438 42483
imp 42311 42484
spec 42348 286 42422
spec 42485 1 42486
mp 42307 42487 3652
mp 42433 42488 42464
mp 354 42489 3652
mp 41581 42467 42490
intro 42491
= 9905 3160
imp 42493 89
all 42494
imp 42495 89
= 9268 5
imp 42497 89
all 42498
imp 42499 89
imp 16590 9996
imp 42500 42501
spec 225 142 3652
spec 42502 3229 42503
= 1328 6
imp 42505 89
all 42506
imp 42507 89
imp 42508 42500
spec 736 142 3652
spec 42509 3229 42510
mp 33209 42511 3652
mp 42496 42504 42512
mp 41569 42513 3652
mp 8425 42492 42514
mp 4043 3652 42515
intro 42516
= 5536 341
imp 42518 89
all 42519
imp 42520 89
+ 346 1173
= 314 42522
imp 42523 89
all 42524
imp 42525 89
imp 42526 89
imp 42521 42527
imp 42528 89
= 184 42469
imp 42530 89
all 42531
imp 42532 89
+ 42474 17
= 288 42534
imp 42535 89
all 42536
imp 42537 89
imp 42538 89
imp 42533 42539
imp 42540 89
imp 42482 119
imp 42541 42542
* 2108 288
s 42544
= 184 42545
imp 42546 89
all 42547
imp 42548 89
* 1 42545
+ 42550 17
= 295 42551
imp 42552 89
all 42553
imp 42554 89
imp 42555 89
imp 42549 42556
imp 42557 89
= 7 42545
imp 42559 89
all 42560
imp 42561 89
+ 42550 5
= 295 42563
imp 42564 89
all 42565
imp 42566 89
imp 42567 89
imp 42562 42568
imp 42569 89
imp 42570 119
imp 42558 42571
all 42572
* 305 295
s 42574
= 184 42575
imp 42576 89
all 42577
imp 42578 89
* 1 42575
+ 42580 17
= 355 42581
imp 42582 89
all 42583
imp 42584 89
imp 42585 89
imp 42579 42586
imp 42587 89
= 7 42575
imp 42589 89
all 42590
imp 42591 89
+ 42580 5
= 355 42593
imp 42594 89
all 42595
imp 42596 89
imp 42597 89
imp 42592 42598
imp 42599 89
imp 42600 119
imp 42588 42601
all 42602
all 42603
= 371 915
imp 42605 89
all 42606
imp 42607 89
imp 42608 89
imp 913 42609
imp 42610 89
= 371 1035
imp 42612 89
all 42613
imp 42614 89
imp 42615 89
imp 1034 42616
imp 42617 89
imp 42618 119
imp 42611 42619
all 42620
all 42621
all 42622
spec 1048 307 3652
spec 42623 279 42624
spec 42604 286 42625
spec 42573 1 42626
spec 42543 1398 42627
mp 354 42628 3652
+ 14766 1
s 6
* 42631 314
s 42632
= 42630 42633
imp 42634 89
all 42635
imp 42636 89
* 1 42633
+ 42638 1178
= 288 42639
imp 42640 89
all 42641
imp 42642 89
imp 42643 89
imp 42637 42644
imp 42645 89
subst 32733 142 3229 3652 32738
subst 42646 3229 142 42647 3652
mp 42529 42629 42648
subst 11916 1 1398 42649 4924
= 42630 4017
imp 42651 89
all 42652
imp 42653 89
imp 42654 89
imp 4122 42655
imp 42656 89
= 41658 4139
imp 42658 89
all 42659
imp 42660 89
imp 42661 89
all 42662
imp 42663 89
+ 1190 4129
= 41666 42665
imp 42666 89
all 42667
imp 42668 89
imp 42669 89
all 42670
imp 42671 89
imp 42672 89
imp 42664 42673
imp 42674 89
imp 42675 89
imp 42657 42676
imp 42677 89
= 42630 326
imp 42679 89
all 42680
imp 42681 89
+ 331 1178
= 295 42683
imp 42684 89
all 42685
imp 42686 89
imp 42687 89
imp 42682 42688
imp 42689 89
= 306 35176
imp 42691 89
all 42692
imp 42693 89
+ 35181 127
= 355 42695
imp 42696 89
all 42697
imp 42698 89
imp 42699 89
imp 42694 42700
imp 42701 89
imp 35189 634
imp 42702 42703
= 184 35269
imp 42705 89
all 42706
imp 42707 89
+ 35274 17
= 371 42709
imp 42710 89
all 42711
imp 42712 89
imp 42713 89
imp 42708 42714
imp 42715 89
imp 35282 119
imp 42716 42717
all 42718
* 305 371
s 42720
= 184 42721
imp 42722 89
all 42723
imp 42724 89
* 1 42721
+ 42726 17
= 1393 42727
imp 42728 89
all 42729
imp 42730 89
imp 42731 89
imp 42725 42732
imp 42733 89
= 7 42721
imp 42735 89
all 42736
imp 42737 89
+ 42726 5
= 1393 42739
imp 42740 89
all 42741
imp 42742 89
imp 42743 89
imp 42738 42744
imp 42745 89
imp 42746 119
imp 42734 42747
all 42748
all 42749
= 1398 915
imp 42751 89
all 42752
imp 42753 89
imp 42754 89
imp 913 42755
imp 42756 89
= 1398 1035
imp 42758 89
all 42759
imp 42760 89
imp 42761 89
imp 1034 42762
imp 42763 89
imp 42764 119
imp 42757 42765
all 42766
all 42767
all 42768
spec 1048 288 3652
spec 42769 314 42770
spec 42750 286 42771
spec 42719 5 42772
spec 42704 1173 42773
mp 339 42774 3652
+ 14892 1
* 42631 295
s 42777
= 42776 42778
imp 42779 89
all 42780
imp 42781 89
* 1 42778
+ 42783 1190
= 355 42784
imp 42785 89
all 42786
imp 42787 89
imp 42788 89
imp 42782 42789
imp 42790 89
subst 42791 3229 142 42647 3652
mp 42690 42775 42792
subst 508 5 1173 42793 7284
= 42776 4017
imp 42795 89
all 42796
imp 42797 89
imp 42798 42655
imp 42799 89
+ 2399 2219
+ 42801 4127
+ 3229 4129
= 42802 42803
imp 42804 89
all 42805
imp 42806 89
imp 42807 89
all 42808
imp 42809 89
+ 307 2230
+ 42811 4127
= 42812 42665
imp 42813 89
all 42814
imp 42815 89
imp 42816 89
all 42817
imp 42818 89
imp 42819 89
imp 42810 42820
imp 42821 89
imp 42822 89
imp 42800 42823
imp 42824 89
= 42776 309
imp 42826 89
all 42827
imp 42828 89
+ 315 1190
= 314 42830
imp 42831 89
all 42832
imp 42833 89
imp 42834 89
imp 42829 42835
imp 42836 89
= 287 42313
imp 42838 89
all 42839
imp 42840 89
+ 42318 142
= 288 42842
imp 42843 89
all 42844
imp 42845 89
imp 42846 89
imp 42841 42847
imp 42848 89
imp 42326 32316
imp 42849 42850
* 1245 288
s 42852
= 184 42853
imp 42854 89
all 42855
imp 42856 89
* 1 42853
+ 42858 17
= 295 42859
imp 42860 89
all 42861
imp 42862 89
imp 42863 89
imp 42857 42864
imp 42865 89
= 7 42853
imp 42867 89
all 42868
imp 42869 89
+ 42858 5
= 295 42871
imp 42872 89
all 42873
imp 42874 89
imp 42875 89
imp 42870 42876
imp 42877 89
imp 42878 119
imp 42866 42879
all 42880
spec 42604 142 42625
spec 42881 17 42882
spec 42851 1178 42883
mp 323 42884 3652
+ 19538 1
* 6 314
s 42887
= 42886 42888
imp 42889 89
all 42890
imp 42891 89
* 1 42888
+ 42893 3229
= 288 42894
imp 42895 89
all 42896
imp 42897 89
imp 42898 89
imp 42892 42899
imp 42900 89
* 33205 355
s 42902
= 42776 42903
imp 42904 89
all 42905
imp 42906 89
* 1 42903
+ 42908 1190
= 371 42909
imp 42910 89
all 42911
imp 42912 89
imp 42913 89
imp 42907 42914
imp 42915 89
+ 33205 1
= 42917 33205
imp 42918 89
all 42919
imp 42920 89
+ 35478 1
= 42922 35478
imp 42923 89
all 42924
imp 42925 89
* 35478 371
s 42927
= 7 42928
imp 42929 89
all 42930
imp 42931 89
* 1 42928
+ 42933 5
= 1393 42934
imp 42935 89
all 42936
imp 42937 89
imp 42938 89
imp 42932 42939
imp 42940 89
* 35478 314
s 42942
= 7 42943
imp 42944 89
all 42945
imp 42946 89
* 1 42943
+ 42948 5
= 288 42949
imp 42950 89
all 42951
imp 42952 89
imp 42953 89
imp 42947 42954
imp 42955 89
imp 42941 42956
imp 42926 42957
spec 42306 3229 3652
spec 42958 1178 42959
spec 107 19538 3652
mp 42921 42960 42961
mp 42916 42962 3652
subst 42901 3229 142 42647 42963
mp 42837 42885 42964
subst 483 17 1178 42965 16365
* 368 3160
+ 2230 42967
+ 42968 4127
= 42969 42803
imp 42970 89
all 42971
imp 42972 89
imp 42973 89
all 42974
imp 42975 89
+ 17 5118
+ 42977 4127
= 42978 42665
imp 42979 89
all 42980
imp 42981 89
imp 42982 89
all 42983
imp 42984 89
imp 42985 89
imp 42976 42986
imp 42987 89
imp 42988 89
imp 42800 42989
imp 42990 89
= 42886 290
imp 42992 89
all 42993
imp 42994 89
+ 296 3229
= 295 42996
imp 42997 89
all 42998
imp 42999 89
imp 43000 89
imp 42995 43001
imp 43002 89
= 281 35146
imp 43004 89
all 43005
imp 43006 89
+ 35151 279
= 355 43008
imp 43009 89
all 43010
imp 43011 89
imp 43012 89
imp 43007 43013
imp 43014 89
imp 42088 16422
imp 43015 43016
= 184 35239
imp 43018 89
all 43019
imp 43020 89
+ 35244 17
= 371 43022
imp 43023 89
all 43024
imp 43025 89
imp 43026 89
imp 43021 43027
imp 43028 89
= 7 35239
imp 43030 89
all 43031
imp 43032 89
+ 35244 5
= 371 43034
imp 43035 89
all 43036
imp 43037 89
imp 43038 89
imp 43033 43039
imp 43040 89
imp 43041 119
imp 43029 43042
all 43043
spec 42750 142 42771
spec 43044 127 43045
spec 43017 1190 43046
mp 304 43047 3652
* 6 295
s 43049
= 42917 43050
imp 43051 89
all 43052
imp 43053 89
* 1 43050
+ 43055 3160
= 355 43056
imp 43057 89
all 43058
imp 43059 89
imp 43060 89
imp 43054 43061
imp 43062 89
* 33205 1393
s 43064
= 42886 43065
imp 43066 89
all 43067
imp 43068 89
* 1 43065
+ 43070 3229
= 1398 43071
imp 43072 89
all 43073
imp 43074 89
imp 43075 89
imp 43069 43076
imp 43077 89
* 35478 1398
s 43079
= 7 43080
imp 43081 89
all 43082
imp 43083 89
* 1 43080
+ 43085 5
= 1173 43086
imp 43087 89
all 43088
imp 43089 89
imp 43090 89
imp 43084 43091
imp 43092 89
* 35478 295
s 43094
= 7 43095
imp 43096 89
all 43097
imp 43098 89
* 1 43095
+ 43100 5
= 355 43101
imp 43102 89
all 43103
imp 43104 89
imp 43105 89
imp 43099 43106
imp 43107 89
imp 43093 43108
imp 42926 43109
spec 42033 3229 3652
spec 43110 1190 43111
mp 42921 43112 42961
mp 43078 43113 3652
subst 43063 3229 142 42647 43114
mp 43003 43048 43115
subst 16389 127 1190 43116 16397
* 368 3229
+ 5118 43118
+ 43119 4018
+ 1190 4020
= 43120 43121
imp 43122 89
all 43123
imp 43124 89
imp 43125 89
all 43126
imp 43127 89
+ 3160 4983
+ 43129 4018
+ 1178 4020
= 43130 43131
imp 43132 89
all 43133
imp 43134 89
imp 43135 89
all 43136
imp 43137 89
imp 43138 89
imp 43128 43139
imp 43140 89
= 42630 3172
imp 43142 89
all 43143
imp 43144 89
= 5536 3172
imp 43146 89
all 43147
imp 43148 89
imp 43149 89
imp 43145 43150
imp 43151 89
mp 43152 3652 3652
mp 43141 43153 3652
intro 43154
subst 42991 1190 127 43117 43155
subst 42825 1178 17 42966 43156
subst 42678 1173 5 42794 43157
subst 41679 1398 1 42650 43158
mp 4043 3652 43159
intro 43160
mp 41569 42517 43161
intro 43162
dne 43163
intro 43164
intro 43165
intro 43166
intro 43167
intro 43168
gen 43169
gen 43170
gen 43171
gen 43172
gen 43173
mp 33215 3652 43174
mp 40840 3652 3652
mp 40852 43176 3652
intro 43177
mp 40855 43175 43178
intro 43179
mp 40858 41567 43180
intro 43181
mp 40861 41536 43182
intro 43183
mp 40864 41503 43184
intro 43185
mp 41501 41502 43186
intro 43187
mp 41390 41391 43188
intro 43189
mp 41348 41349 43190
intro 43191
intro 43192
mp 41121 3652 3652
intro 43194
intro 43195
mp 41123 3652 43196
intro 43197
dne 43198
mp 41121 43193 43199
intro 43200
mp 40852 3652 3652
intro 43202
intro 43203
mp 41123 3652 43204
intro 43205
dne 43206
mp 40852 43201 43207
intro 43208
mp 41124 43209 3652
mp 41291 3652 43210
intro 43211
gen 43212
mp 41126 3652 43213
intro 43214
dne 43215
mp 41225 3652 43216
intro 43217
gen 43218
mp 41129 41159 43219
intro 43220
dne 43221
intro 43222
mp 40895 3652 3652
intro 43224
intro 43225
mp 40897 3652 43226
intro 43227
dne 43228
mp 40895 43223 43229
intro 43230
mp 40888 3652 3652
intro 43232
intro 43233
mp 40897 3652 43234
intro 43235
dne 43236
mp 40888 43231 43237
intro 43238
mp 40898 43239 3652
mp 41114 3652 43240
intro 43241
gen 43242
mp 40900 3652 43243
intro 43244
dne 43245
mp 41048 3652 43246
intro 43247
gen 43248
mp 40903 40987 43249
intro 43250
dne 43251
intro 43252
mp 1261 3652 3652
intro 43254
intro 43255
mp 1263 3652 43256
intro 43257
dne 43258
mp 1261 43253 43259
intro 43260
mp 1244 3652 3652
intro 43262
intro 43263
mp 1263 3652 43264
intro 43265
dne 43266
mp 1244 43261 43267
intro 43268
mp 1264 3652 3652
intro 43270
intro 43271
mp 1266 3652 43272
intro 43273
dne 43274
mp 1264 43269 43275
intro 43276
mp 1226 3652 3652
intro 43278
intro 43279
mp 1266 3652 43280
intro 43281
dne 43282
mp 1226 43277 43283
intro 43284
mp 1267 3652 3652
intro 43286
intro 43287
mp 1269 3652 43288
intro 43289
dne 43290
mp 1267 43285 43291
intro 43292
mp 1269 3652 34463
intro 43294
dne 43295
mp 278 43293 43296
intro 43297
mp 1270 3652 3652
intro 43299
intro 43300
mp 1272 3652 43301
intro 43302
dne 43303
mp 1270 43298 43304
intro 43305
mp 1272 3652 34479
intro 43307
dne 43308
mp 262 43306 43309
intro 43310
mp 1273 43311 3652
mp 40876 3652 43312
intro 43313
gen 43314
mp 1275 3652 43315
intro 43316
dne 43317
mp 40828 3652 43318
intro 43319
gen 43320
mp 1278 3652 43321
intro 43322
dne 43323
mp 33114 3652 43324
intro 43325
gen 43326
mp 1281 3652 43327
intro 43328
dne 43329
mp 40792 3652 43330
intro 43331
gen 43332
mp 1284 3652 43333
intro 43334
dne 43335
intro 43336
intro 43337
intro 43338
gen 43339
gen 43340
gen 43341
gen 43342
gen 43343
gen 43344
mp 1392 40756 43345
intro 43346
* 305 314
s 43348
= 7 43349
imp 43350 89
all 43351
imp 43352 89
* 1 43349
+ 43354 5
= 288 43355
imp 43356 89
all 43357
imp 43358 89
imp 43359 89
imp 43353 43360
imp 43361 89
imp 43362 89
all 43363
imp 1147 89
all 43365
imp 43366 89
= 355 783
imp 43368 89
all 43369
imp 43370 89
imp 43371 89
imp 772 43372
imp 43373 89
imp 43374 89
all 43375
imp 43376 89
all 43377
spec 800 307 3652
spec 43378 279 43379
spec 43367 5 43380
= 184 43349
imp 43382 89
all 43383
imp 43384 89
+ 43354 17
= 288 43386
imp 43387 89
all 43388
imp 43389 89
imp 43390 89
imp 43385 43391
imp 43392 89
* 286 288
s 43394
= 7 43395
imp 43396 89
all 43397
imp 43398 89
* 1 43395
+ 43400 5
= 295 43401
imp 43402 89
all 43403
imp 43404 89
imp 43405 89
imp 43399 43406
imp 43407 89
* 286 307
s 43409
= 184 43410
imp 43411 89
all 43412
imp 43413 89
* 1 43410
+ 43415 17
= 314 43416
imp 43417 89
all 43418
imp 43419 89
imp 43420 89
imp 43414 43421
imp 43422 89
= 7 43410
imp 43424 89
all 43425
imp 43426 89
+ 43415 5
= 314 43428
imp 43429 89
all 43430
imp 43431 89
imp 43432 89
imp 43427 43433
imp 43434 89
imp 43435 119
imp 43423 43436
* 280 314
s 43438
= 184 43439
imp 43440 89
all 43441
imp 43442 89
* 1 43439
+ 43444 17
= 288 43445
imp 43446 89
all 43447
imp 43448 89
imp 43449 89
imp 43443 43450
imp 43451 89
= 7 43439
imp 43453 89
all 43454
imp 43455 89
+ 43444 5
= 288 43457
imp 43458 89
all 43459
imp 43460 89
imp 43461 89
imp 43456 43462
imp 43463 89
imp 43464 119
imp 43452 43465
all 43466
* 305 288
s 43468
= 184 43469
imp 43470 89
all 43471
imp 43472 89
* 1 43469
+ 43474 17
= 295 43475
imp 43476 89
all 43477
imp 43478 89
imp 43479 89
imp 43473 43480
imp 43481 89
= 7 43469
imp 43483 89
all 43484
imp 43485 89
+ 43474 5
= 295 43487
imp 43488 89
all 43489
imp 43490 89
imp 43491 89
imp 43486 43492
imp 43493 89
imp 43494 119
imp 43482 43495
all 43496
all 43497
= 355 915
imp 43499 89
all 43500
imp 43501 89
imp 43502 89
imp 913 43503
imp 43504 89
= 355 1035
imp 43506 89
all 43507
imp 43508 89
imp 43509 89
imp 1034 43510
imp 43511 89
imp 43512 119
imp 43505 43513
all 43514
all 43515
all 43516
spec 1048 279 3652
spec 43517 142 43518
spec 43498 17 43519
spec 43467 1 43520
spec 43437 5 43521
= 287 279
imp 43523 89
all 43524
imp 43525 89
imp 43408 43435
imp 43526 43527
imp 40947 1115
imp 1100 43529
all 43530
spec 43531 17 3652
spec 43528 1 43532
mp 39089 43533 3652
mp 43362 43534 3652
mp 32000 43522 43535
mp 32160 43536 3652
subst 43408 1 5 43537 3652
mp 43393 3652 43538
intro 43539
gen 43540
mp 43364 43381 43541
intro 43542
dne 43543
intro 43544
intro 43545
intro 43546
gen 43547
gen 43548
gen 43549
gen 43550
gen 43551
gen 43552
gen 43553
mp 1172 43347 43554
intro 43555
imp 825 752
imp 438 43557
all 43558
= 39298 5
imp 43560 89
all 43561
imp 43562 89
imp 43563 89
imp 43559 43564
imp 43565 89
imp 43566 89
imp 438 43567
imp 43568 89
imp 43569 89
all 43570
+ 307 127
+ 43572 1
= 43573 5
imp 43574 89
all 43575
imp 43576 89
imp 43577 89
imp 755 43578
imp 43579 89
imp 43580 89
imp 438 43581
imp 43582 89
imp 43583 89
all 43584
imp 43585 89
spec 765 128 3652
spec 43586 5 43587
= 287 2583
imp 43589 89
all 43590
imp 43591 89
+ 2588 142
= 17 43593
imp 43594 89
all 43595
imp 43596 89
imp 43597 89
imp 43592 43598
imp 43599 89
imp 2377 40920
all 43601
all 43602
imp 43603 89
imp 43600 43604
imp 43605 89
imp 43606 89
all 43607
imp 43608 89
imp 43609 89
all 43610
imp 43611 89
imp 1115 1068
imp 1100 43613
all 43614
all 43615
imp 43616 89
all 43617
imp 30117 89
all 43619
imp 43620 89
imp 43621 752
imp 438 43622
all 43623
imp 1147 1068
imp 2377 43625
all 43626
all 43627
imp 43628 89
all 43629
imp 43630 89
imp 42500 43631
imp 43624 43632
imp 438 43633
= 7635 5
imp 43635 89
all 43636
imp 43637 89
imp 40947 1068
imp 675 43639
all 43640
all 43641
imp 43642 89
all 43643
imp 43644 89
imp 43638 43645
imp 755 43646
imp 438 43647
all 43648
= 371 964
imp 43650 89
all 43651
imp 43652 89
imp 43653 89
imp 962 43654
imp 43655 89
imp 43656 1068
imp 675 43657
all 43658
all 43659
imp 43660 89
all 43661
imp 43662 89
imp 32042 43663
imp 755 43664
imp 438 43665
all 43666
all 43667
spec 1081 142 3652
spec 43668 127 43669
spec 43649 17 43670
spec 43634 1 43671
mp 438 43672 3652
mp 43559 43673 3652
= 9905 30541
imp 43675 89
all 43676
imp 43677 89
= 9268 43572
imp 43679 89
all 43680
imp 43681 89
imp 43577 42500
imp 43682 43683
= 7635 17
imp 43685 89
all 43686
imp 43687 89
imp 123 43638
imp 43688 43689
all 43690
spec 140 142 3652
spec 43691 26071 43692
spec 43684 1 43693
= 26071 26071
spec 43676 5 3652
refl 26071
law 43697
mp 43695 43696 43698
intro 43699
mp 43678 43694 43700
mp 43563 43701 3652
mp 39287 43674 43702
= 281 2768
imp 43704 89
all 43705
imp 43706 89
+ 2773 279
= 17 43708
imp 43709 89
all 43710
imp 43711 89
imp 43712 89
imp 43707 43713
imp 43714 89
imp 2732 40948
all 43716
all 43717
imp 43718 89
imp 43715 43719
imp 43720 89
imp 43721 89
all 43722
imp 43723 89
imp 43724 89
all 43725
imp 43726 89
= 287 6645
imp 43728 89
all 43729
imp 43730 89
+ 6650 142
= 5 43732
imp 43733 89
all 43734
imp 43735 89
imp 43736 89
imp 43731 43737
imp 43738 89
= 142 31355
imp 43740 89
all 43741
imp 43742 89
imp 43743 89
imp 31353 43744
imp 43745 89
= 127 31355
imp 43747 89
all 43748
imp 43749 89
imp 43750 89
imp 31353 43751
imp 43752 89
imp 43746 43753
imp 2377 43754
all 43755
all 43756
imp 43757 89
imp 43739 43758
imp 43759 89
imp 43760 89
all 43761
imp 43621 873
imp 438 43763
all 43764
= 8 307
imp 43766 89
all 43767
imp 43768 89
imp 43769 946
imp 438 43770
all 43771
* 1327 142
s 43773
= 184 43774
imp 43775 89
all 43776
imp 43777 89
* 1 43774
+ 43779 17
= 5 43780
imp 43781 89
all 43782
imp 43783 89
imp 43784 89
imp 43778 43785
imp 43786 89
= 279 964
imp 43788 89
all 43789
imp 43790 89
imp 43791 89
imp 962 43792
imp 43793 89
imp 43794 978
imp 2732 43795
all 43796
all 43797
imp 43798 89
imp 43787 43799
imp 43800 89
imp 43801 89
all 43802
imp 43803 89
imp 748 43804
imp 43772 43805
imp 488 43806
imp 748 829
imp 438 43808
all 43809
= 5 32153
imp 43811 89
all 43812
imp 43813 89
imp 43814 89
imp 32152 43815
imp 43816 89
= 307 1108
imp 43818 89
all 43819
imp 43820 89
imp 43821 89
imp 1106 43822
imp 43823 89
= 127 1108
imp 43825 89
all 43826
imp 43827 89
imp 43828 89
imp 1106 43829
imp 43830 89
imp 43824 43831
imp 675 43832
all 43833
all 43834
imp 43835 89
imp 43817 43836
imp 43837 89
imp 43838 89
all 43839
imp 43840 89
imp 825 43841
imp 43810 43842
imp 821 43843
all 43844
spec 994 1 3652
spec 993 5 43846
spec 43845 127 43847
spec 43807 17 43848
mp 513 43849 3652
mp 43765 43850 3652
= 43573 17
imp 43852 89
all 43853
imp 43854 89
= 128 43572
imp 43856 89
all 43857
imp 43858 89
+ 314 142
= 143 43860
imp 43861 89
all 43862
imp 43863 89
+ 43860 1
= 43865 5
imp 43866 89
all 43867
imp 43868 89
imp 43869 1053
imp 43864 43870
spec 40218 30541 40219
spec 43871 5 43872
= 30612 30541
spec 43857 279 3652
spec 30191 279 30192
mp 43874 43875 43876
intro 43877
mp 43859 43873 43878
mp 43855 43879 3652
mp 132 43851 43880
imp 42030 790
imp 3355 43882
all 43883
all 43884
imp 43885 89
imp 3386 43886
imp 43887 89
imp 43888 89
all 43889
imp 43890 89
imp 43891 89
all 43892
imp 43893 89
spec 43892 1 3652
imp 1147 43753
imp 2377 43896
all 43897
all 43898
imp 43899 89
imp 43739 43900
imp 43901 89
spec 43722 17 3652
mp 43739 3652 3652
= 279 31423
imp 43905 89
all 43906
imp 43907 89
imp 43908 89
imp 31421 43909
imp 43910 89
= 142 31423
imp 43912 89
all 43913
imp 43914 89
imp 43915 89
imp 31421 43916
imp 43917 89
imp 43911 43918
imp 2716 43919
= 279 1108
imp 43921 89
all 43922
imp 43923 89
imp 43924 89
imp 1106 43925
imp 43926 89
imp 43824 43927
imp 3355 43928
all 43929
spec 43930 5 3652
spec 43920 1 43931
mp 2377 43932 3652
imp 42600 43911
imp 2716 43934
imp 42030 43824
imp 3355 43936
all 43937
spec 43938 5 3652
spec 43935 1 43939
mp 2377 43940 3652
mp 1147 43941 3652
mp 43746 43933 43942
intro 43943
intro 43944
gen 43945
gen 43946
mp 43899 43904 43947
intro 43948
mp 43902 43903 43949
intro 43950
mp 43724 43895 43951
intro 43952
intro 43953
mp 43757 3652 3652
intro 43955
intro 43956
mp 43759 3652 43957
intro 43958
dne 43959
mp 43757 43954 43960
intro 43961
intro 43904
intro 43963
mp 43759 3652 43964
intro 43965
dne 43966
mp 43739 43962 43967
intro 43968
mp 43760 43969 3652
mp 43894 3652 43970
intro 43971
gen 43972
mp 43762 43881 43973
intro 43974
dne 43975
mp 43727 3652 43976
intro 43977
gen 43978
mp 43618 43703 43979
intro 43980
dne 43981
intro 43982
mp 43563 3652 3652
intro 43984
intro 43985
mp 43565 3652 43986
intro 43987
dne 43988
mp 43563 43983 43989
intro 43990
mp 43559 3652 3652
intro 43992
intro 43993
mp 43565 3652 43994
intro 43995
dne 43996
mp 43559 43991 43997
intro 43998
mp 43566 3652 3652
intro 44000
intro 44001
mp 43568 3652 44002
intro 44003
dne 44004
mp 43566 43999 44005
intro 44006
mp 438 3652 3652
intro 44008
intro 44009
mp 43568 3652 44010
intro 44011
dne 44012
mp 438 44007 44013
intro 44014
mp 43569 44015 3652
mp 43612 3652 44016
intro 44017
gen 44018
mp 43571 43588 44019
intro 44020
dne 44021
gen 44022
gen 44023
gen 44024
gen 44025
mp 1132 43556 44026
intro 44027
imp 1115 43753
imp 1722 44029
all 44030
all 44031
imp 44032 89
all 44033
imp 44034 89
imp 748 44035
all 44036
spec 44036 5 3652
mp 37543 44038 37569
intro 44039
= 184 286
imp 44041 89
all 44042
imp 44043 89
imp 44044 44029
all 44045
all 44046
imp 44047 89
all 44048
imp 44049 89
imp 467 44050
imp 44036 44051
all 44052
= 2 17
imp 44054 89
all 44055
imp 44056 89
imp 1924 1069
all 44058
all 44059
imp 44060 89
all 44061
imp 44062 89
imp 44057 44063
ind 44036
= 0 783
imp 44066 89
all 44067
imp 44068 89
imp 44069 89
imp 772 44070
imp 44071 89
imp 31362 44072
imp 1924 44073
all 44074
all 44075
spec 44061 0 3652
= 306 0
imp 44078 89
all 44079
imp 44080 89
imp 112 31491
imp 44081 44082
spec 31504 0 31505
spec 44083 5 44084
mp 1924 44085 3652
spec 112 5 3652
mp 44057 44086 44087
mp 39162 39163 44088
intro 44089
dne 44090
intro 44091
intro 44092
gen 44093
gen 44094
mp 44076 44077 44095
intro 44096
intro 44097
mp 44064 44065 44098
mp 748 3652 3652
= 184 280
imp 44101 89
all 44102
imp 44103 89
imp 1147 978
imp 44104 44105
all 44106
all 44107
imp 44108 89
all 44109
imp 44110 89
imp 31430 89
all 44112
imp 1115 89
all 44114
imp 44115 89
= 295 783
imp 44117 89
all 44118
imp 44119 89
imp 44120 89
imp 772 44121
imp 44122 89
imp 44123 89
all 44124
imp 44125 89
all 44126
spec 800 279 3652
spec 44127 142 44128
spec 44116 5 44129
imp 40947 43831
imp 2515 44131
all 44132
all 44133
imp 44134 89
all 44135
imp 44136 89
* 286 279
s 44138
= 184 44139
imp 44140 89
all 44141
imp 44142 89
* 1 44139
+ 44144 17
= 5 44145
imp 44146 89
all 44147
imp 44148 89
imp 44149 89
imp 44143 44150
imp 44151 89
imp 43927 43831
imp 1100 44153
all 44154
all 44155
imp 44156 89
imp 44152 44157
imp 44158 89
imp 44159 89
all 44160
imp 43621 1789
imp 438 44162
all 44163
= 184 309
imp 44165 89
all 44166
imp 44167 89
+ 315 17
= 5 44169
imp 44170 89
all 44171
imp 44172 89
imp 44173 89
imp 44168 44174
imp 44175 89
= 307 1140
imp 44177 89
all 44178
imp 44179 89
imp 44180 89
imp 1138 44181
imp 44182 89
= 127 1140
imp 44184 89
all 44185
imp 44186 89
imp 44187 89
imp 1138 44188
imp 44189 89
imp 44183 44190
imp 2377 44191
all 44192
all 44193
imp 44194 89
imp 44176 44195
imp 44196 89
imp 44197 89
all 44198
imp 44199 89
imp 43621 44200
imp 44164 44201
imp 2808 44202
imp 748 37172
imp 438 44204
all 44205
= 5 43386
imp 44207 89
all 44208
imp 44209 89
imp 44210 89
imp 43385 44211
imp 44212 89
= 314 40940
imp 44214 89
all 44215
imp 44216 89
imp 44217 89
imp 40938 44218
imp 44219 89
= 127 40940
imp 44221 89
all 44222
imp 44223 89
imp 44224 89
imp 40938 44225
imp 44226 89
imp 44220 44227
imp 675 44228
all 44229
all 44230
imp 44231 89
imp 44213 44232
imp 44233 89
imp 44234 89
all 44235
imp 44236 89
imp 43769 44237
imp 44206 44238
imp 1892 44239
all 44240
= 288 964
imp 44242 89
all 44243
imp 44244 89
imp 44245 89
imp 962 44246
imp 44247 89
imp 44248 978
imp 675 44249
all 44250
all 44251
imp 44252 89
imp 956 44253
imp 44254 89
imp 44255 89
all 44256
imp 44257 89
imp 748 44258
imp 949 44259
imp 488 44260
all 44261
all 44262
spec 994 5 3652
spec 44263 127 44264
spec 44241 17 44265
spec 44203 1 44266
mp 821 44267 3652
= 8 314
imp 44269 89
all 44270
imp 44271 89
imp 44272 1789
imp 438 44273
spec 44274 1 3652
mp 438 44275 3652
= 143 307
imp 44277 89
all 44278
imp 44279 89
imp 39287 123
imp 37645 44281
spec 140 1 3652
spec 139 127 44283
spec 44282 279 44284
mp 825 44285 3652
mp 44280 44286 3652
mp 43769 44276 44287
intro 44288
intro 44289
gen 44290
mp 832 44268 44291
= 7635 142
imp 44293 89
all 44294
imp 44295 89
= 25 288
imp 44297 89
all 44298
imp 44299 89
imp 32042 123
imp 44300 44301
spec 139 307 44283
spec 44302 127 44303
* 286 314
s 44305
= 7 44306
imp 44307 89
all 44308
imp 44309 89
* 1 44306
+ 44311 5
= 288 44312
imp 44313 89
all 44314
imp 44315 89
imp 44316 89
imp 44310 44317
imp 44318 89
= 8 288
imp 44320 89
all 44321
imp 44322 89
imp 44319 44323
= 8 295
imp 44325 89
all 44326
imp 44327 89
imp 1147 44328
all 44329
= 8 355
imp 44331 89
all 44332
imp 44333 89
imp 43374 44334
all 44335
all 44336
spec 999 307 3652
spec 44337 279 44338
spec 44330 17 44339
spec 44324 1 44340
mp 31430 44341 3652
mp 44272 44304 44342
mp 44296 44343 3652
mp 825 44292 44344
imp 42030 44190
imp 2642 44346
all 44347
all 44348
imp 44349 89
all 44350
imp 44351 89
spec 44350 1 3652
= 5 279
imp 44354 89
= 307 43487
imp 44356 89
all 44357
imp 44358 89
imp 44359 89
imp 43486 44360
imp 44361 89
= 142 43487
imp 44363 89
all 44364
imp 44365 89
imp 44366 89
imp 43486 44367
imp 44368 89
imp 44362 44369
imp 2370 44370
= 279 40940
imp 44372 89
all 44373
imp 44374 89
imp 44375 89
imp 40938 44376
imp 44377 89
imp 44220 44378
imp 2732 44379
all 44380
spec 44381 5 3652
spec 44371 1 44382
mp 1100 44383 3652
* 305 355
s 44385
= 7 44386
imp 44387 89
all 44388
imp 44389 89
* 1 44386
+ 44391 5
= 371 44392
imp 44393 89
all 44394
imp 44395 89
imp 44396 89
imp 44390 44397
imp 44398 89
imp 44399 44362
imp 2370 44400
imp 42068 44220
imp 2732 44402
all 44403
spec 44404 5 3652
spec 44401 1 44405
mp 1100 44406 3652
mp 40947 44407 3652
mp 43927 44384 44408
intro 44409
imp 635 31491
imp 136 44411
spec 225 5 3652
spec 44412 279 44413
= 306 6
imp 44415 89
all 44416
imp 44417 89
imp 44418 136
spec 736 5 3652
spec 44419 279 44420
mp 2515 44421 3652
mp 30116 44414 44422
mp 44355 44423 3652
mp 1100 44410 44424
mp 43831 3652 44425
intro 44426
* 6 288
s 44428
= 184 44429
imp 44430 89
all 44431
imp 44432 89
* 1 44429
+ 44434 17
= 142 44435
imp 44436 89
all 44437
imp 44438 89
imp 44439 89
imp 44433 44440
imp 44441 89
subst 508 5 279 3652 7284
= 142 42871
imp 44444 89
all 44445
imp 44446 89
imp 44447 89
imp 42870 44448
imp 44449 89
imp 43041 16422
imp 35252 44451
= 184 35331
imp 44453 89
all 44454
imp 44455 89
+ 35336 17
= 1393 44457
imp 44458 89
all 44459
imp 44460 89
imp 44461 89
imp 44456 44462
imp 44463 89
= 7 35331
imp 44465 89
all 44466
imp 44467 89
+ 35336 5
= 1393 44469
imp 44470 89
all 44471
imp 44472 89
imp 44473 89
imp 44468 44474
imp 44475 89
imp 44476 119
imp 44464 44477
all 44478
* 305 1393
s 44480
= 184 44481
imp 44482 89
all 44483
imp 44484 89
* 1 44481
+ 44486 17
= 1398 44487
imp 44488 89
all 44489
imp 44490 89
imp 44491 89
imp 44485 44492
imp 44493 89
= 7 44481
imp 44495 89
all 44496
imp 44497 89
+ 44486 5
= 1398 44499
imp 44500 89
all 44501
imp 44502 89
imp 44503 89
imp 44498 44504
imp 44505 89
imp 44506 119
imp 44494 44507
all 44508
all 44509
= 1173 915
imp 44511 89
all 44512
imp 44513 89
imp 44514 89
imp 913 44515
imp 44516 89
= 1173 1035
imp 44518 89
all 44519
imp 44520 89
imp 44521 89
imp 1034 44522
imp 44523 89
imp 44524 119
imp 44517 44525
all 44526
all 44527
all 44528
spec 1048 295 3652
spec 44529 288 44530
spec 44510 279 44531
spec 44479 127 44532
spec 44452 1 44533
mp 35159 44534 3652
mp 42088 44535 3652
subst 44450 127 1 44536 3652
intro 44537
* 6 355
s 44539
= 184 44540
imp 44541 89
all 44542
imp 44543 89
* 1 44540
+ 44545 17
= 371 44546
imp 44547 89
all 44548
imp 44549 89
imp 44550 89
imp 44544 44551
imp 44552 89
subst 32704 279 5 44443 32710
subst 44553 5 279 44554 3652
mp 42088 44538 44555
subst 44442 279 5 44443 44556
mp 43831 3652 44557
intro 44558
mp 44355 44427 44559
intro 44560
dne 44561
intro 44562
intro 44563
gen 44564
gen 44565
mp 44134 44353 44566
intro 44567
intro 44568
mp 44156 3652 3652
intro 44570
intro 44571
mp 44158 3652 44572
intro 44573
dne 44574
mp 44156 44569 44575
intro 44576
mp 44152 3652 3652
intro 44578
intro 44579
mp 44158 3652 44580
intro 44581
dne 44582
mp 44152 44577 44583
intro 44584
mp 44159 44585 3652
mp 44352 3652 44586
intro 44587
gen 44588
mp 44161 44345 44589
intro 44590
dne 44591
mp 44137 3652 44592
intro 44593
gen 44594
mp 44113 44130 44595
intro 44596
dne 44597
mp 44111 3652 44598
intro 44599
gen 44600
mp 44034 44100 44601
intro 44602
dne 44603
intro 44604
imp 201 123
imp 39216 44606
spec 139 208 44283
spec 44607 17 44608
spec 117 1 3652
mp 117 44609 44610
mp 467 44611 3652
mp 748 44605 44612
intro 44613
intro 44614
gen 44615
mp 44053 44099 44616
mp 44037 44040 44617
intro 44618
intro 44619
intro 44620
gen 44621
gen 44622
gen 44623
gen 44624
mp 1082 44028 44625
intro 44626
+ 923 5
= 44628 279
imp 44629 89
all 44630
imp 44631 89
imp 44632 89
imp 1034 44633
imp 44634 89
+ 923 17
= 44636 279
imp 44637 89
all 44638
imp 44639 89
imp 44640 89
imp 913 44641
imp 44642 89
= 306 44139
imp 44644 89
all 44645
imp 44646 89
* 44139 1
+ 44648 127
= 44649 307
imp 44650 89
all 44651
imp 44652 89
imp 44653 89
imp 44647 44654
imp 44655 89
= 7 44139
imp 44657 89
all 44658
imp 44659 89
+ 44648 5
= 44661 307
imp 44662 89
all 44663
imp 44664 89
imp 44665 89
imp 44660 44666
imp 44667 89
imp 44668 634
imp 44656 44669
* 309 1
+ 44671 17
= 44672 314
imp 44673 89
all 44674
imp 44675 89
imp 44676 89
imp 44168 44677
imp 44678 89
= 7 309
imp 44680 89
all 44681
imp 44682 89
+ 44671 5
= 44684 314
imp 44685 89
all 44686
imp 44687 89
imp 44688 89
imp 44683 44689
imp 44690 89
imp 44691 119
imp 44679 44692
all 44693
= 1005 288
imp 44695 89
all 44696
imp 44697 89
imp 44698 89
imp 1004 44699
imp 44700 89
= 451 288
imp 44702 89
all 44703
imp 44704 89
imp 44705 89
imp 449 44706
imp 44707 89
imp 44708 119
imp 44701 44709
all 44710
all 44711
spec 1024 142 3652
spec 44712 767 44713
spec 44694 5 44714
spec 44670 1 44715
+ 44144 5
= 307 44717
imp 44718 89
all 44719
imp 44720 89
imp 44721 89
imp 44660 44722
imp 44723 89
imp 44724 44668
* 958 1
+ 44726 5
= 44727 314
imp 44728 89
all 44729
imp 44730 89
imp 44731 89
imp 962 44732
imp 44733 89
imp 971 44734
all 44735
= 288 783
imp 44737 89
all 44738
imp 44739 89
imp 44740 89
imp 772 44741
imp 44742 89
= 774 288
imp 44744 89
all 44745
imp 44746 89
imp 44747 89
imp 772 44748
imp 44749 89
imp 44743 44750
all 44751
all 44752
spec 1029 142 3652
spec 44753 127 44754
spec 44736 17 44755
spec 44725 5 44756
mp 922 44757 3652
mp 44643 44716 44758
spec 44725 1 44756
mp 1042 44760 3652
mp 44635 44759 44761
intro 44762
intro 44763
gen 44764
gen 44765
gen 44766
gen 44767
gen 44768
mp 1049 44627 44769
intro 44770
mp 772 3652 3652
intro 44772
intro 44773
mp 789 3652 44774
intro 44775
dne 44776
mp 772 3652 44777
mp 787 3652 3652
intro 44779
intro 44780
mp 789 3652 44781
intro 44782
dne 44783
spec 44638 1 3652
* 881 5
+ 44786 17
= 44787 1
subst 32733 142 783 3652 32738
= 44787 42
= 923 914
spec 66 768 3652
spec 44791 1 44792
refl 774
law 44794
subst 44790 773 782 44793 44795
subst 44788 783 142 44789 44796
mp 775 44785 44797
intro 44798
mp 44640 3652 44799
intro 44800
gen 44801
mp 786 44784 44802
intro 44803
dne 44804
mp 778 44778 44805
intro 44806
intro 44807
gen 44808
gen 44809
gen 44810
gen 44811
mp 1030 44771 44812
intro 44813
imp 604 89
all 44815
= 127 17
+ 599 17
= 600 44818
= 26109 30169
= 142 127
imp 44820 44821
= 9906 13
imp 44823 16421
all 44824
spec 46 127 3652
spec 44825 17 44826
spec 44822 599 44827
+ 31841 142
= 44829 1
* 280 1
+ 44831 127
+ 31841 127
= 44832 44833
= 306 280
imp 44835 89
all 44836
imp 44837 89
= 287 1327
imp 44839 89
all 44840
imp 44841 89
+ 2582 127
= 44843 307
+ 44831 142
= 44845 307
imp 44846 219
imp 44844 44847
imp 44842 44848
= 281 1245
imp 44850 89
all 44851
imp 44852 89
+ 2767 142
= 44854 314
* 1327 1
+ 44856 279
= 44857 314
imp 44858 219
imp 44855 44859
imp 44853 44860
all 44861
= 1328 1227
imp 44863 89
all 44864
imp 44865 89
+ 1461 279
= 44867 288
* 1245 1
+ 44869 17
= 44870 288
imp 44871 219
imp 44868 44872
imp 44866 44873
all 44874
all 44875
= 287 1229
imp 44877 89
all 44878
imp 44879 89
+ 3446 127
= 44881 295
* 1227 1
+ 44883 17
= 44884 295
imp 44885 219
imp 44882 44886
imp 44880 44887
all 44888
all 44889
all 44890
= 600 355
= 603 355
imp 44893 219
imp 44892 44894
imp 598 44895
all 44896
all 44897
all 44898
all 44899
spec 612 279 3652
spec 44900 142 44901
spec 44891 17 44902
spec 44876 127 44903
spec 44862 1 44904
spec 44849 5 44905
mp 44838 44906 3652
mp 604 44907 3652
mp 601 44908 3652
mp 123 39062 44909
= 281 1327
imp 44911 89
all 44912
imp 44913 89
= 44829 307
= 44832 307
imp 44916 748
imp 44915 44917
imp 44914 44918
= 1328 1245
imp 44920 89
all 44921
imp 44922 89
+ 2767 279
= 44924 314
+ 44856 142
= 44926 314
imp 44927 219
imp 44925 44928
imp 44923 44929
all 44930
= 1246 1227
imp 44932 89
all 44933
imp 44934 89
+ 1461 307
= 44936 288
imp 44937 44872
imp 44935 44938
all 44939
all 44940
spec 44891 127 44902
spec 44941 17 44942
spec 44931 5 44943
spec 44919 1 44944
mp 598 44945 3652
mp 601 44946 3652
mp 604 44947 3652
mp 219 44910 44948
subst 508 5 1 44949 7284
subst 11916 1 5 44950 4924
refl 44818
law 44952
subst 44834 5 1 44951 44953
= 1 44843
refl 603
law 44956
subst 44955 603 279 3652 44957
subst 16698 603 44818 44954 44958
subst 44830 279 44818 44959 3652
mp 44819 44828 44960
mp 44817 3652 44961
intro 44962
gen 44963
mp 44816 3652 44964
intro 44965
dne 44966
mp 37 3652 44967
intro 44968
gen 44969
mp 1008 3652 44970
intro 44971
dne 44972
intro 44973
mp 1016 3652 3652
intro 44975
intro 44976
mp 1018 3652 44977
intro 44978
dne 44979
mp 1016 44974 44980
intro 44981
mp 449 3652 3652
intro 44983
intro 44984
mp 1018 3652 44985
intro 44986
dne 44987
mp 449 44982 44988
intro 44989
mp 1019 44990 3652
intro 44991
mp 1009 3652 3652
intro 44993
intro 44994
mp 1011 3652 44995
intro 44996
dne 44997
mp 1009 44992 44998
intro 44999
mp 1004 3652 3652
intro 45001
intro 45002
mp 1011 3652 45003
intro 45004
dne 45005
mp 1004 45000 45006
intro 45007
mp 1012 45008 3652
intro 45009
intro 45010
gen 45011
gen 45012
gen 45013
gen 45014
mp 1025 44814 45015
intro 45016
+ 5 782
= 45018 142
spec 37643 782 3652
* 5 881
+ 17 45021
= 45022 1
spec 39095 782 39846
subst 45023 783 142 44789 45024
mp 45019 45020 45025
intro 45026
mp 37645 3652 45027
intro 45028
gen 45029
mp 786 44784 45030
intro 45031
dne 45032
intro 45033
gen 45034
gen 45035
gen 45036
gen 45037
mp 1000 45017 45038
intro 45039
* 6 279
s 45041
* 45042 1
* 44139 17
s 45044
= 45043 45045
imp 45046 89
all 45047
imp 45048 89
imp 563 45049
all 45050
imp 45051 89
all 45052
imp 219 829
imp 438 45054
all 45055
* 6 307
s 45057
* 45058 1
* 31417 17
s 45060
= 45059 45061
imp 45062 89
all 45063
imp 45064 89
imp 467 45065
all 45066
imp 45067 89
all 45068
imp 45069 89
imp 45056 45070
imp 821 45071
spec 895 17 3652
spec 45072 5 45073
mp 488 45074 3652
mp 949 45075 3652
+ 44144 127
= 5 45077
imp 45078 89
all 45079
imp 45080 89
imp 45081 89
imp 44647 45082
imp 45083 89
imp 1115 43831
imp 1100 45085
all 45086
all 45087
imp 45088 89
imp 45084 45089
imp 45090 89
imp 45091 89
all 45092
imp 45093 89
s 44786
* 880 279
+ 45096 17
* 45095 45097
+ 279 45098
= 45099 915
imp 45100 89
all 45101
imp 45102 89
imp 45103 89
imp 913 45104
imp 45105 89
* 309 127
s 45107
* 308 314
+ 45109 142
* 45108 45110
+ 314 45111
= 45112 964
imp 45113 89
all 45114
imp 45115 89
imp 45116 89
imp 962 45117
imp 45118 89
imp 971 45119
imp 675 45120
all 45121
all 45122
imp 45123 89
imp 45106 45124
imp 45125 89
s 773
* 767 142
+ 45128 5
* 45127 45129
+ 142 45130
spec 45092 45131 3652
= 25 880
imp 45133 89
all 45134
imp 45135 89
imp 136 44418
spec 190 5 3652
spec 45137 767 45138
= 143 880
imp 45140 89
all 45141
imp 45142 89
= 128 279
imp 45144 89
all 45145
imp 45146 89
imp 39287 136
imp 45147 45148
spec 39229 127 39230
spec 45149 767 45150
mp 37563 45151 3652
+ 28030 1
= 45153 880
imp 45154 89
all 45155
imp 45156 89
= 143 28030
imp 45158 89
all 45159
imp 45160 89
= 9905 9261
imp 45162 89
all 45163
imp 45164 89
+ 9261 1
= 45166 5
imp 45167 89
all 45168
imp 45169 89
imp 45170 39287
imp 45165 45171
imp 123 42500
imp 30122 45173
all 45174
spec 140 127 3652
spec 45175 248 45176
spec 45172 767 45177
= 127 248
spec 39963 248 39964
= 1 28030
refl 248
law 45182
subst 45181 248 127 28035 45183
mp 45179 45180 45184
mp 45161 45178 45185
= 263 305
imp 45187 89
all 45188
imp 45189 89
= 263 286
imp 45191 89
all 45192
imp 45193 89
= 45166 599
imp 45195 89
all 45196
imp 45197 89
imp 39287 45198
imp 45194 45199
= 263 280
imp 45201 89
all 45202
imp 45203 89
+ 10291 1
= 45205 2582
imp 45206 89
all 45207
imp 45208 89
imp 123 45209
imp 45204 45210
all 45211
= 45205 163
imp 45213 89
all 45214
imp 45215 89
imp 123 45216
imp 488 45217
all 45218
all 45219
spec 172 51 3652
spec 45220 183 45221
spec 45212 127 45222
spec 45200 127 45223
spec 444 17 3652
mp 45190 45224 45225
spec 107 127 3652
mp 39283 45226 45227
mp 45157 45186 45228
mp 45143 45152 45229
mp 45136 45139 45230
mp 913 3652 45231
* 1 45129
+ 45233 142
* 45234 768
+ 45235 5
= 45131 45236
spec 45101 45234 3652
s 923
* 45239 45097
+ 279 45240
* 1 45097
+ 45242 279
* 45243 881
+ 45244 17
= 45241 45245
s 44648
* 44138 307
+ 45248 5
* 45247 45249
+ 307 45250
* 1 45249
+ 45252 307
* 45253 44139
+ 45254 5
= 45251 45255
all 45256
s 44671
* 308 17
+ 45259 5
* 45258 45260
+ 17 45261
* 1 45260
+ 45263 17
* 45264 309
+ 45265 5
= 45262 45266
all 45267
all 45268
spec 908 767 3652
spec 45269 142 45270
spec 45257 5 45271
spec 45246 1 45272
mp 45237 45238 45273
intro 45274
mp 45103 45232 45275
intro 45276
mp 45106 3652 45277
= 44726 45111
imp 45279 89
all 45280
imp 45281 89
* 43349 1
= 45283 5
imp 45284 89
all 45285
imp 45286 89
= 18185 43386
imp 45288 89
all 45289
imp 45290 89
imp 45291 89
imp 43385 45292
imp 45293 89
imp 45287 45294
imp 43393 45295
+ 45248 127
* 45045 45297
= 184 43395
imp 45299 89
all 45300
imp 45301 89
+ 43400 17
= 295 45303
imp 45304 89
all 45305
imp 45306 89
imp 45307 89
imp 45302 45308
imp 45309 89
* 43395 1
= 45311 5
imp 45312 89
all 45313
imp 45314 89
= 6709 45303
imp 45316 89
all 45317
imp 45318 89
imp 45319 89
imp 45302 45320
imp 45321 89
imp 45315 45322
imp 45310 45323
all 45324
* 42575 1
= 45326 5
imp 45327 89
all 45328
imp 45329 89
= 21380 42581
imp 45331 89
all 45332
imp 45333 89
imp 45334 89
imp 42579 45335
imp 45336 89
imp 45330 45337
imp 42588 45338
all 45339
all 45340
+ 371 5
= 45342 915
imp 45343 89
all 45344
imp 45345 89
imp 45346 89
imp 913 45347
imp 45348 89
imp 927 45349
imp 42611 45350
all 45351
all 45352
all 45353
spec 941 307 3652
spec 45354 279 45355
spec 45341 5 45356
spec 45325 1 45357
spec 45296 45298 45358
mp 971 45359 3652
= 44726 45108
imp 45361 89
all 45362
imp 45363 89
* 42313 142
s 45365
= 45283 45366
imp 45367 89
all 45368
imp 45369 89
* 45366 5
= 45283 45371
imp 45372 89
all 45373
imp 45374 89
imp 45370 45375
= 45311 17
imp 45377 89
all 45378
imp 45379 89
= 45311 69
imp 45381 89
all 45382
imp 45383 89
imp 45380 45384
all 45385
spec 733 45042 3652
spec 45386 45045 45387
spec 45376 45297 45388
* 42888 1
= 45390 45366
imp 45391 89
all 45392
imp 45393 89
imp 1289 45394
spec 45395 5 3652
mp 675 45396 3652
mp 45364 45389 45397
mp 45282 45360 45398
intro 45399
intro 45400
gen 45401
gen 45402
mp 45123 45278 45403
intro 45404
mp 45126 45132 45405
intro 45406
mp 45094 3652 45407
intro 45408
gen 45409
mp 45053 45076 45410
intro 45411
dne 45412
intro 45413
intro 45414
intro 45415
gen 45416
gen 45417
gen 45418
gen 45419
mp 995 45040 45420
intro 45421
mp 913 3652 3652
intro 45423
intro 45424
mp 921 3652 45425
intro 45426
dne 45427
mp 913 3652 45428
mp 919 3652 3652
intro 45430
intro 45431
mp 921 3652 45432
intro 45433
dne 45434
= 23327 45077
imp 45436 89
all 45437
imp 45438 89
= 44648 17
imp 45440 89
all 45441
+ 314 127
+ 315 142
= 45443 45444
imp 45445 89
all 45446
imp 45447 89
* 8 44139
+ 45449 127
= 23327 45450
spec 45446 8 3652
* 18 309
+ 45453 142
= 30169 45454
* 5 44139
+ 45456 127
= 1 314
refl 307
law 45459
subst 45458 307 45457 3652 45460
* 17 309
+ 45462 142
+ 45463 1
= 45464 45454
* 309 5
= 1 45466
refl 44648
law 45468
subst 45467 44648 17 3652 45469
subst 483 17 44648 45470 16365
+ 45463 45466
= 45472 1
* 1 2951
* 5 2951
+ 30747 127
+ 45475 45476
+ 5 45477
+ 21907 45478
+ 45474 45479
+ 1 45480
= 1 45454
= 45454 1
+ 45475 30747
+ 5 45484
+ 21907 45485
+ 45474 45486
+ 1 45487
+ 45488 127
* 5 8249
* 17 8249
+ 45491 30752
+ 17 45492
+ 2474 45493
+ 45490 45494
+ 5 45495
+ 45496 142
= 45497 1
+ 45487 127
+ 1 45499
+ 45495 142
+ 5 45501
= 45502 8
= 45501 1
+ 45486 127
+ 45474 45505
+ 45494 142
+ 45490 45507
+ 45490 1
= 45508 45509
= 45507 1
+ 45485 127
+ 21907 45512
+ 45493 142
+ 2474 45514
= 45515 30666
= 45514 1
+ 45484 127
+ 5 45518
+ 45492 142
+ 17 45520
= 45521 25
+ 45492 1
+ 45491 30758
= 45523 45524
* 127 8406
+ 45526 5
+ 45527 1
+ 45526 8
= 45528 45529
all 45530
spec 23 45475 3652
spec 45531 30747 45532
spec 45525 127 45533
refl 45519
law 45535
subst 45522 45518 45477 45534 45536
+ 45493 1
+ 17 45523
= 45538 45539
+ 127 8
= 174 45541
all 45542
spec 23 5 3652
spec 45543 45484 45544
spec 45540 127 45545
subst 45517 45519 45478 45537 45546
refl 45513
law 45548
subst 45516 45512 45478 45547 45549
+ 45494 1
+ 2474 45538
= 45551 45552
spec 30725 45485 30726
spec 45553 127 45554
subst 45511 45513 45479 45550 45555
refl 45506
law 45557
subst 45510 45505 45479 45556 45558
+ 45495 1
+ 45490 45551
= 45560 45561
* 17 8406
+ 45563 5
+ 45564 1
+ 45563 8
= 45565 45566
all 45567
spec 23 45474 3652
spec 45568 45486 45569
spec 45562 127 45570
subst 45504 45506 45480 45559 45571
refl 45500
law 45573
subst 45503 45499 45480 45572 45574
+ 45496 1
+ 5 45560
= 45576 45577
spec 23 1 3652
spec 22 45487 45579
spec 45578 127 45580
subst 45498 45500 45481 45575 45581
= 45454 26109
= 45453 1
+ 2951 279
+ 51 45585
* 13 45586
+ 8249 307
+ 51 45588
* 39140 45589
= 45590 1
+ 45474 21907
+ 1 45592
+ 45593 45485
+ 45490 2474
+ 5 45595
+ 45596 45493
= 45597 1
+ 45592 45485
+ 1 45599
+ 45595 45493
+ 5 45601
= 45602 8
+ 45595 1
+ 45490 30666
= 45604 45605
spec 45568 21907 45569
spec 45606 45485 45607
refl 45600
law 45609
subst 45603 45599 45487 45608 45610
+ 45596 1
+ 5 45604
= 45612 45613
spec 22 45592 45579
spec 45614 45485 45615
subst 45598 45600 45488 45611 45616
* 1 45586
* 5 45586
+ 45618 45619
* 5 45589
* 17 45589
+ 45621 45622
= 45623 1
+ 45593 45619
+ 45596 45622
= 45626 45612
= 45622 1
* 5 45585
+ 10253 45629
* 17 45588
+ 3027 45631
= 45632 1
+ 5 45629
+ 17 45631
= 45635 25
+ 8249 1
* 17 45637
+ 45491 70
= 45638 45639
spec 10276 2951 10277
spec 45640 279 45641
refl 45634
law 45643
subst 45636 45629 45484 45642 45644
+ 1 45631
= 45632 45646
refl 45630
law 45648
subst 45647 10253 5 10260 45649
subst 45633 45634 45485 45645 45650
spec 10272 45585 10278
subst 45628 45630 45485 45651 45652
refl 45625
law 45654
subst 45627 45619 45485 45653 45655
+ 1 45622
= 45623 45657
= 45621 1
* 1 45585
+ 52 45660
* 5 45588
+ 10253 45662
= 45663 1
+ 1 45660
+ 5 45662
= 45666 8
* 5 45637
+ 45490 59
= 45668 45669
spec 74 1 3652
spec 73 2951 45671
spec 45670 279 45672
refl 45665
law 45674
subst 45667 45660 45592 45673 45675
+ 1 45662
= 45663 45677
refl 45661
law 45679
subst 45678 52 1 23512 45680
subst 45664 45665 45593 45676 45681
* 5 263
+ 10253 59
= 45683 45684
spec 73 51 45671
spec 45685 45585 45686
subst 45659 45661 45593 45682 45687
refl 45620
law 45689
subst 45658 45618 45593 45688 45690
subst 45624 45625 45594 45656 45691
* 39140 1
+ 59 70
= 45693 45694
spec 80 1 3652
spec 79 5 45696
spec 45695 45586 45697
subst 45591 45620 45594 45692 45698
subst 45591 45594 45488 45617 45699
* 13 44139
* 39140 309
= 45702 45693
= 309 1
+ 45585 51
+ 45588 51
= 45706 1
+ 2951 13998
+ 8249 263
+ 51 45637
= 45709 45710
+ 8406 8
+ 8406 1
+ 5 45713
= 45712 45714
all 45715
spec 34 2951 3652
spec 45716 51 45717
spec 45711 279 45718
+ 2951 9910
+ 8249 7432
= 45721 45637
refl 45720
law 45723
subst 45722 9910 13998 14036 45724
+ 45588 1
+ 8249 9268
= 45726 45727
+ 8406 5
+ 45729 1
= 45730 45712
all 45731
spec 23 2951 3652
spec 45732 279 45733
spec 45728 51 45734
subst 45707 45720 45708 45725 45735
subst 45707 45708 45586 45719 45736
s 45585
= 1 45706
+ 45585 0
s 45740
+ 45588 0
s 45742
= 45743 208
add0 45585
law 45745
refl 45741
law 45747
subst 45744 45740 45585 45746 45748
addS 45585 0
law 45750
subst 45707 45741 45738 45749 45751
refl 45705
law 45753
subst 45739 45705 45738 45752 45754
= 309 208
= 308 1
* 9770 279
* 13998 307
= 45759 1
+ 279 2951
spec 14034 2951 14035
+ 9261 2951
+ 9263 8249
+ 1 8249
= 45764 45765
refl 45763
law 45767
subst 45766 9261 279 9270 45768
* 13998 1
+ 55 1555
= 45770 45771
spec 6750 142 6751
spec 45772 279 45773
subst 45760 45763 45761 45769 45774
subst 45760 45761 45585 45762 45775
= 308 9282
refl 44138
law 45778
subst 45777 286 9770 9929 45779
subst 45757 45758 45585 45776 45780
refl 44139
law 45782
subst 45756 44138 45585 45781 45783
subst 45704 45738 45705 45755 45784
subst 45704 45705 45586 45737 45785
refl 45701
law 45787
subst 45703 44139 45586 45786 45788
= 45453 315
refl 45449
law 45791
subst 45790 8 13 39847 45792
subst 45584 45701 45587 45789 45793
subst 45584 45587 45488 45700 45794
refl 45450
law 45796
subst 45583 45449 45488 45795 45797
subst 45483 45489 45481 45582 45798
subst 45482 45450 45481 45799 45797
+ 45478 45593
+ 30752 142
+ 45491 45802
+ 17 45803
+ 45804 45596
= 45805 1
+ 21907 45477
+ 45474 45807
+ 1 45808
+ 5 45809
+ 2474 45803
+ 45490 45811
+ 5 45812
+ 17 45813
= 45814 1
+ 5 45808
+ 1 45816
+ 17 45812
+ 5 45818
= 45819 8
= 45818 1
+ 5 45807
+ 45474 45822
+ 17 45811
+ 45490 45824
= 45825 45509
+ 17 30666
+ 2474 25
= 45827 45828
+ 5 128
= 45541 45830
all 45831
spec 34 5 3652
spec 45832 21907 45833
spec 45829 45477 45834
refl 45823
law 45836
subst 45826 45822 45479 45835 45837
+ 17 45509
+ 45490 25
= 45839 45840
spec 45832 45474 45833
spec 45841 45807 45842
subst 45821 45823 45480 45838 45843
refl 45817
law 45845
subst 45820 45816 45480 45844 45846
spec 45832 1 45833
spec 32 45808 45848
subst 45815 45817 45481 45847 45849
+ 45477 45593
+ 5 45851
+ 45803 45596
+ 17 45853
= 45854 25
= 45853 1
+ 21907 45476
+ 45474 45857
+ 1 45858
+ 45475 45859
+ 2474 45802
+ 45490 45861
+ 5 45862
+ 45491 45863
= 45864 1
+ 45475 45858
+ 1 45866
+ 45491 45862
+ 5 45868
= 45869 8
= 45868 1
+ 45475 45857
+ 45474 45872
+ 45491 45861
+ 45490 45874
= 45875 45509
+ 45491 30666
+ 45491 1
+ 2474 45878
= 45877 45879
+ 45526 1
+ 5 45881
= 45529 45882
all 45883
spec 34 45475 3652
spec 45884 21907 45885
spec 45880 45476 45886
refl 45873
law 45888
subst 45876 45872 45807 45887 45889
+ 45491 45509
+ 45490 45878
= 45891 45892
spec 45884 45474 45885
spec 45893 45857 45894
subst 45871 45873 45808 45890 45895
refl 45867
law 45897
subst 45870 45866 45808 45896 45898
+ 45491 8
+ 5 45878
= 45900 45901
spec 45884 1 45885
spec 45902 45858 45903
subst 45865 45867 45809 45899 45904
+ 45476 45593
+ 45475 45906
+ 45802 45596
+ 45491 45908
= 45909 45878
= 45908 1
+ 45474 30664
+ 1 45912
+ 30747 45913
+ 45490 30708
+ 5 45915
+ 30752 45916
= 45917 1
+ 30747 45912
+ 1 45919
+ 30752 45915
+ 5 45921
= 45922 8
= 45921 1
+ 30747 30664
+ 45474 45925
+ 30752 30708
+ 45490 45927
= 45928 45509
+ 30752 30666
+ 2474 30758
= 45930 45931
+ 30767 1
+ 5 45933
= 30770 45934
all 45935
spec 34 30747 3652
spec 45936 21907 45937
spec 45932 127 45938
refl 45926
law 45940
subst 45929 45925 45857 45939 45941
+ 30752 45509
+ 45490 30758
= 45943 45944
spec 45936 45474 45937
spec 45945 30664 45946
subst 45924 45926 45858 45942 45947
refl 45920
law 45949
subst 45923 45919 45858 45948 45950
+ 30752 8
+ 5 30758
= 45952 45953
spec 45936 1 45937
spec 45954 45912 45955
subst 45918 45920 45859 45951 45956
+ 127 45593
+ 30747 45958
+ 142 45596
+ 30752 45960
= 45961 30758
= 45960 1
+ 127 45592
+ 1 45964
+ 142 45595
+ 5 45966
= 45967 8
= 45966 1
+ 45474 30672
+ 45490 30674
= 45971 45509
refl 45970
law 45973
subst 45972 30672 30664 30677 45974
+ 142 45509
+ 45490 143
= 45976 45977
spec 26122 45474 26123
spec 45978 21907 45979
subst 45969 45970 45912 45975 45980
refl 45965
law 45982
subst 45968 45964 45912 45981 45983
spec 26122 1 26123
spec 30202 45592 45985
subst 45963 45965 45913 45984 45986
refl 45959
law 45988
subst 45962 45958 45913 45987 45989
+ 45802 1
+ 30752 143
= 45991 45992
spec 30772 127 30773
spec 45993 45593 45994
subst 45911 45959 45914 45990 45995
subst 45911 45914 45859 45957 45996
refl 45907
law 45998
subst 45910 45906 45859 45997 45999
+ 45803 1
+ 45491 45991
= 46001 46002
spec 45531 45476 45532
spec 46003 45593 46004
subst 45856 45907 45860 46000 46005
subst 45856 45860 45809 45905 46006
refl 45852
law 46008
subst 45855 45851 45809 46007 46009
+ 45804 1
+ 17 46001
= 46011 46012
spec 45543 45477 45544
spec 46013 45593 46014
subst 45806 45852 45810 46010 46015
subst 45806 45810 45481 45850 46016
+ 45478 44648
+ 45804 45466
= 46019 46011
= 45466 1
* 45586 1
* 45589 5
= 46023 1
* 45585 1
+ 55 46025
* 45588 5
+ 264 46027
= 46028 1
+ 1 46025
+ 5 46027
= 46031 8
= 46027 1
+ 37359 1555
* 8249 5
+ 46035 679
= 46036 1
+ 45474 1555
+ 45490 679
= 46039 45509
refl 46038
law 46041
subst 46040 1555 21907 30695 46042
= 46036 30699
= 46035 1
* 142 21907
* 279 2474
= 46047 1
* 26014 279
* 30747 1
* 5 1555
= 46050 46051
spec 85 142 36311
spec 46052 279 46053
* 537 279
* 1552 307
= 46056 9282
spec 36612 1 36613
refl 46055
law 46059
subst 46057 537 26014 46058 46060
= 1 46056
spec 37513 1 37514
spec 37344 279 46063
subst 46062 46055 46046 46064 46060
subst 46048 46055 46049 46061 46065
subst 46048 46049 45474 46054 46066
* 279 679
= 46068 1555
refl 37360
law 46070
subst 46069 1555 21907 30695 46071
* 8249 1
* 279 681
= 46073 46074
spec 37513 279 37514
spec 46075 1 46076
subst 46045 37360 46046 46072 46077
subst 46045 46046 45474 46067 46078
refl 46034
law 46080
subst 46044 37359 45474 46079 46081
subst 46037 46038 45592 46043 46082
* 45588 1
+ 46073 681
= 46084 46085
* 45729 1
* 8406 1
+ 46088 59
= 46087 46089
all 46090
spec 80 2951 3652
spec 46091 279 46092
spec 46086 1 46093
subst 46033 46034 45592 46083 46094
refl 46030
law 46096
subst 46032 46025 45592 46095 46097
+ 1 46027
= 46028 46099
spec 56 1 3652
refl 46026
law 46102
subst 46100 55 1 46101 46103
subst 46029 46030 45593 46098 46104
* 45589 1
+ 55 46084
= 46106 46107
spec 6750 45585 6751
spec 46108 1 46109
subst 46024 46026 45593 46105 46110
= 45466 64
subst 46112 44139 45586 45786 45469
subst 46021 46022 45593 46111 46113
refl 46018
law 46115
subst 46020 44648 45593 46114 46116
+ 1 45466
= 45472 46118
= 45463 1
= 45463 26109
= 45462 1
= 45462 70
refl 45456
law 46124
subst 46123 44139 45586 45786 46125
subst 46122 45619 45485 45653 46126
refl 45457
law 46128
subst 46121 45456 45485 46127 46129
subst 46120 45512 45478 45547 46130
+ 45457 44648
refl 46132
law 46133
subst 46119 45457 45478 46131 46134
subst 45473 46018 45801 46117 46135
subst 45473 45801 45481 46017 46136
subst 45473 45481 45450 45800 46137
subst 45465 44648 17 45471 46138
subst 45455 45457 307 45461 46139
mp 45451 45452 46140
intro 46141
mp 45448 3652 46142
intro 46143
gen 46144
mp 45442 3652 46145
intro 46146
dne 46147
mp 45439 3652 46148
intro 46149
gen 46150
mp 918 45435 46151
intro 46152
dne 46153
mp 932 45429 46154
intro 46155
intro 46156
intro 46157
gen 46158
gen 46159
gen 46160
gen 46161
gen 46162
mp 942 45422 46163
intro 46164
* 1083 619
+ 127 46166
= 46167 1
* 1 36297
* 17 2910
* 1 46170
+ 17 1809
+ 5 46172
+ 46171 46173
+ 37411 46174
+ 46169 46175
+ 64 46176
* 5 619
+ 46178 127
* 46179 286
+ 46180 17
= 1 46181
= 46181 1
+ 46171 46172
+ 37411 46184
+ 46169 46185
+ 64 46186
+ 46187 5
* 5 1804
* 127 2930
* 5 46190
+ 127 15039
+ 46191 46192
+ 37319 46193
+ 46189 46194
+ 36416 46195
+ 46196 17
= 46197 1
+ 46186 5
+ 64 46199
+ 46195 17
+ 36416 46201
+ 36416 1
= 46202 46203
= 46201 1
+ 46185 5
+ 46169 46206
+ 46194 17
+ 46189 46208
+ 46189 1
= 46209 46210
= 46208 1
+ 46184 5
+ 37411 46213
+ 46193 17
+ 37319 46215
+ 37319 1
= 46216 46217
= 46215 1
+ 46172 5
+ 46171 46220
+ 46192 17
+ 46191 46222
+ 46191 1
= 46223 46224
= 46222 1
+ 5 1809
+ 17 46227
+ 127 25
+ 17 128
= 46229 46230
spec 30203 5 30204
spec 46231 1809 46232
+ 1809 5
+ 17 46234
+ 15039 17
+ 127 46236
= 46237 128
spec 36291 5 36292
refl 46235
law 46240
subst 46238 46234 46227 46239 46241
+ 46192 1
+ 127 24729
= 46243 46244
spec 30685 1809 30686
spec 46245 5 46246
subst 46226 46235 46228 46242 46247
subst 46226 46228 46173 46233 46248
refl 46221
law 46250
subst 46225 46220 46173 46249 46251
+ 46193 1
+ 46191 46243
= 46253 46254
* 142 2928
* 17 46256
+ 46257 5
+ 46258 1
+ 46257 8
= 46259 46260
all 46261
spec 23 46171 3652
spec 46262 46172 46263
spec 46255 5 46264
subst 46219 46221 46174 46252 46265
refl 46214
law 46267
subst 46218 46213 46174 46266 46268
+ 46194 1
+ 37319 46253
= 46270 46271
* 17 2951
+ 46273 5
+ 46274 1
+ 46273 8
= 46275 46276
all 46277
spec 23 37411 3652
spec 46278 46184 46279
spec 46272 5 46280
subst 46212 46214 46175 46269 46281
refl 46207
law 46283
subst 46211 46206 46175 46282 46284
+ 46195 1
+ 46189 46270
= 46286 46287
* 17 36244
+ 46289 5
+ 46290 1
+ 46289 8
= 46291 46292
all 46293
spec 23 46169 3652
spec 46294 46185 46295
spec 46288 5 46296
subst 46205 46207 46176 46285 46297
refl 46200
law 46299
subst 46204 46199 46176 46298 46300
+ 46196 1
+ 36416 46286
= 46302 46303
+ 46234 1
+ 1809 8
= 46305 46306
all 46307
spec 23 64 3652
spec 46308 46186 46309
spec 46304 5 46310
subst 46198 46200 46177 46301 46311
= 46181 42
= 46180 1
+ 37411 17
+ 64 46315
* 46316 28537
+ 37319 127
+ 36416 46318
* 46319 9770
= 46320 1
+ 64 46169
+ 46322 46185
+ 36416 46189
+ 46324 1
+ 36416 46210
= 46325 46326
spec 46308 46169 46309
spec 46327 46185 46328
* 64 28537
* 46315 28537
+ 46330 46331
* 36416 9770
* 46318 9770
+ 46333 46334
= 46335 1
+ 46322 46331
+ 46324 46334
= 46338 46325
= 46334 1
+ 37411 46171
+ 46341 46172
+ 37319 46191
+ 46343 1
+ 37319 46224
= 46344 46345
spec 46278 46171 46279
spec 46346 46172 46347
* 37411 28537
* 17 28537
+ 46349 46350
* 37319 9770
* 127 9770
+ 46352 46353
= 46354 1
+ 46341 46350
+ 46343 46353
= 46357 46344
= 46353 1
+ 3027 1809
+ 3014 15039
= 46361 36290
refl 46360
law 46363
subst 46362 3027 17 36845 46364
* 127 263
+ 3014 489
= 46366 46367
spec 26055 51 26056
spec 46368 127 46369
subst 46359 46360 46172 46365 46370
refl 46356
law 46372
subst 46358 46350 46172 46371 46373
+ 1 46353
= 46354 46375
= 46352 1
* 37411 51
* 37411 127
+ 46378 46379
* 37319 51
* 37319 142
+ 46381 46382
= 46383 1
+ 37411 46379
+ 37319 46382
= 46386 46217
= 46382 1
* 1809 127
* 1 46389
* 15039 142
* 5 46391
= 46392 59
spec 37467 127 37468
refl 46390
law 46395
subst 46393 46389 46170 46394 46396
* 37319 1
* 5 37465
= 46398 46399
spec 85 1809 36311
spec 46400 127 46401
subst 46388 46390 46171 46397 46402
refl 46385
law 46404
subst 46387 46379 46171 46403 46405
+ 1 46382
= 46383 46407
spec 53 37411 3652
refl 46380
law 46410
subst 46408 46378 37411 46409 46411
subst 46384 46385 46341 46406 46412
* 37319 263
+ 46381 46398
= 46414 46415
* 46273 8
* 46273 5
* 46273 1
+ 46418 46419
= 46417 46420
all 46421
spec 74 37411 3652
spec 46422 51 46423
spec 46416 127 46424
subst 46377 46380 46341 46413 46425
refl 46351
law 46427
subst 46376 46349 46341 46426 46428
subst 46355 46356 46342 46374 46429
* 46318 1
+ 46398 489
= 46431 46432
* 46274 1
+ 46419 59
= 46434 46435
all 46436
spec 80 37411 3652
spec 46437 17 46438
spec 46433 28537 46439
subst 46340 46351 46342 46430 46440
subst 46340 46342 46185 46348 46441
refl 46337
law 46443
subst 46339 46331 46185 46442 46444
+ 1 46334
= 46335 46446
= 46333 1
* 64 51
* 64 127
+ 46449 46450
* 36416 51
* 36416 142
+ 46452 46453
= 46454 1
+ 64 46450
+ 36416 46453
= 46457 46203
* 36416 1
* 5 70
= 46459 46460
spec 85 5 36311
spec 46461 127 46462
refl 46456
law 46464
subst 46458 46450 46169 46463 46465
+ 1 46453
= 46454 46467
spec 53 64 3652
refl 46451
law 46470
subst 46468 46449 64 46469 46471
subst 46455 46456 46322 46466 46472
* 36416 263
+ 46452 46459
= 46474 46475
* 1809 8
* 1809 5
+ 46478 36418
= 46477 46479
all 46480
spec 74 64 3652
spec 46481 51 46482
spec 46476 127 46483
subst 46448 46451 46322 46473 46484
refl 46332
law 46486
subst 46447 46330 46322 46485 46487
subst 46336 46337 46323 46445 46488
* 46319 1
+ 46459 46431
= 46490 46491
* 46234 1
+ 36418 59
= 46493 46494
all 46495
spec 80 64 3652
spec 46496 46315 46497
spec 46492 28537 46498
subst 46321 46332 46323 46489 46499
subst 46321 46323 46187 46329 46500
* 46316 305
* 46319 286
= 46503 46490
= 286 1
spec 26110 51 26111
= 1 9904
= 9904 1
s 39403
= 9914 208
add0 127
law 46511
refl 46509
law 46513
subst 46510 39403 127 46512 46514
addS 127 0
law 46516
subst 46508 46509 305 46515 46517
refl 30188
law 46519
subst 46507 30188 305 46518 46520
subst 46505 30188 28537 46506 46521
refl 46502
law 46523
subst 46504 305 28537 46522 46524
* 1 286
= 46180 46526
= 46179 1
+ 64 37411
+ 46529 17
+ 36416 37319
+ 46531 1
+ 36416 46217
= 46532 46533
spec 46308 37411 46309
spec 46534 17 46535
= 46179 30169
= 46178 1
* 1 46227
* 5 25
+ 36416 59
= 46540 46541
spec 73 5 45671
spec 46542 1809 46543
= 46178 59
= 619 1
= 619 42
refl 898
law 46548
subst 46547 564 1809 26017 46549
subst 46546 46234 46227 46239 46550
refl 901
law 46552
subst 46545 898 46227 46551 46553
subst 46538 46539 46529 46544 46554
refl 902
law 46556
subst 46537 901 46529 46555 46557
subst 46528 46530 46316 46536 46558
refl 903
law 46560
subst 46527 902 46316 46559 46561
subst 46314 46502 46317 46525 46562
subst 46314 46317 46187 46501 46563
refl 904
law 46565
subst 46313 903 46187 46564 46566
subst 46183 46188 46177 46312 46567
subst 46182 904 46177 46568 46566
+ 46171 46227
+ 37411 46570
+ 46169 46571
+ 64 46572
+ 17 46573
+ 17 15039
+ 46191 46575
+ 37319 46576
+ 46189 46577
+ 36416 46578
+ 127 46579
= 46580 1
+ 17 46572
+ 64 46582
+ 127 46578
+ 36416 46584
= 46585 46203
= 46584 1
+ 17 46571
+ 46169 46588
+ 127 46577
+ 46189 46590
= 46591 46210
= 46590 1
+ 17 46570
+ 37411 46594
+ 127 46576
+ 37319 46596
= 46597 46217
= 46596 1
+ 46171 46228
+ 127 46575
+ 46191 46601
= 46602 46224
refl 46600
law 46604
subst 46603 46228 46173 46233 46605
+ 127 46224
+ 46191 128
= 46607 46608
spec 30203 46171 30204
spec 46609 46227 46610
subst 46599 46600 46174 46606 46611
refl 46595
law 46613
subst 46598 46594 46174 46612 46614
+ 127 46217
+ 37319 128
= 46616 46617
spec 30203 37411 30204
spec 46618 46570 46619
subst 46593 46595 46175 46615 46620
refl 46589
law 46622
subst 46592 46588 46175 46621 46623
+ 127 46210
+ 46189 128
= 46625 46626
spec 30203 46169 30204
spec 46627 46571 46628
subst 46587 46589 46176 46624 46629
refl 46583
law 46631
subst 46586 46582 46176 46630 46632
+ 127 46203
+ 36416 128
= 46634 46635
spec 30203 64 30204
spec 46636 46572 46637
subst 46581 46583 46177 46633 46638
= 46167 128
= 46166 1
+ 1 2609
+ 51 46642
* 46643 46227
+ 5 37035
+ 51 46645
* 46646 46575
= 46647 1
+ 46169 46341
+ 64 46649
+ 46227 46650
+ 46189 46343
+ 36416 46652
+ 46575 46653
= 46654 1
+ 46171 1809
+ 37411 46656
+ 46169 46657
+ 64 46658
+ 5 46659
+ 46191 15039
+ 37319 46661
+ 46189 46662
+ 36416 46663
+ 17 46664
= 46665 1
+ 5 46658
+ 64 46667
+ 17 46663
+ 36416 46669
= 46670 46203
= 46669 1
+ 5 46657
+ 46169 46673
+ 17 46662
+ 46189 46675
= 46676 46210
= 46675 1
+ 5 46656
+ 37411 46679
+ 17 46661
+ 37319 46681
= 46682 46217
+ 17 46224
+ 46191 25
= 46684 46685
spec 45832 46171 45833
spec 46686 1809 46687
refl 46680
law 46689
subst 46683 46679 46570 46688 46690
+ 17 46217
+ 37319 25
= 46692 46693
spec 45832 37411 45833
spec 46694 46656 46695
subst 46678 46680 46571 46691 46696
refl 46674
law 46698
subst 46677 46673 46571 46697 46699
+ 17 46210
+ 46189 25
= 46701 46702
spec 45832 46169 45833
spec 46703 46657 46704
subst 46672 46674 46572 46700 46705
refl 46668
law 46707
subst 46671 46667 46572 46706 46708
+ 17 46203
+ 36416 25
= 46710 46711
spec 45832 64 45833
spec 46712 46658 46713
subst 46666 46668 46573 46709 46714
+ 1809 46650
+ 5 46716
+ 15039 46653
+ 17 46718
= 46719 25
= 46718 1
+ 1809 46649
+ 64 46722
+ 15039 46652
+ 36416 46724
= 46725 46203
= 46724 1
+ 1809 46341
+ 46169 46728
+ 15039 46343
+ 46189 46730
= 46731 46210
= 46730 1
+ 1809 46171
+ 37411 46734
+ 15039 46191
+ 37319 46736
= 46737 46217
spec 36291 46171 36292
refl 46735
law 46740
subst 46738 46734 46656 46739 46741
+ 15039 46217
+ 37319 24729
= 46743 46744
spec 24736 37411 24737
spec 46745 46171 46746
subst 46733 46735 46657 46742 46747
refl 46729
law 46749
subst 46732 46728 46657 46748 46750
+ 15039 46210
+ 46189 24729
= 46752 46753
spec 24736 46169 24737
spec 46754 46341 46755
subst 46727 46729 46658 46751 46756
refl 46723
law 46758
subst 46726 46722 46658 46757 46759
+ 15039 46203
+ 36416 24729
= 46761 46762
spec 24736 64 24737
spec 46763 46649 46764
subst 46721 46723 46659 46760 46765
refl 46717
law 46767
subst 46720 46716 46659 46766 46768
+ 46575 1
+ 17 24729
= 46770 46771
spec 45543 1809 45544
spec 46772 46650 46773
subst 46655 46717 46660 46769 46774
subst 46655 46660 46573 46715 46775
* 51 46227
* 46642 46227
+ 46777 46778
* 51 46575
* 46645 46575
+ 46780 46781
= 46782 1
+ 46227 46778
+ 46575 46781
= 46785 46770
= 46781 1
+ 46169 46171
+ 46529 46788
+ 46189 46191
+ 46531 46790
= 46791 1
+ 37411 46788
+ 64 46793
+ 37319 46790
+ 36416 46795
= 46796 46203
+ 37319 46210
+ 46189 46217
= 46798 46799
+ 46273 1
+ 5 46801
= 46276 46802
all 46803
spec 34 37411 3652
spec 46804 46169 46805
spec 46800 46171 46806
refl 46794
law 46808
subst 46797 46793 46649 46807 46809
spec 46534 46788 46535
subst 46792 46794 46650 46810 46811
* 2609 46227
+ 46539 46813
* 5 46575
* 37035 46575
+ 46815 46816
= 46817 1
+ 46529 46813
+ 46531 46816
= 46820 46532
= 46816 1
* 2609 5
* 2609 1809
+ 46823 46824
* 37035 17
* 37035 15039
+ 46826 46827
= 46828 1
+ 46169 46824
+ 46189 46827
= 46831 46210
= 46827 1
* 127 1809
* 1 46834
* 142 15039
* 5 46836
= 46837 59
= 46836 1
* 564 127
* 618 142
= 46841 26014
refl 46840
law 46843
subst 46842 564 1809 26017 46844
= 1 46841
* 142 489
= 37399 46847
spec 37345 17 37346
spec 46848 127 46849
subst 46846 46840 46834 46850 46844
subst 46839 46840 46389 46845 46851
subst 46839 46389 46170 46394 46852
refl 46835
law 46854
subst 46838 46834 46170 46853 46855
spec 37426 1809 37427
subst 46833 46835 46171 46856 46857
refl 46830
law 46859
subst 46832 46824 46171 46858 46860
+ 1 46827
= 46828 46862
= 46826 1
* 1 163
* 5 161
= 46866 59
refl 46865
law 46868
subst 46867 163 36297 37335 46869
spec 37426 5 37427
subst 46864 46865 46169 46870 46871
refl 46825
law 46873
subst 46863 46823 46169 46872 46874
subst 46829 46830 46788 46861 46875
* 37035 25
+ 46826 37424
= 46877 46878
* 1799 8
* 1799 5
* 1799 1
+ 46881 46882
= 46880 46883
all 46884
spec 74 2609 3652
spec 46885 5 46886
spec 46879 1809 46887
subst 46822 46825 46788 46876 46888
refl 46819
law 46890
subst 46821 46813 46788 46889 46891
+ 1 46816
= 46817 46893
refl 46814
law 46895
subst 46894 46539 46529 46544 46896
subst 46818 46819 46789 46892 46897
* 46645 1
+ 59 37424
= 46899 46900
spec 79 2609 45696
spec 46901 46227 46902
subst 46787 46814 46789 46898 46903
subst 46787 46789 46650 46812 46904
refl 46784
law 46906
subst 46786 46778 46650 46905 46907
+ 1 46781
= 46782 46909
= 46780 1
+ 264 25748
+ 10291 25751
= 46913 1
+ 5 25748
+ 17 25751
= 46916 25
refl 46915
law 46918
subst 46917 25748 1809 25790 46919
+ 1 25751
= 46913 46921
refl 46912
law 46923
subst 46922 264 5 10297 46924
subst 46914 46915 46227 46920 46925
* 51 25
+ 10291 55
= 46927 46928
spec 12603 5 12604
spec 46929 1809 46930
subst 46911 46912 46227 46926 46931
refl 46779
law 46933
subst 46910 46777 46227 46932 46934
subst 46783 46784 46651 46908 46935
* 46646 1
+ 55 46899
= 46937 46938
spec 6750 46642 6751
spec 46939 46227 46940
subst 46648 46779 46651 46936 46941
subst 46648 46651 46573 46776 46942
* 46643 898
* 46646 619
= 46945 46937
refl 46944
law 46947
subst 46946 898 46227 46551 46948
* 1 619
= 46166 46950
= 1083 1
+ 46642 51
+ 46645 51
= 46954 1
+ 51 2609
+ 1 46956
+ 5 263
= 46958 6849
spec 34 1 3652
spec 33 51 46960
spec 46959 2609 46961
+ 2609 51
+ 1 46963
+ 37035 51
+ 5 46965
= 46966 8
+ 37035 1
+ 1 37035
= 46968 46969
spec 15 2609 3652
spec 46970 51 46971
refl 46964
law 46973
subst 46967 46963 46956 46972 46974
+ 46645 1
+ 5 46968
= 46976 46977
spec 22 2609 45579
spec 46978 51 46979
subst 46955 46964 46957 46975 46980
subst 46955 46957 46643 46962 46981
s 46642
= 1 46954
+ 46642 0
s 46985
+ 46645 0
s 46987
= 46988 208
add0 46642
law 46990
refl 46986
law 46992
subst 46989 46985 46642 46991 46993
addS 46642 0
law 46995
subst 46955 46986 46983 46994 46996
refl 46953
law 46998
subst 46984 46953 46983 46997 46999
= 1083 208
= 599 1
* 28537 1
* 9770 5
= 47004 1
+ 55 489
+ 264 535
= 47007 1
+ 1 489
+ 5 535
= 47010 8
refl 47009
law 47012
subst 47011 489 2609 37432 47013
+ 1 535
= 47007 47015
refl 47006
law 47017
subst 47016 55 1 46101 47018
subst 47008 47009 46642 47014 47019
* 9770 1
+ 55 537
= 47021 47022
spec 6750 127 6751
spec 47023 1 47024
subst 47005 47006 46642 47020 47025
= 599 64
refl 450
law 47028
subst 47027 305 28537 46522 47029
subst 47002 47003 46642 47026 47030
refl 897
law 47032
subst 47001 450 46642 47031 47033
subst 46952 46983 46953 47000 47034
subst 46952 46953 46643 46982 47035
refl 899
law 47037
subst 46951 897 46643 47036 47038
subst 46641 46944 46644 46949 47039
subst 46641 46644 46573 46943 47040
refl 900
law 47042
subst 46640 899 46573 47041 47043
subst 46168 46574 46177 46639 47044
subst 46168 46177 904 46569 47045
gen 47046
gen 47047
gen 47048
gen 47049
mp 909 46165 47050
intro 47051
imp 467 45049
all 47053
imp 47054 89
all 47055
imp 47056 89
imp 219 47057
all 47058
spec 47058 1 3652
spec 107 1 3652
mp 107 47060 47061
intro 47062
imp 449 45049
all 47064
imp 47065 89
all 47066
imp 47067 89
imp 517 47068
imp 47058 47069
all 47070
= 7 0
imp 47072 89
all 47073
imp 47074 89
imp 47075 887
all 47076
imp 47077 89
all 47078
imp 47079 89
imp 112 47080
ind 47058
* 6 127
s 47083
* 47084 1
* 768 0
s 47086
= 47085 47087
imp 47088 89
all 47089
imp 47090 89
imp 47075 47091
all 47092
spec 47078 0 3652
spec 196 1 3652
imp 112 201
imp 1924 47096
spec 37669 0 37670
spec 47097 1 47098
mp 47075 47099 3652
mp 112 47100 40191
mp 195 47095 47101
intro 47102
dne 47103
intro 47104
gen 47105
mp 47093 47094 47106
intro 47107
intro 47108
mp 47081 47082 47109
spec 44607 5 44608
mp 117 47111 44610
mp 517 47112 3652
mp 219 3652 47113
* 309 17
s 47115
= 45059 47116
imp 47117 89
all 47118
imp 47119 89
imp 37654 47120
all 47121
imp 47122 89
all 47123
imp 47124 89
* 841 5
= 47126 45247
imp 47127 89
all 47128
imp 47129 89
imp 47130 89
all 47131
* 958 5
= 47133 45258
imp 47134 89
all 47135
imp 47136 89
imp 47137 89
all 47138
imp 47139 89
imp 563 47140
imp 39283 47141
imp 44164 47142
imp 2808 47143
imp 43769 37172
imp 438 47145
all 47146
* 1102 5
s 45283
= 47148 47149
imp 47150 89
all 47151
imp 47152 89
imp 47153 89
all 47154
imp 47155 89
imp 517 47156
imp 37645 47157
imp 47147 47158
imp 1892 47159
all 47160
imp 825 37176
imp 438 47162
all 47163
* 1134 5
* 43469 1
s 47166
= 47165 47167
imp 47168 89
all 47169
imp 47170 89
imp 47171 89
all 47172
imp 47173 89
imp 517 47174
imp 836 47175
imp 47164 47176
imp 2626 47177
all 47178
all 47179
spec 857 127 3652
spec 47180 17 47181
spec 47161 17 47182
spec 47144 5 47183
mp 821 47184 3652
mp 832 47185 3652
mp 37547 47186 39323
mp 1155 47187 3652
= 7 280
imp 47189 89
all 47190
imp 47191 89
* 42313 17
s 47193
= 45390 47194
imp 47195 89
all 47196
imp 47197 89
imp 47192 47198
all 47199
imp 47200 89
all 47201
imp 47202 89
= 7 1327
imp 47204 89
all 47205
imp 47206 89
* 44429 1
* 42853 17
s 47209
= 47208 47210
imp 47211 89
all 47212
imp 47213 89
imp 47207 47214
all 47215
imp 47216 89
all 47217
imp 47218 89
* 142 47194
+ 47220 17
* 42313 47221
s 47222
= 45390 47223
imp 47224 89
all 47225
imp 47226 89
imp 47192 47227
all 47228
* 17 45247
+ 47230 1
spec 47217 47231 3652
* 1134 1
= 47233 5
imp 47234 89
all 47235
imp 47236 89
s 45466
* 45108 47238
* 127 47238
+ 47240 5
* 309 47241
s 47242
= 1 47223
* 42313 1
s 47245
* 142 47246
+ 47247 1
* 42313 47248
s 47249
* 45366 47246
= 47250 47251
* 42853 1
s 47253
* 5 47254
+ 47255 1
* 42853 47256
s 47257
* 42853 5
s 47259
* 47260 47254
= 47258 47261
all 47262
spec 868 309 3652
spec 47263 127 47264
spec 47252 5 47265
refl 47243
law 47267
subst 47244 47243 47239 47266 47268
imp 16389 89
* 45366 47194
= 45390 47271
imp 47272 89
all 47273
imp 47274 89
* 42853 279
s 47276
= 47233 47277
imp 47278 89
all 47279
imp 47280 89
* 47277 5
= 47233 47282
imp 47283 89
all 47284
imp 47285 89
imp 47281 47286
= 45326 17
imp 47288 89
all 47289
imp 47290 89
= 45326 69
imp 47292 89
all 47293
imp 47294 89
imp 47291 47295
all 47296
* 208 307
s 47298
spec 733 47299 3652
spec 47297 45108 47300
spec 47287 47238 47301
= 47208 47277
imp 47303 89
all 47304
imp 47305 89
imp 1289 47306
spec 47307 1 3652
spec 225 1 3652
spec 224 142 47309
spec 735 142 37655
mp 47192 47311 3652
mp 43621 47310 47312
mp 47270 47313 3652
mp 627 47308 47314
mp 45394 47302 47315
mp 47275 3652 47316
intro 47317
* 42853 127
s 47319
* 47277 47320
= 47208 47321
imp 47322 89
all 47323
imp 47324 89
subst 11916 1 142 3652 4924
* 1327 288
s 47327
* 47328 1
= 47329 5
imp 47330 89
all 47331
imp 47332 89
* 47238 45108
= 1 47271
* 45366 1
* 1 45366
= 47336 47337
spec 66 45108 3652
spec 47338 47238 47339
refl 47239
law 47341
subst 47335 47239 47334 47340 47342
* 43439 1
= 47344 47194
imp 47345 89
all 47346
imp 47347 89
= 47329 47320
imp 47349 89
all 47350
imp 47351 89
* 47320 5
= 47329 47353
imp 47354 89
all 47355
imp 47356 89
imp 47352 47357
* 1245 295
s 47359
* 47360 1
= 47361 17
imp 47362 89
all 47363
imp 47364 89
= 47361 69
imp 47366 89
all 47367
imp 47368 89
imp 47365 47369
all 47370
spec 733 43410 3652
spec 47371 47238 47372
spec 47358 45108 47373
* 43410 17
= 47375 47238
spec 47346 17 3652
mp 47376 47377 3652
intro 47378
mp 47348 47374 47379
subst 47333 47334 47239 47343 47380
subst 47325 142 1 47326 47381
mp 47275 3652 47382
intro 47383
mp 47270 47318 47384
intro 47385
dne 47386
subst 47237 47239 47243 47269 47387
intro 47388
gen 47389
mp 47229 47232 47390
intro 47391
mp 47219 3652 47392
intro 47393
gen 47394
mp 47129 3652 47395
intro 47396
dne 47397
mp 47203 3652 47398
intro 47399
gen 47400
mp 47132 47188 47401
intro 47402
dne 47403
mp 47125 3652 47404
intro 47405
gen 47406
mp 47056 47114 47407
intro 47408
dne 47409
intro 47410
intro 47411
gen 47412
mp 47071 47110 47413
mp 47059 47063 47414
intro 47415
intro 47416
gen 47417
gen 47418
mp 896 47052 47419
intro 47420
s 163
* 17 47422
+ 47423 5
* 127 47424
s 47425
= 47426 1
* 5 1939
* 1 47428
+ 10309 36416
+ 47429 47430
+ 51 47431
s 564
* 47433 47422
= 1 47434
= 47434 1
+ 51 36416
+ 51 10309
* 47437 47438
+ 51 1809
+ 51 36297
* 47440 47441
= 47442 1
+ 47429 36416
+ 47438 47444
* 5 46170
+ 47446 1809
+ 47441 47447
= 47448 1
+ 10309 47444
+ 51 47450
+ 36297 47447
+ 51 47452
= 47453 263
+ 47446 1
+ 36297 47455
+ 36297 1
+ 47446 47457
= 47456 47458
+ 1804 8
+ 1804 1
+ 5 47461
= 47460 47462
all 47463
spec 34 10309 3652
spec 47464 47429 47465
spec 47459 36416 47466
refl 47451
law 47468
subst 47454 47450 47431 47467 47469
+ 47441 1
+ 51 47457
= 47471 47472
spec 6851 10309 6852
spec 47473 47444 47474
subst 47449 47451 47432 47470 47475
* 51 47438
* 36416 47438
+ 47477 47478
* 51 47441
* 1809 47441
+ 47480 47481
= 47482 1
+ 47438 47478
+ 47441 47481
= 47485 47471
= 47481 1
+ 36416 47429
+ 1809 1
+ 1 1809
= 47489 47490
spec 15 36416 3652
spec 47491 47429 47492
* 36416 10309
+ 46452 47494
* 1809 51
* 1809 36297
+ 47496 47497
= 47498 1
+ 36416 47494
+ 1809 47497
= 47501 47489
= 47497 1
* 1 1939
* 5 47504
* 5 2910
* 17 47506
= 47507 1
* 64 1939
spec 46461 1939 46462
* 59 1939
* 69 2910
= 47512 9641
= 70 10309
spec 66 5 3652
spec 47514 1 47515
refl 47511
law 47517
subst 47513 59 64 47516 47518
= 1 47512
spec 36421 1 36422
spec 84 1939 47521
subst 47520 47511 47505 47522 47518
subst 47508 47511 47509 47519 47523
subst 47508 47509 47429 47510 47524
* 17 10309
* 5 47526
* 127 36297
* 17 47528
= 47529 70
= 47528 1
* 10309 17
spec 36360 17 36361
* 70 17
* 163 127
= 47535 2609
refl 47534
law 47537
subst 47536 70 10309 36338 47538
= 1 47535
spec 36372 17 36378
subst 47540 47534 47526 47541 47538
subst 47531 47534 47532 47539 47542
subst 47531 47532 47504 47533 47543
refl 47527
law 47545
subst 47530 47526 47504 47544 47546
spec 36420 10309 36423
subst 47503 47527 47505 47547 47548
subst 47503 47505 47429 47525 47549
refl 47500
law 47551
subst 47502 47494 47429 47550 47552
+ 1 47497
= 47498 47554
spec 53 36416 3652
refl 47495
law 47557
subst 47555 46452 36416 47556 47558
subst 47499 47500 47488 47553 47559
* 1809 263
+ 47496 36418
= 47561 47562
* 15039 8
+ 37321 37465
= 47564 47565
all 47566
spec 74 36416 3652
spec 47567 51 47568
spec 47563 10309 47569
subst 47487 47495 47488 47560 47570
subst 47487 47488 47444 47493 47571
refl 47484
law 47573
subst 47486 47478 47444 47572 47574
+ 1 47481
= 47482 47576
= 47480 1
* 51 10309
+ 12582 47579
* 51 36297
+ 12582 47581
= 47582 1
+ 51 47579
+ 51 47581
= 47585 263
spec 56 10309 3652
refl 47584
law 47588
subst 47586 47579 10309 47587 47589
+ 1 47581
= 47582 47591
refl 47580
law 47593
subst 47592 12582 51 12587 47594
subst 47583 47584 47438 47590 47595
spec 12599 10309 12605
subst 47578 47580 47438 47596 47597
refl 47479
law 47599
subst 47577 47477 47438 47598 47600
subst 47483 47484 47445 47575 47601
* 47440 1
+ 55 36418
= 47603 47604
spec 6750 36416 6751
spec 47605 47438 47606
subst 47443 47479 47445 47602 47607
subst 47443 47445 47432 47476 47608
* 47437 859
* 47440 47422
= 47611 47603
= 47422 1
+ 10309 51
+ 1 36297
= 47457 47615
spec 15 10309 3652
spec 47616 51 47617
s 10309
+ 36297 51
= 1 47620
= 47620 1
+ 10309 0
s 47623
+ 36297 0
s 47625
= 47626 208
add0 10309
law 47628
refl 47624
law 47630
subst 47627 47623 10309 47629 47631
addS 10309 0
law 47633
subst 47622 47624 47619 47632 47634
refl 47614
law 47636
subst 47621 47614 47619 47635 47637
= 47422 208
refl 859
law 47640
subst 47639 70 10309 36338 47641
subst 47613 47619 47614 47638 47642
subst 47613 47614 47438 47618 47643
refl 47610
law 47645
subst 47612 859 47438 47644 47646
* 1 47422
= 47434 47648
= 47433 1
+ 36416 51
spec 47491 51 47492
s 36416
+ 1809 51
= 1 47654
= 47654 1
+ 36416 0
s 47657
+ 1809 0
s 47659
= 47660 208
add0 36416
law 47662
refl 47658
law 47664
subst 47661 47657 36416 47663 47665
addS 36416 0
law 47667
subst 47656 47658 47653 47666 47668
refl 47651
law 47670
subst 47655 47651 47653 47669 47671
= 47433 208
refl 864
law 47674
subst 47673 69 36416 36428 47675
subst 47650 47653 47651 47672 47676
subst 47650 47651 47437 47652 47677
refl 865
law 47679
subst 47649 864 47437 47678 47680
subst 47436 47610 47439 47647 47681
subst 47436 47439 47432 47609 47682
subst 47435 865 47432 47683 47680
+ 47431 51
+ 36297 1809
+ 47446 47686
+ 47687 51
= 47688 1
+ 51 47430
+ 47429 47690
+ 47446 263
+ 51 47455
= 47692 47693
* 17 46190
+ 47695 8
+ 47695 1
+ 5 47697
= 47696 47698
all 47699
spec 34 47429 3652
spec 47700 51 47701
spec 47694 47430 47702
+ 47430 51
+ 47429 47704
+ 47686 51
+ 47446 47706
= 47707 47455
= 47706 1
+ 10309 47437
+ 36297 263
= 47711 47472
spec 47464 51 47465
spec 47712 36416 47713
+ 10309 47651
+ 36297 47654
= 47716 47457
refl 47715
law 47718
subst 47717 47651 47437 47652 47719
+ 47686 1
+ 36297 47489
= 47721 47722
+ 1804 5
+ 47724 1
= 47725 47460
all 47726
spec 23 10309 3652
spec 47727 36416 47728
spec 47723 51 47729
subst 47709 47715 47710 47720 47730
subst 47709 47710 47690 47714 47731
refl 47705
law 47733
subst 47708 47704 47690 47732 47734
+ 47687 1
+ 47446 47721
= 47736 47737
+ 47695 5
+ 47739 1
= 47740 47696
all 47741
spec 23 47429 3652
spec 47742 47430 47743
spec 47738 51 47744
subst 47689 47705 47691 47735 47745
subst 47689 47691 47432 47703 47746
s 47431
= 1 47688
+ 47431 0
s 47750
+ 47687 0
s 47752
= 47753 208
add0 47431
law 47755
refl 47751
law 47757
subst 47754 47750 47431 47756 47758
addS 47431 0
law 47760
subst 47689 47751 47748 47759 47761
refl 47685
law 47763
subst 47749 47685 47748 47762 47764
= 47426 208
= 47425 1
* 1 36416
+ 47768 5
+ 1 47769
* 17 47770
* 5 1809
+ 47772 17
+ 5 47773
* 127 47774
= 47775 1
* 17 47769
+ 70 47777
* 127 47773
+ 163 47779
= 47780 1
+ 10309 47777
+ 36297 47779
= 47783 47457
= 47779 1
* 17 47768
+ 47786 69
* 127 47772
+ 47788 564
= 47789 1
+ 47429 69
+ 47446 564
= 47792 47455
refl 47791
law 47794
subst 47793 69 36416 36428 47795
+ 1 564
= 47789 47797
= 47788 1
* 17 36416
* 1 47800
* 5 46834
= 47802 59
= 46834 1
* 36416 17
spec 36420 17 36423
* 69 17
= 46840 2609
refl 47807
law 47809
subst 47808 69 36416 36428 47810
= 1 46840
spec 36434 17 36435
subst 47812 47807 47800 47813 47810
subst 47804 47807 47805 47811 47814
subst 47804 47805 47428 47806 47815
refl 47801
law 47817
subst 47803 47800 47428 47816 47818
* 10309 36416
spec 36360 36416 36361
* 70 36416
* 163 1809
= 47823 37411
refl 47822
law 47825
subst 47824 70 10309 36338 47826
= 1 47823
spec 36372 36416 36378
subst 47828 47822 47786 47829 47826
subst 47799 47822 47820 47827 47830
subst 47799 47820 47801 47821 47831
subst 47799 47801 47429 47819 47832
refl 47787
law 47834
subst 47798 47786 47429 47833 47835
subst 47790 47791 47444 47796 47836
+ 47772 1
* 127 47838
+ 47788 489
= 47839 47840
spec 26055 47768 26056
spec 47841 5 47842
subst 47785 47787 47444 47837 47843
refl 47782
law 47845
subst 47784 47777 47444 47844 47846
+ 1 47779
= 47780 47848
refl 47778
law 47850
subst 47849 70 10309 36338 47851
subst 47781 47782 47450 47847 47852
spec 26055 1 26056
spec 10275 47769 47854
subst 47776 47778 47450 47853 47855
subst 47776 47450 47431 47467 47856
= 47425 489
= 47424 1
+ 47769 1
+ 47773 5
= 47861 1
+ 47768 13
+ 47772 8
+ 5 47838
= 47864 47865
* 17 15039
+ 47867 8
+ 47867 1
+ 5 47869
= 47868 47870
all 47871
spec 34 47768 3652
spec 47872 1 47873
spec 47866 5 47874
+ 47768 8
+ 47772 18
= 47877 47838
refl 47876
law 47879
subst 47878 8 13 39847 47880
+ 47773 1
+ 47772 25
= 47882 47883
+ 47867 5
+ 47885 1
= 47886 47868
all 47887
spec 23 47768 3652
spec 47888 5 47889
spec 47884 1 47890
subst 47862 47876 47863 47881 47891
subst 47862 47863 47770 47875 47892
= 47424 13
= 47423 1
* 5 47438
* 17 47441
= 47897 1
+ 5 47768
spec 39095 47768 39846
* 5 10309
+ 10253 47901
* 17 36297
+ 3027 47903
= 47904 1
+ 5 47901
+ 17 47903
= 47907 25
= 47903 1
* 64 17
spec 46461 17 46462
* 59 17
* 69 127
= 47913 2609
refl 47912
law 47915
subst 47914 59 64 47516 47916
= 1 47913
spec 84 17 47521
subst 47918 47912 47901 47919 47916
subst 47909 47912 47910 47917 47920
subst 47909 47910 47768 47911 47921
refl 47906
law 47923
subst 47908 47901 47768 47922 47924
+ 1 47903
= 47904 47926
refl 47902
law 47928
subst 47927 10253 5 10260 47929
subst 47905 47906 47899 47925 47930
spec 10272 10309 10278
subst 47898 47902 47899 47931 47932
subst 47898 47899 47769 47900 47933
= 47423 70
refl 860
law 47936
subst 47935 859 47438 47644 47937
subst 47895 47896 47769 47934 47938
refl 861
law 47940
subst 47894 860 47769 47939 47941
subst 47859 47860 47770 47893 47942
refl 862
law 47944
subst 47858 861 47770 47943 47945
subst 47767 47771 47431 47857 47946
refl 863
law 47948
subst 47766 862 47431 47947 47949
subst 47427 47748 47685 47765 47950
subst 47427 47685 47432 47747 47951
subst 47427 47432 865 47684 47952
gen 47953
gen 47954
gen 47955
mp 869 47421 47956
intro 47957
* 31417 5
* 43410 1
s 47960
= 47959 47961
imp 47962 89
all 47963
imp 47964 89
imp 47965 89
all 47966
imp 47967 89
= 58 279
imp 47969 89
all 47970
spec 44163 208 3652
spec 444 1 3652
mp 444 47972 47973
= 128 142
imp 47975 89
all 47976
imp 47977 89
spec 37662 127 37671
+ 208 5
= 47980 17
spec 465 5 3652
+ 6 17
= 47983 1
+ 51 13
+ 183 5
= 1 47986
= 47986 1
+ 28517 5
= 47989 1
+ 51 18
= 47991 263
refl 6849
law 47993
subst 47992 8 13 39847 47994
+ 28517 1
+ 51 25
= 47996 47997
spec 6851 5 6852
spec 47998 1 47999
subst 47990 6849 47985 47995 48000
= 47986 13
= 183 1
+ 5 51
spec 39095 51 39846
= 1 7346
= 7346 1
s 23443
s 39402
= 48009 208
refl 48008
law 48011
subst 48010 23443 5 23445 48012
addS 5 0
law 48014
subst 48007 48008 6 48013 48015
refl 48004
law 48017
subst 48006 48004 6 48016 48018
subst 48003 48004 6746 48005 48019
refl 7
law 48021
subst 48002 6 6746 48020 48022
subst 47988 6848 47985 48001 48023
subst 47987 7 47985 48024 48022
+ 263 5
spec 6851 1 6852
spec 6850 5 48027
= 47983 42
= 6 1
+ 1 51
spec 15 1 3652
spec 14 51 48032
= 1 48004
= 48004 1
+ 1 0
s 48036
= 48008 208
add0 1
law 48039
refl 48037
law 48041
subst 48038 48036 1 48040 48042
addS 1 0
law 48044
subst 48035 48037 208 48043 48045
refl 48031
law 48047
subst 48034 48031 208 48046 48048
subst 48030 48031 263 48033 48049
refl 47980
law 48051
subst 48029 208 263 48050 48052
subst 47984 48026 47985 48028 48053
subst 47984 47985 7 48025 48054
subst 47984 7 17 3652 48055
mp 47981 47982 48056
intro 48057
mp 467 47979 48058
mp 47978 48059 3652
mp 563 47974 48060
* 44306 5
s 47344
= 48062 48063
imp 48064 89
all 48065
imp 48066 89
imp 48067 89
all 48068
imp 48069 89
* 31417 1
* 31416 31416
* 31416 48072
s 48073
= 48071 48074
imp 48075 89
all 48076
= 263 31416
imp 48078 89
all 48079
imp 48080 89
spec 809 837 3652
= 263 599
imp 48083 89
all 48084
imp 48085 89
imp 438 48086
imp 45194 48087
spec 721 183 3652
spec 48088 279 48089
mp 45190 48090 45225
mp 1892 48091 3652
mp 48081 48082 48092
* 290 5
s 47329
= 48094 48095
imp 48096 89
all 48097
imp 48098 89
imp 48099 89
all 48100
imp 48101 89
* 286 17
* 286 44305
* 48103 48104
+ 48105 5
* 44306 48106
= 48107 48063
imp 48108 89
all 48109
imp 48110 89
* 305 5
* 305 31416
* 48112 48113
+ 48114 1
spec 48100 48115 3652
* 31417 48115
* 43410 48114
s 48118
= 48117 48119
spec 48109 48114 3652
= 48107 1
* 31417 48114
+ 48123 48071
* 44306 48105
+ 48125 48062
= 48126 1
+ 48123 48074
* 44305 44305
* 44305 48129
s 48130
+ 48125 48131
= 48132 1
* 957 48114
s 48134
+ 48123 48135
* 43348 48105
s 48137
+ 48125 48138
= 48139 1
+ 31417 957
* 48141 48114
s 48142
+ 44306 43348
* 48144 48105
s 48145
* 1 48105
s 48147
= 48146 48148
= 1 43439
= 43439 1
+ 305 183
* 48152 307
s 48153
+ 286 305
* 48155 314
s 48156
= 48157 1
+ 31416 957
s 48159
= 1 48144
+ 44306 1
+ 44305 1
s 48163
= 48162 48164
spec 11 31416 3652
spec 48165 957 48166
refl 48141
law 48168
subst 48161 48141 48160 48167 48169
= 48157 208
* 48155 1
+ 602 450
= 48172 48173
+ 280 5
* 48175 1
+ 44831 59
= 48176 48177
all 48178
spec 80 305 3652
spec 48179 183 48180
spec 48174 307 48181
refl 48154
law 48183
subst 48171 48153 48159 48182 48184
subst 48158 48160 48141 48170 48185
s 21452
= 43439 48187
+ 305 17
s 48189
= 1 48155
addS 305 17
law 48192
refl 48152
law 48194
subst 48191 48152 48190 48193 48195
= 280 208
+ 286 127
= 1 48198
refl 48189
law 48200
subst 48199 48189 142 3652 48201
refl 286
law 48203
subst 48197 142 48189 48202 48204
subst 9903 48190 48152 48196 48205
refl 43410
law 48207
subst 48188 286 48152 48206 48208
subst 48151 48154 48141 48186 48209
subst 48150 43410 48141 48210 48208
refl 48143
law 48212
subst 48149 48141 43410 48211 48213
+ 48123 48134
s 48215
+ 48125 48137
s 48217
= 48218 208
= 1 48145
* 48144 1
* 44306 1
* 43348 1
+ 48222 48223
= 48221 48224
+ 290 5
* 48226 1
* 290 1
+ 48228 59
= 48227 48229
all 48230
spec 80 31417 3652
spec 48231 957 48232
spec 48225 48114 48233
refl 48142
law 48235
subst 48220 48142 48215 48234 48236
refl 48216
law 48238
subst 48219 48215 48142 48237 48239
addS 48123 48134
law 48241
subst 48140 48216 48143 48240 48242
subst 48140 48143 48119 48214 48243
+ 48125 208
= 48132 48245
= 1 48137
= 48137 1
* 183 48112
* 307 48113
* 48249 48250
* 314 48104
* 1 48252
= 48253 48130
* 305 48103
= 1 48255
= 48255 1
* 183 5
* 305 48258
* 305 17
* 286 48260
= 48261 602
refl 48259
law 48263
subst 48262 48258 307 3652 48264
+ 47772 36297
+ 36416 48266
+ 5 48267
= 1 48261
= 48261 1
+ 5 36416
* 28537 48271
* 9770 46172
= 48273 1
+ 48271 48266
+ 46172 1
+ 17 47489
= 48276 48277
spec 45543 36416 45544
spec 48278 48266 48279
* 51 48271
* 127 48271
+ 48281 48282
* 51 46172
* 142 46172
+ 48284 48285
= 48286 1
+ 48271 48282
+ 46172 48285
= 48289 48276
= 48285 1
+ 36297 47772
+ 1 1804
= 47461 48293
spec 15 36297 3652
spec 48294 47772 48295
* 127 36416
+ 163 48297
* 142 1809
+ 161 48299
= 48300 1
+ 36297 48297
+ 1804 48299
= 48303 47461
= 48299 1
* 5 564
* 17 618
= 48307 70
refl 48306
law 48309
subst 48308 564 1809 26017 48310
* 36297 17
spec 37330 17 37331
* 163 17
* 161 127
= 48315 2609
refl 48314
law 48317
subst 48316 163 36297 37335 48318
= 1 48315
spec 37341 17 37347
subst 48320 48314 48297 48321 48318
subst 48305 48314 48312 48319 48322
subst 48305 48312 48306 48313 48323
subst 48305 48306 47772 48311 48324
refl 48302
law 48326
subst 48304 48297 47772 48325 48327
+ 1 48299
= 48300 48329
refl 48298
law 48331
subst 48330 163 36297 37335 48332
subst 48301 48302 48292 48328 48333
* 142 25
+ 161 537
= 48335 48336
spec 15938 5 15939
spec 48337 36416 48338
subst 48291 48298 48292 48334 48339
subst 48291 48292 48266 48296 48340
refl 48288
law 48342
subst 48290 48282 48266 48341 48343
+ 1 48285
= 48286 48345
= 48284 1
* 51 36416
+ 264 48348
+ 10291 25748
= 48350 1
+ 5 48348
+ 17 25748
= 48353 25
spec 56 36416 3652
refl 48352
law 48356
subst 48354 48348 36416 48355 48357
+ 1 25748
= 48350 48359
refl 48349
law 48361
subst 48360 264 5 10297 48362
subst 48351 48352 48271 48358 48363
spec 46929 36416 46930
subst 48347 48349 48271 48364 48365
refl 48283
law 48367
subst 48346 48281 48271 48366 48368
subst 48287 48288 48275 48344 48369
spec 47023 48271 47024
subst 48274 48283 48275 48370 48371
subst 48274 48275 48268 48280 48372
* 28537 48258
* 9770 48260
= 48375 47021
= 48260 1
* 28517 5
* 28537 17
= 48379 1
+ 264 69
+ 10291 564
= 48382 1
+ 5 69
+ 17 564
= 48385 25
refl 48384
law 48387
subst 48386 69 36416 36428 48388
= 48382 47797
refl 48381
law 48391
subst 48390 264 5 10297 48392
subst 48383 48384 48271 48389 48393
= 47003 47006
spec 6750 17 6751
spec 48395 5 48396
subst 48380 48381 48271 48394 48397
= 48260 10309
= 305 1
= 1 30188
= 30188 1
= 46509 208
refl 48009
law 48404
subst 48403 39402 17 39413 48405
addS 17 0
law 48407
subst 48402 48009 183 48406 48408
refl 7346
law 48410
subst 48401 7346 183 48409 48411
subst 48400 7346 28517 30193 48412
refl 48258
law 48414
subst 48399 183 28517 48413 48415
subst 48377 48378 48271 48398 48416
refl 48374
law 48418
subst 48376 48258 48271 48417 48419
* 1 48260
= 48261 48421
subst 48422 305 28537 46522 48264
subst 48270 48374 48272 48420 48423
subst 48270 48272 48268 48373 48424
subst 48269 48259 48268 48425 48264
+ 5 36297
* 28517 48427
+ 17 1804
* 28537 48429
= 48430 1
+ 36416 47772
+ 48427 48432
+ 1809 47867
+ 48429 48434
= 48435 1
+ 36297 48432
+ 5 48437
+ 1804 48434
+ 17 48439
= 48440 25
= 48439 1
+ 36416 48292
+ 1804 47867
+ 1809 48444
= 48445 47489
refl 48443
law 48447
subst 48446 48292 48266 48296 48448
+ 1804 47489
+ 1809 47461
= 48450 48451
+ 36244 8
+ 5 36453
= 48453 48454
all 48455
spec 34 36297 3652
spec 48456 36416 48457
spec 48452 47772 48458
subst 48442 48443 48267 48449 48459
refl 48438
law 48461
subst 48441 48437 48267 48460 48462
+ 48429 1
+ 17 47461
= 48464 48465
spec 45543 36297 45544
spec 48466 48432 48467
subst 48436 48438 48268 48463 48468
* 51 48427
* 17 48427
+ 48470 48471
* 51 48429
* 127 48429
+ 48473 48474
= 48475 1
+ 48427 48471
+ 48429 48474
= 48478 48464
= 48474 1
+ 69 47903
* 127 1804
+ 564 48482
= 48483 1
+ 36416 47903
+ 1809 48482
= 48486 47489
= 48482 1
* 36416 127
spec 36420 127 36423
* 564 142
= 48491 26014
refl 47913
law 48493
subst 48492 69 36416 36428 48494
= 1 48491
spec 36434 127 36435
subst 48496 47913 47903 48497 48494
subst 48488 47913 48489 48495 48498
subst 48488 48489 47772 48490 48499
refl 48485
law 48501
subst 48487 47903 47772 48500 48502
+ 1 48482
= 48483 48504
refl 48481
law 48506
subst 48505 69 36416 36428 48507
subst 48484 48485 48432 48503 48508
* 127 25
+ 564 489
= 48510 48511
spec 26055 5 26056
spec 48512 36297 48513
subst 48480 48481 48432 48509 48514
refl 48477
law 48516
subst 48479 48471 48432 48515 48517
+ 1 48474
= 48475 48519
= 48473 1
+ 264 47581
* 51 1804
+ 10291 48523
= 48524 1
+ 5 47581
+ 17 48523
= 48527 25
spec 56 36297 3652
refl 48526
law 48530
subst 48528 47581 36297 48529 48531
+ 1 48523
= 48524 48533
refl 48522
law 48535
subst 48534 264 5 10297 48536
subst 48525 48526 48427 48532 48537
spec 46929 36297 46930
subst 48521 48522 48427 48538 48539
refl 48472
law 48541
subst 48520 48470 48427 48540 48542
subst 48476 48477 48433 48518 48543
spec 48395 48427 48396
subst 48431 48472 48433 48544 48545
subst 48431 48433 48268 48469 48546
* 28517 48112
* 28537 48103
= 48549 47003
= 48103 1
* 28537 5
* 9770 17
= 48553 1
+ 264 163
+ 10291 161
= 48556 1
+ 5 163
+ 17 161
= 48559 25
refl 48558
law 48561
subst 48560 163 36297 37335 48562
+ 1 161
= 48556 48564
refl 48555
law 48566
subst 48565 264 5 10297 48567
subst 48557 48558 48427 48563 48568
spec 47023 5 47024
subst 48554 48555 48427 48569 48570
= 48103 10309
refl 48112
law 48573
subst 48572 305 28537 46522 48574
subst 48551 48552 48427 48571 48575
refl 48548
law 48577
subst 48550 48112 48427 48576 48578
* 1 48103
= 48255 48580
refl 48249
law 48582
subst 48581 183 28517 48413 48583
subst 48257 48548 48428 48579 48584
subst 48257 48428 48268 48547 48585
subst 48257 48268 48259 48426 48586
subst 48257 48259 31416 48265 48587
subst 48256 48249 31416 48588 48583
* 44305 1
= 48590 48130
= 1 48252
= 48252 1
* 307 305
* 48594 31416
* 314 286
* 48596 44305
* 1 44305
= 48597 48598
spec 38329 305 38330
refl 48595
law 48601
subst 48599 48594 31416 48600 48602
= 1 48597
* 48596 1
* 314 602
= 48605 48606
spec 38352 305 38353
spec 48607 31416 48608
subst 48604 48595 48250 48609 48602
subst 48593 48595 48072 48603 48610
refl 48250
law 48612
subst 48592 48250 48072 48611 48613
refl 48073
law 48615
subst 48591 48072 48250 48614 48616
subst 48254 31416 48249 48589 48617
* 48103 1
* 43348 48619
* 48255 1295
= 48620 48621
* 43394 59
* 599 2390
= 48623 48624
all 48625
* 31841 59
* 2582 70
= 48627 48628
all 48629
all 48630
spec 816 183 3652
spec 48631 307 48632
spec 48626 48112 48633
spec 48622 48113 48634
subst 48248 48251 48073 48618 48635
refl 48134
law 48637
subst 48247 48134 48073 48636 48638
refl 48128
law 48640
subst 48246 48073 48134 48639 48641
subst 48133 48136 48119 48244 48642
+ 48125 1
= 48126 48644
refl 48124
law 48646
subst 48645 48071 48074 3652 48647
subst 48127 48128 48119 48643 48648
+ 48105 1
* 44306 48650
+ 48125 48222
= 48651 48652
* 290 8
+ 48094 48228
= 48654 48655
all 48656
spec 74 31417 3652
spec 48657 48114 48658
spec 48653 1 48659
subst 48122 48124 48119 48649 48660
mp 48120 48121 48661
intro 48662
mp 48111 48116 48663
intro 48664
mp 48102 3652 48665
intro 48666
gen 48667
mp 48077 48093 48668
intro 48669
dne 48670
mp 48070 3652 48671
intro 48672
gen 48673
mp 47971 48061 48674
intro 48675
dne 48676
mp 47968 3652 48677
intro 48678
gen 48679
mp 516 3652 48680
intro 48681
dne 48682
intro 48683
intro 48684
intro 48685
intro 48686
gen 48687
gen 48688
gen 48689
gen 48690
mp 858 47958 48691
intro 48692
* 618 69
= 48694 1
* 127 83
* 127 69
* 142 48697
= 48698 1
* 127 46460
* 161 163
= 1 48701
spec 37341 70 37347
refl 812
law 48704
subst 48702 812 48700 48703 48705
= 48698 537
= 48697 1
* 17 163
= 1 48709
= 48709 1
= 48709 70
refl 46460
law 48713
subst 48712 70 10309 36338 48714
subst 48711 47901 47768 47922 48715
subst 48710 46460 47768 48716 48714
* 17 64
= 48297 1
* 1 69
= 48306 59
refl 48720
law 48722
subst 48721 69 36416 36428 48723
* 10309 5
spec 36360 5 36361
* 70 5
= 48314 10309
refl 48727
law 48729
subst 48728 70 10309 36338 48730
= 1 48314
spec 36372 5 36378
subst 48732 48727 48718 48733 48730
subst 48719 48727 48725 48731 48734
subst 48719 48725 48720 48726 48735
subst 48719 48720 47768 48724 48736
= 48697 489
refl 83
law 48739
subst 48738 59 64 47516 48740
subst 48708 48718 47768 48737 48741
subst 48708 47768 46460 48717 48742
refl 48696
law 48744
subst 48707 83 46460 48743 48745
subst 48699 48700 812 48706 48746
spec 46848 59 46849
subst 48695 48696 812 48747 48748
gen 48749
gen 48750
gen 48751
gen 48752
mp 817 48693 48753
intro 48754
spec 439 1 3652
mp 438 48756 3652
* 183 1
* 17 1939
s 48759
= 48758 48760
imp 48761 89
all 48762
imp 48763 89
s 59
* 6 48765
= 48766 804
spec 48762 48765 3652
s 64
* 208 48769
* 1 2801
s 48771
= 48770 48772
subst 508 5 208 3652 7284
* 6 5
s 48775
* 42631 48776
= 48777 1
+ 2801 48771
+ 2801 48779
+ 2801 48780
+ 1 48781
+ 1 48782
+ 1 48783
+ 51 48784
+ 51 48785
* 208 208
* 208 48787
s 48788
* 6 6
* 6 48790
s 48791
= 1 48792
= 48792 1
+ 48785 51
+ 802 803
+ 802 48796
+ 802 48797
+ 5 48798
+ 5 48799
+ 5 48800
+ 51 48801
+ 48802 51
= 48803 1
+ 48784 51
+ 51 48805
+ 48801 51
+ 51 48807
= 48808 263
= 48807 1
+ 51 48783
+ 1 48811
spec 46959 48783 46961
+ 48783 51
+ 1 48814
+ 48800 51
+ 5 48816
= 48817 8
= 48816 1
+ 51 48782
+ 1 48820
spec 46959 48782 46961
+ 48782 51
+ 1 48823
+ 48799 51
+ 5 48825
= 48826 8
= 48825 1
+ 51 48781
+ 1 48829
spec 46959 48781 46961
+ 48781 51
+ 1 48832
+ 48798 51
+ 5 48834
= 48835 8
= 48834 1
+ 51 48780
+ 2801 48838
+ 802 263
+ 802 1
+ 51 48841
= 48840 48842
+ 1939 8
+ 5 30097
= 48844 48845
all 48846
spec 34 2801 3652
spec 48847 51 48848
spec 48843 48780 48849
+ 48780 51
+ 2801 48851
+ 48797 51
+ 802 48853
= 48854 48841
= 48853 1
+ 51 48779
+ 2801 48857
spec 48843 48779 48849
+ 48779 51
+ 2801 48860
+ 48796 51
+ 802 48862
= 48863 48841
= 48862 1
+ 51 48771
+ 2801 48866
spec 48843 48771 48849
+ 48771 51
+ 2801 48869
+ 803 51
+ 802 48871
= 48872 48841
+ 803 1
+ 1 803
= 48874 48875
spec 15 48771 3652
spec 48876 51 48877
refl 48870
law 48879
subst 48873 48869 48866 48878 48880
+ 48796 1
+ 802 48874
= 48882 48883
+ 1939 5
+ 48885 1
= 48886 48844
all 48887
spec 23 2801 3652
spec 48888 48771 48889
spec 48884 51 48890
subst 48865 48870 48867 48881 48891
subst 48865 48867 48857 48868 48892
refl 48861
law 48894
subst 48864 48860 48857 48893 48895
+ 48797 1
+ 802 48882
= 48897 48898
spec 48888 48779 48889
spec 48899 51 48900
subst 48856 48861 48858 48896 48901
subst 48856 48858 48838 48859 48902
refl 48852
law 48904
subst 48855 48851 48838 48903 48905
+ 48798 1
+ 802 48897
= 48907 48908
spec 48888 48780 48889
spec 48909 51 48910
subst 48837 48852 48839 48906 48911
subst 48837 48839 48829 48850 48912
refl 48833
law 48914
subst 48836 48832 48829 48913 48915
+ 48799 1
+ 5 48907
= 48917 48918
spec 22 48781 45579
spec 48919 51 48920
subst 48828 48833 48830 48916 48921
subst 48828 48830 48820 48831 48922
refl 48824
law 48924
subst 48827 48823 48820 48923 48925
+ 48800 1
+ 5 48917
= 48927 48928
spec 22 48782 45579
spec 48929 51 48930
subst 48819 48824 48821 48926 48931
subst 48819 48821 48811 48822 48932
refl 48815
law 48934
subst 48818 48814 48811 48933 48935
+ 48801 1
+ 5 48927
= 48937 48938
spec 22 48783 45579
spec 48939 51 48940
subst 48810 48815 48812 48936 48941
subst 48810 48812 48785 48813 48942
refl 48806
law 48944
subst 48809 48805 48785 48943 48945
+ 48802 1
+ 51 48937
= 48947 48948
spec 6851 48784 6852
spec 48949 51 48950
subst 48804 48806 48786 48946 48951
s 48785
= 1 48803
+ 48785 0
s 48955
+ 48802 0
s 48957
= 48958 208
add0 48785
law 48960
refl 48956
law 48962
subst 48959 48955 48785 48961 48963
addS 48785 0
law 48965
subst 48804 48956 48953 48964 48966
refl 48795
law 48968
subst 48954 48795 48953 48967 48969
= 48792 208
= 48791 1
+ 1 2801
+ 1 48973
+ 51 48974
* 263 48975
+ 5 802
+ 5 48977
+ 51 48978
* 6746 48979
= 48980 1
+ 1 48780
+ 48975 48982
+ 5 48797
+ 48979 48984
= 48985 1
+ 48974 48982
+ 51 48987
+ 48978 48984
+ 51 48989
= 48990 263
= 48989 1
+ 48973 48982
+ 1 48993
+ 48977 48984
+ 5 48995
= 48996 8
= 48995 1
+ 2801 48982
+ 1 48999
+ 802 48984
+ 5 49001
= 49002 8
+ 802 8
+ 5 48841
= 49004 49005
spec 48847 1 48848
spec 49006 48780 49007
refl 49000
law 49009
subst 49003 48999 48782 49008 49010
+ 48977 1
= 49012 49005
spec 22 2801 45579
spec 49013 48982 49014
subst 48998 49000 48783 49011 49015
refl 48994
law 49017
subst 48997 48993 48783 49016 49018
+ 48978 1
+ 5 49012
= 49020 49021
spec 22 48973 45579
spec 49022 48982 49023
subst 48992 48994 48784 49019 49024
refl 48988
law 49026
subst 48991 48987 48784 49025 49027
+ 48979 1
+ 51 49020
= 49029 49030
spec 6851 48974 6852
spec 49031 48982 49032
subst 48986 48988 48785 49028 49033
* 51 48975
* 1 48975
+ 49035 49036
* 51 48979
* 5 48979
+ 49038 49039
= 49040 1
+ 48975 49036
+ 48979 49039
= 49043 49029
= 49039 1
* 1 48974
+ 52 49046
* 5 48978
+ 10253 49048
= 49049 1
+ 1 49046
+ 5 49048
= 49052 8
= 49048 1
* 1 48973
+ 2801 49055
* 5 48977
+ 802 49057
= 49058 48841
* 5 8
+ 802 59
= 49060 49061
spec 73 1 45671
spec 49062 2801 49063
refl 49056
law 49065
subst 49059 49055 48779 49064 49066
spec 49062 48973 49063
subst 49054 49056 48780 49067 49068
refl 49051
law 49070
subst 49053 49046 48780 49069 49071
+ 1 49048
= 49049 49073
refl 49047
law 49075
subst 49074 52 1 23512 49076
subst 49050 49051 48982 49072 49077
spec 45685 48974 45686
subst 49045 49047 48982 49078 49079
refl 49042
law 49081
subst 49044 49036 48982 49080 49082
+ 1 49039
= 49040 49084
= 49038 1
* 51 48974
+ 12582 49087
* 51 48978
+ 12582 49089
= 49090 1
+ 51 49087
+ 51 49089
= 49093 263
= 49089 1
* 51 48973
+ 55 49096
* 51 48977
+ 264 49098
= 49099 1
+ 1 49096
+ 5 49098
= 49102 8
= 49098 1
* 51 2801
+ 55 49105
* 51 802
+ 264 49107
= 49108 1
+ 1 49105
+ 5 49107
= 49111 8
spec 56 2801 3652
refl 49110
law 49114
subst 49112 49105 2801 49113 49115
+ 1 49107
= 49108 49117
refl 49106
law 49119
subst 49118 55 1 46101 49120
subst 49109 49110 48973 49116 49121
spec 12603 1 12604
spec 12602 2801 49123
subst 49104 49106 48973 49122 49124
refl 49101
law 49126
subst 49103 49096 48973 49125 49127
+ 1 49098
= 49099 49129
refl 49097
law 49131
subst 49130 55 1 46101 49132
subst 49100 49101 48974 49128 49133
spec 12602 48973 49123
subst 49095 49097 48974 49134 49135
refl 49092
law 49137
subst 49094 49087 48974 49136 49138
+ 1 49089
= 49090 49140
refl 49088
law 49142
subst 49141 12582 51 12587 49143
subst 49091 49092 48975 49139 49144
spec 12599 48974 12605
subst 49086 49088 48975 49145 49146
refl 49037
law 49148
subst 49085 49035 48975 49147 49149
subst 49041 49042 48983 49083 49150
spec 6750 1 6751
spec 6749 48975 49152
subst 48981 49037 48983 49151 49153
subst 48981 48983 48785 49034 49154
* 263 48787
* 6746 48790
= 49157 6747
= 48790 1
* 263 263
* 6746 6746
= 49161 1
+ 263 48973
spec 6850 48973 48027
* 1 263
+ 12597 49165
* 51 6746
* 5 6746
+ 49167 49168
= 49169 1
+ 263 49165
+ 6746 49168
= 49172 6848
= 49168 1
+ 52 2801
+ 10253 802
+ 1 802
= 49176 49177
refl 49175
law 49179
subst 49178 52 1 23512 49180
spec 45685 1 45686
subst 49174 49175 48973 49181 49182
refl 49171
law 49184
subst 49173 49165 48973 49183 49185
+ 1 49168
= 49169 49187
= 49167 1
+ 12582 264
= 49190 1
+ 51 55
+ 51 264
= 49193 263
refl 49192
law 49195
subst 49194 55 1 46101 49196
+ 1 264
= 49190 49198
refl 12598
law 49200
subst 49199 12582 51 12587 49201
subst 49191 49192 263 49197 49202
spec 12599 1 12605
subst 49189 12598 263 49203 49204
refl 49166
law 49206
subst 49188 12597 263 49205 49207
subst 49170 49171 49163 49186 49208
spec 6749 263 49152
subst 49162 49166 49163 49209 49210
subst 49162 49163 48975 49164 49211
* 263 208
* 6746 6
= 49214 6747
refl 49213
law 49216
subst 49215 208 263 48050 49217
* 1 6
= 48790 49219
refl 48787
law 49221
subst 49220 208 263 48050 49222
subst 49159 49213 49160 49218 49223
subst 49159 49160 48975 49212 49224
refl 49156
law 49226
subst 49158 48787 48975 49225 49227
* 1 48790
= 48791 49229
refl 48788
law 49231
subst 49230 208 263 48050 49232
subst 48972 49156 48976 49228 49233
subst 48972 48976 48785 49155 49234
refl 48789
law 49236
subst 48971 48788 48785 49235 49237
subst 48794 48953 48795 48970 49238
subst 48794 48795 48786 48952 49239
subst 48793 48789 48786 49240 49237
+ 51 48973
* 6846 49242
+ 51 6746
+ 51 48977
* 49244 49245
= 49246 1
+ 1 48982
+ 51 49248
+ 49242 49249
+ 5 48984
+ 51 49251
+ 49245 49252
= 49253 1
+ 48973 49249
+ 51 49255
+ 48977 49252
+ 51 49257
= 49258 263
= 49257 1
+ 2801 49249
+ 1 49261
+ 802 49252
+ 5 49263
= 49264 8
= 49263 1
+ 2801 49248
+ 51 49267
+ 802 49251
+ 51 49269
= 49270 263
= 49269 1
spec 49006 48982 49007
subst 49272 49000 48783 49011 49273
refl 49268
law 49275
subst 49271 49267 48783 49274 49276
spec 48843 49248 48849
subst 49266 49268 48811 49277 49278
refl 49262
law 49280
subst 49265 49261 48811 49279 49281
spec 49013 49249 49014
subst 49260 49262 48812 49282 49283
subst 49260 48812 48785 48813 49284
refl 49256
law 49286
subst 49259 49255 48785 49285 49287
+ 49245 1
+ 51 49012
= 49289 49290
spec 6851 48973 6852
spec 49291 49249 49292
subst 49254 49256 48786 49288 49293
* 51 49242
* 263 49242
+ 49295 49296
* 51 49245
* 6746 49245
+ 49298 49299
= 49300 1
+ 49242 49296
+ 49245 49299
= 49303 49289
= 49299 1
+ 1 48779
+ 49242 49306
+ 5 48796
+ 49245 49308
= 49309 1
+ 48973 49306
+ 51 49311
+ 48977 49308
+ 51 49313
= 49314 263
= 49313 1
+ 2801 49306
+ 1 49317
+ 802 49308
+ 5 49319
= 49320 8
spec 49006 48779 49007
refl 49318
law 49323
subst 49321 49317 48982 49322 49324
spec 49013 49306 49014
subst 49316 49318 49248 49325 49326
refl 49312
law 49328
subst 49315 49311 49248 49327 49329
spec 49291 49306 49292
subst 49310 49312 49249 49330 49331
* 1 49242
+ 49295 49333
* 5 49245
+ 49298 49335
= 49336 1
+ 49242 49333
+ 49245 49335
= 49339 49289
= 49335 1
+ 52 49055
+ 10253 49057
= 49343 1
+ 1 49055
+ 5 49057
= 49346 8
refl 49345
law 49348
subst 49347 49055 48779 49064 49349
+ 1 49057
= 49343 49351
refl 49342
law 49353
subst 49352 52 1 23512 49354
subst 49344 49345 49306 49350 49355
spec 45685 48973 45686
subst 49341 49342 49306 49356 49357
refl 49338
law 49359
subst 49340 49333 49306 49358 49360
+ 1 49335
= 49336 49362
= 49298 1
+ 12582 49096
+ 12582 49098
= 49366 1
+ 51 49096
+ 51 49098
= 49369 263
refl 49368
law 49371
subst 49370 49096 48973 49125 49372
= 49366 49129
refl 49365
law 49375
subst 49374 12582 51 12587 49376
subst 49367 49368 49242 49373 49377
spec 12599 48973 12605
subst 49364 49365 49242 49378 49379
refl 49334
law 49381
subst 49363 49295 49242 49380 49382
subst 49337 49338 49307 49361 49383
spec 6749 49242 49152
subst 49305 49334 49307 49384 49385
subst 49305 49307 49249 49332 49386
refl 49302
law 49388
subst 49304 49296 49249 49387 49389
+ 1 49299
= 49300 49391
refl 49297
law 49393
subst 49392 49295 49242 49380 49394
subst 49301 49302 49250 49390 49395
* 49244 1
+ 55 6747
= 49397 49398
spec 6750 263 6751
spec 49399 49242 49400
subst 49247 49297 49250 49396 49401
subst 49247 49250 48786 49294 49402
* 208 1
s 49404
* 6846 49405
* 49244 48776
= 49407 49397
= 48776 1
+ 48973 51
+ 48977 51
= 49411 1
+ 51 2801
+ 1 49413
spec 46959 2801 46961
+ 2801 51
+ 1 49416
+ 802 51
+ 5 49418
= 49419 8
= 48841 49177
spec 15 2801 3652
spec 49421 51 49422
refl 49417
law 49424
subst 49420 49416 49413 49423 49425
spec 49013 51 49014
subst 49412 49417 49414 49426 49427
subst 49412 49414 49242 49415 49428
s 48973
= 1 49411
+ 48973 0
s 49432
+ 48977 0
s 49434
= 49435 208
add0 48973
law 49437
refl 49433
law 49439
subst 49436 49432 48973 49438 49440
addS 48973 0
law 49442
subst 49412 49433 49430 49441 49443
refl 49410
law 49445
subst 49431 49410 49430 49444 49446
= 48776 208
= 48775 1
* 263 1
* 6746 5
= 49451 1
+ 55 2801
+ 264 802
= 49454 49177
refl 49453
law 49456
subst 49455 55 1 46101 49457
spec 6749 1 49152
subst 49452 49453 48973 49458 49459
= 48775 64
refl 49404
law 49462
subst 49461 208 263 48050 49463
subst 49449 49450 48973 49460 49464
refl 49405
law 49466
subst 49448 49404 48973 49465 49467
subst 49409 49430 49410 49447 49468
subst 49409 49410 49242 49429 49469
refl 49406
law 49471
subst 49408 49405 49242 49470 49472
* 1 48776
= 48777 49474
s 208
= 42631 1
+ 263 51
+ 6746 51
= 49479 1
+ 51 48031
+ 51 48004
= 49482 263
refl 49481
law 49484
subst 49483 48031 263 48033 49485
spec 6850 51 48027
subst 49480 49481 6846 49486 49487
s 263
= 1 49479
+ 263 0
s 49491
+ 6746 0
s 49493
= 49494 208
add0 263
law 49496
refl 49492
law 49498
subst 49495 49491 263 49497 49499
addS 263 0
law 49501
subst 49480 49492 49489 49500 49502
refl 49478
law 49504
subst 49490 49478 49489 49503 49505
= 42631 208
refl 49476
law 49508
subst 49507 208 263 48050 49509
subst 49477 49489 49478 49506 49510
subst 49477 49478 6846 49488 49511
* 49476 49405
refl 49513
law 49514
subst 49475 49476 6846 49512 49515
subst 48778 49406 49243 49473 49516
subst 48778 49243 48786 49403 49517
subst 48778 48786 48789 49241 49518
subst 48773 208 5 48774 49519
mp 48767 48768 49520
intro 49521
mp 48764 3652 49522
intro 49523
gen 49524
mp 211 48757 49525
intro 49526
dne 49527
intro 49528
gen 49529
mp 810 48755 49530
intro 49531
imp 781 89
all 49533
= 44628 17
imp 49535 89
all 49536
imp 49537 89
imp 49538 89
imp 1034 49539
imp 49540 89
imp 49541 89
all 49542
imp 49543 89
* 208 5
spec 462 49545 3652
spec 49544 17 49546
imp 1042 89
all 49548
imp 49549 89
spec 49548 1 3652
imp 44635 1042
* 838 1
+ 49553 5
= 49554 307
imp 49555 89
all 49556
imp 49557 89
imp 49558 89
imp 31353 49559
imp 49560 89
imp 49561 31362
all 49562
= 774 314
imp 49564 89
all 49565
imp 49566 89
imp 49567 89
imp 772 49568
imp 49569 89
imp 49570 31287
all 49571
all 49572
spec 794 127 3652
spec 49573 17 49574
spec 49563 5 49575
spec 49552 1 49576
mp 781 49577 3652
mp 790 49551 49578
intro 49579
mp 49550 3652 49580
intro 49581
gen 49582
mp 49534 49547 49583
intro 49584
dne 49585
gen 49586
gen 49587
gen 49588
mp 801 49532 49589
intro 49590
mp 780 3652 44774
intro 49592
dne 49593
mp 772 3652 49594
mp 778 3652 3652
intro 49596
intro 49597
mp 780 3652 49598
intro 49599
dne 49600
spec 917 1 3652
= 1 44787
subst 49603 774 142 3652 44795
subst 16589 774 783 44796 49604
mp 784 49602 49605
intro 49606
mp 919 3652 49607
intro 49608
gen 49609
mp 777 49601 49610
intro 49611
dne 49612
mp 787 49595 49613
intro 49614
intro 49615
gen 49616
gen 49617
gen 49618
gen 49619
mp 795 49591 49620
intro 49621
= 8 305
imp 49623 89
all 49624
imp 49625 89
imp 49626 752
imp 438 49627
all 49628
imp 49629 756
imp 49630 89
imp 49631 89
imp 438 49632
imp 49633 89
imp 49634 89
all 49635
imp 49636 89
imp 764 49637
all 49638
imp 1519 752
imp 438 49640
all 49641
imp 49642 215
imp 49643 89
imp 49644 89
imp 438 49645
imp 49646 89
imp 49647 89
all 49648
imp 49649 89
ind 764
= 59 183
imp 49652 89
all 49653
imp 49654 89
imp 1519 49655
imp 438 49656
all 49657
imp 117 89
imp 49658 49659
imp 49660 89
imp 49661 89
imp 444 49662
imp 49663 89
spec 49648 208 3652
mp 444 3652 47973
= 263 0
imp 49667 89
all 49668
imp 49669 89
spec 196 0 3652
spec 3671 1 3672
spec 3670 0 49672
mp 438 49673 3652
mp 1519 49674 3652
mp 49670 49671 49675
intro 49676
dne 49677
intro 49678
intro 49679
gen 49680
mp 49658 3652 49681
mp 117 49682 44610
intro 49683
mp 49661 49666 49684
intro 49685
mp 49664 49665 49686
intro 49687
mp 49650 49651 49688
= 8 286
imp 49690 89
all 49691
imp 49692 89
imp 49693 752
imp 438 49694
all 49695
imp 1053 89
imp 49696 49697
imp 49698 89
imp 49699 89
imp 438 49700
imp 49701 89
imp 49702 89
all 49703
imp 49704 89
* 5 183
= 263 49706
imp 49707 89
all 49708
imp 49709 89
* 17 305
= 59 49711
imp 49712 89
all 49713
imp 49714 89
imp 49626 49715
imp 438 49716
all 49717
= 128 49706
imp 49719 89
all 49720
imp 49721 89
imp 49722 89
imp 49718 49723
imp 49724 89
imp 49725 89
imp 49710 49726
imp 49727 89
spec 49703 49219 3652
= 263 183
imp 49730 89
all 49731
imp 49732 89
spec 721 1 3652
spec 720 6 49734
mp 438 49735 3652
spec 444 5 3652
mp 49733 49736 49737
mp 49710 3652 49738
= 1 183
imp 49740 89
= 70 163
imp 49742 89
all 49743
imp 49744 89
imp 39011 49745
spec 732 5 36949
spec 49746 183 49747
imp 825 873
imp 438 49749
spec 49750 1 3652
mp 438 49751 3652
spec 735 17 37655
spec 224 183 47309
mp 49626 49754 3652
mp 49741 49755 3652
mp 449 49753 49756
mp 748 49752 49757
mp 752 49748 49758
mp 49715 3652 49759
intro 49760
= 64 49706
spec 49713 5 3652
= 10309 49711
subst 11916 1 183 3652 4924
* 1 305
= 450 49766
spec 66 183 3652
spec 49767 5 49768
subst 49764 183 1 49765 49769
mp 49762 49763 49770
intro 49771
mp 49715 3652 49772
intro 49773
mp 49741 49761 49774
intro 49775
dne 49776
intro 49777
intro 49778
gen 49779
mp 49718 3652 49780
= 8 49706
imp 49782 89
all 49783
imp 49784 89
spec 40218 1 40219
spec 39228 49219 49786
mp 136 49787 3652
spec 743 1 3652
spec 742 6 49789
mp 49733 49790 49737
mp 49785 49788 49791
mp 49722 49781 49792
intro 49793
mp 49725 49739 49794
intro 49795
mp 49728 49729 49796
intro 49797
intro 49798
mp 136 3652 3652
intro 49800
intro 49801
mp 757 3652 49802
intro 49803
dne 49804
mp 136 49799 49805
intro 49806
mp 755 3652 3652
intro 49808
intro 49809
mp 757 3652 49810
intro 49811
dne 49812
mp 755 49807 49813
intro 49814
mp 758 3652 3652
intro 49816
intro 49817
mp 760 3652 49818
intro 49819
dne 49820
mp 758 49815 49821
intro 49822
mp 760 3652 44010
intro 49824
dne 49825
mp 438 49823 49826
intro 49827
mp 761 49828 3652
mp 49705 3652 49829
intro 49830
gen 49831
mp 763 3652 49832
intro 49833
dne 49834
intro 49835
gen 49836
mp 49639 49689 49837
gen 49838
mp 766 49622 49839
intro 49840
+ 3027 1
= 49842 69
imp 49843 89
all 49844
imp 49845 89
= 25 3027
imp 49847 89
all 49848
imp 49849 89
= 128 3014
imp 49851 89
all 49852
imp 49853 89
+ 3014 1
= 49855 5
imp 49856 89
all 49857
imp 49858 89
imp 49859 136
imp 49854 49860
spec 39229 10253 39230
spec 49861 59 49862
= 5 10253
imp 634 136
spec 125 5 3652
spec 49865 10253 49866
= 1 3027
refl 10253
law 49869
subst 49868 10253 5 10260 49870
mp 49864 49867 49871
mp 49850 49863 49872
= 49855 163
imp 49874 89
all 49875
imp 49876 89
imp 438 49877
imp 37547 49878
= 162 535
imp 49880 89
all 49881
imp 49882 89
imp 123 49883
imp 39283 49884
all 49885
= 9905 127
imp 49887 89
all 49888
imp 49889 89
= 40011 163
imp 49891 89
all 49892
imp 49893 89
imp 123 49894
imp 49890 49895
all 49896
all 49897
spec 172 5 3652
spec 49898 5 49899
spec 49886 51 49900
spec 49879 1 49901
mp 37543 49902 37569
mp 438 49903 3652
mp 49846 49873 49904
intro 49905
gen 49906
gen 49907
mp 744 49841 49908
intro 49909
+ 7346 1
= 49911 48004
imp 49912 89
all 49913
imp 49914 89
= 30683 18
imp 49916 89
all 49917
imp 49918 89
imp 49919 39226
all 49920
spec 181 5 3652
spec 49921 1 49922
spec 179 51 49923
= 184 48004
imp 49925 89
all 49926
imp 49927 89
= 49911 183
imp 49929 89
all 49930
imp 49931 89
+ 30188 1
= 49933 305
imp 49934 89
all 49935
imp 49936 89
= 49933 5
imp 49938 89
all 49939
imp 49940 89
imp 31491 49941
imp 49937 49942
+ 9904 1
= 49944 17
imp 49945 89
all 49946
imp 49947 89
= 49944 5
imp 49949 89
all 49950
imp 49951 89
imp 123 49952
imp 49948 49953
all 49954
spec 140 48004 3652
spec 49955 6 49956
spec 49943 48031 49957
= 48004 6
imp 48007 49941
spec 125 48004 3652
spec 49960 6 49961
refl 6
law 49963
subst 49740 6 6746 48020 49964
subst 48007 6746 6 49965 48005
mp 49959 49962 49966
mp 49932 49958 49967
= 7 48004
imp 49969 89
all 49970
imp 49971 89
= 306 183
imp 49973 89
all 49974
imp 49975 89
imp 201 31491
imp 49976 49977
spec 31504 208 31505
spec 49978 48031 49979
mp 188 49980 3652
= 208 48031
imp 48030 201
spec 125 208 3652
spec 49983 48031 49984
subst 48034 48031 263 48033 48048
subst 48030 263 48031 49986 48050
mp 49982 49985 49987
mp 49972 49981 49988
mp 49928 49968 49989
mp 49915 49924 49990
intro 49991
gen 49992
gen 49993
mp 737 49910 49994
intro 49995
= 537 564
imp 49997 89
all 49998
imp 49999 89
* 127 64
= 50001 69
spec 49998 64 3652
* 142 36416
= 50004 1
* 489 5
* 535 17
= 50007 10309
refl 50006
law 50009
subst 50008 489 17 3652 50010
= 1 50007
spec 36375 5 37437
subst 50012 50006 50001 50013 50010
subst 50005 50006 69 50011 50014
mp 50002 50003 50015
intro 50016
mp 50000 3652 50017
intro 50018
gen 50019
mp 725 3652 50020
intro 50021
dne 50022
intro 50023
gen 50024
gen 50025
gen 50026
mp 734 49996 50027
intro 50028
+ 12582 1
= 50030 69
imp 50031 89
all 50032
imp 50033 89
= 263 12582
imp 50035 89
all 50036
imp 50037 89
= 50030 5
imp 50039 89
all 50040
imp 50041 89
imp 50042 438
imp 50038 50043
spec 3671 12582 3672
spec 50044 59 50045
= 51 12582
imp 36789 438
spec 125 51 3652
spec 50048 12582 50049
= 1 12582
subst 50051 12582 51 12587 23614
mp 50047 50050 50052
mp 50038 50046 50053
= 50030 163
imp 50055 89
all 50056
imp 50057 89
imp 438 50058
imp 488 50059
= 45205 535
imp 50061 89
all 50062
imp 50063 89
imp 123 50064
imp 821 50065
all 50066
spec 45220 5 45221
spec 50067 51 50068
spec 50060 1 50069
mp 513 50070 3652
mp 438 50071 3652
mp 50034 50054 50072
intro 50073
intro 50074
gen 50075
gen 50076
mp 722 50029 50077
intro 50078
* 368 5
+ 2230 50080
= 1 50081
imp 1716 50082
= 2895 2220
imp 50084 89
all 50085
imp 50086 89
imp 50087 89
imp 563 50088
imp 50089 89
imp 821 50090
imp 50091 89
imp 50083 50092
imp 50093 89
imp 50094 89
all 50095
= 1 2220
imp 507 50097
= 518 18382
imp 50099 89
all 50100
imp 50101 89
imp 50102 89
imp 517 50103
imp 50104 89
imp 513 50105
imp 50106 89
imp 50098 50107
imp 50108 89
imp 50109 89
all 50110
imp 50111 89
* 368 1
+ 10245 50113
spec 533 50114 3652
spec 50112 17 50115
= 24297 1296
imp 50117 89
all 50118
imp 50119 89
imp 50120 89
all 50121
imp 50122 89
imp 28682 89
imp 50123 50124
imp 50125 89
imp 50126 89
imp 1292 50127
imp 50128 89
imp 50129 89
all 50130
imp 50131 89
imp 50132 89
all 50133
imp 50134 89
= 1 2231
imp 2800 50136
= 30356 18391
imp 50138 89
all 50139
imp 50140 89
imp 50141 89
imp 627 50142
imp 50143 89
imp 2808 50144
imp 50145 89
imp 50137 50146
imp 50147 89
imp 50148 89
all 50149
= 1 18391
imp 507 50151
= 518 384
imp 50153 89
all 50154
imp 50155 89
imp 50156 89
imp 517 50157
imp 50158 89
imp 513 50159
imp 50160 89
imp 50152 50161
imp 50162 89
imp 50163 89
all 50164
imp 50165 89
+ 17 10245
spec 533 50167 3652
spec 50166 127 50168
imp 2431 89
imp 2384 50170
imp 50171 89
imp 50172 89
all 50173
imp 50174 89
imp 50175 89
all 50176
imp 50177 89
imp 1896 1290
imp 50179 89
= 24297 2233
imp 50181 89
all 50182
imp 50183 89
imp 50184 89
all 50185
imp 50186 89
imp 50187 50124
imp 50188 89
imp 50189 89
imp 50180 50190
imp 50191 89
imp 50192 89
all 50193
imp 50194 89
spec 50176 5 3652
spec 50193 1 3652
= 2809 18382
imp 50198 89
all 50199
imp 50200 89
imp 50201 89
imp 675 50202
= 5 2220
imp 2800 50204
imp 50203 89
imp 2808 50206
imp 50207 89
imp 50205 50208
mp 50207 3652 3652
intro 50210
intro 50211
mp 50209 3652 50212
intro 50213
dne 50214
mp 2808 50215 3652
mp 675 3652 3652
intro 50217
intro 50218
mp 50203 50216 50219
intro 50220
dne 50221
mp 675 3652 50222
mp 50145 3652 3652
intro 50224
intro 50225
mp 50147 3652 50226
intro 50227
dne 50228
mp 2808 50229 3652
mp 627 3652 3652
intro 50231
intro 50232
mp 50143 50230 50233
intro 50234
dne 50235
mp 627 50223 50236
intro 50237
mp 678 3652 50238
= 24305 2233
imp 50240 89
all 50241
imp 50242 89
imp 50243 89
all 50244
imp 50245 89
imp 24217 50246
spec 24322 5 24323
spec 50247 2220 50248
imp 50209 89
= 1 18382
imp 1885 50251
+ 681 5
= 50253 370
imp 50254 89
all 50255
imp 50256 89
imp 50257 89
imp 1289 50258
imp 50259 89
imp 1892 50260
imp 50261 89
imp 50252 50262
imp 50263 89
imp 50264 24312
= 1 370
imp 507 50266
= 518 18359
imp 50268 89
all 50269
imp 50270 89
imp 50271 89
imp 517 50272
imp 50273 89
imp 513 50274
imp 50275 89
imp 50267 50276
imp 50277 89
+ 2387 489
= 659 50279
imp 50280 89
all 50281
imp 50282 89
imp 50283 89
all 50284
imp 50285 89
imp 50278 50286
all 50287
spec 670 2220 3652
spec 50288 142 50289
spec 50265 5 50290
mp 50250 50291 3652
mp 24202 50249 50292
mp 689 3652 50293
+ 384 681
= 30230 50295
imp 50296 89
all 50297
imp 50298 89
imp 50299 89
all 50300
imp 50301 89
= 24305 1296
imp 50303 89
all 50304
imp 50305 89
imp 50306 89
all 50307
imp 50308 89
imp 29993 50309
spec 24322 1 24323
spec 50310 2231 50311
imp 1885 50151
= 50253 384
imp 50314 89
all 50315
imp 50316 89
imp 50317 89
imp 1289 50318
imp 50319 89
imp 1892 50320
imp 50321 89
imp 50313 50322
imp 50323 89
+ 18368 1295
= 24305 50325
imp 50326 89
all 50327
imp 50328 89
imp 50329 89
all 50330
imp 50331 89
imp 50324 50332
= 1 384
imp 507 50334
= 518 18368
imp 50336 89
all 50337
imp 50338 89
imp 50339 89
imp 517 50340
imp 50341 89
imp 513 50342
imp 50343 89
imp 50335 50344
imp 50345 89
+ 2400 489
= 659 50347
imp 50348 89
all 50349
imp 50350 89
imp 50351 89
all 50352
imp 50353 89
imp 50346 50354
all 50355
spec 670 2231 3652
spec 50356 142 50357
spec 50333 1 50358
mp 50148 50359 3652
mp 50302 50312 50360
mp 698 50294 50361
intro 50362
mp 701 50239 50363
intro 50364
mp 704 50197 50365
intro 50366
mp 50195 50196 50367
intro 50368
mp 50178 3652 50369
intro 50370
gen 50371
mp 50150 50169 50372
intro 50373
dne 50374
mp 50135 3652 50375
intro 50376
gen 50377
mp 50096 50116 50378
intro 50379
dne 50380
intro 50381
gen 50382
gen 50383
gen 50384
mp 714 50079 50385
intro 50386
imp 482 206
= 40197 142
imp 50389 89
imp 563 50390
imp 50391 89
imp 50392 89
all 50393
imp 50394 89
imp 488 50395
imp 50396 89
imp 50388 50397
imp 50398 89
imp 50399 89
all 50400
= 468 279
imp 50402 89
imp 467 50403
imp 50404 89
imp 50405 89
all 50406
imp 50407 89
imp 513 50408
imp 50409 89
imp 582 50410
imp 50411 89
imp 50412 89
all 50413
imp 50414 89
spec 590 17 3652
spec 50415 5 50416
+ 279 537
= 536 50418
imp 50419 89
all 50420
imp 50421 89
imp 50422 89
all 50423
imp 50424 89
spec 50423 1 3652
+ 127 3015
= 36075 50427
spec 662 0 3652
= 659 1
+ 163 17
= 50431 1
+ 142 3026
= 1 50433
= 50433 1
= 50433 143
refl 50427
law 50437
subst 50436 3015 0 7921 50438
subst 50435 39403 127 46512 50439
subst 50434 50427 127 50440 50438
= 5 127
imp 482 50442
+ 489 17
= 50444 142
imp 50445 89
all 50446
imp 50447 89
imp 50448 89
imp 1155 50449
imp 50450 89
imp 488 50451
imp 50452 89
imp 50443 50453
imp 50454 89
imp 1716 507
= 162 279
imp 50457 89
imp 627 50458
imp 50459 89
imp 50460 89
all 50461
imp 50462 89
imp 821 50463
imp 50464 89
imp 50456 50465
imp 50466 89
imp 1716 16389
= 2895 279
imp 50469 89
all 50470
imp 50471 89
imp 50472 89
imp 563 50473
imp 50474 89
imp 821 50475
imp 50476 89
imp 50468 50477
imp 50478 89
imp 50479 50389
imp 50467 50480
imp 2800 507
= 40011 307
imp 50483 89
imp 1289 50484
imp 50485 89
imp 50486 89
all 50487
imp 50488 89
imp 2808 50489
imp 50490 89
imp 50482 50491
imp 50492 89
imp 2800 32733
= 30356 307
imp 50495 89
all 50496
imp 50497 89
imp 50498 89
imp 627 50499
imp 50500 89
imp 2808 50501
imp 50502 89
imp 50494 50503
imp 50504 89
imp 50505 629
imp 50493 50506
all 50507
= 565 314
imp 50509 89
imp 563 50510
imp 50511 89
imp 50512 89
all 50513
imp 50514 89
imp 488 50515
imp 50516 89
imp 559 50517
imp 50518 89
imp 482 32704
= 490 314
imp 50521 89
all 50522
imp 50523 89
imp 50524 89
imp 467 50525
imp 50526 89
imp 488 50527
imp 50528 89
imp 50520 50529
imp 50530 89
= 468 307
imp 50531 50532
imp 50519 50533
all 50534
all 50535
spec 657 127 3652
spec 50536 17 50537
spec 50508 1 50538
spec 50481 5 50539
mp 50399 50540 3652
mp 50455 50541 3652
subst 50432 127 50427 50441 50542
+ 10309 5
= 1 50431
= 50431 42
refl 518
law 50547
subst 50546 70 10309 36338 50548
subst 50545 518 50544 50549 50548
+ 5 10309
spec 39095 10309 39846
= 659 25
refl 36075
law 50554
subst 50553 70 10309 36338 50555
subst 50430 50551 50544 50552 50556
subst 50430 50544 518 50550 50557
subst 50430 518 50427 50543 50558
mp 50428 50429 50559
intro 50560
mp 664 50426 50561
intro 50562
mp 50425 3652 50563
intro 50564
gen 50565
mp 50401 50417 50566
intro 50567
dne 50568
intro 50569
gen 50570
gen 50571
gen 50572
mp 671 50387 50573
intro 50574
imp 1716 482
+ 618 1
= 50577 279
imp 50578 89
imp 627 50579
imp 50580 89
imp 50581 89
all 50582
imp 50583 89
imp 821 50584
imp 50585 89
imp 50576 50586
imp 50587 89
imp 50479 569
imp 50588 50589
imp 821 50590
imp 50505 632
imp 50493 50592
imp 2808 50593
all 50594
imp 50532 89
imp 467 50596
imp 50597 89
imp 50531 50598
imp 50519 50599
imp 488 50600
all 50601
all 50602
spec 651 127 3652
spec 50603 17 50604
spec 50595 5 50605
spec 50591 1 50606
mp 488 50607 11377
mp 576 50608 3652
mp 501 50609 3652
mp 469 3652 3652
intro 50611
intro 50612
mp 471 50610 50613
intro 50614
dne 50615
mp 469 3652 50616
intro 50617
= 898 1
mp 484 3652 3652
intro 50620
intro 50621
mp 500 3652 50622
intro 50623
dne 50624
mp 482 50625 3652
= 898 13
= 564 1
* 0 5
spec 49 5 3652
= 564 10309
refl 69
law 50632
subst 50631 17 0 3652 50633
subst 50628 50629 0 50630 50634
refl 468
law 50636
subst 50627 69 0 50635 50637
subst 50619 2 1 23508 50638
subst 50619 1 127 50626 50639
mp 469 3652 50640
intro 50641
mp 1772 50618 50642
intro 50643
dne 50644
intro 50645
intro 50646
gen 50647
gen 50648
gen 50649
gen 50650
mp 658 50575 50651
intro 50652
mp 573 3652 3652
intro 50654
intro 50655
mp 575 3652 50656
intro 50657
dne 50658
mp 488 50659 3652
= 898 142
imp 50661 89
imp 1722 50662
imp 50663 89
= 1723 279
imp 50665 89
all 50666
imp 50667 89
imp 50668 89
imp 1722 50669
imp 50670 89
imp 617 50666
imp 50672 89
+ 2950 1
= 50674 307
imp 50675 89
imp 1289 50676
imp 50677 89
imp 1717 89
imp 32316 50679
+ 618 5
= 50681 279
imp 50682 89
imp 675 50683
imp 50684 89
+ 2950 17
= 50686 307
imp 50687 89
imp 1896 50688
imp 50689 89
= 39978 307
imp 50691 89
imp 1289 50692
imp 50693 89
= 142 5
imp 50695 635
imp 50696 89
imp 50694 50697
imp 50690 50698
+ 8248 127
= 50700 314
imp 50701 89
imp 2366 50702
imp 50703 89
+ 679 1
= 50705 314
imp 50706 89
imp 2381 50707
imp 50708 89
imp 16421 33800
imp 50710 89
imp 50709 50711
imp 50704 50712
all 50713
+ 8405 17
= 50715 288
imp 50716 89
imp 2716 50717
imp 50718 89
+ 1293 1
= 50720 288
imp 50721 89
imp 11299 50722
imp 50723 89
imp 50724 33905
imp 50719 50725
all 50726
all 50727
+ 38593 17
= 50729 295
imp 50730 89
imp 10040 50731
imp 50732 89
+ 2388 1
= 50734 295
imp 50735 89
imp 1936 50736
imp 50737 89
imp 50738 637
imp 50733 50739
all 50740
all 50741
all 50742
= 619 355
imp 50744 89
imp 617 50745
imp 50746 89
= 628 355
imp 50748 89
imp 627 50749
imp 50750 89
imp 50751 637
imp 50747 50752
all 50753
all 50754
all 50755
all 50756
spec 644 279 3652
spec 50757 142 50758
spec 50743 127 50759
spec 50728 5 50760
spec 50714 1 50761
spec 50699 17 50762
mp 50685 50763 3652
mp 50673 50764 3652
mp 1717 3652 3652
intro 50766
intro 50767
mp 50680 50765 50768
intro 50769
dne 50770
subst 50678 5 17 50771 3652
intro 50772
mp 617 3652 3652
mp 50665 50774 3652
intro 50775
mp 50673 50773 50776
mp 623 3652 50777
intro 50778
gen 50779
mp 50667 3652 50780
intro 50781
dne 50782
intro 50783
mp 50668 3652 3652
intro 50785
intro 50786
mp 50670 3652 50787
intro 50788
dne 50789
mp 50668 50784 50790
intro 50791
mp 1722 3652 3652
intro 50793
intro 50794
mp 50670 3652 50795
intro 50796
dne 50797
mp 1722 50792 50798
intro 50799
imp 1716 37726
imp 821 50671
imp 50802 89
imp 50801 50803
mp 50802 3652 3652
intro 50805
intro 50806
mp 50804 3652 50807
intro 50808
dne 50809
mp 821 50810 3652
mp 50671 50800 50811
intro 50812
mp 566 3652 3652
intro 50814
intro 50815
mp 568 3652 50816
intro 50817
dne 50818
mp 566 50813 50819
intro 50820
mp 563 3652 3652
intro 50822
intro 50823
mp 568 3652 50824
intro 50825
dne 50826
mp 563 50821 50827
intro 50828
mp 569 50829 3652
mp 50664 3652 50830
intro 50831
gen 50832
mp 571 50660 50833
intro 50834
dne 50835
intro 50836
intro 50837
intro 50838
gen 50839
gen 50840
gen 50841
gen 50842
mp 652 50653 50843
intro 50844
= 279 208
imp 50846 89
all 50847
spec 439 142 3652
imp 31501 438
imp 45194 50850
spec 3671 183 3672
spec 50851 142 50852
spec 3679 17 3680
mp 11367 50854 11372
mp 45190 50853 50855
intro 50774
intro 50857
mp 622 3652 50858
intro 50859
dne 50860
mp 617 50856 50861
mp 2808 50849 50862
= 287 6
imp 50864 89
all 50865
imp 50866 89
* 208 142
+ 50868 127
= 50869 307
imp 50870 89
imp 50867 50871
imp 50872 89
* 208 17
+ 50874 5
= 50875 307
imp 50876 89
imp 188 50877
imp 50878 89
imp 43769 16589
imp 42500 50880
spec 229 142 3652
spec 50881 17 50882
+ 47083 17
= 50884 314
+ 58 142
= 50886 314
imp 50887 825
imp 50885 50888
imp 49976 50889
= 287 305
imp 50891 89
all 50892
imp 50893 89
+ 48258 127
= 50895 288
+ 48758 279
= 50897 288
imp 50898 219
imp 50896 50899
imp 50894 50900
all 50901
= 281 286
imp 50903 89
all 50904
imp 50905 89
+ 48112 142
= 50907 295
= 1005 295
imp 50909 219
imp 50908 50910
imp 50906 50911
all 50912
all 50913
= 600 371
= 603 371
imp 50916 219
imp 50915 50917
imp 598 50918
all 50919
all 50920
all 50921
all 50922
spec 612 307 3652
spec 50923 1 50924
spec 44899 5 50925
spec 50914 127 50926
spec 50902 17 50927
spec 50890 142 50928
mp 188 50929 3652
mp 50876 50930 3652
mp 50870 50931 3652
mp 49890 50883 50932
= 281 183
imp 50934 89
all 50935
imp 50936 89
+ 45041 142
= 50938 314
+ 58 17
= 50940 314
imp 50941 43769
imp 50939 50942
imp 50937 50943
= 1328 305
imp 50945 89
all 50946
imp 50947 89
+ 48258 279
= 50949 288
+ 48758 127
= 50951 288
imp 50952 219
imp 50950 50953
imp 50948 50954
all 50955
= 1246 286
imp 50957 89
all 50958
imp 50959 89
+ 48112 307
= 50961 295
imp 50962 50910
imp 50960 50963
all 50964
all 50965
spec 44899 127 50925
spec 50966 5 50967
spec 50956 142 50968
spec 50944 17 50969
mp 50867 50970 3652
mp 50870 50971 3652
mp 50876 50972 3652
mp 45147 50933 50973
mp 33027 3652 50974
+ 50868 5
= 50869 50976
= 26109 42
imp 50978 33027
spec 44825 5 44826
spec 50979 50868 50980
= 50938 1
= 50884 50940
subst 32733 142 17 50974 32738
refl 50875
law 50985
subst 50983 17 142 50984 50986
= 1 50884
subst 50988 50875 307 3652 50986
subst 33444 50875 50976 50987 50989
subst 50982 307 50976 50990 3652
mp 50977 50981 50991
mp 633 50975 50992
intro 50993
intro 50994
mp 50876 3652 3652
intro 50996
intro 50997
mp 50878 3652 50998
intro 50999
dne 51000
mp 50876 50995 51001
intro 51002
mp 188 3652 3652
intro 51004
intro 51005
mp 50878 3652 51006
intro 51007
dne 51008
mp 188 51003 51009
intro 51010
+ 2609 17
= 51012 314
imp 51013 89
imp 31491 51014
imp 51015 89
subst 51016 279 208 3652 3652
mp 50879 51011 51017
intro 51018
mp 50870 3652 3652
intro 51020
intro 51021
mp 50872 3652 51022
intro 51023
dne 51024
mp 50870 51019 51025
intro 51026
mp 50867 3652 3652
intro 51028
intro 51029
mp 50872 3652 51030
intro 51031
dne 51032
mp 50867 51027 51033
intro 51034
= 281 5
imp 51036 89
all 51037
imp 51038 89
+ 21907 142
= 51040 314
imp 51041 89
imp 51039 51042
imp 51043 89
subst 51044 279 208 3652 3652
mp 50873 51035 51045
mp 33030 3652 51046
intro 51047
gen 51048
mp 50848 50863 51049
intro 51050
dne 51051
intro 51052
intro 51053
gen 51054
gen 51055
gen 51056
gen 51057
gen 51058
gen 51059
mp 645 50845 51060
intro 51061
s 44829
+ 51063 1
= 51064 44829
imp 51065 89
all 51066
imp 51067 89
spec 196 600 3652
+ 44843 1
= 51070 44829
imp 51071 89
all 51072
imp 51073 89
= 51064 44843
imp 51075 89
all 51076
imp 51077 89
+ 32194 279
s 51079
+ 51080 1
+ 31025 142
= 51081 51082
imp 51083 89
all 51084
imp 51085 89
+ 51082 1
= 51087 5
imp 51088 89
all 51089
imp 51090 89
= 51081 5
imp 51092 89
all 51093
imp 51094 89
imp 51091 51095
imp 51086 51096
* 1245 142
+ 51098 307
s 51099
+ 51100 1
= 51101 17
imp 51102 89
all 51103
imp 51104 89
= 51101 5
imp 51106 89
all 51107
imp 51108 89
imp 123 51109
imp 51105 51110
all 51111
s 600
spec 140 51113 3652
spec 51112 603 51114
spec 51097 600 51115
+ 31841 280
+ 51117 1
= 51118 44843
imp 51119 89
all 51120
imp 51121 89
= 51064 51117
imp 51123 89
all 51124
imp 51125 89
+ 32194 1327
= 51081 51127
imp 51128 89
all 51129
imp 51130 89
+ 51127 1
= 51132 5
imp 51133 89
all 51134
imp 51135 89
imp 51136 51095
imp 51131 51137
+ 599 286
spec 51112 51139 51114
spec 51138 603 51140
+ 31841 286
+ 51142 1
= 51143 51117
imp 51144 89
all 51145
imp 51146 89
= 51064 51142
imp 51148 89
all 51149
imp 51150 89
+ 32194 280
= 51081 51152
imp 51153 89
all 51154
imp 51155 89
+ 51152 1
= 51157 5
imp 51158 89
all 51159
imp 51160 89
imp 51161 51095
imp 51156 51162
+ 599 305
spec 51112 51164 51114
spec 51163 51139 51165
= 51113 51164
= 51063 1
imp 51168 51095
spec 125 51113 3652
spec 51169 51164 51170
= 1 51142
addS 599 127
law 51173
refl 51164
law 51175
subst 51172 51164 51113 51174 51176
mp 51167 51171 51177
mp 51151 51166 51178
+ 31841 1
= 51180 31841
imp 51181 89
all 51182
imp 51183 89
+ 32194 1
= 51185 32194
imp 51186 89
all 51187
imp 51188 89
+ 32194 5
= 51157 51190
imp 51191 89
all 51192
imp 51193 89
imp 51039 51194
imp 51189 51195
+ 51098 1
= 51197 51098
imp 51198 89
all 51199
imp 51200 89
+ 51098 17
+ 51202 1
+ 51098 5
= 51203 51204
imp 51205 89
all 51206
imp 51207 89
imp 123 51208
imp 51201 51209
all 51210
* 1227 279
+ 51212 1
= 51213 127
imp 51214 89
all 51215
imp 51216 89
+ 51212 17
+ 51218 1
= 51219 150
imp 51220 89
all 51221
imp 51222 89
imp 123 51223
imp 51217 51224
all 51225
all 51226
spec 159 599 3652
spec 51227 599 51228
spec 51211 305 51229
spec 51196 286 51230
spec 107 599 3652
mp 51184 51231 51232
mp 598 51233 3652
mp 51147 51179 51234
mp 51126 51141 51235
+ 2582 1
= 51237 44843
imp 51238 89
all 51239
imp 51240 89
= 51118 2582
imp 51242 89
all 51243
imp 51244 89
= 51132 31025
imp 51246 89
all 51247
imp 51248 89
+ 31025 1
= 51250 5
imp 51251 89
all 51252
imp 51253 89
imp 51254 51136
imp 51249 51255
+ 51098 1245
+ 51257 1
= 51258 17
imp 51259 89
all 51260
imp 51261 89
= 51258 5
imp 51263 89
all 51264
imp 51265 89
imp 123 51266
imp 51262 51267
all 51268
spec 140 51139 3652
spec 51269 602 51270
spec 51256 603 51271
* 280 183
+ 51273 1
= 51274 2582
imp 51275 89
all 51276
imp 51277 89
= 51118 51273
imp 51279 89
all 51280
imp 51281 89
* 1327 305
= 51132 51283
imp 51284 89
all 51285
imp 51286 89
+ 51283 1
= 51288 5
imp 51289 89
all 51290
imp 51291 89
imp 51292 51136
imp 51287 51293
* 286 6
spec 51269 51295 51270
spec 51294 602 51296
= 51139 51295
= 51117 1
imp 51299 51136
spec 125 51139 3652
spec 51300 51295 51301
= 1 51273
mulS 286 5
law 51304
refl 51295
law 51306
subst 51303 51295 51139 51305 51307
mp 51298 51302 51308
mp 51282 51297 51309
= 51288 2767
imp 51311 89
all 51312
imp 51313 89
imp 31491 51314
imp 31100 51315
* 1245 17
+ 51317 1
= 51318 1461
imp 51319 89
all 51320
imp 51321 89
imp 123 51322
imp 31104 51323
all 51324
= 1228 127
imp 51326 89
all 51327
imp 51328 89
* 1227 17
+ 51330 1
= 51331 163
imp 51332 89
all 51333
imp 51334 89
imp 123 51335
imp 51329 51336
all 51337
all 51338
spec 172 286 3652
spec 51339 286 51340
spec 51325 6 51341
spec 51316 1 51342
mp 32193 51343 10001
mp 201 51344 3652
mp 51278 51310 51345
mp 51245 51272 51346
= 603 603
spec 51239 17 3652
mp 51348 51349 44957
intro 51350
mp 51241 51347 51351
mp 51122 51236 51352
mp 51078 51116 51353
= 603 600
= 44843 1
imp 51356 51091
spec 125 603 3652
spec 51357 600 51358
= 1 44829
refl 600
law 51361
subst 51360 600 279 3652 51362
subst 51356 279 600 51363 3652
mp 51355 51359 51364
mp 51074 51354 51365
mp 51068 51069 51366
intro 51367
imp 219 89
spec 593 1 3652
spec 592 5 51370
mp 51369 51371 3652
mp 201 51368 51372
intro 51373
dne 51374
intro 51375
intro 51376
intro 51377
gen 51378
gen 51379
gen 51380
gen 51381
gen 51382
gen 51383
mp 613 51062 51384
intro 51385
imp 11916 89
spec 224 5 47309
mp 219 51388 40090
spec 49865 1 49866
subst 11916 1 5 3652 4924
mp 119 51390 51391
mp 123 3652 51392
intro 51393
mp 51387 51389 51394
intro 51395
gen 51396
gen 51397
mp 594 51386 51398
intro 51399
= 468 142
imp 51401 89
imp 467 51402
imp 51403 89
imp 51404 89
all 51405
imp 51406 89
imp 51407 89
all 51408
imp 51409 89
imp 438 51410
spec 480 5 3652
spec 51411 1 51412
mp 438 51413 40234
imp 50401 89
imp 1716 206
imp 632 89
all 51417
imp 51418 89
imp 821 51419
imp 51420 89
imp 51416 51421
imp 51422 89
imp 51423 89
all 51424
imp 51425 89
spec 51424 5 3652
imp 569 50588
imp 632 50493
all 51429
imp 50598 50519
all 51431
all 51432
spec 580 127 3652
spec 51433 17 51434
spec 51430 5 51435
spec 51428 1 51436
mp 472 51437 3652
mp 576 51427 51438
intro 51439
mp 51426 3652 51440
intro 51441
gen 51442
mp 474 3652 51443
intro 51444
dne 51445
mp 51415 3652 51446
intro 51447
gen 51448
mp 477 51414 51449
intro 51450
dne 51451
mp 589 3652 51452
intro 51453
= 0 0
imp 206 51455
+ 23439 1
= 51457 17
imp 51458 89
imp 517 51459
imp 51460 89
imp 51461 89
all 51462
imp 51463 89
imp 438 51464
imp 51465 89
imp 51456 51466
imp 51467 89
spec 587 0 3652
intro 7632
mp 51456 3652 51470
spec 10222 1 10223
mp 438 51472 3652
mp 10220 51473 39406
intro 51474
dne 51475
intro 51476
mp 51465 51471 51477
intro 51478
mp 51468 51469 51479
intro 51480
mp 589 3652 51481
intro 51482
mp 207 51454 51483
intro 51484
dne 51485
gen 51486
gen 51487
mp 591 51400 51488
intro 51489
spec 10222 17 10223
imp 201 438
imp 49733 51492
spec 3671 208 3672
spec 51493 17 51494
spec 3679 1 3680
mp 112 51496 40191
mp 444 51495 51497
mp 471 3652 37682
intro 51499
dne 51500
mp 467 51498 51501
mp 488 51491 51502
mp 11362 51503 39865
intro 51504
dne 51505
intro 51506
mp 559 3652 51507
spec 570 1 3652
mp 472 51509 3652
intro 51510
intro 51511
mp 573 51508 51512
intro 51513
intro 51514
gen 51515
gen 51516
gen 51517
gen 51518
mp 581 51490 51519
intro 51520
spec 37875 1 3652
= 538 536
spec 37864 5 3652
+ 142 7964
= 1 51525
refl 536
law 51527
subst 51526 536 538 3652 51528
mp 51523 51524 51529
intro 51530
mp 37866 51522 51531
intro 51532
mp 37877 3652 51533
intro 51534
gen 51535
mp 541 3652 51536
intro 51537
dne 51538
mp 37869 3652 51539
intro 51540
gen 51541
mp 544 3652 51542
intro 51543
dne 51544
intro 51545
gen 51546
gen 51547
gen 51548
mp 558 51521 51549
intro 51550
imp 501 89
all 51552
imp 51553 89
imp 50479 89
all 51555
imp 51556 89
spec 51555 1 3652
imp 569 50479
imp 632 50505
all 51560
imp 50598 50531
all 51562
all 51563
spec 505 127 3652
spec 51564 17 51565
spec 51561 5 51566
spec 51559 1 51567
mp 472 51568 3652
mp 501 51558 51569
intro 51570
mp 51557 3652 51571
intro 51572
gen 51573
mp 474 3652 51574
intro 51575
dne 51576
mp 51554 3652 51577
intro 51578
gen 51579
mp 477 51414 51580
intro 51581
dne 51582
mp 532 3652 51583
intro 51584
= 5 5
imp 206 51586
+ 59 17
= 51588 17
imp 51589 89
all 51590
imp 51591 89
imp 51592 89
imp 201 51593
imp 51594 89
imp 438 51595
imp 51596 89
imp 51587 51597
imp 51598 89
spec 530 5 3652
intro 7284
mp 51587 3652 51601
mp 51596 51602 51477
intro 51603
mp 51599 51600 51604
intro 51605
mp 532 3652 51606
intro 51607
mp 207 51585 51608
intro 51609
dne 51610
gen 51611
gen 51612
mp 534 51551 51613
intro 51614
mp 484 3652 51507
mp 467 3652 51501
spec 492 5 3652
mp 471 3652 50613
intro 51619
dne 51620
mp 469 51618 51621
intro 51622
mp 494 51617 51623
intro 51624
intro 51625
mp 498 51616 51626
intro 51627
intro 51628
gen 51629
gen 51630
gen 51631
gen 51632
mp 506 51615 51633
intro 51634
imp 50395 89
all 51636
imp 51637 89
imp 50408 89
all 51639
imp 51640 89
= 7 183
imp 51642 89
all 51643
imp 51644 89
+ 48758 5
= 51646 142
imp 51647 89
all 51648
imp 51649 89
imp 51650 89
imp 51645 51651
imp 51652 89
imp 51653 89
all 51654
spec 462 1 3652
spec 461 17 51656
+ 48112 1
= 51658 279
imp 51659 89
imp 37654 51660
imp 51661 89
imp 51662 89
all 51663
imp 51664 89
imp 51665 89
all 51666
imp 51667 89
+ 599 1
= 51669 307
imp 51670 89
imp 47192 51671
imp 51672 89
imp 51673 89
all 51674
imp 51675 89
imp 51676 89
all 51677
imp 51678 89
spec 51677 1 3652
imp 1004 51648
imp 51681 89
spec 51663 5 3652
mp 51647 45001 3652
intro 51684
mp 51682 51683 51685
intro 51686
mp 51665 51680 51687
intro 51688
mp 51679 3652 51689
intro 51690
gen 51691
mp 51649 3652 51692
intro 51693
dne 51694
intro 51695
mp 51650 3652 3652
intro 51697
intro 51698
mp 51652 3652 51699
intro 51700
dne 51701
mp 51650 51696 51702
intro 51703
mp 51645 3652 3652
intro 51705
intro 51706
mp 51652 3652 51707
intro 51708
dne 51709
mp 51645 51704 51710
intro 51711
mp 51653 51712 3652
mp 51668 3652 51713
intro 51714
gen 51715
mp 51655 51657 51716
intro 51717
dne 51718
subst 51641 208 5 48774 51719
mp 51638 3652 51720
intro 51721
gen 51722
mp 211 48757 51723
intro 51724
dne 51725
intro 51726
gen 51727
gen 51728
mp 481 51635 51729
intro 51730
= 451 183
imp 51732 89
all 51733
imp 51734 89
imp 51735 89
imp 449 51736
imp 51737 89
imp 51738 89
all 51739
imp 51740 89
imp 461 51741
all 51742
= 51646 0
imp 51744 89
all 51745
imp 51746 89
imp 51747 89
imp 51645 51748
imp 51749 89
imp 51750 89
all 51751
imp 51752 89
ind 461
+ 58 0
= 51755 0
imp 51756 89
all 51757
imp 51758 89
imp 51759 89
imp 444 51760
imp 51761 89
spec 51751 0 3652
* 208 0
+ 51764 0
= 51765 0
spec 51757 0 3652
* 6 0
+ 51768 0
= 51769 1
mul0 208
law 51771
add0 51764
law 51773
subst 51770 51764 0 51772 51774
mp 51766 51767 51775
intro 51776
mp 51759 49666 51777
intro 51778
mp 51762 51763 51779
intro 51780
mp 51753 51754 51781
+ 602 5
= 51783 305
imp 51784 89
all 51785
imp 51786 89
imp 51787 89
imp 37654 51788
imp 51789 89
imp 51790 89
all 51791
imp 51792 89
mp 455 3652 3652
intro 51794
intro 51795
mp 457 3652 51796
intro 51797
dne 51798
+ 44831 5
= 51800 286
imp 51801 89
all 51802
imp 51803 89
imp 51804 89
imp 47192 51805
imp 51806 89
imp 51807 89
all 51808
imp 51809 89
= 6 305
imp 51811 89
+ 2477 1
= 51813 286
imp 51814 89
all 51815
imp 51816 89
+ 602 183
= 51818 305
imp 51819 89
all 51820
imp 51821 89
imp 51822 89
imp 51817 51823
imp 51824 89
spec 51808 6 3652
imp 48003 89
+ 1952 1
= 51828 5
imp 51829 89
all 51830
imp 51831 89
imp 51827 51832
imp 31491 51833
spec 225 6 3652
spec 51834 305 51835
mp 44044 51836 3652
mp 51812 51837 3652
mp 51817 3652 51838
+ 450 6
= 51840 183
spec 51820 1 3652
+ 599 183
= 51843 1
s 451
s 44818
= 51846 208
refl 51845
law 51848
subst 51847 451 17 3652 51849
addS 450 5
law 51851
subst 51844 51845 183 51850 51852
mp 51841 51842 51853
intro 51854
mp 51822 51839 51855
intro 51856
mp 51825 51826 51857
intro 51858
mp 51810 3652 51859
intro 51860
+ 602 0
= 51862 305
imp 51863 89
all 51864
imp 51865 89
imp 51866 89
imp 45194 51867
imp 51868 89
spec 51808 0 3652
spec 444 127 3652
mp 45194 3652 51871
* 305 208
+ 51873 0
= 51874 183
spec 51864 208 3652
+ 51295 0
= 51877 1
+ 450 305
= 51139 1
+ 64 1
+ 64 183
= 51881 51882
= 1 286
subst 49740 6 305 3652 49964
refl 305
law 51886
subst 51884 305 6 51885 51887
+ 58 6
refl 51889
law 51890
subst 51883 6 305 51888 51891
subst 51880 51840 183 51853 51892
mulS 305 1
law 51894
add0 51873
law 51896
subst 51878 51873 51879 51895 51897
subst 51878 51879 183 51893 51898
mp 51875 51876 51899
intro 51900
mp 51866 51872 51901
intro 51902
mp 51869 51870 51903
intro 51904
mp 51810 3652 51905
intro 51906
mp 51812 51861 51907
intro 51908
dne 51909
mp 51810 3652 51910
intro 51911
gen 51912
mp 454 51799 51913
intro 51914
dne 51915
intro 51916
mp 457 3652 44985
intro 51918
dne 51919
mp 449 51917 51920
mp 51793 3652 51921
intro 51922
gen 51923
mp 460 3652 51924
intro 51925
dne 51926
intro 51927
gen 51928
mp 51743 51782 51929
gen 51930
mp 463 51731 51931
intro 51932
gen 51497
mp 445 51933 51934
intro 51935
spec 213 1 3652
mp 207 51937 51475
intro 51938
gen 51939
mp 440 51936 51940
intro 51941
= 51 255
imp 51943 89
all 51944
imp 51945 89
imp 51946 89
imp 253 51947
imp 51948 89
= 51 297
imp 51950 89
all 51951
imp 51952 89
imp 51953 89
imp 294 51954
imp 51955 89
= 51 332
imp 51957 89
all 51958
imp 51959 89
imp 51960 89
imp 330 51961
imp 51962 89
+ 370 3301
= 51964 3303
imp 51965 89
all 51966
imp 51967 89
imp 51968 89
all 51969
imp 51970 89
+ 384 3301
= 51972 3315
imp 51973 89
all 51974
imp 51975 89
imp 51976 89
all 51977
imp 51978 89
imp 51979 89
imp 51971 51980
imp 51981 89
imp 51982 89
imp 13054 51983
imp 51984 89
imp 354 51985
imp 51963 51986
imp 323 51987
imp 51956 51988
imp 285 51989
all 51990
all 51991
all 51992
all 51993
all 51994
imp 51949 410
imp 51996 89
imp 51997 89
imp 51995 51998
imp 51999 89
imp 52000 89
imp 278 52001
imp 52002 89
imp 52003 89
imp 51949 52004
imp 52005 89
imp 52006 89
all 52007
imp 52008 89
imp 52009 89
all 52010
imp 52011 89
imp 52012 89
all 52013
imp 52014 89
spec 431 51 3652
s 12582
= 247 52017
imp 52018 89
all 52019
imp 52020 89
* 1 52017
+ 52022 51
= 51 52023
imp 52024 89
all 52025
imp 52026 89
imp 52027 89
imp 52021 52028
imp 52029 89
* 280 51
s 52031
= 287 52032
imp 52033 89
all 52034
imp 52035 89
* 1 52032
+ 52037 142
= 51 52038
imp 52039 89
all 52040
imp 52041 89
imp 52042 89
imp 52036 52043
imp 52044 89
* 324 51
s 52046
= 184 52047
imp 52048 89
all 52049
imp 52050 89
* 1 52047
+ 52052 17
= 51 52053
imp 52054 89
all 52055
imp 52056 89
imp 52057 89
imp 52051 52058
imp 52059 89
imp 354 40405
imp 52060 52061
imp 323 52062
imp 52045 52063
imp 285 52064
all 52065
all 52066
all 52067
all 52068
all 52069
imp 52030 410
imp 52071 89
imp 52072 89
imp 52070 52073
imp 52074 89
imp 52075 89
imp 278 52076
imp 52077 89
imp 52078 89
imp 52030 52079
imp 52080 89
imp 52081 89
all 52082
imp 52083 89
imp 52084 89
all 52085
imp 52086 89
spec 52013 51 3652
= 0 271
imp 52089 89
all 52090
imp 52091 89
imp 52092 89
imp 269 52093
imp 52094 89
= 0 316
imp 52096 89
all 52097
imp 52098 89
imp 52099 89
imp 313 52100
imp 52101 89
= 0 347
imp 52103 89
all 52104
imp 52105 89
imp 52106 89
imp 345 52107
imp 52108 89
+ 370 2388
= 52110 2413
imp 52111 89
all 52112
imp 52113 89
imp 52114 89
all 52115
imp 52116 89
+ 384 2388
= 52118 2421
imp 52119 89
all 52120
imp 52121 89
imp 52122 89
all 52123
imp 52124 89
imp 52125 89
imp 52117 52126
imp 52127 89
imp 52128 89
imp 2384 52129
imp 52130 89
imp 52109 52131
imp 52060 52132
imp 52102 52133
imp 52045 52134
imp 285 52135
all 52136
all 52137
all 52138
all 52139
all 52140
imp 52095 89
imp 52030 52142
imp 52143 89
imp 52144 89
imp 52141 52145
imp 52146 89
imp 52147 89
imp 52095 52148
imp 52149 89
imp 52150 89
imp 52030 52151
imp 52152 89
imp 52153 89
all 52154
imp 52155 89
spec 52085 0 3652
= 263 52017
imp 52158 89
all 52159
imp 52160 89
+ 52022 0
= 0 52162
imp 52163 89
all 52164
imp 52165 89
imp 52166 89
imp 52161 52167
imp 52168 89
= 306 52032
imp 52170 89
all 52171
imp 52172 89
+ 52037 127
= 0 52174
imp 52175 89
all 52176
imp 52177 89
imp 52178 89
imp 52173 52179
imp 52180 89
= 7 52047
imp 52182 89
all 52183
imp 52184 89
+ 52052 5
= 0 52186
imp 52187 89
all 52188
imp 52189 89
imp 52190 89
imp 52185 52191
imp 52192 89
imp 52193 2453
imp 52060 52194
imp 52181 52195
imp 52045 52196
imp 285 52197
all 52198
all 52199
all 52200
all 52201
all 52202
imp 52169 89
imp 52030 52204
imp 52205 89
imp 52206 89
imp 52203 52207
imp 52208 89
imp 52209 89
imp 52169 52210
imp 52211 89
imp 52212 89
imp 52030 52213
imp 52214 89
spec 52154 51 3652
+ 246 0
= 52217 52017
spec 52019 0 3652
= 52217 1
= 1 52017
= 52017 1
= 52017 208
refl 52017
law 52224
subst 52223 12582 51 12587 52225
subst 52222 246 6721 6772 52226
subst 52221 52017 6721 52227 52225
= 52217 48036
refl 52217
law 52230
subst 52229 246 6721 6772 52231
subst 52220 6885 6721 6889 52232
subst 52220 6721 52017 52228 52233
mp 52218 52219 52234
intro 52235
mp 52021 3652 52236
* 0 52017
+ 52238 51
= 51 52239
spec 52025 0 3652
= 1 52239
= 52239 1
+ 0 51
spec 3 51 3652
= 52239 48031
= 52238 1
* 0 6721
spec 49 6721 3652
= 52238 48
refl 52238
law 52251
subst 52250 52017 6721 52227 52252
subst 52247 52248 0 52249 52253
refl 52239
law 52255
subst 52246 52238 0 52254 52256
subst 52243 52244 51 52245 52257
subst 52242 52239 51 52258 52256
mp 52240 52241 52259
intro 52260
mp 52027 52237 52261
intro 52262
mp 52030 3652 52263
= 6721 52017
spec 52159 51 3652
mp 52265 52266 52228
intro 52267
mp 52161 3652 52268
+ 52238 0
= 0 52270
spec 52164 0 3652
= 1 52270
= 52270 1
= 52270 48036
refl 52270
law 52276
subst 52275 52238 0 52254 52277
subst 52274 4939 0 4941 52278
subst 52273 52270 0 52279 52277
mp 52271 52272 52280
intro 52281
mp 52166 52269 52282
intro 52283
mp 52169 3652 52284
= 281 279
imp 52286 89
all 52287
imp 52288 89
spec 196 142 3652
= 2 279
imp 52291 89
all 52292
imp 52293 89
= 1328 0
imp 52295 89
all 52296
imp 52297 89
imp 112 9996
imp 52298 52299
spec 35582 0 35583
spec 52300 142 52301
mp 285 52302 3652
spec 112 142 3652
mp 52294 52303 52304
mp 52289 52290 52305
intro 52306
dne 52307
intro 52308
intro 52309
intro 52310
intro 52311
intro 52312
gen 52313
gen 52314
gen 52315
gen 52316
gen 52317
mp 52203 3652 52318
mp 52169 52264 52284
intro 52320
mp 52206 52319 52321
intro 52322
mp 52209 52285 52323
intro 52324
mp 52212 52264 52325
intro 52326
mp 52215 52216 52327
intro 52328
mp 52156 52157 52329
intro 52330
mp 52087 52088 52331
intro 52332
mp 52015 52016 52333
intro 52334
gen 52335
mp 434 51942 52336
intro 52337
imp 132 89
= 236 235
= 235 37299
imp 52341 37702
imp 47978 52342
= 37299 236
imp 52344 633
imp 39226 52345
all 52346
spec 241 5 3652
spec 52347 17 52348
spec 52343 1 52349
imp 49697 825
spec 221 17 3652
spec 52351 5 52352
mp 52339 52353 3652
mp 836 52350 52354
* 127 6
= 1 52356
refl 235
law 52358
subst 52357 235 236 3652 52359
mp 52340 52355 52360
subst 508 5 17 52361 7284
mp 37 3652 52362
intro 52363
= 37299 235
imp 52365 44817
imp 147 52366
* 142 208
= 52368 236
imp 52369 50695
imp 39896 52370
all 52371
spec 241 17 3652
spec 52372 5 52373
spec 52367 1 52374
mp 132 52375 3652
mp 237 52376 3652
mp 37 3652 52377
intro 52378
mp 52339 52364 52379
intro 52380
dne 52381
intro 52382
gen 52383
gen 52384
gen 52385
mp 245 52338 52386
intro 52387
= 49219 0
= 142 143
= 1 9913
refl 39403
law 52392
subst 52391 39403 127 46512 52393
subst 52390 0 1 39406 52394
subst 16422 128 17 3652 52395
intro 52396
= 51881 0
= 46203 0
imp 52399 206
spec 233 64 3652
spec 52400 1 52401
+ 36416 5
= 52403 1
= 1 49706
mulS 1 5
law 52406
refl 49219
law 52408
subst 52405 49219 51881 52407 52409
subst 52404 49219 0 3652 52410
mp 52398 52402 52411
mp 206 52397 52412
intro 52413
+ 52356 49219
+ 52356 0
= 52415 52416
+ 1 49706
= 52418 48036
= 49706 0
imp 52419 52420
+ 1 49711
= 52422 13
= 49711 5
imp 52423 52424
all 52425
spec 46 49219 3652
spec 52426 0 52427
spec 52421 52356 52428
* 142 183
+ 52430 49706
= 52431 1
* 128 6
* 26071 183
= 52434 1
* 17 6
* 127 183
= 52437 1
+ 52430 0
= 1 52439
add0 52356
law 52441
refl 52416
law 52443
subst 52440 52416 52356 52442 52444
= 1 52430
refl 52356
law 52447
subst 52446 52356 52436 3652 52448
subst 52438 52356 52416 52445 52449
* 1 183
= 52434 52451
refl 52433
law 52453
subst 52452 128 17 3652 52454
subst 52435 52436 52416 52450 52455
+ 36297 127
+ 64 52457
+ 1 52458
= 1 52434
* 30169 6746
* 39063 28517
= 52462 1
+ 1 64
+ 52464 52457
+ 48271 1
+ 5 46203
= 52466 52467
spec 22 64 45579
spec 52468 52457 52469
* 1 6746
* 127 6746
+ 52471 52472
* 5 28517
* 142 28517
+ 52474 52475
= 52476 1
+ 52464 52472
+ 48271 52475
= 52479 52466
= 52475 1
+ 127 36297
spec 26110 36297 26111
+ 3014 163
+ 15916 161
= 52485 1
+ 127 163
+ 142 161
= 52488 143
refl 52487
law 52490
subst 52489 163 36297 37335 52491
= 52485 48564
refl 52484
law 52494
subst 52493 3014 127 15922 52495
subst 52486 52487 52482 52492 52496
spec 15934 5 15940
subst 52481 52484 52482 52497 52498
subst 52481 52482 52457 52483 52499
refl 52478
law 52501
subst 52480 52472 52457 52500 52502
+ 1 52475
= 52476 52504
= 52474 1
+ 52 64
+ 10253 36416
+ 1 36416
= 52508 52509
refl 52507
law 52511
subst 52510 52 1 23512 52512
spec 45685 5 45686
subst 52506 52507 52464 52513 52514
refl 52473
law 52516
subst 52505 52471 52464 52515 52517
subst 52477 52478 52465 52503 52518
* 39063 1
+ 59 537
= 52520 52521
spec 79 127 45696
spec 52522 6746 52523
subst 52463 52473 52465 52519 52524
subst 52463 52465 52459 52470 52525
* 30169 6
* 39063 183
= 52528 52520
refl 52527
law 52530
subst 52529 6 6746 48020 52531
spec 26110 1 26111
subst 52452 128 30169 52533 52454
subst 52435 52527 52461 52532 52534
subst 52435 52461 52459 52526 52535
subst 52460 52433 52459 52536 52454
+ 52457 52464
+ 1804 142
+ 52539 48271
= 52540 1
+ 64 127
+ 1 52542
+ 36297 52543
+ 36416 142
+ 5 52545
+ 1804 52546
= 52547 1
+ 36297 52542
+ 1 52549
+ 1804 52545
+ 5 52551
= 52552 8
+ 1804 46203
+ 36416 47461
= 52554 52555
spec 48456 64 48457
spec 52556 127 52557
refl 52550
law 52559
subst 52553 52549 52458 52558 52560
spec 48456 1 48457
spec 47463 52542 52562
subst 52548 52550 52459 52561 52563
+ 127 52464
+ 36297 52565
+ 142 48271
+ 1804 52567
= 52568 47461
= 52567 1
+ 127 64
+ 1 52571
+ 142 36416
+ 5 52573
= 52574 8
spec 26110 64 26111
refl 52572
law 52577
subst 52575 52571 52542 52576 52578
spec 30202 64 45985
subst 52570 52572 52543 52579 52580
refl 52566
law 52582
subst 52569 52565 52543 52581 52583
+ 52539 1
+ 1804 143
= 52585 52586
+ 36244 5
+ 52588 1
= 52589 48453
all 52590
spec 23 36297 3652
spec 52591 127 52592
spec 52587 52464 52593
subst 52541 52566 52544 52584 52594
subst 52541 52544 52459 52564 52595
+ 52457 49219
+ 52539 49706
= 52598 52585
= 49706 1
= 49706 59
subst 52601 6 6746 48020 52409
subst 52600 52471 52464 52515 52602
refl 52597
law 52604
subst 52599 49219 52464 52603 52605
= 52431 52418
= 52430 1
= 52430 537
subst 52609 6 6746 48020 52448
subst 52608 52472 52457 52500 52610
refl 52415
law 52612
subst 52607 52356 52457 52611 52613
subst 52432 52597 52538 52606 52614
subst 52432 52538 52459 52596 52615
subst 52432 52459 52433 52537 52616
subst 52432 52433 52416 52456 52617
mp 52417 52429 52618
mp 52389 52414 52619
mp 44817 3652 52620
intro 52621
gen 52622
mp 131 3652 52623
intro 52624
dne 52625
intro 52626
intro 52627
gen 52628
gen 52629
gen 52630
mp 242 52388 52631
intro 52632
+ 5 208
= 52634 0
= 208 0
imp 52635 52636
imp 232 52637
all 52638
= 48036 0
imp 52640 51455
ind 232
mp 52641 52642 51470
= 9 0
nz 8
law 52645
s 18
= 52647 1
+ 17 6
= 1 52649
addS 5 1
law 52651
refl 52634
law 52653
subst 52650 52634 9 52652 52654
subst 52648 52634 0 3652 52655
mp 52644 52646 52656
intro 52657
dne 52658
intro 52659
intro 52660
gen 52661
mp 52639 52643 52662
gen 52663
mp 234 52633 52664
intro 52665
spec 31504 1 31505
spec 37668 5 52667
spec 44412 1 44413
mp 123 52669 3652
mp 202 52670 3652
mp 201 52668 52671
mp 219 52672 3652
mp 39162 39163 52673
intro 52674
dne 52675
intro 52676
intro 52677
gen 52678
gen 52679
mp 230 52666 52680
intro 52681
mp 207 51937 3652
= 287 127
imp 52684 89
all 52685
imp 52686 89
spec 52685 1 3652
+ 286 5
= 52689 1
= 1 148
refl 150
law 52692
subst 52691 150 17 3652 52693
subst 483 17 150 52694 16365
= 52689 143
+ 51 30169
+ 127 208
+ 142 6
= 1 52699
= 52699 1
+ 142 6746
= 52702 1
+ 51 26071
= 52704 263
refl 30198
law 52706
subst 52705 128 30169 52533 52707
+ 142 263
+ 51 143
= 52709 52710
spec 26122 51 26123
spec 52711 1 52712
subst 52703 30198 52697 52708 52713
= 52699 143
refl 52698
law 52716
subst 52715 208 263 48050 52717
subst 52701 30197 52697 52714 52718
subst 52700 52698 52697 52719 52717
+ 28537 1
+ 9770 5
= 52722 1
+ 9770 1
= 52724 52710
spec 6851 127 6852
spec 52725 1 52726
subst 52723 30198 52697 52708 52727
= 52689 13
refl 306
law 52730
subst 52729 305 28537 46522 52731
subst 52690 52721 52697 52728 52732
subst 52690 52697 52698 52720 52733
subst 52696 208 5 48774 52734
subst 52690 150 17 52695 52735
mp 37663 52688 52736
intro 52737
mp 52687 3652 52738
intro 52739
gen 52740
mp 211 52683 52741
intro 52742
dne 52743
mp 37666 3652 52744
intro 52745
= 127 128
subst 52747 0 1 39406 39414
subst 32316 25 5 3652 52748
mp 37 3652 52749
intro 52750
dne 52751
mp 37666 3652 52752
intro 52753
mp 207 52746 52754
intro 52755
dne 52756
mp 37666 3652 52757
intro 52758
gen 52759
mp 122 3652 52760
intro 52761
dne 52762
intro 52763
intro 52764
gen 52765
gen 52766
mp 226 52682 52767
intro 52768
imp 201 89
= 8 183
imp 52771 89
all 52772
imp 52773 89
imp 52770 52774
all 52775
imp 221 52776
all 52777
imp 112 89
imp 52779 1519
all 52780
ind 221
mp 112 3652 40191
intro 52783
dne 52784
intro 52785
gen 52786
mp 52781 52782 52787
spec 190 1 3652
spec 189 17 52789
spec 52351 1 3652
imp 1053 50867
spec 190 17 3652
spec 52792 1 52793
mp 136 52794 3652
subst 31501 208 5 48774 52795
mp 37666 3652 52796
intro 52797
mp 756 52791 52798
mp 748 52790 52799
subst 49693 208 5 48774 52800
mp 37578 3652 52801
intro 52802
gen 52803
mp 211 52683 52804
intro 52805
dne 52806
mp 52774 3652 52807
intro 52808
spec 112 6 3652
subst 49626 0 1 39406 52810
mp 52774 3652 52811
intro 52812
mp 207 52809 52813
intro 52814
dne 52815
intro 52816
gen 52817
intro 52818
gen 52819
mp 52778 52788 52820
mp 222 52769 52821
intro 52822
imp 52636 89
= 6 208
imp 52825 89
all 52826
imp 52827 89
imp 52824 52828
imp 213 52829
all 52830
imp 51455 89
= 0 208
imp 52833 89
all 52834
imp 52835 89
imp 52832 52836
ind 213
mp 51455 3652 7632
intro 52839
dne 52840
intro 52841
mp 52837 52838 52842
= 208 208
spec 52826 1 3652
refl 208
law 52846
mp 52844 52845 52847
intro 52848
intro 52849
intro 52850
gen 52851
mp 52831 52843 52852
mp 214 52823 52853
intro 52854
mp 201 52668 3652
spec 125 1 3652
spec 124 5 52857
subst 508 5 1 3652 7284
mp 11916 52858 52859
mp 219 52856 52860
mp 39162 39163 52861
intro 52862
intro 52863
gen 52864
gen 52865
mp 205 52855 52866
intro 52867
nz 1
law 52869
= 52634 23443
+ 1 6
= 52872 48036
= 6 0
imp 52873 52874
+ 1 183
= 52876 13
= 183 5
imp 52877 52878
all 52879
spec 46 208 3652
spec 52880 0 52881
spec 52875 5 52882
= 52649 1
subst 47988 5 23443 39506 3652
+ 17 6746
= 52886 1
+ 17 263
= 52888 47997
spec 45832 51 45833
spec 52889 1 52890
subst 52887 6849 47985 47995 52891
= 52649 25
subst 52893 208 263 48050 52654
subst 52884 46958 47985 52892 52894
subst 52884 47985 7 48025 52895
subst 52884 7 23443 52885 52896
mp 52871 52883 52897
mp 52636 52870 52898
mp 89 3652 52899
intro 52900
gen 52901
mp 194 3652 52902
intro 52903
dne 52904
intro 52905
gen 52906
mp 197 52868 52907
intro 52908
spec 49974 1 3652
+ 305 5
= 52911 208
subst 508 5 25 39384 7284
= 52911 1
+ 51 42
s 25
s 150
= 1 52917
= 52917 1
+ 42 51
+ 1613 51
= 52921 1
+ 1 28517
spec 46959 17 46961
+ 1 7346
+ 5 30188
= 52926 8
refl 52925
law 52928
subst 52927 7346 28517 30193 52929
= 39164 45830
spec 22 17 45579
spec 52931 51 52932
subst 52922 52925 52923 52930 52933
subst 52922 52923 52915 52924 52934
s 42
= 1 52921
+ 42 0
s 52938
+ 1613 0
s 52940
= 52941 208
add0 42
law 52943
refl 52939
law 52945
subst 52942 52938 42 52944 52946
addS 42 0
law 52948
subst 52922 52939 52936 52947 52949
refl 52920
law 52951
subst 52937 52920 52936 52950 52952
= 52917 208
refl 52916
law 52955
subst 52954 25 42 38670 52956
subst 52919 52936 52920 52953 52957
subst 52919 52920 52915 52935 52958
subst 52918 52916 52915 52959 52956
+ 28537 5
= 52961 1
+ 51 150
= 52963 263
refl 47997
law 52965
subst 52964 25 42 38670 52966
= 52721 30198
spec 6851 17 6852
spec 52968 1 52969
subst 52962 47997 52915 52967 52970
= 52911 13
refl 184
law 52973
subst 52972 183 28517 48413 52974
subst 52914 47996 52915 52971 52975
subst 52914 52915 52916 52960 52976
subst 52912 25 5 52913 52977
mp 185 52910 52978
intro 52979
mp 49976 3652 52980
intro 52981
gen 52982
mp 122 3652 52983
intro 52984
dne 52985
intro 52986
gen 52987
gen 52988
mp 191 52909 52989
intro 52990
spec 145 1 3652
+ 128 5
= 52993 18
= 30683 128
= 26071 127
imp 52995 52996
= 39298 8
= 30541 5
imp 52998 52999
all 53000
spec 40 128 3652
spec 53001 17 53002
spec 52997 5 53003
+ 26071 17
= 53005 1
+ 1 1613
+ 148 5
= 1 53008
= 53008 1
+ 1551 5
= 53011 1
+ 5 30169
spec 32 127 45848
+ 17 26071
= 53015 25
refl 45830
law 53017
subst 53016 128 30169 52533 53018
+ 17 143
= 39173 53020
spec 45543 127 45544
spec 53021 1 53022
subst 53012 45830 53013 53019 53023
subst 53012 53013 53007 53014 53024
= 53008 13
refl 174
law 53027
subst 53026 150 1613 38942 53028
subst 53010 39164 53007 53025 53029
subst 53009 174 53007 53030 53028
+ 30169 5
+ 39063 17
= 53033 1
+ 1 150
+ 5 148
= 53036 8
refl 53035
law 53038
subst 53037 150 1613 38942 53039
+ 39063 1
= 53041 30201
spec 22 127 45579
spec 53042 5 53043
subst 53034 53035 53007 53040 53044
= 53005 42
refl 52993
law 53047
subst 53046 128 30169 52533 53048
subst 53006 53032 53007 53045 53049
subst 53006 53007 174 53031 53050
subst 53006 174 18 3652 53051
mp 52994 53004 53052
mp 129 52992 53053
intro 53054
mp 147 3652 53055
intro 53056
gen 53057
mp 177 3652 53058
intro 53059
dne 53060
intro 53061
gen 53062
gen 53063
gen 53064
mp 182 52991 53065
intro 53066
+ 2070 1
= 53068 161
imp 53069 89
all 53070
imp 53071 89
+ 15119 1
= 53073 2070
imp 53074 89
all 53075
imp 53076 89
+ 36297 537
+ 2070 53078
= 53079 161
spec 53075 53078 3652
+ 1804 64
+ 15119 53082
= 53083 2609
= 1 23327
refl 928
law 53086
subst 53085 928 142 3652 53087
subst 32733 142 928 53088 32738
* 23327 5
+ 1804 53090
+ 15119 53091
* 23327 1
= 53092 53093
= 1 26071
refl 128
law 53096
subst 53095 128 17 3652 53097
subst 483 17 128 53098 16365
= 53092 1
+ 36297 36244
+ 21907 53101
+ 64 53102
* 928 128
* 23327 26071
= 1 53105
= 53105 1
* 39070 30169
+ 17 307
* 53109 39063
= 53110 1
+ 64 36297
+ 21907 36244
+ 53112 53113
+ 36416 1804
+ 2474 15120
+ 53115 53116
= 53117 1
+ 36297 53113
+ 64 53119
+ 1804 53116
+ 36416 53121
= 53122 46203
+ 1804 30666
+ 2474 47461
= 53124 53125
spec 48456 21907 48457
spec 53126 36244 53127
refl 53120
law 53129
subst 53123 53119 53102 53128 53130
+ 53115 1
= 53132 52555
spec 46308 36297 46309
spec 53133 53113 53134
subst 53118 53120 53103 53131 53135
* 5 30169
* 279 30169
+ 53137 53138
* 17 39063
* 307 39063
+ 53140 53141
= 53142 1
+ 53112 53138
+ 53115 53141
= 53145 53132
= 53141 1
+ 1555 2070
+ 679 15119
= 53149 1
+ 21907 2070
+ 2474 15119
= 53152 30666
spec 30693 127 30694
refl 53151
law 53155
subst 53153 2070 36244 53154 53156
+ 1 15119
= 53149 53158
refl 53148
law 53160
subst 53159 1555 21907 30695 53161
subst 53150 53151 53113 53157 53162
* 307 8
+ 679 681
= 53164 53165
spec 40140 1 40141
spec 53166 127 53167
subst 53147 53148 53113 53163 53168
refl 53144
law 53170
subst 53146 53138 53113 53169 53171
+ 1 53141
= 53142 53173
= 53140 1
+ 59 36297
+ 69 1804
= 53177 48293
refl 53176
law 53179
subst 53178 59 64 47516 53180
spec 10276 1 10277
spec 72 127 53182
subst 53175 53176 53112 53181 53183
refl 53139
law 53185
subst 53174 53137 53112 53184 53186
subst 53143 53144 53114 53172 53187
* 53109 1
+ 70 681
= 53189 53190
* 150 1
+ 489 59
= 53192 53193
all 53194
spec 80 5 3652
spec 53195 279 53196
spec 53191 30169 53197
subst 53111 53139 53114 53188 53198
subst 53111 53114 53103 53136 53199
* 39070 128
* 53109 26071
= 53202 53189
refl 53201
law 53204
subst 53203 128 30169 52533 53205
* 1 26071
= 53105 53207
spec 14034 5 14035
refl 53104
law 53210
subst 53208 928 39070 53209 53211
subst 53107 53201 53108 53206 53212
subst 53107 53108 53103 53200 53213
subst 53106 53104 53103 53214 53211
+ 21907 36297
+ 64 53216
+ 36244 53217
+ 2474 1804
+ 36416 53219
+ 15120 53220
= 53221 1
+ 36244 53216
+ 64 53223
+ 15120 53219
+ 36416 53225
= 53226 46203
= 53225 1
+ 36244 36297
+ 21907 53229
+ 15120 1804
+ 2474 53231
= 53232 30666
+ 15120 1
+ 1 15120
= 53234 53235
spec 15 36244 3652
spec 53236 36297 53237
refl 53230
law 53239
subst 53233 53229 53101 53238 53240
+ 15120 30666
+ 2474 53234
= 53242 53243
+ 37113 8
+ 37113 1
+ 5 53246
= 53245 53247
all 53248
spec 34 36244 3652
spec 53249 21907 53250
spec 53244 36297 53251
subst 53228 53230 53102 53241 53252
refl 53224
law 53254
subst 53227 53223 53102 53253 53255
+ 15120 46203
+ 36416 53234
= 53257 53258
spec 53249 64 53250
spec 53259 53216 53260
subst 53222 53224 53103 53256 53261
+ 36297 27834
+ 36244 53263
+ 15120 53091
= 53265 53234
= 53091 1
+ 64 21907
+ 36297 53268
+ 36416 2474
+ 1804 53270
= 53271 1
+ 36297 21907
+ 64 53273
+ 1804 2474
+ 36416 53275
= 53276 46203
spec 48294 21907 48295
refl 53274
law 53279
subst 53277 53273 53216 53278 53280
spec 52556 21907 52557
subst 53272 53274 53217 53281 53282
= 53091 47461
= 53090 1
* 39070 1
* 53109 5
= 53287 1
+ 59 1555
+ 69 679
= 53290 1
+ 64 1555
+ 36416 679
= 53293 46203
refl 53292
law 53295
subst 53294 1555 21907 30695 53296
= 53290 30699
refl 53289
law 53299
subst 53298 59 64 47516 53300
subst 53291 53292 53268 53297 53301
spec 53191 1 53197
subst 53288 53289 53268 53302 53303
= 53090 64
refl 27834
law 53306
subst 53305 928 39070 53209 53307
subst 53285 53286 53268 53304 53308
refl 53263
law 53310
subst 53284 27834 53268 53309 53311
subst 53267 53269 53217 53283 53312
refl 53264
law 53314
subst 53266 53263 53217 53313 53315
+ 1 53091
= 53092 53317
+ 2070 53263
refl 53319
law 53320
subst 53318 2070 36244 53154 53321
subst 53100 53264 53218 53316 53322
subst 53100 53218 53103 53262 53323
subst 53100 53103 53104 53215 53324
subst 53094 128 17 53099 53325
subst 53084 928 142 53089 53326
mp 53080 53081 53327
intro 53328
mp 53077 3652 53329
intro 53330
gen 53331
mp 131 3652 53332
intro 53333
dne 53334
mp 53072 3652 53335
intro 53336
gen 53337
mp 146 3652 53338
intro 53339
dne 53340
intro 53341
intro 53342
gen 53343
gen 53344
gen 53345
gen 53346
mp 173 53067 53347
intro 53348
+ 2856 1
= 53350 148
imp 53351 89
all 53352
imp 53353 89
+ 30482 1
= 53355 2856
imp 53356 89
all 53357
imp 53358 89
+ 2856 8
= 53360 148
spec 53357 8 3652
+ 30482 18
= 53363 30169
= 53363 39310
= 53363 1
+ 5 30790
+ 1 53367
+ 928 128
+ 23327 26071
= 1 53370
= 53370 1
+ 39070 30169
+ 53109 39063
= 53374 1
+ 1 30790
+ 5 53376
spec 32 30790 45848
+ 279 30169
+ 5 53379
+ 307 39063
+ 17 53381
= 53382 25
= 53381 1
+ 1 2856
+ 5 30482
= 53386 8
spec 14034 127 14035
refl 53385
law 53389
subst 53387 2856 30790 53388 53390
spec 14015 1 14016
spec 38631 127 53392
subst 53384 53385 53376 53391 53393
refl 53380
law 53395
subst 53383 53379 53376 53394 53396
+ 53109 1
+ 17 9268
= 53398 53399
spec 45543 279 45544
spec 53400 30169 53401
subst 53375 53380 53377 53397 53402
subst 53375 53377 53368 53378 53403
+ 39070 128
+ 53109 26071
= 53406 53398
refl 53405
law 53408
subst 53407 128 30169 52533 53409
+ 1 26071
= 53370 53411
refl 53369
law 53413
subst 53412 928 39070 53209 53414
subst 53372 53405 53373 53410 53415
subst 53372 53373 53368 53404 53416
subst 53371 53369 53368 53417 53414
+ 30790 13
+ 39629 39140
= 53420 1
+ 1 39070
+ 127 53422
+ 5 53109
+ 142 53424
= 53425 1
+ 127 39070
+ 1 53427
+ 142 53109
+ 5 53429
= 53430 8
+ 142 25
= 53432 53020
spec 26122 5 26123
spec 53433 279 53434
refl 53428
law 53436
subst 53431 53427 53367 53435 53437
spec 30202 39070 45985
subst 53426 53428 53368 53438 53439
+ 279 13
+ 127 53441
+ 307 39140
+ 142 53443
= 53444 143
= 53443 1
+ 1 928
+ 5 23327
= 53448 8
refl 53447
law 53450
subst 53449 928 39070 53209 53451
spec 38631 5 53392
subst 53446 53447 53422 53452 53453
refl 53442
law 53455
subst 53445 53441 53422 53454 53456
+ 39629 1
+ 142 9268
= 53458 53459
spec 27987 279 27988
spec 53460 13 53461
subst 53421 53442 53423 53457 53462
subst 53421 53423 53368 53440 53463
+ 30790 8
+ 39629 18
= 53466 53458
refl 53465
law 53468
subst 53467 8 13 39847 53469
+ 1 18
= 53363 53471
refl 53360
law 53473
subst 53472 2856 30790 53388 53474
subst 53366 53465 53419 53470 53475
subst 53366 53419 53368 53464 53476
subst 53366 53368 53369 53418 53477
subst 53365 128 17 53099 53478
subst 53364 928 142 53089 53479
mp 53361 53362 53480
intro 53481
mp 53359 3652 53482
intro 53483
gen 53484
mp 131 3652 53485
intro 53486
dne 53487
mp 53354 3652 53488
intro 53489
gen 53490
mp 146 3652 53491
intro 53492
dne 53493
intro 53494
intro 53495
gen 53496
gen 53497
gen 53498
gen 53499
mp 160 53349 53500
intro 53501
= 30200 17
spec 49888 8 3652
+ 279 18
= 53505 1
= 53505 13
= 1 30541
subst 53508 26071 127 3652 43698
subst 16389 127 26071 53509 16397
+ 1 39063
+ 30541 5
= 1 53512
= 53512 1
+ 30612 5
= 53515 1
+ 5 26109
spec 32 142 45848
+ 17 928
= 53519 25
spec 9907 1 9908
refl 30201
law 53522
subst 53520 143 26109 53521 53523
+ 17 9905
= 39185 53525
spec 45543 142 45544
spec 53526 1 53527
subst 53516 30201 53517 53524 53528
subst 53516 53517 53511 53518 53529
= 53512 13
spec 9907 5 9908
refl 30683
law 53533
subst 53531 26071 39063 53532 53534
subst 53514 53041 53511 53530 53535
subst 53513 30683 53511 53536 53534
+ 142 13
+ 279 39140
= 53539 1
+ 5 30541
= 53541 8
refl 53411
law 53543
subst 53542 26071 39063 53532 53544
spec 38632 1 38633
spec 26121 5 53546
subst 53540 53411 53511 53545 53547
= 53505 9905
refl 30200
law 53550
subst 53549 8 13 39847 53551
subst 53506 53538 53511 53548 53552
subst 53506 53511 30683 53537 53553
subst 53507 26071 127 53510 53554
subst 53506 128 17 53099 53555
mp 53503 53504 53556
intro 53557
mp 49890 3652 53558
intro 53559
gen 53560
mp 131 3652 53561
intro 53562
dne 53563
mp 39226 3652 53564
intro 53565
gen 53566
mp 131 3652 53567
intro 53568
dne 53569
intro 53570
intro 53571
gen 53572
gen 53573
gen 53574
mp 141 53502 53575
intro 53576
= 23443 1
spec 121 0 3652
= 39402 1
subst 53580 5 1 3652 23445
mp 53578 53579 53581
intro 53582
intro 53583
gen 53584
gen 53585
mp 126 53577 53586
intro 53587
= 48031 208
spec 115 51 3652
= 1 6
subst 53591 208 263 48050 52847
subst 48035 263 208 53592 48033
mp 53589 53590 53593
intro 53594
gen 53595
mp 118 53588 53596
intro 53597
spec 110 1 3652
mp 3 53599 23508
intro 53600
gen 53601
mp 113 53598 53602
intro 53603
= 48036 1
spec 105 0 3652
mp 53605 53606 48040
intro 53607
gen 53608
mp 108 53604 53609
intro 53610
= 12770 0
spec 100 0 3652
mp 53612 53613 23454
intro 53614
gen 53615
mp 103 53611 53616
intro 53617
spec 95 1 3652
mp 56 53619 46101
intro 53620
gen 53621
mp 98 53618 53622
intro 53623
spec 90 51 3652
mp 53 53625 23512
intro 53626
gen 53627
mp 93 53624 53628
intro 53629
* 69 208
* 17 236
= 53631 53632
imp 84 53633
all 53634
* 59 0
* 5 12770
= 53636 53637
ind 84
* 69 0
= 53640 1
= 3015 70
= 1 23439
refl 12770
law 53644
subst 53643 12770 0 23454 53645
refl 23439
law 53647
subst 53642 0 12770 53646 53648
= 1 3015
subst 53650 23439 0 23519 53648
subst 10220 23439 53637 53649 53651
mul0 59
law 53653
subst 53641 0 53637 53652 53654
mp 53638 53639 53655
* 564 6
= 53657 1
+ 82 69
* 564 5
+ 53660 564
= 53661 1
+ 83 69
+ 48697 564
= 53664 1
+ 59 5
* 17 53666
+ 69 17
* 127 53668
= 53669 489
= 1 52436
mulS 5 1
law 53672
refl 236
law 53674
subst 53671 236 53666 53673 53675
refl 53667
law 53677
subst 53670 53666 236 53676 53678
= 1 53669
* 127 468
+ 48697 489
= 53681 53682
spec 26055 59 26056
spec 53683 5 53684
subst 53680 53667 53663 53685 53678
subst 53665 53667 53632 53679 53686
= 53661 47797
refl 53659
law 53689
subst 53688 82 83 3652 53690
subst 53662 53663 53632 53687 53691
mulS 69 1
law 53693
subst 53658 53659 53632 53692 53694
intro 53695
gen 53696
mp 53635 53656 53697
gen 53698
gen 53699
mp 87 53630 53700
intro 53701
* 1586 5
= 53703 1
* 1 18
* 5 1586
= 53706 1
+ 10309 64
+ 36297 36416
= 53709 1
+ 70 64
+ 163 36416
= 53712 40197
spec 66 1 3652
spec 65 5 53714
refl 53711
law 53716
subst 53713 64 59 53715 53717
= 53709 52509
spec 65 17 53714
refl 53708
law 53721
subst 53719 10309 70 53720 53722
subst 53710 53711 77 53718 53723
* 5 128
+ 36297 59
= 53725 53726
spec 73 17 45671
spec 53727 5 53728
subst 53707 53708 77 53724 53729
* 1586 1
* 1 1586
= 53731 53732
spec 66 18 3652
spec 53733 1 53734
subst 53704 53705 77 53730 53735
gen 53736
gen 53737
gen 53738
mp 81 53702 53739
intro 53740
* 17 52634
+ 69 235
= 53742 53743
imp 72 53744
all 53745
* 5 48036
+ 59 23439
= 53747 53748
ind 72
* 17 23443
= 53751 1
= 69 1
+ 59 0
+ 69 0
= 53755 468
refl 53754
law 53757
subst 53756 0 23439 53651 53758
= 1 53755
add0 59
law 53761
subst 53760 53754 59 53762 53758
subst 53753 53754 53748 53759 53763
= 53751 70
refl 53747
law 53766
subst 53765 48036 1 48040 53767
subst 53752 59 53748 53764 53768
mp 53749 53750 53769
* 127 52649
= 53771 1
* 17 9
* 127 52647
= 53774 1
+ 68 17
* 127 18
+ 53777 127
= 53778 1
+ 71 17
+ 564 163
+ 53781 127
= 53782 1
+ 70 17
+ 69 53784
+ 163 127
+ 564 53786
= 53787 565
mulS 17 1
law 53789
subst 52357 235 53784 53790 52359
refl 53785
law 53792
subst 53788 53784 235 53791 53793
+ 53781 1
+ 564 40197
= 53795 53796
+ 50681 1
+ 618 8
= 53798 53799
all 53800
spec 23 69 3652
spec 53801 70 53802
spec 53797 17 53803
subst 53783 53785 53743 53794 53804
= 53778 30169
refl 53776
law 53807
subst 53806 68 71 3652 53808
subst 53779 53780 53743 53805 53809
mulS 17 8
law 53811
subst 53775 53776 53743 53810 53812
= 53771 489
refl 53742
law 53815
subst 53814 52634 9 52652 53816
subst 53772 53773 53743 53813 53817
intro 53818
gen 53819
mp 53746 53770 53820
gen 53821
gen 53822
mp 75 53741 53823
intro 53824
= 236 49545
imp 65 53826
all 53827
= 12770 48
ind 65
= 23439 1
= 1 50629
spec 49 1 3652
refl 48
law 53834
subst 53832 48 0 53833 53835
subst 53831 0 48 53836 23454
mp 53829 53830 53837
= 52436 1
= 53668 1
+ 64 5
* 6 17
= 1 53842
spec 62 1 3652
spec 61 5 53844
refl 49545
law 53846
subst 53843 49545 53841 53845 53847
= 53668 42
refl 53666
law 53850
subst 53849 59 64 3652 53851
subst 53840 53841 49545 53848 53852
subst 53839 53666 49545 53853 53673
intro 53854
gen 53855
mp 53828 53838 53856
gen 53857
mp 67 53825 53858
intro 53859
* 6 208
+ 236 208
= 53861 53862
imp 61 53863
all 53864
+ 12770 0
= 51764 53866
ind 61
= 51768 1
+ 23439 0
= 1 53870
add0 12770
law 53872
refl 53866
law 53874
subst 53871 53866 12770 53873 53875
subst 10220 12770 53866 53876 53646
subst 53869 0 53866 53877 51772
mp 53867 53868 53878
* 183 6
= 53880 1
+ 48258 183
= 53882 1
+ 60 6
+ 69 5
+ 53885 183
= 53886 1
+ 60 5
s 53888
+ 53885 17
s 53890
= 53891 1
+ 53666 1
s 53893
+ 53668 5
s 53895
= 53896 1
+ 53666 208
+ 53668 6
= 53899 52872
refl 53898
law 53901
subst 53900 53666 236 53676 53902
= 1 53899
addS 53666 1
law 53905
subst 53904 53898 53894 53906 53902
subst 53897 53898 53862 53903 53907
= 53891 208
+ 53885 1
+ 468 5
= 53910 53911
+ 898 1
+ 565 5
= 53913 53914
all 53915
spec 29 59 3652
spec 53916 1 53917
spec 53912 5 53918
refl 53889
law 53920
subst 53909 53888 53893 53919 53921
subst 53892 53894 53862 53908 53922
addS 60 5
law 53924
subst 53887 53889 53862 53923 53925
= 53882 52876
subst 53927 58 60 3652 51891
subst 53883 53884 53862 53926 53928
mulS 6 1
law 53930
subst 53881 51889 53862 53929 53931
intro 53932
gen 53933
mp 53865 53879 53934
gen 53935
mp 63 53860 53936
intro 53937
* 51 208
= 53939 208
imp 56 53940
all 53941
* 51 0
= 53943 0
ind 56
mul0 51
law 53946
mp 53944 53945 53947
* 51 6
= 53949 1
+ 55 51
+ 264 51
= 53952 1
+ 55 0
s 53954
+ 264 0
s 53956
= 53957 1
s 55
= 265 208
refl 53959
law 53961
subst 53960 55 1 3652 53962
= 53957 208
add0 55
law 53965
refl 53955
law 53967
subst 53964 53954 55 53966 53968
subst 53958 53959 208 53963 53969
addS 55 0
law 53971
subst 53953 53955 208 53970 53972
mulS 51 1
law 53974
subst 53950 53951 208 53973 53975
intro 53976
gen 53977
mp 53942 53948 53978
mp 57 53938 53979
intro 53980
= 10253 1
+ 12770 1
+ 23439 5
= 53984 1
= 53984 13
refl 53983
law 53987
subst 53986 12770 0 23454 53988
subst 53985 2 1 23508 53989
mulS 1 0
law 53991
subst 53982 53983 1 53990 53992
gen 53993
mp 54 53981 53994
intro 53995
* 0 208
= 53997 0
imp 49 53998
all 53999
= 4959 0
ind 49
mp 54001 54002 7308
* 0 6
= 54004 1
+ 48 0
+ 50629 0
= 54007 1
add0 48
law 54009
subst 54008 48 0 3652 54010
mulS 0 1
law 54012
subst 54005 54006 0 54011 54013
intro 54014
gen 54015
mp 54000 54003 54016
mp 50 53996 54017
intro 54018
= 128 25
imp 54020 44817
= 143 8
imp 54022 50695
all 54023
spec 40 17 3652
spec 54024 5 54025
spec 54021 1 54026
= 1613 1
spec 14 5 48032
subst 54028 13 8 54029 3652
subst 39391 42 8 54030 38670
mp 36 54027 54031
intro 54032
gen 54033
gen 54034
gen 54035
mp 47 54019 54036
intro 54037
+ 17 208
= 54039 52634
imp 54040 37
imp 38 54041
all 54042
= 23443 48036
imp 54044 119
ind 38
subst 53580 48036 1 48040 3652
subst 634 23443 1 54047 39506
intro 54048
mp 54045 54046 54049
= 52916 9
inj 25 8
law 54052
+ 127 6
= 54054 1
subst 54055 52634 9 52652 3652
= 1 54054
addS 17 1
law 54058
refl 54039
law 54060
subst 54057 54039 52916 54059 54061
subst 52919 54039 9 54056 54062
mp 54051 54053 54063
mp 36 3652 54064
intro 54065
intro 54066
gen 54067
mp 54043 54050 54068
gen 54069
gen 54070
mp 41 54038 54071
intro 54072
+ 127 18
= 54074 1
+ 1586 5
= 54076 1
+ 39140 1
= 1603 46230
spec 45543 17 45544
spec 54079 1 54080
= 54076 13
refl 19
law 54083
subst 54082 18 39140 39145 54084
subst 54077 54078 31 54081 54085
= 1 54076
+ 1586 1
= 54088 46229
spec 30685 5 30686
spec 54089 1 54090
subst 54087 19 20 54091 54084
subst 54075 19 31 54086 54092
gen 54093
gen 54094
gen 54095
mp 35 54073 54096
intro 54097
+ 17 13
+ 150 17
= 1 54100
spec 30685 1 30686
spec 45542 5 54102
refl 26
law 54104
subst 54101 26 54099 54103 54105
= 54074 128
refl 20
law 54108
subst 54107 8 13 39847 54109
subst 54075 54099 26 54106 54110
subst 54077 20 26 54111 54091
gen 54112
gen 54113
gen 54114
mp 30 54098 54115
intro 54116
+ 18 208
+ 17 52634
= 54118 54119
imp 21 54120
all 54121
+ 8 0
+ 5 48036
= 54123 54124
ind 21
+ 18 0
= 54127 1
= 18 25
= 1 23443
refl 48036
law 54131
subst 54130 48036 1 48040 54132
subst 54129 1 48036 54133 39508
add0 8
law 54135
subst 54128 8 54124 54134 54136
mp 54125 54126 54137
+ 1586 6
= 54139 1
s 19
s 54076
= 54142 1
s 20
s 54074
= 54145 1
+ 17 9
+ 127 52647
= 54148 128
refl 54147
law 54150
subst 54149 9 52634 52655 54151
= 1 54148
addS 17 8
law 54154
subst 54153 54147 54144 54155 54151
subst 54146 54147 54119 54152 54156
= 54142 208
refl 54141
law 54159
subst 54158 19 20 3652 54160
subst 54143 54144 54119 54157 54161
addS 18 1
law 54163
subst 54140 54141 54119 54162 54164
intro 54165
gen 54166
mp 54122 54138 54167
gen 54168
gen 54169
mp 24 54117 54170
intro 54171
= 52634 47980
imp 14 54173
all 54174
= 48036 2
ind 14
= 1 39879
refl 2
law 54179
subst 54178 2 1 23508 54180
subst 53578 1 2 54181 48040
mp 54176 54177 54182
s 13
= 1 47983
spec 11 1 3652
spec 10 5 54186
subst 54185 47980 54184 54187 48052
= 52647 208
refl 9
law 54190
subst 54189 8 13 3652 54191
subst 52648 54184 47980 54188 54192
subst 52884 9 47980 54193 52652
intro 54194
gen 54195
mp 54175 54183 54196
gen 54197
mp 16 54172 54198
intro 54199
+ 6 208
s 52634
= 54201 54202
imp 10 54203
all 54204
+ 208 0
= 54206 48037
ind 10
+ 6 0
= 54209 1
subst 52825 1 48036 54133 52847
add0 208
law 54212
subst 54210 208 48037 54211 54213
mp 54207 54208 54214
+ 183 6
= 54216 1
s 7
s 47986
= 54219 1
s 9
s 52647
= 54222 208
refl 54221
law 54224
subst 54223 9 52634 52655 54225
= 54219 208
refl 54218
law 54228
subst 54227 7 9 3652 54229
subst 54220 54221 54202 54226 54230
addS 6 1
law 54232
subst 54217 54218 54202 54231 54233
intro 54234
gen 54235
mp 54205 54215 54236
gen 54237
mp 12 54200 54238
intro 54239
+ 0 208
= 54241 208
imp 3 54242
all 54243
= 4939 0
ind 3
mp 54245 54246 4941
+ 0 6
= 54248 1
s 2
s 39879
= 54251 208
refl 54250
law 54253
subst 54252 2 1 3652 54254
addS 0 1
law 54256
subst 54249 54250 208 54255 54257
intro 54258
gen 54259
mp 54244 54247 54260
mp 4 54240 54261"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((n1 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((n1 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n1 = 0) → (n11 = ((n10 * n10) + n2))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → (((∀ n12 : Nat, ((((n1 * n12) + n11) = ((n10 * n10) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ n5)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0)) → ((∃ n6 : Nat, ((n0 * n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n1 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) ∧ (∃ n9 : Nat, (((n1 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (∃ n11 : Nat, ((((n1 = 0) → (n11 = ((n10 * n10) + n2))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n1)) ∧ (∃ n12 : Nat, (((n1 * n12) + n11) = ((n10 * n10) + n2)))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + 0)))))))))) → ((n0 = (Nat.succ n5)) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) + (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) + 0)))))))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) + n5)))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) + 0))))))))))))))))))))))))))) :=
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
