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
* 5 5
= 18 247
imp 248 7
all 249
imp 250 7
imp 246 251
imp 10 252
all 253
all 254"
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
= 221 17
imp 228 89
all 229
imp 230 89
= 221 69
imp 232 89
all 233
imp 234 89
imp 225 235
imp 231 236
all 237
all 238
= 221 6
imp 240 89
all 241
imp 242 89
all 243
* 117 1
= 245 17
imp 246 89
all 247
imp 248 89
= 245 69
imp 250 89
all 251
imp 252 89
imp 249 253
all 254
all 255
all 256
imp 178 113
all 258
all 259
= 25 69
imp 261 89
all 262
imp 263 89
imp 225 264
all 265
all 266
= 8 117
imp 268 89
all 269
imp 270 89
= 59 17
imp 272 89
all 273
imp 274 89
imp 271 275
imp 225 276
all 277
imp 126 89
imp 278 279
imp 280 89
imp 281 89
imp 225 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
all 288
s 117
= 7 290
imp 291 89
all 292
imp 293 89
* 290 1
+ 295 5
= 296 17
imp 297 89
all 298
imp 299 89
imp 300 89
imp 294 301
imp 302 89
imp 303 89
all 304
imp 305 89
all 306
all 307
* 173 117
s 309
= 7 310
imp 311 89
all 312
imp 313 89
* 310 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
* 1 310
+ 324 5
= 132 325
imp 326 89
all 327
imp 328 89
imp 329 89
imp 314 330
imp 331 89
imp 323 332
all 333
all 334
all 335
all 336
imp 332 89
all 338
imp 339 89
all 340
all 341
all 342
* 5 5
* 5 344
s 345
= 58 346
imp 347 89
all 348
imp 349 89
imp 225 350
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
imp 225 374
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
* 290 369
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
imp 225 422
all 423
= 7 117
imp 425 89
all 426
imp 427 89
* 6 132
s 429
* 430 1
* 290 132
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
imp 231 445
all 446
all 447
s 295
+ 353 5
* 449 450
+ 17 451
* 1 450
+ 453 17
* 454 290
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
imp 271 502
imp 225 503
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
imp 271 550
imp 505 551
imp 498 552
all 553
all 554
all 555
all 556
imp 332 368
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
= 174 290
imp 588 89
all 589
imp 590 89
+ 295 17
= 592 132
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
= 296 132
imp 600 89
all 601
imp 602 89
imp 603 89
imp 294 604
imp 605 89
imp 606 109
imp 599 607
all 608
all 609
all 610
all 611
imp 332 323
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
imp 278 663
imp 225 664
all 665
all 666
all 667
all 668
+ 290 1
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
imp 704 332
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
= 173 982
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
= 173 1082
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
imp 332 1095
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
imp 225 1197
all 1198
all 1199
= 17 0
= 1 117
imp 1201 1202
+ 245 5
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
imp 231 1231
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
imp 231 1194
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
+ 132 245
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
imp 225 1672
all 1673
= 70 5
imp 1675 89
all 1676
imp 1677 89
imp 197 113
imp 1678 1679
all 1680
all 1681
= 8 0
imp 1683 89
all 1684
imp 1685 89
imp 1686 196
all 1687
= 245 18
imp 1689 89
all 1690
imp 1691 89
= 245 5
imp 1693 89
all 1694
imp 1695 89
imp 1692 1696
imp 249 1697
all 1698
all 1699
all 1700
imp 1692 249
imp 1696 1702
all 1703
all 1704
all 1705
+ 0 245
= 1342 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 1678
all 1715
all 1716
+ 17 132
* 369 5
+ 1718 1719
+ 17 117
+ 1721 981
= 1720 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
+ 132 1719
+ 117 981
= 1730 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1729 1738
all 1739
all 1740
all 1741
all 1742
imp 1738 1729
all 1744
all 1745
all 1746
all 1747
imp 1678 1714
all 1749
all 1750
+ 117 17
+ 1752 1243
= 1242 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1760 1696
imp 1696 1760
imp 1762 89
imp 1761 1763
imp 1764 89
all 1765
all 1766
all 1767
+ 1721 1
= 1769 5
imp 1770 89
all 1771
imp 1772 89
imp 191 1773
imp 1251 1774
all 1775
all 1776
all 1777
+ 5 117
= 174 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 113
imp 1251 1784
all 1785
all 1786
all 1787
imp 428 109
imp 745 1789
imp 1251 1790
all 1791
all 1792
all 1793
= 174 1560
imp 1795 89
all 1796
imp 1797 89
= 7 1560
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1798 1803
imp 1804 89
* 796 5
+ 877 1806
* 796 1
+ 117 1808
= 1807 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
+ 891 1806
+ 17 1808
= 1817 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1816 1826
imp 1827 89
imp 1828 89
imp 1805 1829
imp 1830 89
imp 861 1831
imp 846 1832
imp 830 1833
imp 815 1834
imp 1112 1835
all 1836
all 1837
all 1838
all 1839
all 1840
= 918 766
imp 1842 89
all 1843
imp 1844 89
+ 771 517
= 132 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
= 795 781
imp 1854 89
all 1855
imp 1856 89
+ 786 369
= 17 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1857 1863
imp 1864 89
imp 1865 89
imp 1853 1866
imp 1867 89
imp 1868 89
imp 1841 1869
imp 1870 89
imp 1871 89
imp 794 1872
imp 1873 89
imp 1874 89
imp 779 1875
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
= 5 51
imp 1890 197
imp 1891 89
imp 1889 1892
all 1893
all 1894
all 1895
+ 17 245
= 1342 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
all 1904
all 1905
s 1560
= 795 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 1605
all 1912
all 1913
all 1914
all 1915
all 1916
s 1422
* 1918 117
s 1919
= 918 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 517
= 132 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
* 1918 5
s 1934
= 795 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 369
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
imp 1917 1952
imp 1953 89
imp 1954 89
imp 794 1955
imp 1956 89
imp 1957 89
imp 779 1958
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
= 918 1408
imp 1973 89
all 1974
imp 1975 89
+ 1413 517
= 132 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1976 1982
imp 1983 89
= 795 1425
imp 1985 89
all 1986
imp 1987 89
+ 1430 369
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1988 1994
imp 1995 89
imp 1996 89
imp 1984 1997
imp 1998 89
imp 1999 89
imp 1404 2000
imp 2001 89
imp 2002 89
imp 794 2003
imp 2004 89
imp 2005 89
imp 779 2006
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
imp 2017 89
all 2018
imp 2019 89
= 567 517
imp 2021 89
all 2022
imp 2023 89
= 670 517
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2024 2029
imp 2030 89
* 763 117
* 875 17
+ 2032 2033
+ 2034 1463
+ 369 1081
= 2035 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
* 763 17
+ 117 2044
+ 2045 1463
+ 132 1081
= 2046 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2043 2055
imp 2056 89
imp 2057 89
imp 2031 2058
imp 2059 89
imp 2060 89
imp 2020 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1972 2069
all 2070
all 2071
all 2072
all 2073
+ 117 1719
+ 17 981
= 2075 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
= 1730 2076
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2083 2090
imp 1738 2091
all 2092
all 2093
all 2094
all 2095
+ 151 1719
+ 353 981
= 2097 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 1738 2105
all 2106
all 2107
all 2108
all 2109
* 17 132
+ 2111 1719
* 17 117
+ 2113 981
= 2112 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 1738 2121
all 2122
all 2123
all 2124
all 2125
+ 369 1358
+ 132 1360
= 2127 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
+ 117 1358
= 2136 1370
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
* 369 117
+ 2144 1358
+ 151 1360
= 2145 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2143 2153
imp 2135 2154
all 2155
all 2156
all 2157
all 2158
all 2159
+ 138 1719
+ 1752 981
= 2161 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 1738 2169
all 2170
all 2171
all 2172
all 2173
+ 369 117
+ 2175 1358
+ 138 1360
= 2176 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2143 2184
imp 2135 2185
all 2186
all 2187
all 2188
all 2189
all 2190
* 369 369
+ 2192 1358
* 132 132
* 875 2194
+ 51 2195
+ 2196 1360
= 2193 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
* 117 117
+ 2205 1358
* 17 17
* 875 2207
+ 51 2208
+ 2209 1360
= 2206 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 1380 2217
imp 2204 2218
all 2219
all 2220
all 2221
all 2222
all 2223
+ 2205 1719
+ 2209 981
= 2225 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 1665 2233
all 2234
all 2235
all 2236
all 2237
= 764 132
imp 2239 89
all 2240
imp 2241 89
= 174 132
imp 2243 89
all 2244
imp 2245 89
imp 1269 89
imp 2246 2247
imp 2248 89
imp 1665 2249
imp 2242 2250
all 2251
all 2252
all 2253
all 2254
* 290 524
s 2256
= 7 2257
imp 2258 89
all 2259
imp 2260 89
* 1 2257
+ 2262 5
= 695 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2261 2268
imp 2269 89
= 1 369
= 5 132
imp 2271 2272
imp 2271 89
imp 2274 109
imp 2275 89
imp 2273 2276
imp 2277 89
imp 2278 89
imp 2270 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 384 2287
all 2288
* 290 728
s 2290
= 7 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 5
= 1113 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
= 1 524
= 5 517
imp 2305 2306
imp 2305 89
imp 2308 109
imp 2309 89
imp 2307 2310
imp 2311 89
imp 2312 89
imp 2304 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 332 2318
imp 516 2319
all 2320
all 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2289 2328
all 2329
all 2330
all 2331
all 2332
all 2333
= 132 117
imp 2335 1222
imp 2335 89
= 1 5
imp 2337 2338
imp 2339 89
imp 2336 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
all 2345
all 2346
all 2347
all 2348
all 2328
all 2350
all 2351
all 2352
all 2353
= 118 132
imp 2355 89
all 2356
imp 2357 89
= 25 132
imp 2359 89
all 2360
imp 2361 89
= 5 17
imp 2363 89
= 5 117
imp 2365 1222
imp 2365 89
imp 2367 2338
imp 2368 89
imp 2366 2369
imp 2370 89
imp 2371 1269
imp 2364 2372
imp 2362 2373
imp 2358 2374
all 2375
all 2376
all 2377
all 2378
= 17 117
imp 2380 89
= 17 132
imp 2382 1202
imp 2382 89
imp 2384 1222
imp 2385 89
imp 2383 2386
imp 2387 89
imp 2272 1202
imp 2272 89
imp 2390 2338
imp 2391 89
imp 2389 2392
imp 2393 89
imp 2394 37
imp 2388 2395
imp 2367 2396
imp 2381 2397
all 2398
all 2399
all 2400
all 2401
all 2402
= 174 568
imp 2404 89
all 2405
imp 2406 89
= 7 566
imp 2408 89
all 2409
imp 2410 89
imp 737 2411
imp 2407 2412
all 2413
all 2414
= 670 917
imp 2416 89
all 2417
imp 2418 89
= 174 917
imp 2420 89
all 2421
imp 2422 89
* 173 728
s 2424
= 7 2425
imp 2426 89
all 2427
imp 2428 89
* 1 2425
+ 2430 5
= 1113 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2429 2436
imp 2437 89
imp 2438 37
imp 2304 2439
imp 2423 2440
imp 2419 2441
all 2442
all 2443
all 2444
* 290 517
s 2446
= 7 2447
imp 2448 89
all 2449
imp 2450 89
* 1 2447
+ 2452 5
= 524 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2451 2458
imp 2459 89
= 1 132
imp 2461 2365
imp 2461 89
imp 2463 109
imp 2464 89
imp 2462 2465
imp 2466 89
imp 2467 89
imp 2304 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 533 2473
imp 516 2474
all 2475
all 2476
imp 533 1269
imp 516 2478
all 2479
all 2480
imp 704 37
imp 2270 2482
imp 688 2483
imp 2028 2484
all 2485
all 2486
all 2487
imp 2488 89
imp 2481 2489
imp 2490 89
imp 2477 2491
imp 2460 2492
imp 2445 2493
imp 2415 2494
all 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
= 7 728
imp 2503 89
all 2504
imp 2505 89
imp 332 2506
imp 516 2507
all 2508
all 2509
imp 752 37
imp 629 2511
imp 688 2512
imp 2028 2513
all 2514
all 2515
all 2516
= 118 524
imp 2518 89
all 2519
imp 2520 89
imp 2517 2521
imp 2510 2522
all 2523
all 2524
all 2525
= 7 917
imp 2527 89
all 2528
imp 2529 89
imp 332 2530
imp 2407 2531
all 2532
all 2533
imp 2423 2512
imp 2419 2535
all 2536
all 2537
all 2538
= 670 566
imp 2540 89
all 2541
imp 2542 89
imp 2539 2543
imp 2534 2544
imp 2526 2545
all 2546
all 2547
all 2548
all 2549
imp 332 977
imp 516 2551
all 2552
all 2553
imp 2517 2358
imp 2554 2555
all 2556
all 2557
all 2558
all 2559
= 567 117
imp 2561 89
all 2562
imp 2563 89
s 138
+ 2565 1
= 2566 140
imp 2567 89
all 2568
imp 2569 89
imp 113 2570
imp 2564 2571
all 2572
all 2573
all 2574
all 2575
imp 191 89
imp 2577 209
all 2578
all 2579
= 567 524
imp 2581 89
all 2582
imp 2583 89
= 670 524
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2584 2589
imp 2590 89
= 174 524
imp 2592 89
all 2593
imp 2594 89
= 7 524
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2595 2600
imp 2601 89
* 763 524
* 875 517
+ 2603 2604
* 695 5
+ 2605 2606
* 695 1
+ 369 2608
= 2607 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
* 763 517
+ 524 2617
+ 2618 2606
+ 132 2608
= 2619 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2616 2628
imp 2629 89
+ 117 2608
= 2607 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
+ 17 2608
= 2619 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2638 2647
imp 2648 89
imp 2649 1320
imp 2630 2650
imp 2602 2651
imp 2591 2652
all 2653
all 2654
all 2655
all 2656
all 2657
all 2658
all 2659
imp 2020 1320
imp 1462 2661
all 2662
all 2663
all 2664
all 2665
all 2666
all 2667
= 918 524
imp 2669 89
all 2670
imp 2671 89
= 795 524
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2672 2677
imp 2678 89
+ 877 2606
= 2680 2631
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
+ 891 2606
= 2688 2639
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2687 2696
imp 2697 89
= 369 117
= 132 17
imp 2700 89
imp 2699 2701
imp 2702 89
imp 2698 2703
imp 2649 2704
imp 2591 2705
imp 2679 2706
all 2707
all 2708
all 2709
all 2710
all 2711
all 2712
all 2713
= 764 17
imp 2715 89
all 2716
imp 2717 89
= 174 878
imp 2719 89
all 2720
imp 2721 89
= 7 878
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2722 2727
imp 2728 89
* 1001 5
+ 877 2730
* 1001 1
+ 117 2732
= 2731 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
+ 891 2730
+ 17 2732
= 2741 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2740 2750
imp 2751 89
imp 2752 89
imp 2729 2753
imp 2754 89
imp 861 2755
imp 846 2756
imp 830 2757
imp 815 2758
imp 1398 2759
all 2760
all 2761
all 2762
all 2763
all 2764
imp 2765 1442
imp 2766 89
imp 2767 89
imp 794 2768
imp 2769 89
imp 2770 89
imp 779 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
+ 1394 862
= 795 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 2759
all 2791
all 2792
all 2793
all 2794
all 2795
+ 728 1113
s 2797
* 2798 117
s 2799
= 1405 2800
imp 2801 89
all 2802
imp 2803 89
* 1 2800
+ 2805 695
= 132 2806
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
imp 2804 2811
imp 2812 89
* 2798 5
s 2814
= 1423 2815
imp 2816 89
all 2817
imp 2818 89
* 1 2815
+ 2820 524
= 17 2821
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
imp 2819 2826
imp 2827 89
imp 2828 89
imp 2813 2829
imp 2830 89
imp 2831 89
imp 2796 2832
imp 2833 89
imp 2834 89
imp 794 2835
imp 2836 89
imp 2837 89
imp 779 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
= 795 862
imp 2853 89
all 2854
imp 2855 89
imp 2856 2759
all 2857
all 2858
all 2859
all 2860
all 2861
s 1113
* 2863 117
s 2864
= 918 2865
imp 2866 89
all 2867
imp 2868 89
* 1 2865
+ 2870 517
= 132 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 2869 2876
imp 2877 89
* 2863 5
s 2879
= 795 2880
imp 2881 89
all 2882
imp 2883 89
* 1 2880
+ 2885 369
= 17 2886
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
imp 2884 2891
imp 2892 89
imp 2893 89
imp 2878 2894
imp 2895 89
imp 2896 89
imp 2862 2897
imp 2898 89
imp 2899 89
imp 794 2900
imp 2901 89
imp 2902 89
imp 779 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 1892
imp 2852 2918
imp 2785 2919
all 2920
all 2921
all 2922
all 2923
all 2924
imp 2718 2925
all 2926
all 2927
= 2207 198
imp 2929 89
all 2930
= 221 2207
imp 2932 89
all 2933
imp 2934 89
hyp
spec 226 344 2936
= 221 153
imp 2938 89
all 2939
imp 2940 89
imp 225 2941
imp 498 2942
spec 238 5 2936
spec 2943 5 2944
= 221 763
imp 2946 89
all 2947
imp 2948 89
= 764 5
imp 2950 89
all 2951
imp 2952 89
imp 2953 225
imp 2949 2954
imp 113 225
imp 231 2956
all 2957
spec 130 51 2936
spec 2958 763 2959
spec 2955 5 2960
spec 107 51 2936
mp 2949 2961 2962
mp 2718 2963 2936
mp 231 2945 2964
mp 231 2965 2964
mp 2935 2937 2966
= 174 2205
imp 2968 89
all 2969
imp 2970 89
= 174 1013
imp 2972 89
all 2973
imp 2974 89
= 7 1013
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2975 2980
imp 2981 89
v n19
* 2983 5
+ 877 2984
* 2983 1
+ 117 2986
= 2985 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
+ 891 2984
+ 17 2986
= 2995 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2994 3004
imp 3005 89
imp 3006 89
imp 2982 3007
imp 3008 89
imp 861 3009
imp 846 3010
imp 830 3011
imp 815 3012
imp 800 3013
all 3014
all 3015
all 3016
all 3017
all 3018
imp 3019 953
imp 3020 89
imp 3021 89
imp 794 3022
imp 3023 89
imp 3024 89
imp 779 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
= 174 728
imp 3040 89
all 3041
imp 3042 89
imp 2506 89
imp 3043 3044
imp 3045 89
+ 2608 5
= 173 3047
imp 3048 89
imp 3046 3049
imp 3050 89
imp 3051 89
imp 3039 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 332 3060
imp 688 3061
all 3062
all 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 800 2759
all 3070
all 3071
all 3072
all 3073
all 3074
imp 3075 953
imp 3076 89
imp 3077 89
imp 794 3078
imp 3079 89
imp 3080 89
imp 779 3081
imp 3082 89
imp 3083 89
all 3084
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
+ 1360 5
= 173 3096
imp 3097 89
imp 2602 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 428 3112
all 3113
imp 1095 89
all 3115
imp 3116 89
imp 384 3117
all 3118
= 174 2983
imp 3120 89
all 3121
imp 3122 89
= 7 2983
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3123 3128
imp 3129 89
v n20
* 3131 5
+ 877 3132
* 3131 1
+ 117 3134
= 3133 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
+ 891 3132
+ 17 3134
= 3143 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3142 3152
imp 3153 89
imp 3154 89
imp 3130 3155
imp 3156 89
imp 861 3157
imp 846 3158
imp 830 3159
imp 815 3160
imp 800 3161
all 3162
all 3163
all 3164
all 3165
all 3166
imp 3167 953
imp 3168 89
imp 3169 89
imp 794 3170
imp 3171 89
imp 3172 89
imp 779 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
* 728 1
+ 3188 5
= 173 3189
imp 3190 89
imp 1124 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 332 3202
imp 516 3203
all 3204
all 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3119 3212
spec 1107 17 2936
spec 3213 5 3214
imp 1564 910
all 3216
all 3217
all 3218
all 3219
all 3220
imp 3221 1645
imp 3222 89
imp 3223 89
imp 794 3224
imp 3225 89
imp 3226 89
imp 779 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 1564 2759
all 3247
all 3248
all 3249
all 3250
all 3251
imp 3252 1645
imp 3253 89
imp 3254 89
imp 794 3255
imp 3256 89
imp 3257 89
imp 779 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
spec 1673 117 2936
spec 2955 117 2960
mp 2949 3280 2962
mp 2242 3281 2936
mp 364 3279 3282
spec 3278 1 3283
imp 1398 1043
all 3285
all 3286
all 3287
all 3288
all 3289
imp 3290 2000
imp 3291 89
imp 3292 89
imp 794 3293
imp 3294 89
imp 3295 89
imp 779 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 1087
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
imp 2856 3013
all 3322
all 3323
all 3324
all 3325
all 3326
imp 3327 2897
imp 3328 89
imp 3329 89
imp 794 3330
imp 3331 89
imp 3332 89
imp 779 3333
imp 3334 89
imp 3335 89
all 3336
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
imp 3347 3052
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
+ 1358 17
= 3359 198
imp 3360 89
all 3361
= 221 3359
imp 3363 89
all 3364
imp 3365 89
spec 226 982 2936
= 0 982
imp 3368 89
= 2 3359
imp 3370 89
all 3371
imp 3372 89
= 0 1
imp 3374 89
imp 3375 225
imp 102 3376
spec 215 0 2936
spec 3377 982 3378
spec 102 982 2936
mp 3373 3379 3380
= 0 51
= 221 51
imp 3383 89
all 3384
imp 3385 89
imp 225 3375
spec 194 0 2936
spec 3387 51 3388
spec 97 51 2936
mp 3386 3389 3390
= 764 517
imp 3392 89
all 3393
imp 3394 89
= 221 517
imp 3396 89
all 3397
imp 3398 89
+ 0 1463
+ 51 1081
= 3400 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
+ 0 2606
= 3409 2639
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 221 524
imp 3417 89
all 3418
imp 3419 89
imp 2599 3374
imp 3420 3421
imp 3416 3422
* 728 5
+ 117 3424
+ 17 3188
= 3425 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 1077 109
imp 1073 3434
imp 3433 3435
all 3436
spec 1793 369 2936
spec 3437 0 3438
spec 3423 51 3439
* 0 0
* 875 3441
+ 51 3442
= 3443 1
+ 51 0
add0 51
law 3446
= 3443 221
= 3442 1
+ 51 51
+ 51 3450
* 3451 0
mul0 3451
law 3453
* 3451 3441
* 3451 1
= 3455 3456
mul0 0
law 3458
refl 3455
law 3460
subst 3457 3441 0 3459 3461
* 1 3441
= 3442 3463
= 875 1
+ 3450 51
+ 3450 1
+ 51 221
= 3467 3468
+ 51 5
+ 3470 1
+ 51 8
= 3471 3472
all 3473
spec 23 51 2936
spec 3474 51 3475
spec 3469 51 3476
s 3450
= 1 3466
= 3466 1
+ 3450 0
s 3481
= 3482 198
add0 3450
law 3484
refl 3482
law 3486
subst 3483 3481 3450 3485 3487
addS 3450 0
law 3489
subst 3480 3482 3478 3488 3490
refl 3466
law 3492
subst 3479 3466 3478 3491 3493
= 875 198
= 1 3450
= 3450 1
s 3445
= 3498 198
refl 3498
law 3500
subst 3499 3445 51 3447 3501
addS 51 0
law 3503
subst 3497 3498 763 3502 3504
refl 3450
law 3506
subst 3496 3450 763 3505 3507
refl 875
law 3509
subst 3495 763 3450 3508 3510
subst 3465 3478 3466 3494 3511
subst 3465 3466 3451 3477 3512
refl 3442
law 3514
subst 3464 875 3451 3513 3515
subst 3449 3455 3452 3462 3516
subst 3449 3452 0 3454 3517
refl 3443
law 3519
subst 3448 3442 0 3518 3520
subst 3444 3445 51 3447 3521
+ 17 2606
+ 3443 2608
= 3523 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
+ 3441 2606
+ 2209 2608
= 3532 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
spec 1687 1 2936
refl 0
law 3542
subst 196 0 982 2936 3543
+ 1358 1
= 3545 3359
imp 3546 89
all 3547
imp 3548 89
= 8 1358
imp 3550 89
all 3551
imp 3552 89
* 524 17
= 25 3554
imp 3555 89
all 3556
imp 3557 89
+ 3554 1
= 3559 5
imp 3560 89
all 3561
imp 3562 89
imp 3563 113
imp 3558 3564
spec 130 1 2936
spec 129 981 3566
spec 3565 982 3567
+ 780 1
= 3569 1358
imp 3570 89
all 3571
imp 3572 89
= 8 780
imp 3574 89
all 3575
imp 3576 89
* 51 17
= 25 3578
imp 3579 89
all 3580
imp 3581 89
+ 3578 1
= 3583 5
imp 3584 89
all 3585
imp 3586 89
imp 3587 113
imp 3582 3588
spec 129 55 3566
spec 3589 981 3590
= 1 55
spec 115 1 2936
spec 114 55 3593
= 1 780
spec 56 1 2936
refl 55
law 3597
subst 3595 55 1 3596 3598
mp 3592 3594 3599
mp 3577 3591 3600
= 3545 1358
imp 3602 89
all 3603
imp 3604 89
= 3583 3554
imp 3606 89
all 3607
imp 3608 89
imp 3563 3587
imp 3609 3610
+ 765 1
= 3612 17
imp 3613 89
all 3614
imp 3615 89
= 3612 5
imp 3617 89
all 3618
imp 3619 89
imp 113 3620
imp 3616 3621
all 3622
spec 130 55 2936
spec 3623 981 3624
spec 3611 981 3625
= 3583 1463
imp 3627 89
all 3628
imp 3629 89
imp 113 3630
imp 3420 3631
= 221 695
imp 3633 89
all 3634
imp 3635 89
= 3583 2606
imp 3637 89
all 3638
imp 3639 89
imp 113 3640
imp 3636 3641
all 3642
= 3583 153
imp 3644 89
all 3645
imp 3646 89
imp 113 3647
imp 498 3648
all 3649
all 3650
spec 162 51 2936
spec 3651 369 3652
spec 3643 1 3653
spec 3632 1 3654
spec 2955 369 2960
mp 2949 3656 2962
mp 3395 3657 2936
mp 3399 3655 3658
spec 97 1 2936
mp 97 3659 3660
mp 3573 3626 3661
= 981 981
= 1358 1
imp 3664 3563
spec 115 981 2936
spec 3665 981 3666
refl 981
law 3668
mp 3663 3667 3669
mp 3605 3662 3670
mp 3573 3601 3671
mp 3553 3568 3672
= 982 982
spec 3547 5 2936
refl 982
law 3676
mp 3674 3675 3677
intro 3678
mp 3549 3673 3679
subst 113 982 0 3544 3680
mp 1686 3541 3681
+ 2207 2606
* 875 2205
+ 51 3684
+ 3685 2608
= 3683 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
= 25 0
imp 3694 89
all 3695
imp 3696 89
spec 1687 5 2936
+ 5 981
= 3699 982
= 25 3359
imp 3701 89
spec 3702 981 2936
+ 17 1358
= 3704 1
* 1 369
+ 3706 5
= 1 3359
= 3359 42
* 1 517
= 1360 3710
spec 66 369 2936
spec 3711 1 3712
subst 3709 981 3706 3713 3677
subst 3708 982 3707 3714 3677
+ 5 3706
= 25 42
spec 15 5 2936
spec 3717 3706 3718
= 3704 25
refl 3699
law 3721
subst 3720 981 3706 3713 3722
subst 3705 3716 3707 3719 3723
subst 3705 3707 982 3715 3724
mp 3700 3703 3725
intro 3726
subst 126 982 0 3544 3727
mp 3697 3698 3728
= 1423 921
imp 3730 89
all 3731
imp 3732 89
+ 926 524
= 132 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 950
imp 3742 89
imp 3743 89
imp 3075 3744
imp 3745 89
imp 3746 89
imp 794 3747
imp 3748 89
imp 3749 89
imp 779 3750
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
+ 2194 2606
= 3765 3533
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3764 3772
+ 2205 3424
+ 2209 3188
= 3774 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3310 3782
all 3783
imp 1564 3013
all 3785
all 3786
all 3787
all 3788
all 3789
imp 3790 1645
imp 3791 89
imp 3792 89
imp 794 3793
imp 3794 89
imp 3795 89
imp 779 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
* 1113 5
+ 2205 3811
* 1113 1
+ 2209 3813
= 3812 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3810 3821
all 3822
all 3823
spec 2237 369 2936
spec 3824 17 3825
spec 3784 5 3826
spec 3773 1 3827
mp 3241 3828 2936
subst 3693 5 0 3729 3829
subst 3540 1 0 3682 3830
subst 3531 3441 0 3459 3831
subst 3416 3443 51 3522 3832
mp 3408 3440 3833
mp 3399 3834 3658
mp 3395 3835 2936
mp 3382 3391 3836
intro 3837
mp 3369 3381 3838
mp 3366 3367 3839
= 795 878
imp 3841 89
all 3842
imp 3843 89
imp 3844 3161
all 3845
all 3846
all 3847
all 3848
all 3849
s 1125
* 3851 117
s 3852
= 918 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 517
= 132 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
* 3851 5
s 3867
= 795 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 369
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 89
imp 3866 3882
imp 3883 89
imp 3884 89
imp 3850 3885
imp 3886 89
imp 3887 89
imp 794 3888
imp 3889 89
imp 3890 89
imp 779 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 3194
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
spec 3914 1 2936
imp 1421 1997
imp 3918 89
imp 3919 89
imp 3290 3920
imp 3921 89
imp 3922 89
imp 794 3923
imp 3924 89
imp 3925 89
imp 779 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
= 567 695
imp 3941 89
all 3942
imp 3943 89
imp 3944 1078
imp 3945 89
+ 1081 117
= 6 3947
imp 3948 89
imp 3946 3949
imp 3950 89
imp 3951 89
imp 3940 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
spec 3353 17 2936
= 918 936
imp 3959 89
all 3960
imp 3961 89
+ 941 517
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
imp 3741 3971
imp 3972 89
imp 3973 89
imp 3075 3974
imp 3975 89
imp 3976 89
imp 794 3977
imp 3978 89
imp 3979 89
imp 779 3980
imp 3981 89
imp 3982 89
all 3983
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
imp 2595 89
imp 2588 3995
imp 3996 89
= 198 3359
imp 3998 89
imp 3997 3999
imp 4000 89
imp 4001 89
imp 3994 4002
imp 4003 89
spec 3955 5 2936
mp 3994 2936 2936
= 764 524
imp 4007 89
all 4008
imp 4009 89
= 764 695
imp 4011 89
all 4012
imp 4013 89
imp 3940 3946
imp 4014 4015
= 764 728
imp 4017 89
all 4018
imp 4019 89
imp 3347 3046
imp 4020 4021
all 4022
= 764 1113
imp 4024 89
all 4025
imp 4026 89
imp 1564 3161
all 4028
all 4029
all 4030
all 4031
all 4032
imp 4033 1645
imp 4034 89
imp 4035 89
imp 794 4036
imp 4037 89
imp 4038 89
imp 779 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 1124
imp 4027 4054
all 4055
all 4056
spec 2254 517 2936
spec 4057 117 4058
spec 4023 17 4059
spec 4016 5 4060
mp 4010 4061 2936
mp 3994 4062 2936
mp 3997 2936 4063
+ 3554 117
= 1 4065
refl 3359
law 4067
subst 4066 3359 198 2936 4068
mp 3998 4064 4069
intro 4070
mp 4001 4006 4071
intro 4072
mp 4004 4005 4073
intro 4074
mp 3957 3958 4075
intro 4076
mp 3355 3917 4077
intro 4078
mp 3916 2936 4079
intro 4080
gen 4081
mp 3362 3840 4082
intro 4083
dne 4084
mp 3358 2936 4085
intro 4086
gen 4087
mp 3243 2936 4088
intro 4089
dne 4090
mp 3321 2936 4091
intro 4092
gen 4093
mp 3246 3284 4094
intro 4095
dne 4096
intro 4097
gen 4098
mp 3114 3215 4099
= 670 2194
imp 4101 89
all 4102
imp 4103 89
= 567 2192
imp 4105 89
all 4106
imp 4107 89
= 795 5
imp 4109 89
all 4110
imp 4111 89
= 1 2192
refl 2194
law 4114
subst 4113 2194 173 2936 4115
+ 369 1
= 4117 5
imp 4118 89
all 4119
imp 4120 89
= 795 6
imp 4122 89
all 4123
imp 4124 89
imp 4121 4125
spec 180 117 2936
spec 4126 17 4127
imp 2595 2512
imp 2588 4129
all 4130
all 4131
all 4132
imp 332 1310
imp 688 4134
all 4135
all 4136
= 369 325
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 314 4142
imp 4143 89
imp 4144 977
imp 2595 4145
all 4146
all 4147
= 670 695
imp 4149 89
all 4150
imp 4151 89
= 517 622
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 621 4157
imp 4158 89
= 517 648
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 646 4164
imp 4165 89
imp 4166 37
imp 4159 4167
imp 1073 4168
imp 4152 4169
all 4170
all 4171
all 4172
= 4117 132
imp 4174 89
all 4175
imp 4176 89
imp 4173 4177
imp 4148 4178
imp 332 2599
imp 1073 4180
all 4181
all 4182
= 670 728
imp 4184 89
all 4185
imp 4186 89
imp 3043 2512
imp 4187 4188
all 4189
all 4190
all 4191
+ 517 1
= 4193 369
imp 4194 89
all 4195
imp 4196 89
imp 4192 4197
imp 4183 4198
all 4199
imp 332 1077
imp 516 4201
all 4202
all 4203
= 118 517
imp 4205 89
all 4206
imp 4207 89
imp 2517 4208
imp 4204 4209
all 4210
all 4211
spec 2559 17 2936
spec 4212 117 4213
spec 4200 5 4214
spec 4179 1 4215
imp 1398 3161
all 4217
all 4218
all 4219
all 4220
all 4221
imp 4222 2000
imp 4223 89
imp 4224 89
imp 794 4225
imp 4226 89
imp 4227 89
imp 779 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 3194
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 629 4250
imp 2588 4251
= 7 386
imp 4253 89
all 4254
imp 4255 89
* 1 386
+ 4257 5
= 517 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4256 4263
imp 4264 89
= 174 3131
imp 4266 89
all 4267
imp 4268 89
= 7 3131
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4269 4274
imp 4275 89
v n21
* 4277 5
+ 877 4278
* 4277 1
+ 117 4280
= 4279 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
+ 891 4278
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
imp 861 4303
imp 846 4304
imp 830 4305
imp 815 4306
imp 800 4307
all 4308
all 4309
all 4310
all 4311
all 4312
imp 4313 953
imp 4314 89
imp 4315 89
imp 794 4316
imp 4317 89
imp 4318 89
imp 779 4319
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
= 174 1125
imp 4334 89
all 4335
imp 4336 89
= 7 1125
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4337 4342
imp 4343 89
+ 3813 5
= 173 4345
imp 4346 89
imp 4344 4347
imp 4348 89
imp 4349 89
imp 4333 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4265 4358
imp 1073 4359
all 4360
spec 4361 5 2936
spec 4252 1 4362
mp 688 4363 2936
mp 332 4364 2936
s 290
+ 4366 1
= 4367 1422
imp 4368 89
all 4369
imp 4370 89
s 566
+ 4372 1
= 4373 6
imp 4374 89
all 4375
imp 4376 89
= 567 5
imp 4378 89
all 4379
imp 4380 89
imp 4377 4381
spec 259 173 2936
spec 4382 517 4383
= 4373 5
imp 4385 89
all 4386
imp 4387 89
* 695 695
* 1113 1113
= 7 4390
imp 4391 89
all 4392
imp 4393 89
= 1 290
refl 173
law 4396
subst 4395 173 3047 2936 4397
+ 3424 728
+ 4399 1
* 728 728
= 4400 4401
imp 4402 89
all 4403
imp 4404 89
+ 3424 17
s 4406
+ 4407 1
= 4408 4399
imp 4409 89
all 4410
imp 4411 89
* 1113 17
+ 4413 117
s 4414
+ 4415 1
+ 4413 1113
= 4416 4417
imp 4418 89
all 4419
imp 4420 89
+ 4417 1
= 4422 5
imp 4423 89
all 4424
imp 4425 89
= 4416 5
imp 4427 89
all 4428
imp 4429 89
imp 4426 4430
imp 4421 4431
* 1125 117
+ 4433 132
s 4434
+ 4435 1
= 4436 17
imp 4437 89
all 4438
imp 4439 89
= 4436 5
imp 4441 89
all 4442
imp 4443 89
imp 113 4444
imp 4440 4445
all 4446
+ 2608 695
s 3047
spec 130 4449 2936
spec 4447 4448 4450
spec 4432 4389 4451
= 7 4417
imp 4453 89
all 4454
imp 4455 89
+ 5 2608
+ 17 3424
= 4458 1
* 1 695
+ 4460 5
= 1 4406
= 4406 42
* 1 728
= 3188 4464
spec 66 695 2936
spec 4465 1 4466
refl 3047
law 4468
subst 4463 2608 4460 4467 4469
subst 4462 3047 4461 4470 4469
+ 5 4460
spec 3717 4460 3718
= 4458 25
refl 4457
law 4475
subst 4474 2608 4460 4467 4476
subst 4459 4472 4461 4473 4477
subst 4459 4461 3047 4471 4478
+ 117 4413
s 4480
+ 4481 1
= 4482 5
imp 4483 89
all 4484
imp 4485 89
+ 695 2608
+ 728 3424
= 4488 1
+ 4460 695
= 1 4399
+ 1 728
= 4399 4492
refl 4448
law 4494
subst 4493 2608 4460 4467 4495
subst 4491 4448 4490 4496 4495
+ 695 4460
+ 728 1
= 4499 4492
spec 15 695 2936
spec 4500 4460 4501
= 4488 4499
refl 4487
law 4504
subst 4503 2608 4460 4467 4505
subst 4489 4498 4490 4502 4506
subst 4489 4490 4448 4497 4507
+ 3424 1
= 4509 3424
imp 4510 89
all 4511
imp 4512 89
= 670 1113
imp 4514 89
all 4515
imp 4516 89
+ 4413 1
= 4518 5
imp 4519 89
all 4520
imp 4521 89
+ 1113 5
= 4482 4523
imp 4524 89
all 4525
imp 4526 89
imp 4522 4527
imp 4517 4528
= 567 1125
imp 4530 89
all 4531
imp 4532 89
+ 1125 5
= 2566 4534
imp 4535 89
all 4536
imp 4537 89
imp 113 4538
imp 4533 4539
all 4540
= 795 117
imp 4542 89
all 4543
imp 4544 89
+ 369 17
s 4546
+ 4547 1
= 4548 140
imp 4549 89
all 4550
imp 4551 89
imp 113 4552
imp 4545 4553
all 4554
all 4555
spec 2575 5 2936
spec 4556 695 4557
spec 4541 2608 4558
spec 4529 2608 4559
mp 3043 2936 2936
intro 4561
intro 4562
mp 3045 2936 4563
intro 4564
dne 4565
mp 3043 4560 4566
spec 97 2608 2936
mp 4513 4567 4568
subst 4486 4487 4448 4508 4569
subst 4456 4457 3047 4479 4570
mp 4412 4452 4571
* 728 6
+ 4573 1
= 4574 4401
imp 4575 89
all 4576
imp 4577 89
= 4400 4573
imp 4579 89
all 4580
imp 4581 89
* 1113 173
= 4422 4583
imp 4584 89
all 4585
imp 4586 89
+ 4583 1
= 4588 5
imp 4589 89
all 4590
imp 4591 89
imp 4592 4426
imp 4587 4593
+ 4433 1125
+ 4595 1
= 4596 17
imp 4597 89
all 4598
imp 4599 89
= 4596 5
imp 4601 89
all 4602
imp 4603 89
imp 113 4604
imp 4600 4605
all 4606
* 695 198
spec 130 4448 2936
spec 4607 4608 4609
spec 4594 4389 4610
= 4448 4608
= 4399 1
imp 4613 4426
spec 115 4448 2936
spec 4614 4608 4615
= 1 4573
= 4573 1
* 695 221
* 728 3470
= 4620 1
* 695 51
+ 4622 2608
* 728 51
+ 4624 3424
= 4625 1
+ 1 3424
= 4625 4627
spec 53 695 2936
refl 4623
law 4630
subst 4628 4622 695 4629 4631
subst 4626 4487 4498 4506 4632
* 728 221
+ 4624 3188
= 4634 4635
* 1113 8
+ 3811 3813
= 4637 4638
all 4639
spec 74 695 2936
spec 4640 51 4641
spec 4636 1 4642
subst 4621 4623 4498 4633 4643
subst 4621 4498 4490 4502 4644
= 4573 3188
= 6 1
+ 1 51
spec 15 1 2936
spec 14 51 4649
+ 5 51
= 1 4651
= 4651 1
+ 1 0
s 4654
+ 5 0
s 4656
= 4657 198
add0 1
law 4659
refl 4655
law 4661
subst 4658 4654 1 4660 4662
addS 1 0
law 4664
subst 4653 4655 198 4663 4665
refl 4648
law 4667
subst 4652 4648 198 4666 4668
subst 4647 4648 221 4650 4669
refl 4608
law 4671
subst 4646 198 221 4670 4672
subst 4618 4619 4490 4645 4673
subst 4617 4608 4490 4674 4672
subst 4613 4490 4608 4675 4496
mp 4612 4616 4676
mp 4582 4611 4677
+ 4401 1
= 4679 4401
imp 4680 89
all 4681
imp 4682 89
= 4588 4390
imp 4684 89
all 4685
imp 4686 89
+ 4390 1
= 4688 5
imp 4689 89
all 4690
imp 4691 89
imp 4692 4592
imp 4687 4693
* 1125 290
+ 4695 1
= 4696 17
imp 4697 89
all 4698
imp 4699 89
= 4696 5
imp 4701 89
all 4702
imp 4703 89
imp 113 4704
imp 4700 4705
all 4706
spec 130 4608 2936
spec 4707 4389 4708
spec 4694 4389 4709
= 4499 728
imp 4711 89
all 4712
imp 4713 89
+ 1113 1
= 4715 1113
imp 4716 89
all 4717
imp 4718 89
= 4588 3811
imp 4720 89
all 4721
imp 4722 89
imp 191 4723
imp 4719 4724
+ 1125 1
= 4726 1125
imp 4727 89
all 4728
imp 4729 89
* 1125 17
+ 4731 1
= 4732 1126
imp 4733 89
all 4734
imp 4735 89
imp 113 4736
imp 4730 4737
all 4738
+ 1560 1
= 4740 117
imp 4741 89
all 4742
imp 4743 89
* 1560 17
+ 4745 1
= 4746 153
imp 4747 89
all 4748
imp 4749 89
imp 113 4750
imp 4744 4751
all 4752
all 4753
spec 162 695 2936
spec 4754 695 4755
spec 4739 198 4756
spec 4725 695 4757
spec 97 695 2936
mp 4714 4758 4759
mp 2506 2936 2936
intro 4761
intro 4762
mp 3045 2936 4763
intro 4764
dne 4765
mp 2506 4760 4766
mp 4578 4710 4767
= 4389 4389
= 4401 1
imp 4770 4692
spec 115 4389 2936
spec 4771 4389 4772
refl 4389
law 4774
mp 4769 4773 4775
mp 4683 4768 4776
mp 4578 4678 4777
mp 4405 4572 4778
subst 4394 3047 173 4398 4779
subst 4388 4389 917 2936 4780
mp 4371 4384 4781
intro 4782
mp 3048 2936 2936
intro 4784
intro 4785
mp 3050 2936 4786
intro 4787
dne 4788
mp 3048 4783 4789
intro 4790
mp 3046 2936 2936
intro 4792
intro 4793
mp 3050 2936 4794
intro 4795
dne 4796
mp 3046 4791 4797
intro 4798
mp 3051 2936 2936
intro 4800
intro 4801
mp 3053 2936 4802
intro 4803
dne 4804
mp 3051 4799 4805
intro 4806
mp 3039 2936 2936
intro 4808
intro 4809
mp 3053 2936 4810
intro 4811
dne 4812
mp 3039 4807 4813
intro 4814
mp 3054 4815 2936
mp 2588 2936 4816
intro 4817
gen 4818
mp 3056 2936 4819
intro 4820
dne 4821
mp 688 2936 4822
intro 4823
gen 4824
mp 3059 4365 4825
intro 4826
dne 4827
intro 4828
intro 4829
gen 4830
gen 4831
mp 4137 4216 4832
* 566 369
s 4834
= 7 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 5
= 517 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
imp 2856 4307
all 4849
all 4850
all 4851
all 4852
all 4853
imp 4854 2897
imp 4855 89
imp 4856 89
imp 794 4857
imp 4858 89
imp 4859 89
imp 779 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 4350
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4848 4882
imp 3944 4883
= 174 4277
imp 4885 89
all 4886
imp 4887 89
= 7 4277
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4888 4893
imp 4894 89
v n22
* 4896 5
+ 877 4897
* 4896 1
+ 117 4899
= 4898 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
+ 891 4897
+ 17 4899
= 4908 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4907 4917
imp 4918 89
imp 4919 89
imp 4895 4920
imp 4921 89
imp 861 4922
imp 846 4923
imp 830 4924
imp 815 4925
imp 800 4926
all 4927
all 4928
all 4929
all 4930
all 4931
imp 4932 953
imp 4933 89
imp 4934 89
imp 794 4935
imp 4936 89
imp 4937 89
imp 779 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
+ 1128 5
= 173 4953
imp 4954 89
imp 1805 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 533 4966
imp 3043 4967
all 4968
spec 4969 17 2936
spec 4884 1 4970
mp 2588 4971 2936
mp 629 4972 2936
= 117 17
imp 2856 4926
all 4975
all 4976
all 4977
all 4978
all 4979
imp 4980 2897
imp 4981 89
imp 4982 89
imp 794 4983
imp 4984 89
imp 4985 89
imp 779 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
= 566 4953
imp 5001 89
imp 1805 5002
imp 5003 89
imp 5004 89
imp 5000 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
* 566 517
s 5013
= 670 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 117
= 524 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
= 567 728
imp 5028 89
all 5029
imp 5030 89
= 795 1113
imp 5032 89
all 5033
imp 5034 89
* 568 524
s 5036
= 7 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 5
= 695 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
= 174 4896
imp 5051 89
all 5052
imp 5053 89
= 7 4896
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5054 5059
imp 5060 89
v n23
* 5062 5
+ 877 5063
* 5062 1
+ 117 5065
= 5064 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
+ 891 5063
+ 17 5065
= 5074 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5073 5083
imp 5084 89
imp 5085 89
imp 5061 5086
imp 5087 89
imp 861 5088
imp 846 5089
imp 830 5090
imp 815 5091
imp 3844 5092
all 5093
all 5094
all 5095
all 5096
all 5097
imp 5098 3885
imp 5099 89
imp 5100 89
imp 794 5101
imp 5102 89
imp 5103 89
imp 779 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
* 1560 1
+ 5119 5
= 173 5120
imp 5121 89
imp 1575 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5050 5133
imp 5035 5134
= 174 5062
imp 5136 89
all 5137
imp 5138 89
= 7 5062
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5139 5144
imp 5145 89
v n24
* 5147 5
+ 877 5148
* 5147 1
+ 117 5150
= 5149 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
+ 891 5148
+ 17 5150
= 5159 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5158 5168
imp 5169 89
imp 5170 89
imp 5146 5171
imp 5172 89
imp 861 5173
imp 846 5174
imp 830 5175
imp 815 5176
imp 800 5177
all 5178
all 5179
all 5180
all 5181
all 5182
imp 5183 953
imp 5184 89
imp 5185 89
imp 794 5186
imp 5187 89
imp 5188 89
imp 779 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
= 174 1394
imp 5204 89
all 5205
imp 5206 89
= 7 1394
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5207 5212
imp 5213 89
+ 1808 5
= 173 5215
imp 5216 89
imp 5214 5217
imp 5218 89
imp 5219 89
imp 5203 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 737 5228
imp 4337 5229
all 5230
spec 5231 117 2936
spec 5135 17 5232
mp 5031 5233 2936
mp 5027 5234 2936
= 369 132
= 517 369
imp 5237 89
= 1423 517
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
= 4193 524
imp 5244 89
all 5245
= 4193 917
imp 5247 89
all 5248
imp 5249 89
+ 524 1
= 5251 1422
imp 5252 89
all 5253
imp 5254 89
= 1423 5
imp 5256 89
all 5257
imp 5258 89
= 5251 5
imp 5260 89
all 5261
imp 5262 89
imp 5259 5263
imp 5255 5264
+ 695 1
= 5266 17
imp 5267 89
all 5268
imp 5269 89
= 5266 5
imp 5271 89
all 5272
imp 5273 89
imp 113 5274
imp 5270 5275
all 5276
spec 130 369 2936
spec 5277 568 5278
spec 5265 517 5279
spec 107 369 2936
mp 5250 5280 5281
= 369 517
imp 5283 89
imp 5246 89
= 517 1
imp 5286 89
imp 5287 5259
imp 5263 5288
spec 215 369 2936
spec 5289 517 5290
= 1405 5
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
= 8 695
imp 5297 89
all 5298
imp 5299 89
imp 5296 5300
spec 2579 517 2936
spec 5301 369 5302
mp 5243 5303 2936
mp 5285 5291 5304
= 1 517
refl 369
law 5307
subst 5306 369 517 2936 5308
mp 5237 2936 5309
intro 5310
mp 5284 5305 5311
mp 2672 5282 5312
imp 5035 5092
all 5314
all 5315
all 5316
all 5317
all 5318
* 568 117
s 5320
= 764 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 51
= 132 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
* 568 5
s 5335
= 221 5336
imp 5337 89
all 5338
imp 5339 89
* 1 5336
+ 5341 0
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5340 5347
imp 5348 89
imp 5349 89
imp 5334 5350
imp 5351 89
imp 5352 89
imp 5319 5353
imp 5354 89
imp 5355 89
imp 794 5356
imp 5357 89
imp 5358 89
imp 779 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5035 5177
all 5374
all 5375
all 5376
all 5377
all 5378
imp 5379 5353
imp 5380 89
imp 5381 89
imp 794 5382
imp 5383 89
imp 5384 89
imp 779 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 1572 5400
imp 225 5401
spec 5402 1 2936
spec 3377 1 3378
spec 102 1 2936
mp 102 5404 5405
= 517 524
= 1423 695
imp 5408 89
all 5409
imp 5410 89
= 524 1
imp 5412 89
imp 5295 5413
spec 194 517 2936
spec 5414 524 5415
imp 5407 89
= 5251 695
imp 5418 89
all 5419
imp 5420 89
imp 5413 5295
imp 5274 5422
spec 215 517 2936
spec 5423 524 5424
= 1405 524
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
+ 1406 1
= 5431 5
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
= 8 728
imp 5437 89
all 5438
imp 5439 89
imp 5436 5440
spec 2579 524 2936
spec 5441 517 5442
mp 5430 5443 2936
mp 5421 5425 5444
= 524 517
refl 517
law 5447
subst 2305 517 524 2936 5448
mp 5446 2936 5449
intro 5450
mp 5417 5445 5451
mp 5411 5416 5452
= 524 5251
refl 1
law 5455
subst 2338 1 0 2936 5456
+ 524 0
= 1 5458
+ 517 0
add0 517
law 5461
refl 5460
law 5463
subst 5459 5460 517 5462 5464
subst 5454 0 1 5457 5465
subst 5412 4193 524 2936 5466
mp 5407 5453 5467
intro 5468
subst 196 0 1 2936 3543
mp 196 5469 5470
intro 5471
mp 3375 5406 5472
mp 225 5403 5473
= 1405 1560
imp 5475 89
all 5476
imp 5477 89
= 7 919
imp 5479 89
all 5480
imp 5481 89
= 174 1406
imp 5483 89
all 5484
imp 5485 89
imp 5435 191
imp 5486 5487
= 670 17
imp 5489 89
all 5490
imp 5491 89
= 670 5
imp 5493 89
all 5494
imp 5495 89
imp 113 5496
imp 5492 5497
all 5498
spec 130 198 2936
spec 5499 1422 5500
spec 5488 1125 5501
spec 180 1 2936
spec 179 524 5503
+ 1 517
= 5505 524
spec 5298 517 2936
+ 5 524
= 5508 1
+ 524 5
= 1 5510
+ 1 524
= 5251 5512
spec 15 517 2936
spec 5513 1 5514
refl 4193
law 5516
subst 5511 4193 5505 5515 5517
subst 5509 4193 524 2936 5518
mp 5506 5507 5519
intro 5520
mp 5300 5504 5521
mp 5482 5502 5522
mp 5478 5523 2936
mp 1802 5474 5524
= 174 5147
imp 5526 89
all 5527
imp 5528 89
= 7 5147
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5529 5534
imp 5535 89
v n25
* 5537 5
+ 877 5538
* 5537 1
+ 117 5540
= 5539 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
+ 891 5538
+ 17 5540
= 5549 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5548 5558
imp 5559 89
imp 5560 89
imp 5536 5561
imp 5562 89
imp 861 5563
imp 846 5564
imp 830 5565
imp 815 5566
imp 1564 5567
all 5568
all 5569
all 5570
all 5571
all 5572
imp 5573 1645
imp 5574 89
imp 5575 89
imp 794 5576
imp 5577 89
imp 5578 89
imp 779 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
= 174 5537
imp 5599 89
all 5600
imp 5601 89
= 7 5537
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5602 5607
imp 5608 89
v n26
* 5610 5
+ 877 5611
* 5610 1
+ 117 5613
= 5612 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
+ 891 5611
+ 17 5613
= 5622 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5621 5631
imp 5632 89
imp 5633 89
imp 5609 5634
imp 5635 89
imp 861 5636
imp 846 5637
imp 830 5638
imp 815 5639
imp 1564 5640
all 5641
all 5642
all 5643
all 5644
all 5645
imp 5646 1645
imp 5647 89
imp 5648 89
imp 794 5649
imp 5650 89
imp 5651 89
imp 779 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 221 796
imp 5673 89
all 5674
imp 5675 89
spec 1673 1560 2936
= 764 796
imp 5678 89
all 5679
imp 5680 89
spec 2955 1560 2960
mp 2949 5682 2962
mp 5681 5683 2936
mp 5676 5677 5684
spec 5672 1 5685
= 795 1125
imp 5687 89
all 5688
imp 5689 89
imp 5690 5177
all 5691
all 5692
all 5693
all 5694
all 5695
* 917 117
s 5697
= 764 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 51
= 132 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
* 917 5
s 5712
= 221 5713
imp 5714 89
all 5715
imp 5716 89
* 1 5713
+ 5718 0
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5717 5724
imp 5725 89
imp 5726 89
imp 5711 5727
imp 5728 89
imp 5729 89
imp 5696 5730
imp 5731 89
imp 5732 89
imp 794 5733
imp 5734 89
imp 5735 89
imp 779 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
= 764 1613
imp 5751 89
all 5752
imp 5753 89
+ 1618 51
= 132 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
= 221 1628
imp 5763 89
all 5764
imp 5765 89
+ 1633 0
= 17 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
imp 5774 89
imp 5762 5775
imp 5776 89
imp 5777 89
imp 5573 5778
imp 5779 89
imp 5780 89
imp 794 5781
imp 5782 89
imp 5783 89
imp 779 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 800 5640
all 5799
all 5800
all 5801
all 5802
all 5803
= 764 921
imp 5805 89
all 5806
imp 5807 89
+ 926 51
= 132 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5808 5814
imp 5815 89
imp 5816 950
imp 5817 89
imp 5818 89
imp 5804 5819
imp 5820 89
imp 5821 89
imp 794 5822
imp 5823 89
imp 5824 89
imp 779 5825
imp 5826 89
imp 5827 89
all 5828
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
= 795 921
imp 5840 89
all 5841
imp 5842 89
+ 926 369
= 132 5844
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 5843 5849
imp 5850 89
imp 5851 3971
imp 5852 89
imp 5853 89
imp 5804 5854
imp 5855 89
imp 5856 89
imp 794 5857
imp 5858 89
imp 5859 89
imp 779 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
subst 5874 5 51 2936 2936
subst 5839 1 0 2936 5875
intro 5876
mp 196 2936 2936
intro 5878
intro 5879
mp 1891 2936 5880
intro 5881
dne 5882
mp 196 5877 5883
intro 5884
mp 1890 2936 2936
intro 5886
intro 5887
mp 1891 2936 5888
intro 5889
dne 5890
mp 1890 5885 5891
intro 5892
+ 1013 1560
= 795 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 5567
all 5899
all 5900
all 5901
all 5902
all 5903
+ 796 524
s 5905
* 5906 117
s 5907
= 5431 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 728
= 132 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
* 5906 5
s 5922
= 1405 5923
imp 5924 89
all 5925
imp 5926 89
* 1 5923
+ 5928 695
= 17 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5927 5934
imp 5935 89
imp 5936 89
imp 5921 5937
imp 5938 89
imp 5939 89
imp 5904 5940
imp 5941 89
imp 5942 89
imp 794 5943
imp 5944 89
imp 5945 89
imp 779 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
= 795 1013
imp 5961 89
all 5962
imp 5963 89
imp 5964 5567
all 5965
all 5966
all 5967
all 5968
all 5969
s 796
* 5971 117
s 5972
= 5431 5973
imp 5974 89
all 5975
imp 5976 89
* 1 5973
+ 5978 728
= 132 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
* 5971 5
s 5987
= 1405 5988
imp 5989 89
all 5990
imp 5991 89
* 1 5988
+ 5993 695
= 17 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5992 5999
imp 6000 89
imp 6001 89
imp 5986 6002
imp 6003 89
imp 6004 89
imp 5970 6005
imp 6006 89
imp 6007 89
imp 794 6008
imp 6009 89
imp 6010 89
imp 779 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
= 795 2983
imp 6026 89
all 6027
imp 6028 89
imp 6029 5640
all 6030
all 6031
all 6032
all 6033
all 6034
+ 2863 1
* 1485 117
s 6037
= 6036 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 1113
= 132 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
* 1485 5
s 6052
= 5431 6053
imp 6054 89
all 6055
imp 6056 89
* 1 6053
+ 6058 728
= 17 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6057 6064
imp 6065 89
imp 6066 89
imp 6051 6067
imp 6068 89
imp 6069 89
imp 6035 6070
imp 6071 89
imp 6072 89
imp 794 6073
imp 6074 89
imp 6075 89
imp 779 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
+ 2983 796
= 795 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 5640
all 6096
all 6097
all 6098
all 6099
all 6100
+ 1394 695
s 6102
* 6103 117
s 6104
= 6036 6105
imp 6106 89
all 6107
imp 6108 89
* 1 6105
+ 6110 1113
= 132 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6109 6116
imp 6117 89
* 6103 5
s 6119
= 5431 6120
imp 6121 89
all 6122
imp 6123 89
* 1 6120
+ 6125 728
= 17 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6124 6131
imp 6132 89
imp 6133 89
imp 6118 6134
imp 6135 89
imp 6136 89
imp 6101 6137
imp 6138 89
imp 6139 89
imp 794 6140
imp 6141 89
imp 6142 89
imp 779 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 5804 3744
imp 6158 89
imp 6159 89
imp 794 6160
imp 6161 89
imp 6162 89
imp 779 6163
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
imp 6174 89
all 6175
imp 6176 89
= 17 51
imp 6178 197
imp 6179 89
imp 6177 6180
imp 6157 6181
imp 6090 6182
= 795 3131
imp 6184 89
all 6185
imp 6186 89
= 174 5610
imp 6188 89
all 6189
imp 6190 89
= 7 5610
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6191 6196
imp 6197 89
v n27
* 6199 5
+ 877 6200
* 6199 1
+ 117 6202
= 6201 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
+ 891 6200
+ 17 6202
= 6211 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6210 6220
imp 6221 89
imp 6222 89
imp 6198 6223
imp 6224 89
imp 861 6225
imp 846 6226
imp 830 6227
imp 815 6228
imp 6187 6229
all 6230
all 6231
all 6232
all 6233
all 6234
+ 3851 1
s 862
* 6237 117
s 6238
= 6236 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 1125
= 132 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
* 6237 5
s 6253
= 6036 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 1113
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
imp 6267 89
imp 6252 6268
imp 6269 89
imp 6270 89
imp 6235 6271
imp 6272 89
imp 6273 89
imp 794 6274
imp 6275 89
imp 6276 89
imp 779 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
+ 3131 1394
= 795 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 6229
all 6297
all 6298
all 6299
all 6300
all 6301
+ 862 728
s 6303
* 6304 117
s 6305
= 6236 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 1125
= 132 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
* 6304 5
s 6320
= 6036 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 1113
= 17 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
imp 6334 89
imp 6319 6335
imp 6336 89
imp 6337 89
imp 6302 6338
imp 6339 89
imp 6340 89
imp 794 6341
imp 6342 89
imp 6343 89
imp 779 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 1398 6229
all 6359
all 6360
all 6361
all 6362
all 6363
imp 6364 2000
imp 6365 89
imp 6366 89
imp 794 6367
imp 6368 89
imp 6369 89
imp 779 6370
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
imp 6381 89
all 6382
imp 6383 89
imp 6384 1892
imp 6358 6385
imp 6291 6386
all 6387
= 795 4277
imp 6389 89
all 6390
imp 6391 89
= 174 6199
imp 6393 89
all 6394
imp 6395 89
= 7 6199
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6396 6401
imp 6402 89
v n28
* 6404 5
+ 877 6405
* 6404 1
+ 117 6407
= 6406 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
+ 891 6405
+ 17 6407
= 6416 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6415 6425
imp 6426 89
imp 6427 89
imp 6403 6428
imp 6429 89
imp 861 6430
imp 846 6431
imp 830 6432
imp 815 6433
imp 6392 6434
all 6435
all 6436
all 6437
all 6438
all 6439
+ 1907 1
s 878
* 6442 117
s 6443
= 6441 6444
imp 6445 89
all 6446
imp 6447 89
* 1 6444
+ 6449 1560
= 132 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6448 6455
imp 6456 89
* 6442 5
s 6458
= 1423 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 524
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
imp 6472 89
imp 6457 6473
imp 6474 89
imp 6475 89
imp 6440 6476
imp 6477 89
imp 6478 89
imp 794 6479
imp 6480 89
imp 6481 89
imp 779 6482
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
+ 4277 862
= 795 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 6434
all 6502
all 6503
all 6504
all 6505
all 6506
+ 878 1113
s 6508
* 6509 117
s 6510
= 6441 6511
imp 6512 89
all 6513
imp 6514 89
* 1 6511
+ 6516 1560
= 132 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6515 6522
imp 6523 89
* 6509 5
s 6525
= 1423 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 524
= 17 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
imp 6539 89
imp 6524 6540
imp 6541 89
imp 6542 89
imp 6507 6543
imp 6544 89
imp 6545 89
imp 794 6546
imp 6547 89
imp 6548 89
imp 779 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 2856 6434
all 6564
all 6565
all 6566
all 6567
all 6568
imp 6569 2897
imp 6570 89
imp 6571 89
imp 794 6572
imp 6573 89
imp 6574 89
imp 779 6575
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
imp 6589 1892
imp 6563 6590
imp 6496 6591
all 6592
all 6593
= 795 4896
imp 6595 89
all 6596
imp 6597 89
= 174 6404
imp 6599 89
all 6600
imp 6601 89
= 7 6404
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6602 6607
imp 6608 89
v n29
* 6610 5
+ 877 6611
* 6610 1
+ 117 6613
= 6612 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
+ 891 6611
+ 17 6613
= 6622 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6621 6631
imp 6632 89
imp 6633 89
imp 6609 6634
imp 6635 89
imp 861 6636
imp 846 6637
imp 830 6638
imp 815 6639
imp 6598 6640
all 6641
all 6642
all 6643
all 6644
all 6645
s 1001
* 6647 117
s 6648
= 1405 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 695
= 132 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
* 6647 5
s 6663
= 1423 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 524
= 17 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
imp 6677 89
imp 6662 6678
imp 6679 89
imp 6680 89
imp 6646 6681
imp 6682 89
imp 6683 89
imp 794 6684
imp 6685 89
imp 6686 89
imp 779 6687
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
imp 6698 89
all 6699
imp 6700 89
+ 4896 878
= 795 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 6640
all 6707
all 6708
all 6709
all 6710
all 6711
+ 1001 1125
s 6713
* 6714 117
s 6715
= 1405 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 695
= 132 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
* 6714 5
s 6730
= 1423 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 524
= 17 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
imp 6744 89
imp 6729 6745
imp 6746 89
imp 6747 89
imp 6712 6748
imp 6749 89
imp 6750 89
imp 794 6751
imp 6752 89
imp 6753 89
imp 779 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 3844 6640
all 6769
all 6770
all 6771
all 6772
all 6773
imp 6774 3885
imp 6775 89
imp 6776 89
imp 794 6777
imp 6778 89
imp 6779 89
imp 779 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 1892
imp 6768 6795
imp 6701 6796
all 6797
all 6798
all 6799
= 174 6610
imp 6801 89
all 6802
imp 6803 89
= 7 6610
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6804 6809
imp 6810 89
v n30
* 6812 5
+ 877 6813
* 6812 1
+ 117 6815
= 6814 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
+ 891 6813
+ 17 6815
= 6824 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6823 6833
imp 6834 89
imp 6835 89
imp 6811 6836
imp 6837 89
imp 861 6838
imp 846 6839
imp 830 6840
imp 815 6841
imp 1398 6842
all 6843
all 6844
all 6845
all 6846
all 6847
imp 6848 1442
imp 6849 89
imp 6850 89
imp 794 6851
imp 6852 89
imp 6853 89
imp 779 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 1394 1001
= 795 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 6842
all 6874
all 6875
all 6876
all 6877
all 6878
+ 728 1560
s 6880
* 6881 117
s 6882
= 1405 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 695
= 132 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
* 6881 5
s 6897
= 1423 6898
imp 6899 89
all 6900
imp 6901 89
* 1 6898
+ 6903 524
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6902 6909
imp 6910 89
imp 6911 89
imp 6896 6912
imp 6913 89
imp 6914 89
imp 6879 6915
imp 6916 89
imp 6917 89
imp 794 6918
imp 6919 89
imp 6920 89
imp 779 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
= 795 1001
imp 6936 89
all 6937
imp 6938 89
imp 6939 6842
all 6940
all 6941
all 6942
all 6943
all 6944
* 1907 117
s 6946
= 918 6947
imp 6948 89
all 6949
imp 6950 89
* 1 6947
+ 6952 517
= 132 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6951 6958
imp 6959 89
* 1907 5
s 6961
= 795 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 369
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
imp 6975 89
imp 6960 6976
imp 6977 89
imp 6978 89
imp 6945 6979
imp 6980 89
imp 6981 89
imp 794 6982
imp 6983 89
imp 6984 89
imp 779 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 1892
imp 6935 7000
imp 6868 7001
all 7002
all 7003
all 7004
all 7005
= 764 862
imp 7007 89
all 7008
imp 7009 89
= 764 878
imp 7011 89
all 7012
imp 7013 89
= 174 6812
imp 7015 89
all 7016
imp 7017 89
= 7 6812
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 7018 7023
imp 7024 89
v n31
* 7026 5
+ 877 7027
* 7026 1
+ 117 7029
= 7028 7030
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
+ 891 7027
+ 17 7029
= 7038 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7037 7047
imp 7048 89
imp 7049 89
imp 7025 7050
imp 7051 89
imp 861 7052
imp 846 7053
imp 830 7054
imp 815 7055
imp 1398 7056
all 7057
all 7058
all 7059
all 7060
all 7061
imp 7062 1442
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
imp 2790 7056
all 7083
all 7084
all 7085
all 7086
all 7087
imp 7088 2832
imp 7089 89
imp 7090 89
imp 794 7091
imp 7092 89
imp 7093 89
imp 779 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 2856 7056
all 7109
all 7110
all 7111
all 7112
all 7113
imp 7114 2897
imp 7115 89
imp 7116 89
imp 794 7117
imp 7118 89
imp 7119 89
imp 779 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 1892
imp 7108 7135
imp 7082 7136
all 7137
all 7138
all 7139
all 7140
all 7141
imp 7014 7142
spec 2927 1394 2936
spec 7143 17 7144
mp 7010 7145 2936
spec 7006 695 7146
spec 6800 132 7147
spec 6594 117 7148
spec 6388 5 7149
spec 6183 1 7150
mp 6025 7151 2936
= 795 6120
imp 7153 89
all 7154
imp 7155 89
+ 6125 369
= 17 7157
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 7156 7162
imp 7163 89
imp 7164 89
imp 6118 7165
imp 7166 89
imp 7167 89
imp 6101 7168
imp 7169 89
imp 7170 89
imp 794 7171
imp 7172 89
imp 7173 89
imp 779 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
= 117 369
= 132 517
imp 7190 89
imp 7189 7191
= 1423 862
imp 7193 89
all 7194
imp 7195 89
* 1394 369
+ 7197 517
= 7198 1422
imp 7199 89
imp 7196 7200
imp 7201 89
* 1394 117
+ 7203 132
= 7204 1422
imp 7205 89
imp 2856 7206
imp 7207 89
= 918 878
imp 7209 89
all 7210
imp 7211 89
* 862 132
+ 7213 369
= 7214 919
imp 7215 89
imp 7212 7216
imp 7217 89
* 862 517
+ 7219 1
= 7220 919
imp 7221 89
imp 2726 7222
imp 7223 89
= 369 1
imp 7225 89
imp 7190 7226
imp 7227 89
imp 7224 7228
imp 7218 7229
= 1423 1001
imp 7231 89
all 7232
imp 7233 89
* 878 369
+ 7235 517
= 7236 1406
imp 7237 89
imp 7234 7238
imp 7239 89
+ 879 1
= 7241 1406
imp 7242 89
imp 1009 7243
imp 7244 89
= 369 5
imp 7246 5287
imp 7247 89
imp 7245 7248
imp 7240 7249
all 7250
= 670 1013
imp 7252 89
all 7253
imp 7254 89
* 1001 517
+ 7256 17
= 7257 2863
imp 7258 89
imp 7255 7259
imp 7260 89
+ 2730 1
= 7262 2863
imp 7263 89
imp 2979 7264
imp 7265 89
= 517 5
imp 7267 1318
imp 7268 89
imp 7266 7269
imp 7261 7270
all 7271
all 7272
= 670 2983
imp 7274 89
all 7275
imp 7276 89
* 1013 117
+ 7278 17
= 7279 3851
imp 7280 89
imp 7277 7281
imp 7282 89
+ 1014 1
= 7284 3851
imp 7285 89
imp 3127 7286
imp 7287 89
imp 7288 1320
imp 7283 7289
all 7290
all 7291
all 7292
= 1302 1907
imp 7294 89
imp 1300 7295
imp 7296 89
= 1311 1907
imp 7298 89
imp 1310 7299
imp 7300 89
imp 7301 1320
imp 7297 7302
all 7303
all 7304
all 7305
all 7306
spec 1327 1422 2936
spec 7307 1394 7308
spec 7293 117 7309
spec 7273 132 7310
spec 7251 369 7311
spec 7230 517 7312
= 567 862
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 2856 7318
mp 2856 2936 2936
intro 7320
intro 7321
mp 7319 2936 7322
intro 7323
dne 7324
mp 2856 2936 7325
= 1 919
refl 1422
law 7328
subst 7327 1422 7204 2936 7329
mp 7205 7326 7330
intro 7331
mp 7208 7313 7332
= 918 862
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7196 7338
mp 7196 2936 2936
intro 7340
intro 7341
mp 7339 2936 7342
intro 7343
dne 7344
mp 7196 2936 7345
subst 7327 1422 7198 2936 7329
mp 7199 7346 7347
intro 7348
mp 7202 7333 7349
mp 7189 2936 2936
intro 7351
intro 7352
mp 7192 7350 7353
intro 7354
dne 7355
refl 117
law 7357
subst 2461 117 369 7356 7358
= 795 6105
imp 7360 89
all 7361
imp 7362 89
+ 6110 369
= 132 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7363 7369
imp 7370 89
= 6236 6120
imp 7372 89
all 7373
imp 7374 89
+ 6125 1125
= 17 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7375 7381
imp 7382 89
imp 7383 89
imp 7371 7384
imp 7385 89
imp 7386 89
imp 6101 7387
imp 7388 89
imp 7389 89
imp 794 7390
imp 7391 89
imp 7392 89
imp 779 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
mp 7190 2936 2936
intro 7408
intro 7409
mp 7192 7350 7410
intro 7411
dne 7412
refl 132
law 7414
subst 2271 132 517 7413 7415
imp 5035 5640
all 7417
all 7418
all 7419
all 7420
all 7421
= 6441 5321
imp 7423 89
all 7424
imp 7425 89
+ 5326 1560
= 132 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
= 6236 5336
imp 7435 89
all 7436
imp 7437 89
+ 5341 1125
= 17 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7438 7444
imp 7445 89
imp 7446 89
imp 7434 7447
imp 7448 89
imp 7449 89
imp 7422 7450
imp 7451 89
imp 7452 89
imp 794 7453
imp 7454 89
imp 7455 89
imp 779 7456
imp 7457 89
imp 7458 89
all 7459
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
+ 695 17
+ 728 117
= 1 7472
refl 7471
law 7474
subst 7473 7471 728 2936 7475
subst 7470 728 7471 7476 2936
subst 7407 517 132 7416 7477
subst 7188 369 117 7359 7478
mp 5960 7152 7479
mp 5593 7480 2936
mp 1892 5893 7481
mp 5798 2936 7482
intro 7483
gen 7484
mp 5595 2936 7485
intro 7486
dne 7487
mp 5750 2936 7488
intro 7489
gen 7490
mp 5598 5686 7491
intro 7492
dne 7493
mp 5373 5525 7494
mp 89 2936 7495
intro 7496
gen 7497
mp 5246 5313 7498
intro 7499
dne 7500
intro 7501
dne 7502
mp 5237 2936 7503
intro 7504
= 5251 517
imp 7506 89
all 7507
= 5266 919
imp 7509 89
all 7510
imp 7511 89
imp 5295 5274
imp 7512 7513
= 4499 17
imp 7515 89
all 7516
imp 7517 89
= 4499 5
imp 7519 89
all 7520
imp 7521 89
imp 113 7522
imp 7518 7523
all 7524
spec 130 517 2936
spec 7525 917 7526
spec 7514 369 7527
spec 107 517 2936
mp 5255 7528 7529
mp 5242 7530 2936
= 695 1
imp 7532 89
imp 5435 7533
spec 194 524 2936
spec 7534 517 7535
mp 5429 7536 2936
= 695 5266
+ 695 0
= 1 7539
add0 524
law 7541
refl 5458
law 7543
subst 7540 5458 524 7542 7544
subst 7538 0 1 5457 7545
subst 7532 5251 517 2936 7546
mp 5446 7537 7547
intro 7548
mp 196 7549 5470
intro 7550
mp 3375 5406 7551
mp 225 5403 7552
= 1423 1560
imp 7554 89
all 7555
imp 7556 89
= 7 1422
imp 7558 89
all 7559
imp 7560 89
= 174 919
imp 7562 89
all 7563
imp 7564 89
imp 5295 191
imp 7565 7566
spec 5499 917 5500
spec 7567 1125 7568
= 8 524
imp 7570 89
all 7571
imp 7572 89
spec 179 517 5503
= 5512 517
spec 7571 524 2936
+ 5 695
= 7577 1
+ 695 5
= 1 7579
+ 1 695
= 5266 7581
spec 15 524 2936
spec 7582 1 7583
refl 5251
law 7585
subst 7580 5251 5512 7584 7586
subst 7578 5251 517 2936 7587
mp 7575 7576 7588
intro 7589
mp 7573 7574 7590
mp 7561 7569 7591
mp 7557 7592 2936
mp 1802 7553 7593
+ 2983 1560
= 795 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 5567
all 7600
all 7601
all 7602
all 7603
all 7604
+ 1394 524
s 7606
* 7607 117
s 7608
= 6236 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 1125
= 132 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
* 7607 5
s 7623
= 6036 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 1113
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
imp 7637 89
imp 7622 7638
imp 7639 89
imp 7640 89
imp 7605 7641
imp 7642 89
imp 7643 89
imp 794 7644
imp 7645 89
imp 7646 89
imp 779 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 6029 5567
all 7662
all 7663
all 7664
all 7665
all 7666
= 6236 6038
imp 7668 89
all 7669
imp 7670 89
+ 6043 1125
= 132 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
= 6036 6053
imp 7680 89
all 7681
imp 7682 89
+ 6058 1113
= 17 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7683 7689
imp 7690 89
imp 7691 89
imp 7679 7692
imp 7693 89
imp 7694 89
imp 7667 7695
imp 7696 89
imp 7697 89
imp 794 7698
imp 7699 89
imp 7700 89
imp 779 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 6187 5640
all 7716
all 7717
all 7718
all 7719
all 7720
= 6441 6239
imp 7722 89
all 7723
imp 7724 89
+ 6244 1560
= 132 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7725 7731
imp 7732 89
= 6236 6254
imp 7734 89
all 7735
imp 7736 89
+ 6259 1125
= 17 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 89
imp 7733 7746
imp 7747 89
imp 7748 89
imp 7721 7749
imp 7750 89
imp 7751 89
imp 794 7752
imp 7753 89
imp 7754 89
imp 779 7755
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
+ 3131 796
= 795 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 5640
all 7775
all 7776
all 7777
all 7778
all 7779
+ 862 695
s 7781
* 7782 117
s 7783
= 6441 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 1560
= 132 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
* 7782 5
s 7798
= 6236 7799
imp 7800 89
all 7801
imp 7802 89
* 1 7799
+ 7804 1125
= 17 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
imp 7812 89
imp 7797 7813
imp 7814 89
imp 7815 89
imp 7780 7816
imp 7817 89
imp 7818 89
imp 794 7819
imp 7820 89
imp 7821 89
imp 779 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 6181
imp 7769 7837
imp 6392 6229
all 7839
all 7840
all 7841
all 7842
all 7843
+ 5971 1
= 7845 6444
imp 7846 89
all 7847
imp 7848 89
+ 6449 796
= 132 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7849 7855
imp 7856 89
= 6441 6459
imp 7858 89
all 7859
imp 7860 89
+ 6464 1560
= 17 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7869 89
imp 7857 7870
imp 7871 89
imp 7872 89
imp 7844 7873
imp 7874 89
imp 7875 89
imp 794 7876
imp 7877 89
imp 7878 89
imp 779 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
+ 4277 1394
= 795 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 6229
all 7899
all 7900
all 7901
all 7902
all 7903
+ 878 728
s 7905
* 7906 117
s 7907
= 7845 7908
imp 7909 89
all 7910
imp 7911 89
* 1 7908
+ 7913 796
= 132 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7912 7919
imp 7920 89
* 7906 5
s 7922
= 6441 7923
imp 7924 89
all 7925
imp 7926 89
* 1 7923
+ 7928 1560
= 17 7929
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 7927 7934
imp 7935 89
imp 7936 89
imp 7921 7937
imp 7938 89
imp 7939 89
imp 7904 7940
imp 7941 89
imp 7942 89
imp 794 7943
imp 7944 89
imp 7945 89
imp 779 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 6385
imp 7893 7961
all 7962
imp 6598 6434
all 7964
all 7965
all 7966
all 7967
all 7968
+ 1485 1
= 7970 6649
imp 7971 89
all 7972
imp 7973 89
+ 6654 1394
= 132 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 7974 7980
imp 7981 89
imp 7982 6678
imp 7983 89
imp 7984 89
imp 7969 7985
imp 7986 89
imp 7987 89
imp 794 7988
imp 7989 89
imp 7990 89
imp 779 7991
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
imp 8002 89
all 8003
imp 8004 89
+ 4896 862
= 795 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 6434
all 8011
all 8012
all 8013
all 8014
all 8015
+ 1001 1113
s 8017
* 8018 117
s 8019
= 7970 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 1394
= 132 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
* 8018 5
s 8034
= 1423 8035
imp 8036 89
all 8037
imp 8038 89
* 1 8035
+ 8040 524
= 17 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 8039 8046
imp 8047 89
imp 8048 89
imp 8033 8049
imp 8050 89
imp 8051 89
imp 8016 8052
imp 8053 89
imp 8054 89
imp 794 8055
imp 8056 89
imp 8057 89
imp 779 8058
imp 8059 89
imp 8060 89
all 8061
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
imp 8072 6590
imp 8005 8073
all 8074
all 8075
= 795 5062
imp 8077 89
all 8078
imp 8079 89
imp 8080 6640
all 8081
all 8082
all 8083
all 8084
all 8085
s 1013
* 8087 117
s 8088
= 1405 8089
imp 8090 89
all 8091
imp 8092 89
* 1 8089
+ 8094 695
= 132 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8093 8100
imp 8101 89
* 8087 5
s 8103
= 1423 8104
imp 8105 89
all 8106
imp 8107 89
* 1 8104
+ 8109 524
= 17 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8108 8115
imp 8116 89
imp 8117 89
imp 8102 8118
imp 8119 89
imp 8120 89
imp 8086 8121
imp 8122 89
imp 8123 89
imp 794 8124
imp 8125 89
imp 8126 89
imp 779 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
+ 5062 878
= 795 8142
imp 8143 89
all 8144
imp 8145 89
imp 8146 6640
all 8147
all 8148
all 8149
all 8150
all 8151
+ 1013 1125
s 8153
* 8154 117
s 8155
= 1405 8156
imp 8157 89
all 8158
imp 8159 89
* 1 8156
+ 8161 695
= 132 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8160 8167
imp 8168 89
* 8154 5
s 8170
= 1423 8171
imp 8172 89
all 8173
imp 8174 89
* 1 8171
+ 8176 524
= 17 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8175 8182
imp 8183 89
imp 8184 89
imp 8169 8185
imp 8186 89
imp 8187 89
imp 8152 8188
imp 8189 89
imp 8190 89
imp 794 8191
imp 8192 89
imp 8193 89
imp 779 8194
imp 8195 89
imp 8196 89
all 8197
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
imp 8208 6795
imp 8141 8209
all 8210
all 8211
all 8212
spec 7006 728 7146
spec 8213 517 8214
spec 8076 369 8215
spec 7963 5 8216
spec 7838 1 8217
mp 7715 8218 2936
= 795 7799
imp 8220 89
all 8221
imp 8222 89
+ 7804 369
= 17 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8223 8229
imp 8230 89
imp 8231 89
imp 7797 8232
imp 8233 89
imp 8234 89
imp 7780 8235
imp 8236 89
imp 8237 89
imp 794 8238
imp 8239 89
imp 8240 89
imp 779 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
= 517 132
imp 8256 89
imp 2699 8257
= 1405 878
imp 8259 89
all 8260
imp 8261 89
+ 7219 524
= 8263 919
imp 8264 89
imp 8262 8265
imp 8266 89
+ 7213 1
= 8268 919
imp 8269 89
imp 2726 8270
imp 8271 89
imp 8256 5413
imp 8273 89
imp 8272 8274
imp 8267 8275
= 5431 1001
imp 8277 89
all 8278
imp 8279 89
* 878 524
+ 8281 695
= 8282 1406
imp 8283 89
imp 8280 8284
imp 8285 89
= 524 5
imp 8287 7533
imp 8288 89
imp 7245 8289
imp 8286 8290
all 8291
* 1001 695
+ 8293 17
= 8294 2863
imp 8295 89
imp 7255 8296
imp 8297 89
= 695 5
imp 8299 1318
imp 8300 89
imp 7266 8301
imp 8298 8302
all 8303
all 8304
spec 7293 369 7309
spec 8305 517 8306
spec 8292 117 8307
spec 8276 132 8308
mp 7202 8309 7349
mp 7208 8310 7332
mp 2699 2936 2936
intro 8312
intro 8313
mp 8258 8311 8314
intro 8315
dne 8316
subst 5306 369 117 8317 5308
= 795 7784
imp 8319 89
all 8320
imp 8321 89
+ 7789 369
= 132 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8322 8328
imp 8329 89
= 5431 7799
imp 8331 89
all 8332
imp 8333 89
+ 7804 728
= 17 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8334 8340
imp 8341 89
imp 8342 89
imp 8330 8343
imp 8344 89
imp 8345 89
imp 7780 8346
imp 8347 89
imp 8348 89
imp 794 8349
imp 8350 89
imp 8351 89
imp 779 8352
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
imp 8363 89
all 8364
imp 8365 89
mp 8256 2936 2936
intro 8367
intro 8368
mp 8258 8311 8369
intro 8370
dne 8371
subst 2305 517 132 8372 5448
= 6036 5321
imp 8374 89
all 8375
imp 8376 89
+ 5326 1113
= 132 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8377 8383
imp 8384 89
= 5431 5336
imp 8386 89
all 8387
imp 8388 89
+ 5341 728
= 17 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8389 8395
imp 8396 89
imp 8397 89
imp 8385 8398
imp 8399 89
imp 8400 89
imp 7422 8401
imp 8402 89
imp 8403 89
imp 794 8404
imp 8405 89
imp 8406 89
imp 779 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
+ 728 17
+ 1113 117
= 1 8423
refl 8422
law 8425
subst 8424 8422 695 2936 8426
subst 8421 695 8422 8427 2936
subst 8366 132 517 8373 8428
subst 8255 117 369 8318 8429
mp 7661 8219 8430
mp 5593 8431 2936
mp 1892 5893 8432
mp 5798 2936 8433
intro 8434
gen 8435
mp 5595 2936 8436
intro 8437
dne 8438
mp 5750 2936 8439
intro 8440
gen 8441
mp 5598 5686 8442
intro 8443
dne 8444
mp 5373 7594 8445
mp 89 2936 8446
intro 8447
gen 8448
mp 7508 7531 8449
intro 8450
dne 8451
intro 8452
dne 8453
mp 5237 2936 8454
intro 8455
mp 5243 7505 8456
intro 8457
dne 8458
mp 5237 2936 8459
intro 8460
mp 5237 2936 2936
intro 8462
mp 5238 8461 8463
intro 8464
dne 8465
intro 8466
mp 5001 2936 2936
intro 8468
intro 8469
mp 5003 2936 8470
intro 8471
dne 8472
mp 5001 8467 8473
intro 8474
mp 1805 2936 2936
intro 8476
intro 8477
mp 5003 2936 8478
intro 8479
dne 8480
mp 1805 8475 8481
intro 8482
mp 5004 2936 2936
intro 8484
intro 8485
mp 5006 2936 8486
intro 8487
dne 8488
mp 5004 8483 8489
intro 8490
mp 5000 2936 2936
intro 8492
intro 8493
mp 5006 2936 8494
intro 8495
dne 8496
mp 5000 8491 8497
intro 8498
mp 5007 8499 2936
mp 5237 2936 8500
intro 8501
gen 8502
mp 5009 2936 8503
intro 8504
dne 8505
mp 5236 2936 8506
intro 8507
gen 8508
mp 5012 5235 8509
intro 8510
dne 8511
intro 8512
mp 3190 2936 2936
intro 8514
intro 8515
mp 3192 2936 8516
intro 8517
dne 8518
mp 3190 8513 8519
intro 8520
mp 1124 2936 2936
intro 8522
intro 8523
mp 3192 2936 8524
intro 8525
dne 8526
mp 1124 8521 8527
intro 8528
mp 3193 2936 2936
intro 8530
intro 8531
mp 4243 2936 8532
intro 8533
dne 8534
mp 3193 8529 8535
intro 8536
mp 4242 2936 2936
intro 8538
intro 8539
mp 4243 2936 8540
intro 8541
dne 8542
mp 4242 8537 8543
intro 8544
mp 4244 8545 2936
mp 2335 2936 8546
intro 8547
gen 8548
mp 4246 2936 8549
intro 8550
dne 8551
mp 4974 2936 8552
intro 8553
gen 8554
mp 4249 4973 8555
intro 8556
dne 8557
intro 8558
intro 8559
intro 8560
intro 8561
gen 8562
gen 8563
gen 8564
mp 4133 4833 8565
mp 137 4128 8566
subst 4112 173 2194 4116 8567
mp 4108 2936 8568
intro 8569
gen 8570
mp 3066 2936 8571
intro 8572
dne 8573
mp 4104 2936 8574
intro 8575
gen 8576
mp 3069 4100 8577
intro 8578
dne 8579
mp 2971 2936 8580
intro 8581
gen 8582
mp 2931 2967 8583
intro 8584
dne 8585
intro 8586
intro 8587
gen 8588
gen 8589
intro 8590
imp 1489 2759
all 8592
all 8593
all 8594
all 8595
all 8596
= 1405 1498
imp 8598 89
all 8599
imp 8600 89
+ 1503 695
= 132 8602
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
imp 8601 8607
imp 8608 89
= 1423 1513
imp 8610 89
all 8611
imp 8612 89
+ 1518 524
= 17 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8613 8619
imp 8620 89
imp 8621 89
imp 8609 8622
imp 8623 89
imp 8624 89
imp 8597 8625
imp 8626 89
imp 8627 89
imp 794 8628
imp 8629 89
imp 8630 89
imp 779 8631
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
imp 8642 89
all 8643
imp 8644 89
+ 1485 862
= 795 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 2759
all 8651
all 8652
all 8653
all 8654
all 8655
+ 1406 1113
s 8657
* 8658 117
s 8659
= 1405 8660
imp 8661 89
all 8662
imp 8663 89
* 1 8660
+ 8665 695
= 132 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8664 8671
imp 8672 89
* 8658 5
s 8674
= 1423 8675
imp 8676 89
all 8677
imp 8678 89
* 1 8675
+ 8680 524
= 17 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8679 8686
imp 8687 89
imp 8688 89
imp 8673 8689
imp 8690 89
imp 8691 89
imp 8656 8692
imp 8693 89
imp 8694 89
imp 794 8695
imp 8696 89
imp 8697 89
imp 779 8698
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
imp 8709 89
all 8710
imp 8711 89
imp 8712 2918
imp 8645 8713
all 8714
all 8715
all 8716
all 8717
imp 2924 8718
all 8719
imp 1112 910
all 8721
all 8722
all 8723
all 8724
all 8725
= 1405 766
imp 8727 89
all 8728
imp 8729 89
+ 771 695
= 132 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
= 1423 781
imp 8739 89
all 8740
imp 8741 89
+ 786 524
= 17 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8742 8748
imp 8749 89
imp 8750 89
imp 8738 8751
imp 8752 89
imp 8753 89
imp 8726 8754
imp 8755 89
imp 8756 89
imp 794 8757
imp 8758 89
imp 8759 89
imp 779 8760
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
+ 0 1394
= 795 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 910
all 8780
all 8781
all 8782
all 8783
all 8784
+ 0 728
s 8786
* 8787 117
s 8788
= 1405 8789
imp 8790 89
all 8791
imp 8792 89
* 1 8789
+ 8794 695
= 132 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8793 8800
imp 8801 89
* 8787 5
s 8803
= 1423 8804
imp 8805 89
all 8806
imp 8807 89
* 1 8804
+ 8809 524
= 17 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8808 8815
imp 8816 89
imp 8817 89
imp 8802 8818
imp 8819 89
imp 8820 89
imp 8785 8821
imp 8822 89
imp 8823 89
imp 794 8824
imp 8825 89
imp 8826 89
imp 779 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 2020 1892
imp 8841 8842
imp 8774 8843
all 8844
all 8845
all 8846
all 8847
ind 2924
= 117 51
imp 1201 89
imp 8850 8851
imp 1112 2759
all 8853
all 8854
all 8855
all 8856
all 8857
= 5431 766
imp 8859 89
all 8860
imp 8861 89
+ 771 728
= 132 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
imp 8870 1866
imp 8871 89
imp 8872 89
imp 8858 8873
imp 8874 89
imp 8875 89
imp 794 8876
imp 8877 89
imp 8878 89
imp 779 8879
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
= 132 51
imp 8894 197
imp 8895 89
imp 8893 8896
imp 1112 1043
all 8898
all 8899
all 8900
all 8901
all 8902
imp 8903 1869
imp 8904 89
imp 8905 89
imp 794 8906
imp 8907 89
imp 8908 89
imp 779 8909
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
imp 8923 1892
all 8924
spec 1895 369 2936
spec 8925 117 8926
spec 8897 17 8927
mp 8774 8928 2936
mp 8850 2936 2936
intro 8930
intro 8931
mp 8852 8929 8932
intro 8933
dne 8934
imp 1222 89
imp 2365 8936
= 1423 2865
imp 8938 89
all 8939
imp 8940 89
+ 2870 524
= 132 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8941 8947
imp 8948 89
= 918 2880
imp 8950 89
all 8951
imp 8952 89
+ 2885 517
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8953 8959
imp 8960 89
imp 8961 89
imp 8949 8962
imp 8963 89
imp 8964 89
imp 2862 8965
imp 8966 89
imp 8967 89
imp 794 8968
imp 8969 89
imp 8970 89
imp 779 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
= 5431 2865
imp 8986 89
all 8987
imp 8988 89
+ 2870 728
= 132 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8989 8995
imp 8996 89
imp 8997 2894
imp 8998 89
imp 8999 89
imp 2862 9000
imp 9001 89
imp 9002 89
imp 794 9003
imp 9004 89
imp 9005 89
imp 779 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 2382 192
imp 9021 89
imp 9020 9022
imp 8985 9023
imp 3844 1043
all 9025
all 9026
all 9027
all 9028
all 9029
= 1405 3853
imp 9031 89
all 9032
imp 9033 89
+ 3858 695
= 132 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
= 1423 3868
imp 9043 89
all 9044
imp 9045 89
+ 3873 524
= 17 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9046 9052
imp 9053 89
imp 9054 89
imp 9042 9055
imp 9056 89
imp 9057 89
imp 9030 9058
imp 9059 89
imp 9060 89
imp 794 9061
imp 9062 89
imp 9063 89
imp 779 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9030 3885
imp 9079 89
imp 9080 89
imp 794 9081
imp 9082 89
imp 9083 89
imp 779 9084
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
imp 9095 89
all 9096
imp 9097 89
imp 9098 1320
imp 9078 9099
all 9100
imp 6939 3013
all 9102
all 9103
all 9104
all 9105
all 9106
= 5431 6947
imp 9108 89
all 9109
imp 9110 89
+ 6952 728
= 132 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9111 9117
imp 9118 89
= 1423 6962
imp 9120 89
all 9121
imp 9122 89
+ 6967 524
= 17 9124
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 9123 9129
imp 9130 89
imp 9131 89
imp 9119 9132
imp 9133 89
imp 9134 89
imp 9107 9135
imp 9136 89
imp 9137 89
imp 794 9138
imp 9139 89
imp 9140 89
imp 779 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9107 6979
imp 9156 89
imp 9157 89
imp 794 9158
imp 9159 89
imp 9160 89
imp 779 9161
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
= 132 5
imp 9176 1318
imp 9177 89
imp 9175 9178
imp 9155 9179
all 9180
all 9181
imp 5964 3161
all 9183
all 9184
all 9185
all 9186
all 9187
= 1405 5973
imp 9189 89
all 9190
imp 9191 89
+ 5978 695
= 132 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9192 9198
imp 9199 89
= 1423 5988
imp 9201 89
all 9202
imp 9203 89
+ 5993 524
= 17 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 9204 9210
imp 9211 89
imp 9212 89
imp 9200 9213
imp 9214 89
imp 9215 89
imp 9188 9216
imp 9217 89
imp 9218 89
imp 794 9219
imp 9220 89
imp 9221 89
imp 779 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
= 918 5973
imp 9237 89
all 9238
imp 9239 89
+ 5978 517
= 132 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 9240 9246
imp 9247 89
= 795 5988
imp 9249 89
all 9250
imp 9251 89
+ 5993 369
= 17 9253
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 9252 9258
imp 9259 89
imp 9260 89
imp 9248 9261
imp 9262 89
imp 9263 89
imp 9188 9264
imp 9265 89
imp 9266 89
imp 794 9267
imp 9268 89
imp 9269 89
imp 779 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 1320
imp 9236 9285
all 9286
all 9287
all 9288
imp 1398 4307
all 9290
all 9291
all 9292
all 9293
all 9294
imp 9295 1442
imp 9296 89
imp 9297 89
imp 794 9298
imp 9299 89
imp 9300 89
imp 779 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9295 2000
imp 9316 89
imp 9317 89
imp 794 9318
imp 9319 89
imp 9320 89
imp 779 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 1320
imp 9315 9336
all 9337
all 9338
all 9339
all 9340
spec 2667 369 2936
spec 9341 132 9342
spec 9289 5 9343
spec 9182 1 9344
spec 9101 117 9345
spec 9024 17 9346
mp 2020 9347 2936
imp 5035 2759
all 9349
all 9350
all 9351
all 9352
all 9353
= 5431 5321
imp 9355 89
all 9356
imp 9357 89
+ 5326 728
= 132 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9358 9364
imp 9365 89
= 1405 5336
imp 9367 89
all 9368
imp 9369 89
+ 5341 695
= 17 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9370 9376
imp 9377 89
imp 9378 89
imp 9366 9379
imp 9380 89
imp 9381 89
imp 9354 9382
imp 9383 89
imp 9384 89
imp 794 9385
imp 9386 89
imp 9387 89
imp 779 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
+ 0 132
spec 3 132 2936
subst 9402 9403 132 9404 2936
mp 1462 9348 9405
mp 2365 2936 2936
intro 9407
intro 9408
mp 8937 9406 9409
intro 9410
dne 9411
subst 1317 117 51 8935 9412
mp 1890 2936 9413
mp 1201 2936 2936
intro 9415
intro 9416
mp 8852 8929 9417
intro 9418
dne 9419
mp 1222 2936 2936
intro 9421
intro 9422
mp 8937 9406 9423
intro 9424
dne 9425
subst 109 17 0 9420 9426
mp 196 9414 9427
intro 9428
intro 9429
intro 9430
intro 9431
gen 9432
gen 9433
gen 9434
gen 9435
mp 8848 8849 9436
imp 3844 3013
all 9438
all 9439
all 9440
all 9441
all 9442
imp 9443 3885
imp 9444 89
imp 9445 89
imp 794 9446
imp 9447 89
imp 9448 89
imp 779 9449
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
= 918 728
imp 9464 89
all 9465
imp 9466 89
= 795 728
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9467 9472
imp 9473 89
+ 2034 3811
+ 524 3813
= 9475 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
+ 2045 3811
+ 517 3813
= 9484 9485
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 9483 9493
imp 9494 89
imp 9495 89
imp 9474 9496
imp 9497 89
imp 9498 89
imp 9463 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
= 795 6237
imp 9507 89
all 9508
imp 9509 89
imp 9510 1043
all 9511
all 9512
all 9513
all 9514
all 9515
s 2863
* 9517 117
s 9518
= 5431 9519
imp 9520 89
all 9521
imp 9522 89
* 1 9519
+ 9524 728
= 132 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9523 9530
imp 9531 89
* 9517 5
s 9533
= 795 9534
imp 9535 89
all 9536
imp 9537 89
* 1 9534
+ 9539 369
= 17 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9538 9545
imp 9546 89
imp 9547 89
imp 9532 9548
imp 9549 89
imp 9550 89
imp 9516 9551
imp 9552 89
imp 9553 89
imp 794 9554
imp 9555 89
imp 9556 89
imp 779 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 6939 3161
all 9572
all 9573
all 9574
all 9575
all 9576
imp 9577 6979
imp 9578 89
imp 9579 89
imp 794 9580
imp 9581 89
imp 9582 89
imp 779 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
= 1423 1113
imp 9598 89
all 9599
imp 9600 89
imp 4517 89
imp 9601 9602
imp 9603 89
+ 2034 1126
+ 695 1128
= 9605 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
+ 2045 1126
+ 132 1128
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
imp 9604 9626
imp 9627 89
imp 9628 89
imp 9597 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9571 9637
= 795 6442
imp 9639 89
all 9640
imp 9641 89
imp 9642 3013
all 9643
all 9644
all 9645
all 9646
all 9647
s 3851
* 9649 117
s 9650
= 918 9651
imp 9652 89
all 9653
imp 9654 89
* 1 9651
+ 9656 517
= 132 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
* 9649 5
s 9665
= 795 9666
imp 9667 89
all 9668
imp 9669 89
* 1 9666
+ 9671 369
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9670 9677
imp 9678 89
imp 9679 89
imp 9664 9680
imp 9681 89
imp 9682 89
imp 9648 9683
imp 9684 89
imp 9685 89
imp 794 9686
imp 9687 89
imp 9688 89
imp 779 9689
imp 9690 89
imp 9691 89
all 9692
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
imp 5964 4307
all 9704
all 9705
all 9706
all 9707
all 9708
imp 9709 9264
imp 9710 89
imp 9711 89
imp 794 9712
imp 9713 89
imp 9714 89
imp 779 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
= 670 1125
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 4533 9734
imp 9735 89
* 1560 5
+ 2034 9737
+ 369 5119
= 9738 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
+ 2045 9737
+ 132 5119
= 9747 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
imp 9746 9756
imp 9757 89
imp 9758 89
imp 9736 9759
imp 9760 89
imp 9761 89
imp 9729 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9703 9770
all 9771
imp 1911 3161
all 9773
all 9774
all 9775
all 9776
all 9777
imp 9778 1952
imp 9779 89
imp 9780 89
imp 794 9781
imp 9782 89
imp 9783 89
imp 779 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 1398 4926
all 9799
all 9800
all 9801
all 9802
all 9803
imp 9804 2000
imp 9805 89
imp 9806 89
imp 794 9807
imp 9808 89
imp 9809 89
imp 779 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
= 567 1560
imp 9825 89
all 9826
imp 9827 89
= 670 1560
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 9828 9833
imp 9834 89
+ 2034 1806
+ 369 1808
= 9836 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
+ 2045 1806
+ 132 1808
= 9845 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 9844 9854
imp 9855 89
imp 9856 89
imp 9835 9857
imp 9858 89
imp 9859 89
imp 9824 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9798 9868
all 9869
all 9870
spec 2073 517 2936
spec 9871 132 9872
spec 9772 117 9873
spec 9638 17 9874
mp 8645 9875 2936
imp 1221 89
imp 6178 9877
imp 9878 89
imp 8852 89
+ 1013 2983
= 795 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 4307
all 9886
all 9887
all 9888
all 9889
all 9890
+ 796 1394
s 9892
* 9893 117
s 9894
= 918 9895
imp 9896 89
all 9897
imp 9898 89
* 1 9895
+ 9900 517
= 132 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9899 9906
imp 9907 89
* 9893 5
s 9909
= 795 9910
imp 9911 89
all 9912
imp 9913 89
* 1 9910
+ 9915 369
= 17 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9914 9921
imp 9922 89
imp 9923 89
imp 9908 9924
imp 9925 89
imp 9926 89
imp 9891 9927
imp 9928 89
imp 9929 89
imp 794 9930
imp 9931 89
imp 9932 89
imp 779 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
= 1405 1125
imp 9948 89
all 9949
imp 9950 89
= 1423 1125
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9951 9956
imp 9957 89
+ 728 5119
= 9738 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
+ 695 5119
= 9747 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9966 9975
imp 9976 89
imp 9977 89
imp 9958 9978
imp 9979 89
imp 9980 89
imp 9947 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
+ 878 1001
s 9989
= 795 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 3013
all 9995
all 9996
all 9997
all 9998
all 9999
+ 1125 1560
s 10001
s 10002
* 10003 117
s 10004
= 6036 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 1113
= 132 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
* 10003 5
s 10019
= 5431 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 728
= 17 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
imp 10033 89
imp 10018 10034
imp 10035 89
imp 10036 89
imp 10000 10037
imp 10038 89
imp 10039 89
imp 794 10040
imp 10041 89
imp 10042 89
imp 779 10043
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
+ 1001 1013
s 10058
= 795 10059
imp 10060 89
all 10061
imp 10062 89
imp 10063 3161
all 10064
all 10065
all 10066
all 10067
all 10068
+ 1560 796
s 10070
s 10071
* 10072 117
s 10073
= 6236 10074
imp 10075 89
all 10076
imp 10077 89
* 1 10074
+ 10079 1125
= 132 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10078 10085
imp 10086 89
* 10072 5
s 10088
= 795 10089
imp 10090 89
all 10091
imp 10092 89
* 1 10089
+ 10094 369
= 17 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10093 10100
imp 10101 89
imp 10102 89
imp 10087 10103
imp 10104 89
imp 10105 89
imp 10069 10106
imp 10107 89
imp 10108 89
imp 794 10109
imp 10110 89
imp 10111 89
imp 779 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
+ 2983 3131
= 795 10127
imp 10128 89
all 10129
imp 10130 89
imp 10131 4926
all 10132
all 10133
all 10134
all 10135
all 10136
s 2786
* 10138 117
s 10139
= 918 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 517
= 132 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
* 10138 5
s 10154
= 795 10155
imp 10156 89
all 10157
imp 10158 89
* 1 10155
+ 10160 369
= 17 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10159 10166
imp 10167 89
imp 10168 89
imp 10153 10169
imp 10170 89
imp 10171 89
imp 10137 10172
imp 10173 89
imp 10174 89
imp 794 10175
imp 10176 89
imp 10177 89
imp 779 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
= 5431 1560
imp 10193 89
all 10194
imp 10195 89
imp 10196 9833
imp 10197 89
+ 1113 1808
= 9836 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 9854
imp 10207 89
imp 10208 89
imp 10198 10209
imp 10210 89
imp 10211 89
imp 10192 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10126 10220
s 9881
= 795 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 4307
all 10227
all 10228
all 10229
all 10230
all 10231
s 9893
* 10233 117
s 10234
= 918 10235
imp 10236 89
all 10237
imp 10238 89
* 1 10235
+ 10240 517
= 132 10241
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 10239 10246
imp 10247 89
* 10233 5
s 10249
= 795 10250
imp 10251 89
all 10252
imp 10253 89
* 1 10250
+ 10255 369
= 17 10256
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10254 10261
imp 10262 89
imp 10263 89
imp 10248 10264
imp 10265 89
imp 10266 89
imp 10232 10267
imp 10268 89
imp 10269 89
imp 794 10270
imp 10271 89
imp 10272 89
imp 779 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
+ 3131 4277
= 795 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 5092
all 10293
all 10294
all 10295
all 10296
all 10297
+ 862 878
s 10299
* 10300 117
s 10301
= 918 10302
imp 10303 89
all 10304
imp 10305 89
* 1 10302
+ 10307 517
= 132 10308
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
imp 10306 10313
imp 10314 89
* 10300 5
s 10316
= 795 10317
imp 10318 89
all 10319
imp 10320 89
* 1 10317
+ 10322 369
= 17 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10321 10328
imp 10329 89
imp 10330 89
imp 10315 10331
imp 10332 89
imp 10333 89
imp 10298 10334
imp 10335 89
imp 10336 89
imp 794 10337
imp 10338 89
imp 10339 89
imp 779 10340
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
= 567 796
imp 10355 89
all 10356
imp 10357 89
= 670 796
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10358 10363
imp 10364 89
+ 2034 1576
+ 369 1578
= 10366 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
+ 2045 1576
+ 132 1578
= 10375 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10374 10384
imp 10385 89
imp 10386 89
imp 10365 10387
imp 10388 89
imp 10389 89
imp 10354 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 10287 10398
all 10399
imp 1911 4926
all 10401
all 10402
all 10403
all 10404
all 10405
imp 10406 1952
imp 10407 89
imp 10408 89
imp 794 10409
imp 10410 89
imp 10411 89
imp 779 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 1398 5177
all 10427
all 10428
all 10429
all 10430
all 10431
imp 10432 2000
imp 10433 89
imp 10434 89
imp 794 10435
imp 10436 89
imp 10437 89
imp 779 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
= 567 1394
imp 10453 89
all 10454
imp 10455 89
= 670 1394
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10456 10461
imp 10462 89
* 862 5
+ 2034 10464
* 862 1
+ 369 10466
= 10465 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
+ 2045 10464
+ 132 10466
= 10475 10476
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
imp 10474 10484
imp 10485 89
imp 10486 89
imp 10463 10487
imp 10488 89
imp 10489 89
imp 10452 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10426 10498
all 10499
all 10500
+ 517 524
spec 2073 695 2936
spec 10501 10502 10503
spec 10400 369 10504
spec 10221 132 10505
imp 5035 3161
all 10507
all 10508
all 10509
all 10510
all 10511
= 6236 5321
imp 10513 89
all 10514
imp 10515 89
+ 5326 1125
= 132 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 10516 10522
imp 10523 89
= 6036 5336
imp 10525 89
all 10526
imp 10527 89
+ 5341 1113
= 17 10529
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 10528 10534
imp 10535 89
imp 10536 89
imp 10524 10537
imp 10538 89
imp 10539 89
imp 10512 10540
imp 10541 89
imp 10542 89
imp 794 10543
imp 10544 89
imp 10545 89
imp 779 10546
imp 10547 89
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
+ 917 524
s 10502
+ 1422 695
= 10563 1
+ 51 10502
+ 524 695
s 10566
= 1 10567
= 10567 1
+ 10502 51
+ 10566 51
= 10571 1
+ 51 524
+ 517 10573
+ 524 221
+ 51 5251
= 10575 10576
+ 695 8
+ 5 5266
= 10578 10579
all 10580
spec 34 517 2936
spec 10581 51 10582
spec 10577 524 10583
+ 524 51
+ 517 10585
+ 695 51
+ 524 10587
= 10588 5251
spec 7582 51 7583
refl 10586
law 10591
subst 10589 10585 10573 10590 10592
+ 10566 1
+ 524 5266
= 10594 10595
+ 7579 1
= 10597 10578
all 10598
spec 23 517 2936
spec 10599 524 10600
spec 10596 51 10601
subst 10572 10586 10574 10593 10602
subst 10572 10574 10565 10584 10603
= 1 10571
+ 10502 0
s 10606
+ 10566 0
s 10608
= 10609 198
add0 10502
law 10611
refl 10607
law 10613
subst 10610 10606 10502 10612 10614
addS 10502 0
law 10616
subst 10572 10607 10562 10615 10617
refl 10570
law 10619
subst 10605 10570 10562 10618 10620
subst 10569 10570 10565 10604 10621
refl 10562
law 10623
subst 10568 10562 10565 10622 10624
+ 51 517
+ 10626 524
+ 10573 1
= 10628 10576
spec 3474 517 3475
spec 10629 524 10630
= 10563 7581
= 1422 1
+ 517 51
spec 5513 51 5514
= 1 10585
= 10585 1
s 5460
s 5458
= 10639 198
refl 10638
law 10641
subst 10640 5460 517 5462 10642
addS 517 0
law 10644
subst 10637 10638 917 10643 10645
refl 10634
law 10647
subst 10636 10634 917 10646 10648
subst 10633 10634 10626 10635 10649
refl 10561
law 10651
subst 10632 917 10626 10650 10652
subst 10564 10627 10565 10631 10653
subst 10564 10565 10562 10625 10654
subst 10560 10561 10562 10655 2936
mp 10057 10506 10656
= 117 0
imp 10658 89
imp 8894 10659
imp 10660 89
= 369 51
= 132 0
imp 10663 89
imp 10662 10664
imp 10665 89
imp 6029 4307
all 10667
all 10668
all 10669
all 10670
all 10671
imp 10672 6070
imp 10673 89
imp 10674 89
imp 794 10675
imp 10676 89
imp 10677 89
imp 779 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
= 1405 9895
imp 10693 89
all 10694
imp 10695 89
+ 9900 695
= 132 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10696 10702
imp 10703 89
= 1423 9910
imp 10705 89
all 10706
imp 10707 89
+ 9915 524
= 17 10709
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 10708 10714
imp 10715 89
imp 10716 89
imp 10704 10717
imp 10718 89
imp 10719 89
imp 9891 10720
imp 10721 89
imp 10722 89
imp 794 10723
imp 10724 89
imp 10725 89
imp 779 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 9709 9216
imp 10741 89
imp 10742 89
imp 794 10743
imp 10744 89
imp 10745 89
imp 779 10746
imp 10747 89
imp 10748 89
all 10749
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
imp 6029 4926
all 10761
all 10762
all 10763
all 10764
all 10765
= 5431 6038
imp 10767 89
all 10768
imp 10769 89
+ 6043 728
= 132 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
= 1405 6053
imp 10779 89
all 10780
imp 10781 89
+ 6058 695
= 17 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10782 10788
imp 10789 89
imp 10790 89
imp 10778 10791
imp 10792 89
imp 10793 89
imp 10766 10794
imp 10795 89
imp 10796 89
imp 794 10797
imp 10798 89
imp 10799 89
imp 779 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
= 5431 10140
imp 10815 89
all 10816
imp 10817 89
+ 10145 728
= 132 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10818 10824
imp 10825 89
= 1405 10155
imp 10827 89
all 10828
imp 10829 89
+ 10160 695
= 17 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
imp 10838 89
imp 10826 10839
imp 10840 89
imp 10841 89
imp 10137 10842
imp 10843 89
imp 10844 89
imp 794 10845
imp 10846 89
imp 10847 89
imp 779 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 6187 4926
all 10863
all 10864
all 10865
all 10866
all 10867
= 795 6254
imp 10869 89
all 10870
imp 10871 89
+ 6259 369
= 17 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10872 10878
imp 10879 89
imp 10880 89
imp 6252 10881
imp 10882 89
imp 10883 89
imp 10868 10884
imp 10885 89
imp 10886 89
imp 794 10887
imp 10888 89
imp 10889 89
imp 779 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
= 517 51
imp 10905 197
imp 10906 89
imp 10904 10907
imp 10862 10908
imp 10814 10909
imp 6187 5092
all 10911
all 10912
all 10913
all 10914
all 10915
= 6036 6239
imp 10917 89
all 10918
imp 10919 89
+ 6244 1113
= 132 10921
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 10920 10926
imp 10927 89
= 5431 6254
imp 10929 89
all 10930
imp 10931 89
+ 6259 728
= 17 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10940 89
imp 10928 10941
imp 10942 89
imp 10943 89
imp 10916 10944
imp 10945 89
imp 10946 89
imp 794 10947
imp 10948 89
imp 10949 89
imp 779 10950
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
imp 10961 89
all 10962
imp 10963 89
= 6036 10302
imp 10965 89
all 10966
imp 10967 89
+ 10307 1113
= 132 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
= 5431 10317
imp 10977 89
all 10978
imp 10979 89
+ 10322 728
= 17 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10980 10986
imp 10987 89
imp 10988 89
imp 10976 10989
imp 10990 89
imp 10991 89
imp 10298 10992
imp 10993 89
imp 10994 89
imp 794 10995
imp 10996 89
imp 10997 89
imp 779 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 6392 5092
all 11013
all 11014
all 11015
all 11016
all 11017
= 918 6444
imp 11019 89
all 11020
imp 11021 89
+ 6449 517
= 132 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11022 11028
imp 11029 89
= 795 6459
imp 11031 89
all 11032
imp 11033 89
+ 6464 369
= 17 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11034 11040
imp 11041 89
imp 11042 89
imp 11030 11043
imp 11044 89
imp 11045 89
imp 11018 11046
imp 11047 89
imp 11048 89
imp 794 11049
imp 11050 89
imp 11051 89
imp 779 11052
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
imp 11066 1892
imp 11012 11067
imp 10964 11068
all 11069
imp 6392 5177
all 11071
all 11072
all 11073
all 11074
all 11075
= 6236 6444
imp 11077 89
all 11078
imp 11079 89
+ 6449 1125
= 132 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11080 11086
imp 11087 89
imp 11088 6473
imp 11089 89
imp 11090 89
imp 11076 11091
imp 11092 89
imp 11093 89
imp 794 11094
imp 11095 89
imp 11096 89
imp 779 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
+ 4277 4896
= 795 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 5177
all 11117
all 11118
all 11119
all 11120
all 11121
* 9990 117
s 11123
= 6236 11124
imp 11125 89
all 11126
imp 11127 89
* 1 11124
+ 11129 1125
= 132 11130
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11128 11135
imp 11136 89
* 9990 5
s 11138
= 1423 11139
imp 11140 89
all 11141
imp 11142 89
* 1 11139
+ 11144 524
= 17 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 11143 11150
imp 11151 89
imp 11152 89
imp 11137 11153
imp 11154 89
imp 11155 89
imp 11122 11156
imp 11157 89
imp 11158 89
imp 794 11159
imp 11160 89
imp 11161 89
imp 779 11162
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
imp 11173 89
all 11174
imp 11175 89
imp 6598 5177
all 11177
all 11178
all 11179
all 11180
all 11181
= 918 6649
imp 11183 89
all 11184
imp 11185 89
+ 6654 517
= 132 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11186 11192
imp 11193 89
= 795 6664
imp 11195 89
all 11196
imp 11197 89
+ 6669 369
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
imp 11182 11210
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
imp 11230 1892
imp 11176 11231
imp 11111 11232
all 11233
all 11234
imp 6598 5567
all 11236
all 11237
all 11238
all 11239
all 11240
imp 11241 6681
imp 11242 89
imp 11243 89
imp 794 11244
imp 11245 89
imp 11246 89
imp 779 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
+ 4896 5062
= 795 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 5567
all 11267
all 11268
all 11269
all 11270
all 11271
* 10059 117
s 11273
= 1405 11274
imp 11275 89
all 11276
imp 11277 89
* 1 11274
+ 11279 695
= 132 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11278 11285
imp 11286 89
* 10059 5
s 11288
= 1423 11289
imp 11290 89
all 11291
imp 11292 89
* 1 11289
+ 11294 524
= 17 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11293 11300
imp 11301 89
imp 11302 89
imp 11287 11303
imp 11304 89
imp 11305 89
imp 11272 11306
imp 11307 89
imp 11308 89
imp 794 11309
imp 11310 89
imp 11311 89
imp 779 11312
imp 11313 89
imp 11314 89
all 11315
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
imp 8080 5567
all 11327
all 11328
all 11329
all 11330
all 11331
= 918 8089
imp 11333 89
all 11334
imp 11335 89
+ 8094 517
= 132 11337
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 11336 11342
imp 11343 89
= 795 8104
imp 11345 89
all 11346
imp 11347 89
+ 8109 369
= 17 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 89
imp 11344 11357
imp 11358 89
imp 11359 89
imp 11332 11360
imp 11361 89
imp 11362 89
imp 794 11363
imp 11364 89
imp 11365 89
imp 779 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 1892
imp 11326 11381
imp 11261 11382
all 11383
all 11384
all 11385
spec 11386 117 2936
spec 11235 17 11387
spec 11070 369 11388
spec 10910 132 11389
mp 10760 11390 2936
imp 10826 10169
imp 11392 89
imp 11393 89
imp 10137 11394
imp 11395 89
imp 11396 89
imp 794 11397
imp 11398 89
imp 11399 89
imp 779 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
all 11412
imp 11413 89
+ 877 9737
= 11415 9959
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
+ 891 9737
= 11423 9967
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11422 11431
imp 11432 89
imp 9828 89
imp 1564 11434
imp 11435 89
imp 1798 89
imp 9832 11437
imp 11438 89
* 875 369
+ 2617 11440
+ 11441 1806
= 11442 10199
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
+ 517 874
+ 11450 1806
= 11451 1818
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 11449 11459
imp 11460 89
* 875 117
+ 890 11462
+ 11463 1806
= 11464 10199
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
+ 132 2032
+ 11472 1806
= 11473 1818
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11471 11481
imp 11482 89
imp 1316 89
imp 2700 11484
imp 11485 89
imp 11483 11486
imp 11461 11487
imp 11439 11488
imp 11436 11489
= 918 796
imp 11491 89
all 11492
imp 11493 89
imp 800 89
imp 11494 11495
imp 11496 89
+ 2605 1576
= 11498 1579
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
+ 2618 1576
= 11506 1588
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11505 11514
imp 11515 89
imp 1598 2703
imp 11516 11517
imp 10365 11518
imp 11497 11519
all 11520
= 1423 1394
imp 11522 89
all 11523
imp 11524 89
= 918 1394
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11525 11530
imp 11531 89
imp 1398 10461
imp 11533 89
* 763 695
* 875 524
+ 11535 11536
+ 11537 10464
+ 117 10466
= 11538 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
+ 695 2603
+ 11547 10464
+ 17 10466
= 11548 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11546 11557
imp 11558 89
+ 2617 876
+ 11560 10464
= 11561 11539
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
+ 517 890
+ 11569 10464
= 11570 11549
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11568 11578
imp 11579 89
= 369 17
imp 11581 89
imp 8256 11582
imp 11583 89
imp 11580 11584
imp 11559 11585
imp 11534 11586
imp 11532 11587
all 11588
all 11589
= 1405 862
imp 11591 89
all 11592
imp 11593 89
imp 7196 89
imp 11594 11595
imp 11596 89
= 670 862
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
imp 7317 11602
imp 11603 89
* 763 728
* 875 695
+ 11605 11606
+ 11607 879
= 11608 882
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
+ 728 11535
+ 11616 879
= 11617 893
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 11624 89
imp 11615 11625
imp 11626 89
= 524 117
= 517 17
imp 11629 89
imp 11628 11630
imp 11631 89
imp 903 11632
imp 11627 11633
imp 11604 11634
imp 11597 11635
all 11636
all 11637
all 11638
= 5431 878
imp 11640 89
all 11641
imp 11642 89
imp 3844 89
imp 11643 11644
imp 11645 89
= 567 878
imp 11647 89
all 11648
imp 11649 89
= 670 878
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11650 11655
imp 11656 89
* 763 1113
+ 11658 2604
+ 11659 2730
= 11660 2733
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
+ 1113 2617
+ 11668 2730
= 11669 2742
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 11667 11677
imp 11678 89
= 695 117
imp 11680 2701
imp 11681 89
imp 2752 11682
imp 11679 11683
imp 11657 11684
imp 11646 11685
all 11686
all 11687
all 11688
all 11689
= 918 1001
imp 11691 89
all 11692
imp 11693 89
imp 6939 89
imp 11694 11695
imp 11696 89
= 567 1001
imp 11698 89
all 11699
imp 11700 89
= 670 1001
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 11701 11706
imp 11707 89
+ 2605 1014
= 11709 1017
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
+ 2618 1014
= 11717 1026
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11716 11725
imp 11726 89
imp 1036 2703
imp 11727 11728
imp 11708 11729
imp 11697 11730
all 11731
all 11732
all 11733
all 11734
all 11735
spec 2713 1113 2936
spec 11736 117 11737
spec 11690 17 11738
spec 11639 5 11739
spec 11590 1 11740
spec 11521 524 11741
spec 11490 517 11742
= 764 1125
imp 11744 89
all 11745
imp 11746 89
= 764 1560
imp 11748 89
all 11749
imp 11750 89
= 795 6053
imp 11752 89
all 11753
imp 11754 89
+ 6058 369
= 17 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11755 11761
imp 11762 89
imp 11763 89
imp 10778 11764
imp 11765 89
imp 11766 89
imp 10766 11767
imp 11768 89
imp 11769 89
imp 794 11770
imp 11771 89
imp 11772 89
imp 779 11773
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
imp 11784 89
all 11785
imp 11786 89
imp 1564 1803
imp 11788 89
imp 11787 11789
imp 11751 11790
= 918 6239
imp 11792 89
all 11793
imp 11794 89
+ 6244 517
= 132 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11795 11801
imp 11802 89
imp 11803 10881
imp 11804 89
imp 11805 89
imp 10916 11806
imp 11807 89
imp 11808 89
imp 794 11809
imp 11810 89
imp 11811 89
imp 779 11812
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
imp 11823 89
all 11824
imp 11825 89
imp 11826 1575
imp 5681 11827
all 11828
= 764 1394
imp 11830 89
all 11831
imp 11832 89
imp 1564 5177
all 11834
all 11835
all 11836
all 11837
all 11838
imp 11839 1645
imp 11840 89
imp 11841 89
imp 794 11842
imp 11843 89
imp 11844 89
imp 779 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 5214
imp 11833 11860
all 11861
all 11862
spec 2254 1113 2936
spec 11863 695 11864
spec 11829 117 11865
spec 11791 17 11866
mp 11747 11867 2936
mp 10760 11868 2936
mp 9736 11743 11869
= 1423 10140
imp 11871 89
all 11872
imp 11873 89
+ 10145 524
= 132 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11874 11880
imp 11881 89
imp 11882 10169
imp 11883 89
imp 11884 89
imp 10137 11885
imp 11886 89
imp 11887 89
imp 794 11888
imp 11889 89
imp 11890 89
imp 779 11891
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
imp 11902 89
all 11903
imp 11904 89
imp 9832 1803
imp 11906 89
imp 11905 11907
imp 11751 11908
imp 10354 1575
imp 5681 11910
all 11911
+ 695 728
spec 11863 11913 11864
spec 11912 5 11914
spec 11909 1 11915
mp 11747 11916 2936
mp 9947 11917 2936
mp 4344 11870 11918
mp 11433 11919 2936
mp 9977 11920 2936
mp 1317 2936 2936
intro 11922
intro 11923
mp 1319 11921 11924
intro 11925
dne 11926
refl 17
law 11928
subst 1202 17 1 11927 11929
= 795 10140
imp 11931 89
all 11932
imp 11933 89
+ 10145 369
= 132 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11934 11940
imp 11941 89
= 918 10155
imp 11943 89
all 11944
imp 11945 89
+ 10160 517
= 17 11947
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 11946 11952
imp 11953 89
imp 11954 89
imp 11942 11955
imp 11956 89
imp 11957 89
imp 10137 11958
imp 11959 89
imp 11960 89
imp 794 11961
imp 11962 89
imp 11963 89
imp 779 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
all 11976
imp 11977 89
mp 1316 2936 2936
intro 11979
intro 11980
mp 1319 11921 11981
intro 11982
dne 11983
subst 2461 117 5 11984 7358
subst 11978 5 117 11985 2936
subst 11414 1 17 11930 11986
mp 10740 11391 11987
mp 10692 11988 2936
intro 11989
mp 9977 2936 2936
intro 11991
intro 11992
mp 9979 2936 11993
intro 11994
dne 11995
mp 9977 11990 11996
intro 11997
mp 9958 2936 2936
intro 11999
intro 12000
mp 9979 2936 12001
intro 12002
dne 12003
mp 9958 11998 12004
intro 12005
mp 9980 2936 2936
intro 12007
intro 12008
mp 9982 2936 12009
intro 12010
dne 12011
mp 9980 12006 12012
intro 12013
mp 9947 2936 2936
intro 12015
intro 12016
mp 9982 2936 12017
intro 12018
dne 12019
mp 9947 12014 12020
intro 12021
mp 9983 12022 2936
mp 10666 2936 12023
intro 12024
gen 12025
mp 9985 2936 12026
intro 12027
dne 12028
mp 10661 2936 12029
intro 12030
gen 12031
mp 9988 10657 12032
intro 12033
dne 12034
intro 12035
mp 9495 2936 2936
intro 12037
intro 12038
mp 9497 2936 12039
intro 12040
dne 12041
mp 9495 12036 12042
intro 12043
mp 9474 2936 2936
intro 12045
intro 12046
mp 9497 2936 12047
intro 12048
dne 12049
mp 9474 12044 12050
intro 12051
mp 9498 2936 2936
intro 12053
intro 12054
mp 9500 2936 12055
intro 12056
dne 12057
mp 9498 12052 12058
intro 12059
mp 9463 2936 2936
intro 12061
intro 12062
mp 9500 2936 12063
intro 12064
dne 12065
mp 9463 12060 12066
intro 12067
mp 9501 12068 2936
mp 9880 2936 12069
intro 12070
gen 12071
mp 9503 2936 12072
intro 12073
dne 12074
mp 9879 2936 12075
intro 12076
gen 12077
mp 9506 9876 12078
intro 12079
dne 12080
intro 12081
intro 12082
intro 12083
gen 12084
gen 12085
gen 12086
gen 12087
intro 12088
gen 12089
mp 8720 9437 12090
intro 12091
gen 12092
gen 12093
mp 2928 8591 12094
intro 12095
+ 524 2606
= 12097 2609
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
+ 695 3424
= 12105 3426
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 1077 5286
imp 5411 12113
imp 12112 12114
+ 117 3811
+ 17 3813
= 12116 12117
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 2506 109
imp 3043 12125
imp 12124 12126
all 12127
spec 1793 517 2936
spec 12128 369 12129
spec 12115 117 12130
+ 11536 11440
s 875
s 12133
s 12134
* 12135 517
* 12135 132
+ 12136 12137
+ 12132 12138
+ 12139 524
+ 12140 2606
+ 12139 369
+ 12142 2608
= 12141 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
+ 17 695
+ 12151 3424
+ 17 517
+ 12153 3188
= 12152 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
+ 517 3188
= 12105 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
imp 12161 12169
+ 11440 11462
* 12135 17
+ 12137 12172
+ 12171 12173
+ 17 728
+ 12175 3811
+ 1721 3813
= 12176 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
+ 728 3811
+ 117 3813
= 12185 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12184 12193
all 12194
+ 1718 1126
+ 1721 1128
= 12196 12197
imp 12198 89
all 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
+ 132 1126
= 12205 1129
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12204 12212
all 12213
all 12214
spec 1742 517 2936
spec 12215 369 12216
spec 12195 117 12217
spec 12170 12174 12218
+ 11606 2604
* 12135 524
* 12135 369
+ 12221 12222
+ 12220 12223
+ 12224 695
+ 12225 3424
= 12226 3426
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
* 763 2034
* 875 891
+ 12234 12235
+ 12174 117
* 763 11463
* 875 11450
+ 12238 12239
= 12240 1
+ 369 369
+ 369 12242
+ 132 12243
+ 132 12244
+ 132 12245
+ 132 12246
+ 132 12247
+ 132 12248
+ 117 12249
+ 117 12250
+ 117 12251
+ 117 12252
+ 17 12253
+ 17 12254
+ 17 12255
+ 17 12256
+ 17 12257
+ 17 12258
+ 2604 876
* 12135 117
+ 12222 12261
+ 12260 12262
+ 12263 132
= 1 12264
= 12264 1
+ 17 12252
+ 17 12267
+ 17 12268
+ 17 12269
+ 17 12270
+ 17 12271
+ 12272 117
+ 517 517
+ 517 12274
+ 369 12275
+ 369 12276
+ 369 12277
+ 369 12278
+ 369 12279
+ 369 12280
+ 132 12281
+ 132 12282
+ 132 12283
+ 117 12284
+ 117 12285
+ 117 12286
+ 117 12287
+ 117 12288
+ 117 12289
+ 12290 132
= 12291 1
+ 12271 117
+ 17 12293
+ 12289 132
+ 117 12295
= 12296 118
= 12295 1
+ 12270 117
+ 17 12299
+ 12288 132
+ 117 12301
= 12302 118
= 12301 1
+ 12269 117
+ 17 12305
+ 12287 132
+ 117 12307
= 12308 118
= 12307 1
+ 12268 117
+ 17 12311
+ 12286 132
+ 117 12313
= 12314 118
= 12313 1
+ 12267 117
+ 17 12317
+ 12285 132
+ 117 12319
= 12320 118
= 12319 1
+ 12252 117
+ 17 12323
+ 12284 132
+ 117 12325
= 12326 118
= 12325 1
+ 12251 117
+ 117 12329
+ 12283 132
+ 132 12331
= 12332 133
= 12331 1
+ 12250 117
+ 117 12335
+ 12282 132
+ 132 12337
= 12338 133
= 12337 1
+ 12249 117
+ 117 12341
+ 12281 132
+ 132 12343
= 12344 133
= 12343 1
+ 117 12248
+ 132 12347
+ 369 133
+ 132 4117
= 12349 12350
+ 517 8
+ 5 4193
= 12352 12353
all 12354
spec 34 132 2936
spec 12355 117 12356
spec 12351 12248 12357
+ 12248 117
+ 132 12359
+ 12280 132
+ 369 12361
= 12362 4117
= 12361 1
+ 117 12247
+ 132 12365
spec 12351 12247 12357
+ 12247 117
+ 132 12368
+ 12279 132
+ 369 12370
= 12371 4117
= 12370 1
+ 117 12246
+ 132 12374
spec 12351 12246 12357
+ 12246 117
+ 132 12377
+ 12278 132
+ 369 12379
= 12380 4117
= 12379 1
+ 117 12245
+ 132 12383
spec 12351 12245 12357
+ 12245 117
+ 132 12386
+ 12277 132
+ 369 12388
= 12389 4117
= 12388 1
+ 117 12244
+ 132 12392
spec 12351 12244 12357
+ 12244 117
+ 132 12395
+ 12276 132
+ 369 12397
= 12398 4117
= 12397 1
+ 117 12243
+ 132 12401
spec 12351 12243 12357
+ 12243 117
+ 132 12404
+ 12275 132
+ 369 12406
= 12407 4117
= 12406 1
+ 117 12242
+ 369 12410
+ 517 133
+ 132 4193
= 12412 12413
+ 524 8
+ 5 5251
= 12415 12416
all 12417
spec 34 369 2936
spec 12418 117 12419
spec 12414 12242 12420
+ 12242 117
+ 369 12422
+ 12274 132
+ 517 12424
= 12425 4193
= 12424 1
+ 117 369
+ 369 12428
spec 12414 369 12420
+ 369 2175
+ 517 132
+ 517 12432
= 12433 4193
= 4193 5505
spec 15 369 2936
spec 12435 117 12436
refl 12431
law 12438
subst 12434 2175 12428 12437 12439
+ 12274 1
+ 517 4193
= 12441 12442
+ 5510 1
= 12444 12415
all 12445
spec 23 369 2936
spec 12446 369 12447
spec 12443 117 12448
subst 12427 12431 12429 12440 12449
subst 12427 12429 12410 12430 12450
refl 12423
law 12452
subst 12426 12422 12410 12451 12453
+ 12275 1
+ 517 12441
= 12455 12456
spec 12446 12242 12447
spec 12457 117 12458
subst 12409 12423 12411 12454 12459
subst 12409 12411 12401 12421 12460
refl 12405
law 12462
subst 12408 12404 12401 12461 12463
+ 12276 1
+ 369 12455
= 12465 12466
+ 517 5
+ 12468 1
= 12469 12352
all 12470
spec 23 132 2936
spec 12471 12243 12472
spec 12467 117 12473
subst 12400 12405 12402 12464 12474
subst 12400 12402 12392 12403 12475
refl 12396
law 12477
subst 12399 12395 12392 12476 12478
+ 12277 1
+ 369 12465
= 12480 12481
spec 12471 12244 12472
spec 12482 117 12483
subst 12391 12396 12393 12479 12484
subst 12391 12393 12383 12394 12485
refl 12387
law 12487
subst 12390 12386 12383 12486 12488
+ 12278 1
+ 369 12480
= 12490 12491
spec 12471 12245 12472
spec 12492 117 12493
subst 12382 12387 12384 12489 12494
subst 12382 12384 12374 12385 12495
refl 12378
law 12497
subst 12381 12377 12374 12496 12498
+ 12279 1
+ 369 12490
= 12500 12501
spec 12471 12246 12472
spec 12502 117 12503
subst 12373 12378 12375 12499 12504
subst 12373 12375 12365 12376 12505
refl 12369
law 12507
subst 12372 12368 12365 12506 12508
+ 12280 1
+ 369 12500
= 12510 12511
spec 12471 12247 12472
spec 12512 117 12513
subst 12364 12369 12366 12509 12514
subst 12364 12366 12347 12367 12515
refl 12360
law 12517
subst 12363 12359 12347 12516 12518
+ 12281 1
+ 369 12510
= 12520 12521
spec 12471 12248 12472
spec 12522 117 12523
subst 12346 12360 12348 12519 12524
subst 12346 12348 12250 12358 12525
refl 12342
law 12527
subst 12345 12341 12250 12526 12528
+ 12282 1
+ 132 12520
= 12530 12531
+ 480 1
+ 369 8
= 12533 12534
all 12535
spec 23 117 2936
spec 12536 12249 12537
spec 12532 117 12538
subst 12340 12342 12251 12529 12539
refl 12336
law 12541
subst 12339 12335 12251 12540 12542
+ 12283 1
+ 132 12530
= 12544 12545
spec 12536 12250 12537
spec 12546 117 12547
subst 12334 12336 12252 12543 12548
refl 12330
law 12550
subst 12333 12329 12252 12549 12551
+ 12284 1
+ 132 12544
= 12553 12554
spec 12536 12251 12537
spec 12555 117 12556
subst 12328 12330 12253 12552 12557
refl 12324
law 12559
subst 12327 12323 12253 12558 12560
+ 12285 1
+ 117 12553
= 12562 12563
+ 132 5
+ 12565 1
+ 132 8
= 12566 12567
all 12568
spec 23 17 2936
spec 12569 12252 12570
spec 12564 117 12571
subst 12322 12324 12254 12561 12572
refl 12318
law 12574
subst 12321 12317 12254 12573 12575
+ 12286 1
+ 117 12562
= 12577 12578
spec 12569 12267 12570
spec 12579 117 12580
subst 12316 12318 12255 12576 12581
refl 12312
law 12583
subst 12315 12311 12255 12582 12584
+ 12287 1
+ 117 12577
= 12586 12587
spec 12569 12268 12570
spec 12588 117 12589
subst 12310 12312 12256 12585 12590
refl 12306
law 12592
subst 12309 12305 12256 12591 12593
+ 12288 1
+ 117 12586
= 12595 12596
spec 12569 12269 12570
spec 12597 117 12598
subst 12304 12306 12257 12594 12599
refl 12300
law 12601
subst 12303 12299 12257 12600 12602
+ 12289 1
+ 117 12595
= 12604 12605
spec 12569 12270 12570
spec 12606 117 12607
subst 12298 12300 12258 12603 12608
refl 12294
law 12610
subst 12297 12293 12258 12609 12611
+ 12290 1
+ 117 12604
= 12613 12614
spec 12569 12271 12570
spec 12615 117 12616
subst 12292 12294 12259 12612 12617
+ 1 132
= 12264 12619
= 12263 1
+ 117 12401
+ 117 12622
+ 132 132
+ 132 12624
+ 132 12625
+ 132 12626
+ 132 12627
+ 17 12628
+ 17 12629
+ 17 12630
+ 17 12631
+ 17 12632
+ 17 12633
+ 12623 12634
+ 132 12275
+ 132 12636
+ 132 12637
+ 369 12243
+ 369 12639
+ 369 12640
+ 117 12641
+ 117 12642
+ 117 12643
+ 117 12644
+ 117 12645
+ 117 12646
+ 12638 12647
= 12648 1
+ 17 12251
+ 17 12650
+ 17 12651
+ 17 12652
+ 17 12653
+ 17 12654
+ 117 12655
+ 117 12283
+ 117 12657
+ 117 12658
+ 117 12659
+ 117 12660
+ 117 12661
+ 132 12662
= 12663 1
+ 117 12654
+ 17 12665
+ 132 12661
+ 117 12667
= 12668 118
= 12667 1
+ 117 12653
+ 17 12671
+ 132 12660
+ 117 12673
= 12674 118
= 12673 1
+ 117 12652
+ 17 12677
+ 132 12659
+ 117 12679
= 12680 118
= 12679 1
+ 117 12651
+ 17 12683
+ 132 12658
+ 117 12685
= 12686 118
= 12685 1
+ 117 12650
+ 17 12689
+ 132 12657
+ 117 12691
= 12692 118
+ 132 118
+ 117 133
= 12694 12695
+ 5 4117
= 12534 12697
all 12698
spec 34 117 2936
spec 12699 17 12700
spec 12696 12251 12701
refl 12690
law 12703
subst 12693 12689 12267 12702 12704
spec 12696 12650 12701
subst 12688 12690 12268 12705 12706
refl 12684
law 12708
subst 12687 12683 12268 12707 12709
spec 12696 12651 12701
subst 12682 12684 12269 12710 12711
refl 12678
law 12713
subst 12681 12677 12269 12712 12714
spec 12696 12652 12701
subst 12676 12678 12270 12715 12716
refl 12672
law 12718
subst 12675 12671 12270 12717 12719
spec 12696 12653 12701
subst 12670 12672 12271 12720 12721
refl 12666
law 12723
subst 12669 12665 12271 12722 12724
spec 12696 12654 12701
subst 12664 12666 12272 12725 12726
+ 12622 12634
+ 117 12728
+ 12637 12647
+ 132 12730
= 12731 133
= 12730 1
+ 17 12250
+ 17 12734
+ 17 12735
+ 17 12736
+ 17 12737
+ 17 12738
+ 117 12739
+ 117 12282
+ 117 12741
+ 117 12742
+ 117 12743
+ 117 12744
+ 117 12745
+ 132 12746
= 12747 1
+ 117 12738
+ 17 12749
+ 132 12745
+ 117 12751
= 12752 118
= 12751 1
+ 117 12737
+ 17 12755
+ 132 12744
+ 117 12757
= 12758 118
= 12757 1
+ 117 12736
+ 17 12761
+ 132 12743
+ 117 12763
= 12764 118
= 12763 1
+ 117 12735
+ 17 12767
+ 132 12742
+ 117 12769
= 12770 118
= 12769 1
+ 117 12734
+ 17 12773
+ 132 12741
+ 117 12775
= 12776 118
spec 12696 12250 12701
refl 12774
law 12779
subst 12777 12773 12650 12778 12780
spec 12696 12734 12701
subst 12772 12774 12651 12781 12782
refl 12768
law 12784
subst 12771 12767 12651 12783 12785
spec 12696 12735 12701
subst 12766 12768 12652 12786 12787
refl 12762
law 12789
subst 12765 12761 12652 12788 12790
spec 12696 12736 12701
subst 12760 12762 12653 12791 12792
refl 12756
law 12794
subst 12759 12755 12653 12793 12795
spec 12696 12737 12701
subst 12754 12756 12654 12796 12797
refl 12750
law 12799
subst 12753 12749 12654 12798 12800
spec 12696 12738 12701
subst 12748 12750 12655 12801 12802
+ 12401 12634
+ 117 12804
+ 12636 12647
+ 132 12806
= 12807 133
= 12806 1
+ 17 12249
+ 17 12810
+ 17 12811
+ 17 12812
+ 17 12813
+ 17 12814
+ 117 12815
+ 117 12281
+ 117 12817
+ 117 12818
+ 117 12819
+ 117 12820
+ 117 12821
+ 132 12822
= 12823 1
+ 117 12814
+ 17 12825
+ 132 12821
+ 117 12827
= 12828 118
= 12827 1
+ 117 12813
+ 17 12831
+ 132 12820
+ 117 12833
= 12834 118
= 12833 1
+ 117 12812
+ 17 12837
+ 132 12819
+ 117 12839
= 12840 118
= 12839 1
+ 117 12811
+ 17 12843
+ 132 12818
+ 117 12845
= 12846 118
= 12845 1
+ 117 12810
+ 17 12849
+ 132 12817
+ 117 12851
= 12852 118
spec 12696 12249 12701
refl 12850
law 12855
subst 12853 12849 12734 12854 12856
spec 12696 12810 12701
subst 12848 12850 12735 12857 12858
refl 12844
law 12860
subst 12847 12843 12735 12859 12861
spec 12696 12811 12701
subst 12842 12844 12736 12862 12863
refl 12838
law 12865
subst 12841 12837 12736 12864 12866
spec 12696 12812 12701
subst 12836 12838 12737 12867 12868
refl 12832
law 12870
subst 12835 12831 12737 12869 12871
spec 12696 12813 12701
subst 12830 12832 12738 12872 12873
refl 12826
law 12875
subst 12829 12825 12738 12874 12876
spec 12696 12814 12701
subst 12824 12826 12739 12877 12878
+ 12243 12634
+ 117 12880
+ 12275 12647
+ 132 12882
= 12883 133
= 12882 1
+ 132 12242
+ 132 12886
+ 132 12887
+ 132 12888
+ 132 12889
+ 132 12890
+ 17 12891
+ 17 12892
+ 17 12893
+ 17 12894
+ 17 12895
+ 17 12896
+ 369 12897
+ 369 12274
+ 369 12899
+ 369 12900
+ 369 12901
+ 369 12902
+ 369 12903
+ 117 12904
+ 117 12905
+ 117 12906
+ 117 12907
+ 117 12908
+ 117 12909
+ 517 12910
= 12911 1
+ 369 12896
+ 17 12913
+ 517 12909
+ 117 12915
= 12916 118
= 12915 1
+ 369 12895
+ 17 12919
+ 517 12908
+ 117 12921
= 12922 118
= 12921 1
+ 369 12894
+ 17 12925
+ 517 12907
+ 117 12927
= 12928 118
= 12927 1
+ 369 12893
+ 17 12931
+ 517 12906
+ 117 12933
= 12934 118
= 12933 1
+ 369 12892
+ 17 12937
+ 517 12905
+ 117 12939
= 12940 118
= 12939 1
+ 369 12891
+ 17 12943
+ 517 12904
+ 117 12945
= 12946 118
= 12945 1
+ 369 12890
+ 132 12949
+ 517 12903
+ 369 12951
= 12952 4117
= 12951 1
+ 369 12889
+ 132 12955
+ 517 12902
+ 369 12957
= 12958 4117
= 12957 1
+ 369 12888
+ 132 12961
+ 517 12901
+ 369 12963
= 12964 4117
= 12963 1
+ 369 12887
+ 132 12967
+ 517 12900
+ 369 12969
= 12970 4117
= 12969 1
+ 369 12886
+ 132 12973
+ 517 12899
+ 369 12975
= 12976 4117
+ 517 4117
+ 369 4193
= 12978 12979
spec 12418 132 12419
spec 12980 12242 12981
refl 12974
law 12983
subst 12977 12973 12244 12982 12984
spec 12980 12886 12981
subst 12972 12974 12245 12985 12986
refl 12968
law 12988
subst 12971 12967 12245 12987 12989
spec 12980 12887 12981
subst 12966 12968 12246 12990 12991
refl 12962
law 12993
subst 12965 12961 12246 12992 12994
spec 12980 12888 12981
subst 12960 12962 12247 12995 12996
refl 12956
law 12998
subst 12959 12955 12247 12997 12999
spec 12980 12889 12981
subst 12954 12956 12248 13000 13001
refl 12950
law 13003
subst 12953 12949 12248 13002 13004
spec 12980 12890 12981
subst 12948 12950 12249 13005 13006
refl 12944
law 13008
subst 12947 12943 12249 13007 13009
+ 517 118
+ 117 4193
= 13011 13012
spec 12418 17 12419
spec 13013 12891 13014
subst 12942 12944 12810 13010 13015
refl 12938
law 13017
subst 12941 12937 12810 13016 13018
spec 13013 12892 13014
subst 12936 12938 12811 13019 13020
refl 12932
law 13022
subst 12935 12931 12811 13021 13023
spec 13013 12893 13014
subst 12930 12932 12812 13024 13025
refl 12926
law 13027
subst 12929 12925 12812 13026 13028
spec 13013 12894 13014
subst 12924 12926 12813 13029 13030
refl 12920
law 13032
subst 12923 12919 12813 13031 13033
spec 13013 12895 13014
subst 12918 12920 12814 13034 13035
refl 12914
law 13037
subst 12917 12913 12814 13036 13038
spec 13013 12896 13014
subst 12912 12914 12815 13039 13040
+ 12242 12634
+ 369 13042
+ 12274 12647
+ 517 13044
= 13045 4193
= 13044 1
+ 132 369
+ 132 13048
+ 132 13049
+ 132 13050
+ 132 13051
+ 132 13052
+ 17 13053
+ 17 13054
+ 17 13055
+ 17 13056
+ 17 13057
+ 17 13058
+ 369 13059
+ 369 517
+ 369 13061
+ 369 13062
+ 369 13063
+ 369 13064
+ 369 13065
+ 117 13066
+ 117 13067
+ 117 13068
+ 117 13069
+ 117 13070
+ 117 13071
+ 517 13072
= 13073 1
+ 369 13058
+ 17 13075
+ 517 13071
+ 117 13077
= 13078 118
= 13077 1
+ 369 13057
+ 17 13081
+ 517 13070
+ 117 13083
= 13084 118
= 13083 1
+ 369 13056
+ 17 13087
+ 517 13069
+ 117 13089
= 13090 118
= 13089 1
+ 369 13055
+ 17 13093
+ 517 13068
+ 117 13095
= 13096 118
= 13095 1
+ 369 13054
+ 17 13099
+ 517 13067
+ 117 13101
= 13102 118
= 13101 1
+ 369 13053
+ 17 13105
+ 517 13066
+ 117 13107
= 13108 118
= 13107 1
+ 369 13052
+ 132 13111
+ 517 13065
+ 369 13113
= 13114 4117
= 13113 1
+ 369 13051
+ 132 13117
+ 517 13064
+ 369 13119
= 13120 4117
= 13119 1
+ 369 13050
+ 132 13123
+ 517 13063
+ 369 13125
= 13126 4117
= 13125 1
+ 369 13049
+ 132 13129
+ 517 13062
+ 369 13131
= 13132 4117
= 13131 1
+ 369 13048
+ 132 13135
+ 517 13061
+ 369 13137
= 13138 4117
spec 12980 369 12981
refl 13136
law 13141
subst 13139 13135 12886 13140 13142
spec 12980 13048 12981
subst 13134 13136 12887 13143 13144
refl 13130
law 13146
subst 13133 13129 12887 13145 13147
spec 12980 13049 12981
subst 13128 13130 12888 13148 13149
refl 13124
law 13151
subst 13127 13123 12888 13150 13152
spec 12980 13050 12981
subst 13122 13124 12889 13153 13154
refl 13118
law 13156
subst 13121 13117 12889 13155 13157
spec 12980 13051 12981
subst 13116 13118 12890 13158 13159
refl 13112
law 13161
subst 13115 13111 12890 13160 13162
spec 12980 13052 12981
subst 13110 13112 12891 13163 13164
refl 13106
law 13166
subst 13109 13105 12891 13165 13167
spec 13013 13053 13014
subst 13104 13106 12892 13168 13169
refl 13100
law 13171
subst 13103 13099 12892 13170 13172
spec 13013 13054 13014
subst 13098 13100 12893 13173 13174
refl 13094
law 13176
subst 13097 13093 12893 13175 13177
spec 13013 13055 13014
subst 13092 13094 12894 13178 13179
refl 13088
law 13181
subst 13091 13087 12894 13180 13182
spec 13013 13056 13014
subst 13086 13088 12895 13183 13184
refl 13082
law 13186
subst 13085 13081 12895 13185 13187
spec 13013 13057 13014
subst 13080 13082 12896 13188 13189
refl 13076
law 13191
subst 13079 13075 12896 13190 13192
spec 13013 13058 13014
subst 13074 13076 12897 13193 13194
+ 369 12634
+ 369 13196
+ 517 12647
+ 517 13198
= 13199 4193
= 13198 1
+ 369 12633
+ 17 13202
+ 517 12646
+ 117 13204
= 13205 118
= 13204 1
+ 369 12632
+ 17 13208
+ 517 12645
+ 117 13210
= 13211 118
= 13210 1
+ 369 12631
+ 17 13214
+ 517 12644
+ 117 13216
= 13217 118
= 13216 1
+ 369 12630
+ 17 13220
+ 517 12643
+ 117 13222
= 13223 118
= 13222 1
+ 369 12629
+ 17 13226
+ 517 12642
+ 117 13228
= 13229 118
= 13228 1
+ 369 12628
+ 17 13232
+ 517 12641
+ 117 13234
= 13235 118
= 13234 1
+ 369 12627
+ 132 13238
+ 517 12640
+ 369 13240
= 13241 4117
= 13240 1
+ 369 12626
+ 132 13244
+ 517 12639
+ 369 13246
= 13247 4117
= 13246 1
+ 369 12625
+ 132 13250
+ 517 12243
+ 369 13252
= 13253 4117
= 13252 1
+ 369 12624
+ 132 13256
+ 517 12242
+ 369 13258
= 13259 4117
= 13258 1
+ 369 132
+ 132 13262
+ 517 369
+ 369 13264
= 13265 4117
spec 12435 132 12436
refl 13263
law 13268
subst 13266 13262 13048 13267 13269
spec 12980 132 12981
subst 13261 13263 13049 13270 13271
refl 13257
law 13273
subst 13260 13256 13049 13272 13274
spec 12980 12624 12981
subst 13255 13257 13050 13275 13276
refl 13251
law 13278
subst 13254 13250 13050 13277 13279
spec 12980 12625 12981
subst 13249 13251 13051 13280 13281
refl 13245
law 13283
subst 13248 13244 13051 13282 13284
spec 12980 12626 12981
subst 13243 13245 13052 13285 13286
refl 13239
law 13288
subst 13242 13238 13052 13287 13289
spec 12980 12627 12981
subst 13237 13239 13053 13290 13291
refl 13233
law 13293
subst 13236 13232 13053 13292 13294
spec 13013 12628 13014
subst 13231 13233 13054 13295 13296
refl 13227
law 13298
subst 13230 13226 13054 13297 13299
spec 13013 12629 13014
subst 13225 13227 13055 13300 13301
refl 13221
law 13303
subst 13224 13220 13055 13302 13304
spec 13013 12630 13014
subst 13219 13221 13056 13305 13306
refl 13215
law 13308
subst 13218 13214 13056 13307 13309
spec 13013 12631 13014
subst 13213 13215 13057 13310 13311
refl 13209
law 13313
subst 13212 13208 13057 13312 13314
spec 13013 12632 13014
subst 13207 13209 13058 13315 13316
refl 13203
law 13318
subst 13206 13202 13058 13317 13319
spec 13013 12633 13014
subst 13201 13203 13059 13320 13321
refl 13197
law 13323
subst 13200 13196 13059 13322 13324
spec 12443 12634 12448
subst 13047 13197 13060 13325 13326
subst 13047 13060 12897 13195 13327
refl 13043
law 13329
subst 13046 13042 12897 13328 13330
spec 12457 12634 12458
subst 12885 13043 12898 13331 13332
subst 12885 12898 12815 13041 13333
refl 12881
law 13335
subst 12884 12880 12815 13334 13336
+ 12636 1
+ 132 12455
= 13338 13339
spec 12536 12243 12537
spec 13340 12634 13341
subst 12809 12881 12816 13337 13342
subst 12809 12816 12739 12879 13343
refl 12805
law 13345
subst 12808 12804 12739 13344 13346
+ 12637 1
+ 132 13338
= 13348 13349
spec 12536 12401 12537
spec 13350 12634 13351
subst 12733 12805 12740 13347 13352
subst 12733 12740 12655 12803 13353
refl 12729
law 13355
subst 12732 12728 12655 13354 13356
+ 12638 1
+ 132 13348
= 13358 13359
spec 12536 12622 12537
spec 13360 12634 13361
subst 12649 12729 12656 13357 13362
subst 12649 12656 12272 12727 13363
+ 12623 12173
+ 12638 12262
= 13366 13358
= 12262 1
+ 17 17
+ 17 13369
+ 17 13370
+ 17 13371
+ 17 13372
+ 12628 13373
+ 117 117
+ 117 13375
+ 117 13376
+ 117 13377
+ 117 13378
+ 12641 13379
= 13380 1
+ 17 12627
+ 17 13382
+ 17 13383
+ 17 13384
+ 17 13385
+ 17 13386
+ 132 13387
+ 117 12640
+ 117 13389
+ 117 13390
+ 117 13391
+ 117 13392
+ 117 13393
+ 369 13394
= 13395 1
+ 132 13386
+ 17 13397
+ 369 13393
+ 117 13399
= 13400 118
= 13399 1
+ 132 13385
+ 17 13403
+ 369 13392
+ 117 13405
= 13406 118
= 13405 1
+ 132 13384
+ 17 13409
+ 369 13391
+ 117 13411
= 13412 118
= 13411 1
+ 132 13383
+ 17 13415
+ 369 13390
+ 117 13417
= 13418 118
= 13417 1
+ 132 13382
+ 17 13421
+ 369 13389
+ 117 13423
= 13424 118
+ 369 118
+ 117 4117
= 13426 13427
spec 12355 17 12356
spec 13428 12627 13429
refl 13422
law 13431
subst 13425 13421 12629 13430 13432
spec 13428 13382 13429
subst 13420 13422 12630 13433 13434
refl 13416
law 13436
subst 13419 13415 12630 13435 13437
spec 13428 13383 13429
subst 13414 13416 12631 13438 13439
refl 13410
law 13441
subst 13413 13409 12631 13440 13442
spec 13428 13384 13429
subst 13408 13410 12632 13443 13444
refl 13404
law 13446
subst 13407 13403 12632 13445 13447
spec 13428 13385 13429
subst 13402 13404 12633 13448 13449
refl 13398
law 13451
subst 13401 13397 12633 13450 13452
spec 13428 13386 13429
subst 13396 13398 12634 13453 13454
+ 12627 13373
+ 132 13456
+ 12640 13379
+ 369 13458
= 13459 4117
= 13458 1
+ 17 12626
+ 17 13462
+ 17 13463
+ 17 13464
+ 17 13465
+ 17 13466
+ 132 13467
+ 117 12639
+ 117 13469
+ 117 13470
+ 117 13471
+ 117 13472
+ 117 13473
+ 369 13474
= 13475 1
+ 132 13466
+ 17 13477
+ 369 13473
+ 117 13479
= 13480 118
= 13479 1
+ 132 13465
+ 17 13483
+ 369 13472
+ 117 13485
= 13486 118
= 13485 1
+ 132 13464
+ 17 13489
+ 369 13471
+ 117 13491
= 13492 118
= 13491 1
+ 132 13463
+ 17 13495
+ 369 13470
+ 117 13497
= 13498 118
= 13497 1
+ 132 13462
+ 17 13501
+ 369 13469
+ 117 13503
= 13504 118
spec 13428 12626 13429
refl 13502
law 13507
subst 13505 13501 13382 13506 13508
spec 13428 13462 13429
subst 13500 13502 13383 13509 13510
refl 13496
law 13512
subst 13499 13495 13383 13511 13513
spec 13428 13463 13429
subst 13494 13496 13384 13514 13515
refl 13490
law 13517
subst 13493 13489 13384 13516 13518
spec 13428 13464 13429
subst 13488 13490 13385 13519 13520
refl 13484
law 13522
subst 13487 13483 13385 13521 13523
spec 13428 13465 13429
subst 13482 13484 13386 13524 13525
refl 13478
law 13527
subst 13481 13477 13386 13526 13528
spec 13428 13466 13429
subst 13476 13478 13387 13529 13530
+ 12626 13373
+ 132 13532
+ 12639 13379
+ 369 13534
= 13535 4117
= 13534 1
+ 17 12625
+ 17 13538
+ 17 13539
+ 17 13540
+ 17 13541
+ 17 13542
+ 132 13543
+ 117 12623
+ 117 13545
+ 117 13546
+ 369 13547
= 13548 1
+ 132 13542
+ 17 13550
+ 369 13546
+ 117 13552
= 13553 118
= 13552 1
+ 132 13541
+ 17 13556
+ 369 13545
+ 117 13558
= 13559 118
= 13558 1
+ 132 13540
+ 17 13562
+ 369 12623
+ 117 13564
= 13565 118
= 13564 1
+ 132 13539
+ 17 13568
+ 369 12622
+ 117 13570
= 13571 118
= 13570 1
+ 132 13538
+ 17 13574
+ 369 12401
+ 117 13576
= 13577 118
spec 13428 12625 13429
refl 13575
law 13580
subst 13578 13574 13462 13579 13581
spec 13428 13538 13429
subst 13573 13575 13463 13582 13583
refl 13569
law 13585
subst 13572 13568 13463 13584 13586
spec 13428 13539 13429
subst 13567 13569 13464 13587 13588
refl 13563
law 13590
subst 13566 13562 13464 13589 13591
spec 13428 13540 13429
subst 13561 13563 13465 13592 13593
refl 13557
law 13595
subst 13560 13556 13465 13594 13596
spec 13428 13541 13429
subst 13555 13557 13466 13597 13598
refl 13551
law 13600
subst 13554 13550 13466 13599 13601
spec 13428 13542 13429
subst 13549 13551 13467 13602 13603
+ 12625 13373
+ 132 13605
+ 12243 13379
+ 369 13607
= 13608 4117
= 13607 1
+ 17 12624
+ 17 13611
+ 17 13612
+ 17 13613
+ 17 13614
+ 17 13615
+ 132 13616
+ 117 12410
+ 117 13618
+ 117 13619
+ 117 13620
+ 117 13621
+ 369 13622
= 13623 1
+ 132 13615
+ 17 13625
+ 369 13621
+ 117 13627
= 13628 118
= 13627 1
+ 132 13614
+ 17 13631
+ 369 13620
+ 117 13633
= 13634 118
= 13633 1
+ 132 13613
+ 17 13637
+ 369 13619
+ 117 13639
= 13640 118
= 13639 1
+ 132 13612
+ 17 13643
+ 369 13618
+ 117 13645
= 13646 118
= 13645 1
+ 132 13611
+ 17 13649
+ 117 12411
= 13651 118
spec 13428 12624 13429
refl 13650
law 13654
subst 13652 13649 13538 13653 13655
spec 13428 13611 13429
subst 13648 13650 13539 13656 13657
refl 13644
law 13659
subst 13647 13643 13539 13658 13660
spec 13428 13612 13429
subst 13642 13644 13540 13661 13662
refl 13638
law 13664
subst 13641 13637 13540 13663 13665
spec 13428 13613 13429
subst 13636 13638 13541 13666 13667
refl 13632
law 13669
subst 13635 13631 13541 13668 13670
spec 13428 13614 13429
subst 13630 13632 13542 13671 13672
refl 13626
law 13674
subst 13629 13625 13542 13673 13675
spec 13428 13615 13429
subst 13624 13626 13543 13676 13677
+ 12624 13373
+ 132 13679
+ 12242 13379
+ 369 13681
= 13682 4117
= 13681 1
+ 17 1718
+ 17 13685
+ 17 13686
+ 17 13687
+ 17 13688
+ 132 13689
+ 117 12428
+ 117 13691
+ 117 13692
+ 117 13693
+ 117 13694
+ 369 13695
= 13696 1
+ 132 13688
+ 17 13698
+ 369 13694
+ 117 13700
= 13701 118
= 13700 1
+ 132 13687
+ 17 13704
+ 369 13693
+ 117 13706
= 13707 118
= 13706 1
+ 132 13686
+ 17 13710
+ 369 13692
+ 117 13712
= 13713 118
= 13712 1
+ 132 13685
+ 17 13716
+ 369 13691
+ 117 13718
= 13719 118
= 13718 1
+ 132 1718
+ 17 13722
+ 117 12429
= 13724 118
spec 13428 132 13429
refl 13723
law 13727
subst 13725 13722 13611 13726 13728
spec 13428 1718 13429
subst 13721 13723 13612 13729 13730
refl 13717
law 13732
subst 13720 13716 13612 13731 13733
spec 13428 13685 13429
subst 13715 13717 13613 13734 13735
refl 13711
law 13737
subst 13714 13710 13613 13736 13738
spec 13428 13686 13429
subst 13709 13711 13614 13739 13740
refl 13705
law 13742
subst 13708 13704 13614 13741 13743
spec 13428 13687 13429
subst 13703 13705 13615 13744 13745
refl 13699
law 13747
subst 13702 13698 13615 13746 13748
spec 13428 13688 13429
subst 13697 13699 13616 13749 13750
+ 132 13373
+ 132 13752
+ 369 13379
+ 369 13754
= 13755 4117
= 13754 1
+ 132 13372
+ 17 13758
+ 369 13378
+ 117 13760
= 13761 118
= 13760 1
+ 132 13371
+ 17 13764
+ 369 13377
+ 117 13766
= 13767 118
= 13766 1
+ 132 13370
+ 17 13770
+ 369 13376
+ 117 13772
= 13773 118
= 13772 1
+ 132 13369
+ 17 13776
+ 369 13375
+ 117 13778
= 13779 118
= 13778 1
+ 17 138
+ 117 2175
= 13783 118
+ 1 369
= 4117 13785
spec 15 132 2936
spec 13786 17 13787
refl 13782
law 13789
subst 13784 138 1718 13788 13790
spec 13428 17 13429
subst 13781 13782 13685 13791 13792
refl 13777
law 13794
subst 13780 13776 13685 13793 13795
spec 13428 13369 13429
subst 13775 13777 13686 13796 13797
refl 13771
law 13799
subst 13774 13770 13686 13798 13800
spec 13428 13370 13429
subst 13769 13771 13687 13801 13802
refl 13765
law 13804
subst 13768 13764 13687 13803 13805
spec 13428 13371 13429
subst 13763 13765 13688 13806 13807
refl 13759
law 13809
subst 13762 13758 13688 13808 13810
spec 13428 13372 13429
subst 13757 13759 13689 13811 13812
refl 13753
law 13814
subst 13756 13752 13689 13813 13815
+ 12242 1
+ 369 4117
= 13817 13818
spec 12471 132 12472
spec 13819 13373 13820
subst 13684 13753 13690 13816 13821
subst 13684 13690 13616 13751 13822
refl 13680
law 13824
subst 13683 13679 13616 13823 13825
+ 12243 1
+ 369 13817
= 13827 13828
spec 12471 12624 12472
spec 13829 13373 13830
subst 13610 13680 13617 13826 13831
subst 13610 13617 13543 13678 13832
refl 13606
law 13834
subst 13609 13605 13543 13833 13835
+ 12639 1
+ 369 13827
= 13837 13838
spec 12471 12625 12472
spec 13839 13373 13840
subst 13537 13606 13544 13836 13841
subst 13537 13544 13467 13604 13842
refl 13533
law 13844
subst 13536 13532 13467 13843 13845
+ 12640 1
+ 369 13837
= 13847 13848
spec 12471 12626 12472
spec 13849 13373 13850
subst 13461 13533 13468 13846 13851
subst 13461 13468 13387 13531 13852
refl 13457
law 13854
subst 13460 13456 13387 13853 13855
+ 12641 1
+ 369 13847
= 13857 13858
spec 12471 12627 12472
spec 13859 13373 13860
subst 13381 13457 13388 13856 13861
subst 13381 13388 12634 13455 13862
+ 12628 12172
+ 12641 12261
= 13865 13857
= 12261 1
+ 51 3451
+ 51 13868
+ 51 13869
* 13870 17
* 13870 117
= 13872 1
* 13869 17
+ 3578 13874
* 13869 117
+ 765 13876
= 13877 1
+ 17 13874
+ 117 13876
= 13880 118
= 13876 1
* 13868 17
+ 3578 13883
* 13868 117
+ 765 13885
= 13886 1
+ 17 13883
+ 117 13885
= 13889 118
= 13885 1
* 3451 17
+ 3578 13892
* 3451 117
+ 765 13894
= 13895 1
+ 17 13892
+ 117 13894
= 13898 118
= 13894 1
* 3450 17
+ 3578 13901
* 3450 117
+ 765 13903
= 13904 1
+ 17 13901
+ 117 13903
= 13907 118
= 13903 1
+ 3578 3578
+ 765 765
= 13911 1
+ 17 3578
+ 117 765
= 13914 118
spec 56 17 2936
refl 13913
law 13917
subst 13915 3578 17 13916 13918
+ 1 765
= 13911 13920
refl 13910
law 13922
subst 13921 3578 17 13916 13923
subst 13912 13913 13369 13919 13924
* 3450 1
+ 55 55
= 13926 13927
* 3470 1
+ 55 59
= 13929 13930
all 13931
spec 80 51 2936
spec 13932 51 13933
spec 13928 17 13934
subst 13909 13910 13369 13925 13935
refl 13906
law 13937
subst 13908 13901 13369 13936 13938
+ 1 13903
= 13904 13940
refl 13902
law 13942
subst 13941 3578 17 13916 13943
subst 13905 13906 13370 13939 13944
+ 55 13926
= 3456 13946
spec 13932 3450 13933
spec 13947 17 13948
subst 13900 13902 13370 13945 13949
refl 13897
law 13951
subst 13899 13892 13370 13950 13952
+ 1 13894
= 13895 13954
refl 13893
law 13956
subst 13955 3578 17 13916 13957
subst 13896 13897 13371 13953 13958
* 13868 1
+ 55 3456
= 13960 13961
spec 13932 3451 13933
spec 13962 17 13963
subst 13891 13893 13371 13959 13964
refl 13888
law 13966
subst 13890 13883 13371 13965 13967
+ 1 13885
= 13886 13969
refl 13884
law 13971
subst 13970 3578 17 13916 13972
subst 13887 13888 13372 13968 13973
* 13869 1
+ 55 13960
= 13975 13976
spec 13932 13868 13933
spec 13977 17 13978
subst 13882 13884 13372 13974 13979
refl 13879
law 13981
subst 13881 13874 13372 13980 13982
+ 1 13876
= 13877 13984
refl 13875
law 13986
subst 13985 3578 17 13916 13987
subst 13878 13879 13373 13983 13988
* 13870 1
+ 55 13975
= 13990 13991
spec 13932 13869 13933
spec 13992 17 13993
subst 13873 13875 13373 13989 13994
* 1 117
= 12261 13996
= 12135 1
+ 13869 51
= 13999 1
+ 13868 51
+ 51 14001
= 14002 221
= 14001 1
+ 3451 51
+ 51 14005
= 14006 221
= 14005 1
+ 51 3466
= 14009 221
refl 14009
law 14011
subst 14010 3466 3451 3477 14012
+ 3451 1
+ 51 3467
= 14014 14015
spec 3474 3450 3475
spec 14016 51 14017
subst 14008 14009 13868 14013 14018
refl 14006
law 14020
subst 14007 14005 13868 14019 14021
+ 13868 1
+ 51 14014
= 14023 14024
spec 3474 3451 3475
spec 14025 51 14026
subst 14004 14006 13869 14022 14027
refl 14002
law 14029
subst 14003 14001 13869 14028 14030
+ 13869 1
+ 51 14023
= 14032 14033
spec 3474 13868 3475
spec 14034 51 14035
subst 14000 14002 13870 14031 14036
s 13869
= 1 13999
+ 13869 0
s 14040
= 14041 198
add0 13869
law 14043
refl 14041
law 14045
subst 14042 14040 13869 14044 14046
addS 13869 0
law 14048
subst 14000 14041 14038 14047 14049
refl 13999
law 14051
subst 14039 13999 14038 14050 14052
= 12135 198
= 12134 1
s 13868
= 1 14001
+ 13868 0
s 14058
= 14059 198
add0 13868
law 14061
refl 14059
law 14063
subst 14060 14058 13868 14062 14064
addS 13868 0
law 14066
subst 14004 14059 14056 14065 14067
refl 14001
law 14069
subst 14057 14001 14056 14068 14070
= 12134 198
= 12133 1
s 3451
= 1 14005
+ 3451 0
s 14076
= 14077 198
add0 3451
law 14079
refl 14077
law 14081
subst 14078 14076 3451 14080 14082
addS 3451 0
law 14084
subst 14008 14077 14074 14083 14085
refl 14005
law 14087
subst 14075 14005 14074 14086 14088
= 12133 198
refl 12133
law 14091
subst 14090 875 3451 3513 14092
subst 14073 14074 14005 14089 14093
subst 14073 14005 13868 14019 14094
refl 12134
law 14096
subst 14072 12133 13868 14095 14097
subst 14055 14056 14001 14071 14098
subst 14055 14001 13869 14028 14099
refl 12135
law 14101
subst 14054 12134 13869 14100 14102
subst 13998 14038 13999 14053 14103
subst 13998 13999 13870 14037 14104
refl 12172
law 14106
subst 13997 12135 13870 14105 14107
subst 13867 13871 13373 13995 14108
refl 13864
law 14110
subst 13866 12172 13373 14109 14111
+ 1 12261
= 12262 14113
= 12222 1
* 13870 132
* 13870 369
= 14117 1
* 51 132
* 13869 132
+ 14119 14120
* 51 369
* 13869 369
+ 14122 14123
= 14124 1
+ 132 14120
+ 369 14123
= 14127 4117
= 14123 1
* 13868 132
+ 14119 14130
* 13868 369
+ 14122 14132
= 14133 1
+ 132 14130
+ 369 14132
= 14136 4117
= 14132 1
* 3451 132
+ 14119 14139
* 3451 369
+ 14122 14141
= 14142 1
+ 132 14139
+ 369 14141
= 14145 4117
= 14141 1
* 3450 132
+ 14119 14148
* 3450 369
+ 14122 14150
= 14151 1
+ 132 14148
+ 369 14150
= 14154 4117
= 14150 1
+ 14119 14119
+ 14122 14122
= 14158 1
+ 132 14119
+ 369 14122
= 14161 4117
spec 56 132 2936
refl 14160
law 14164
subst 14162 14119 132 14163 14165
+ 1 14122
= 14158 14167
refl 14157
law 14169
subst 14168 14119 132 14163 14170
subst 14159 14160 12624 14166 14171
spec 13928 132 13934
subst 14156 14157 12624 14172 14173
refl 14153
law 14175
subst 14155 14148 12624 14174 14176
+ 1 14150
= 14151 14178
refl 14149
law 14180
subst 14179 14119 132 14163 14181
subst 14152 14153 12625 14177 14182
spec 13947 132 13948
subst 14147 14149 12625 14183 14184
refl 14144
law 14186
subst 14146 14139 12625 14185 14187
+ 1 14141
= 14142 14189
refl 14140
law 14191
subst 14190 14119 132 14163 14192
subst 14143 14144 12626 14188 14193
spec 13962 132 13963
subst 14138 14140 12626 14194 14195
refl 14135
law 14197
subst 14137 14130 12626 14196 14198
+ 1 14132
= 14133 14200
refl 14131
law 14202
subst 14201 14119 132 14163 14203
subst 14134 14135 12627 14199 14204
spec 13977 132 13978
subst 14129 14131 12627 14205 14206
refl 14126
law 14208
subst 14128 14120 12627 14207 14209
+ 1 14123
= 14124 14211
refl 14121
law 14213
subst 14212 14119 132 14163 14214
subst 14125 14126 12628 14210 14215
spec 13992 132 13993
subst 14118 14121 12628 14216 14217
= 12222 3706
refl 12137
law 14220
subst 14219 12135 13870 14105 14221
subst 14115 14116 12628 14218 14222
refl 12173
law 14224
subst 14114 12137 12628 14223 14225
subst 13368 13864 13374 14112 14226
subst 13368 13374 12634 13863 14227
refl 13365
law 14229
subst 13367 12173 12634 14228 14230
+ 1 12262
= 12263 14232
= 12260 1
+ 12243 13376
+ 12275 12625
= 14236 1
+ 132 12274
+ 132 14238
+ 132 14239
+ 517 14240
= 14241 1
+ 517 14239
+ 132 14243
= 14244 133
= 14243 1
+ 517 14238
+ 132 14247
= 14248 133
refl 13651
law 14250
subst 14249 12411 12401 12421 14251
spec 12414 12410 12420
subst 14246 13651 12622 14252 14253
refl 13646
law 14255
subst 14245 13645 12622 14254 14256
spec 12414 13618 12420
subst 14242 13646 12623 14257 14258
+ 12242 13376
+ 369 14260
+ 12274 12625
+ 517 14262
= 14263 4193
= 14262 1
+ 132 517
+ 132 14266
+ 132 14267
+ 517 14268
= 14269 1
+ 517 14267
+ 132 14271
= 14272 133
= 14271 1
+ 517 14266
+ 132 14275
= 14276 133
refl 13724
law 14278
subst 14277 12429 12410 12430 14279
spec 12414 12428 12420
subst 14274 13724 13618 14280 14281
refl 13719
law 14283
subst 14273 13718 13618 14282 14284
spec 12414 13691 12420
subst 14270 13719 13619 14285 14286
+ 369 13772
+ 517 12625
+ 517 14289
= 14290 4193
= 14289 1
+ 517 12624
+ 132 14293
= 14294 133
= 14293 1
+ 132 12432
= 14297 133
refl 13783
law 14299
subst 14298 2175 12428 12437 14300
spec 12414 117 12420
subst 14296 13783 13691 14301 14302
refl 13779
law 14304
subst 14295 13778 13691 14303 14305
spec 12414 13375 12420
subst 14292 13779 13692 14306 14307
refl 14288
law 14309
subst 14291 13772 13692 14308 14310
spec 12443 13376 12448
subst 14265 14288 13712 14311 14312
subst 14265 13712 13619 14287 14313
refl 14261
law 14315
subst 14264 14260 13619 14314 14316
spec 12457 13376 12458
subst 14237 14261 13639 14317 14318
subst 14237 13639 12623 14259 14319
+ 12243 11462
+ 12275 876
= 14322 12455
= 876 1
= 14139 1
= 14149 1
= 14153 133
= 14148 1
= 14157 1
= 14160 133
spec 56 117 2936
refl 13914
law 14332
subst 14330 765 117 14331 14333
+ 1 14119
= 14157 14335
refl 13911
law 14337
subst 14336 765 117 14331 14338
subst 14329 13914 13375 14334 14339
spec 13928 117 13934
subst 14328 13911 13375 14340 14341
refl 13907
law 14343
subst 14327 13903 13375 14342 14344
+ 1 14148
= 14149 14346
refl 13904
law 14348
subst 14347 765 117 14331 14349
subst 14326 13907 13376 14345 14350
spec 13947 117 13948
subst 14325 13904 13376 14351 14352
* 1 132
= 876 14354
refl 11462
law 14356
subst 14355 875 3451 3513 14357
subst 14324 13894 13376 14353 14358
refl 14321
law 14360
subst 14323 11462 13376 14359 14361
+ 1 876
= 12260 14363
= 2604 1
* 3451 517
= 14366 1
* 51 517
* 3450 517
+ 14368 14369
= 14370 1
+ 517 14369
= 14372 4193
= 14369 1
+ 14368 14368
= 14375 1
+ 517 14368
= 14377 4193
spec 56 369 2936
refl 14161
law 14380
subst 14378 14122 369 14379 14381
+ 1 14368
= 14375 14383
refl 14158
law 14385
subst 14384 14122 369 14379 14386
subst 14376 14161 12242 14382 14387
spec 13928 369 13934
subst 14374 14158 12242 14388 14389
refl 14154
law 14391
subst 14373 14150 12242 14390 14392
+ 1 14369
= 14370 14394
refl 14151
law 14396
subst 14395 14122 369 14379 14397
subst 14371 14154 12243 14393 14398
spec 13947 369 13948
subst 14367 14151 12243 14399 14400
= 2604 3710
refl 11440
law 14403
subst 14402 875 3451 3513 14404
subst 14365 14141 12243 14401 14405
refl 12171
law 14407
subst 14364 11440 12243 14406 14408
subst 14234 14321 14235 14362 14409
subst 14234 14235 12623 14320 14410
refl 12174
law 14412
subst 14233 12171 12623 14411 14413
subst 12621 13365 12635 14231 14414
subst 12621 12635 12272 13364 14415
refl 12237
law 14417
subst 12620 12174 12272 14416 14418
subst 12266 12273 12259 12618 14419
subst 12265 12237 12259 14420 14418
+ 17 13377
+ 17 14422
+ 17 14423
+ 17 14424
+ 17 14425
+ 17 14426
+ 14427 12249
+ 117 12626
+ 117 14429
+ 117 14430
+ 117 14431
+ 117 14432
+ 117 14433
+ 14434 12281
= 14435 1
+ 14426 12249
+ 17 14437
+ 14433 12281
+ 117 14439
= 14440 118
= 14439 1
+ 14425 12249
+ 17 14443
+ 14432 12281
+ 117 14445
= 14446 118
= 14445 1
+ 14424 12249
+ 17 14449
+ 14431 12281
+ 117 14451
= 14452 118
= 14451 1
+ 14423 12249
+ 17 14455
+ 14430 12281
+ 117 14457
= 14458 118
= 14457 1
+ 14422 12249
+ 17 14461
+ 14429 12281
+ 117 14463
= 14464 118
= 14463 1
+ 13377 12249
+ 17 14467
+ 12626 12281
+ 117 14469
= 14470 118
= 14469 1
+ 13376 12249
+ 117 14473
+ 12625 12281
+ 132 14475
= 14476 133
= 14475 1
+ 13375 12249
+ 117 14479
+ 12624 12281
+ 132 14481
= 14482 133
+ 12624 1
+ 132 133
= 14484 14485
spec 12536 117 12537
spec 14486 12249 14487
refl 14480
law 14489
subst 14483 14479 12251 14488 14490
+ 12625 1
+ 132 14484
= 14492 14493
spec 12536 13375 12537
spec 14494 12249 14495
subst 14478 14480 12252 14491 14496
refl 14474
law 14498
subst 14477 14473 12252 14497 14499
+ 12626 1
+ 132 14492
= 14501 14502
spec 12536 13376 12537
spec 14503 12249 14504
subst 14472 14474 12253 14500 14505
refl 14468
law 14507
subst 14471 14467 12253 14506 14508
+ 14429 1
+ 117 14501
= 14510 14511
spec 12569 13377 12570
spec 14512 12249 14513
subst 14466 14468 12254 14509 14514
refl 14462
law 14516
subst 14465 14461 12254 14515 14517
+ 14430 1
+ 117 14510
= 14519 14520
spec 12569 14422 12570
spec 14521 12249 14522
subst 14460 14462 12255 14518 14523
refl 14456
law 14525
subst 14459 14455 12255 14524 14526
+ 14431 1
+ 117 14519
= 14528 14529
spec 12569 14423 12570
spec 14530 12249 14531
subst 14454 14456 12256 14527 14532
refl 14450
law 14534
subst 14453 14449 12256 14533 14535
+ 14432 1
+ 117 14528
= 14537 14538
spec 12569 14424 12570
spec 14539 12249 14540
subst 14448 14450 12257 14536 14541
refl 14444
law 14543
subst 14447 14443 12257 14542 14544
+ 14433 1
+ 117 14537
= 14546 14547
spec 12569 14425 12570
spec 14548 12249 14549
subst 14442 14444 12258 14545 14550
refl 14438
law 14552
subst 14441 14437 12258 14551 14553
+ 14434 1
+ 117 14546
= 14555 14556
spec 12569 14426 12570
spec 14557 12249 14558
subst 14436 14438 12259 14554 14559
+ 14427 12235
+ 14434 12239
= 14562 14555
= 12239 1
* 3451 13049
* 3451 13062
= 14566 1
+ 13049 12889
+ 13062 12902
= 14569 1
+ 13048 12889
+ 132 14571
+ 13061 12902
+ 369 14573
= 14574 4117
= 14573 1
+ 13061 1
= 14577 12979
spec 12471 369 12472
spec 14578 12889 14579
subst 14576 12956 12248 13000 14580
refl 14572
law 14582
subst 14575 14571 12248 14581 14583
+ 13062 1
+ 369 14577
= 14585 14586
spec 12471 13048 12472
spec 14587 12889 14588
subst 14570 14572 12249 14584 14589
* 51 13049
* 3450 13049
+ 14591 14592
* 51 13062
* 3450 13062
+ 14594 14595
= 14596 1
+ 13049 14592
+ 13062 14595
= 14599 14585
= 14595 1
+ 13049 13049
+ 13062 13062
= 14603 1
+ 13048 13049
+ 132 14605
+ 13061 13062
+ 369 14607
= 14608 4117
= 14607 1
spec 14578 13049 14579
subst 14610 13130 12888 13148 14611
refl 14606
law 14613
subst 14609 14605 12888 14612 14614
spec 14587 13049 14588
subst 14604 14606 12889 14615 14616
+ 14591 14591
+ 14594 14594
= 14619 1
+ 13049 14591
+ 13062 14594
= 14622 14585
= 14594 1
* 51 13048
+ 14119 14625
* 51 13061
+ 14122 14627
= 14628 1
+ 132 14625
+ 369 14627
= 14631 4117
= 14627 1
+ 14119 14122
+ 14122 14368
= 14635 1
+ 132 14122
+ 369 14368
= 14638 4117
refl 14637
law 14640
subst 14639 14122 369 14379 14641
= 14635 14383
refl 14634
law 14644
subst 14643 14119 132 14163 14645
subst 14636 14637 13048 14642 14646
* 51 4117
+ 14122 55
= 14648 14649
* 51 8
+ 780 55
= 14651 14652
all 14653
spec 74 51 2936
spec 14654 132 14655
spec 14650 369 14656
subst 14633 14634 13048 14647 14657
refl 14630
law 14659
subst 14632 14625 13048 14658 14660
+ 1 14627
= 14628 14662
refl 14626
law 14664
subst 14663 14119 132 14163 14665
subst 14629 14630 13049 14661 14666
spec 14650 13048 14656
subst 14624 14626 13049 14667 14668
refl 14621
law 14670
subst 14623 14591 13049 14669 14671
+ 1 14594
= 14619 14673
refl 14618
law 14675
subst 14674 14591 13049 14669 14676
subst 14620 14621 14602 14672 14677
spec 13928 13049 13934
subst 14601 14618 14602 14678 14679
subst 14601 14602 12889 14617 14680
refl 14598
law 14682
subst 14600 14592 12889 14681 14683
+ 1 14595
= 14596 14685
refl 14593
law 14687
subst 14686 14591 13049 14669 14688
subst 14597 14598 14568 14684 14689
spec 13947 13049 13948
subst 14567 14593 14568 14690 14691
subst 14567 14568 12249 14590 14692
* 3451 891
* 3451 11450
= 14695 3456
= 11450 1
= 11450 4193
= 874 1
= 874 3706
refl 890
law 14701
subst 14700 763 3450 3508 14702
subst 14699 14148 12624 14174 14703
refl 891
law 14705
subst 14698 890 12624 14704 14706
subst 14697 13256 13049 13272 14707
refl 14694
law 14709
subst 14696 891 13049 14708 14710
* 1 11450
= 12239 14712
refl 12235
law 14714
subst 14713 875 3451 3513 14715
subst 14564 14694 14565 14711 14716
subst 14564 14565 12249 14693 14717
refl 14561
law 14719
subst 14563 12235 12249 14718 14720
+ 1 12239
= 12240 14722
= 12238 1
+ 17 13375
+ 17 14725
+ 17 14726
* 3450 14727
+ 117 12624
+ 117 14729
+ 117 14730
* 3450 14731
= 14732 1
+ 14727 14727
+ 14731 14731
= 14735 1
+ 14726 14727
+ 17 14737
+ 14730 14731
+ 117 14739
= 14740 118
= 14739 1
+ 14725 14727
+ 17 14743
+ 14729 14731
+ 117 14745
= 14746 118
= 14745 1
+ 13375 14727
+ 17 14749
+ 12624 14731
+ 117 14751
= 14752 118
= 14751 1
+ 17 13376
+ 17 14755
+ 17 14756
+ 117 14757
+ 117 12625
+ 117 14759
+ 117 14760
+ 132 14761
= 14762 1
+ 117 14756
+ 17 14764
+ 132 14760
+ 117 14766
= 14767 118
= 14766 1
+ 117 14755
+ 17 14770
+ 132 14759
+ 117 14772
= 14773 118
spec 12696 13376 12701
refl 14771
law 14776
subst 14774 14770 14422 14775 14777
spec 12696 14755 12701
subst 14769 14771 14423 14778 14779
refl 14765
law 14781
subst 14768 14764 14423 14780 14782
spec 12696 14756 12701
subst 14763 14765 14424 14783 14784
+ 117 14727
+ 117 14786
+ 132 14731
+ 132 14788
= 14789 133
= 14788 1
+ 117 14726
+ 17 14792
+ 132 14730
+ 117 14794
= 14795 118
= 14794 1
+ 117 14725
+ 17 14798
+ 132 14729
+ 117 14800
= 14801 118
spec 12696 13375 12701
refl 14799
law 14804
subst 14802 14798 14755 14803 14805
spec 12696 14725 12701
subst 14797 14799 14756 14806 14807
refl 14793
law 14809
subst 14796 14792 14756 14808 14810
spec 12696 14726 12701
subst 14791 14793 14757 14811 14812
refl 14787
law 14814
subst 14790 14786 14757 14813 14815
spec 14486 14727 14487
subst 14754 14787 14758 14816 14817
subst 14754 14758 14424 14785 14818
refl 14750
law 14820
subst 14753 14749 14424 14819 14821
+ 14729 1
+ 117 14484
= 14823 14824
spec 12569 13375 12570
spec 14825 14727 14826
subst 14748 14750 14425 14822 14827
refl 14744
law 14829
subst 14747 14743 14425 14828 14830
+ 14730 1
+ 117 14823
= 14832 14833
spec 12569 14725 12570
spec 14834 14727 14835
subst 14742 14744 14426 14831 14836
refl 14738
law 14838
subst 14741 14737 14426 14837 14839
+ 14731 1
+ 117 14832
= 14841 14842
spec 12569 14726 12570
spec 14843 14727 14844
subst 14736 14738 14427 14840 14845
* 51 14727
+ 14847 14847
* 51 14731
+ 14849 14849
= 14850 1
+ 14727 14847
+ 14731 14849
= 14853 14841
= 14849 1
* 51 14726
+ 3578 14856
* 51 14730
+ 765 14858
= 14859 1
+ 17 14856
+ 117 14858
= 14862 118
= 14858 1
* 51 14725
+ 3578 14865
* 51 14729
+ 765 14867
= 14868 1
+ 17 14865
+ 117 14867
= 14871 118
= 14867 1
* 51 13375
+ 3578 14874
* 51 12624
+ 765 14876
= 14877 1
+ 17 14874
+ 117 14876
= 14880 118
= 14876 1
* 51 133
+ 14119 55
= 14883 14884
spec 14654 117 14655
spec 14885 117 14886
subst 14882 13911 13375 14340 14887
refl 14879
law 14889
subst 14881 14874 13375 14888 14890
+ 1 14876
= 14877 14892
refl 14875
law 14894
subst 14893 3578 17 13916 14895
subst 14878 14879 14725 14891 14896
* 51 118
+ 765 55
= 14898 14899
spec 14654 17 14655
spec 14900 13375 14901
subst 14873 14875 14725 14897 14902
refl 14870
law 14904
subst 14872 14865 14725 14903 14905
+ 1 14867
= 14868 14907
refl 14866
law 14909
subst 14908 3578 17 13916 14910
subst 14869 14870 14726 14906 14911
spec 14900 14725 14901
subst 14864 14866 14726 14912 14913
refl 14861
law 14915
subst 14863 14856 14726 14914 14916
+ 1 14858
= 14859 14918
refl 14857
law 14920
subst 14919 3578 17 13916 14921
subst 14860 14861 14727 14917 14922
spec 14900 14726 14901
subst 14855 14857 14727 14923 14924
refl 14852
law 14926
subst 14854 14847 14727 14925 14927
+ 1 14849
= 14850 14929
refl 14848
law 14931
subst 14930 14847 14727 14925 14932
subst 14851 14852 14734 14928 14933
spec 13928 14727 13934
subst 14733 14848 14734 14934 14935
subst 14733 14734 14427 14846 14936
* 3450 2034
* 3450 11463
= 14939 13926
= 11463 1
+ 13375 13370
+ 12624 13376
= 14943 1
+ 17 1721
+ 17 14945
+ 117 14946
+ 117 132
+ 117 14948
+ 117 14949
+ 132 14950
= 14951 1
+ 117 14945
+ 17 14953
+ 132 14949
+ 117 14955
= 14956 118
= 14955 1
+ 117 1721
+ 17 14959
+ 132 14948
+ 117 14961
= 14962 118
spec 12696 117 12701
refl 14960
law 14965
subst 14963 14959 14725 14964 14966
spec 12696 1721 12701
subst 14958 14960 14726 14967 14968
refl 14954
law 14970
subst 14957 14953 14726 14969 14971
spec 12696 14945 12701
subst 14952 14954 14727 14972 14973
+ 117 13370
+ 117 14975
+ 132 13376
+ 132 14977
= 14978 133
= 14977 1
+ 117 13369
+ 17 14981
+ 132 13375
+ 117 14983
= 14984 118
= 14983 1
+ 17 1752
+ 132 117
+ 117 14988
= 14989 118
= 133 12619
spec 15 117 2936
spec 14991 17 14992
refl 14987
law 14994
subst 14990 1752 1721 14993 14995
spec 12696 17 12701
subst 14986 14987 14945 14996 14997
refl 14982
law 14999
subst 14985 14981 14945 14998 15000
spec 12696 13369 12701
subst 14980 14982 14946 15001 15002
refl 14976
law 15004
subst 14979 14975 14946 15003 15005
spec 14486 13370 14487
subst 14944 14976 14947 15006 15007
subst 14944 14947 14727 14974 15008
+ 13375 2033
+ 12624 11462
= 15011 14484
= 11462 1
= 11462 13996
refl 2033
law 15015
subst 15014 875 3451 3513 15016
subst 15013 13892 13370 13950 15017
refl 15010
law 15019
subst 15012 2033 13370 15018 15020
+ 1 11462
= 11463 15022
= 890 1
= 890 14354
refl 2032
law 15026
subst 15025 763 3450 3508 15027
subst 15024 13903 13375 14342 15028
refl 2034
law 15030
subst 15023 2032 13375 15029 15031
subst 14941 15010 14942 15021 15032
subst 14941 14942 14727 15009 15033
refl 14938
law 15035
subst 14940 2034 14727 15034 15036
* 1 11463
= 12238 15038
refl 12234
law 15040
subst 15039 763 3450 3508 15041
subst 14724 14938 14728 15037 15042
subst 14724 14728 14427 14937 15043
refl 12236
law 15045
subst 14723 12234 14427 15044 15046
subst 12241 14561 14428 14721 15047
subst 12241 14428 12259 14560 15048
subst 12241 12259 12237 14421 15049
* 763 11441
* 875 11547
+ 15051 15052
+ 15053 3188
= 4458 15054
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
all 15059
imp 15060 89
* 763 877
* 875 2045
+ 15062 15063
+ 12174 369
* 875 11472
+ 15051 15066
= 15067 1
+ 132 12639
+ 132 15069
+ 132 15070
+ 132 15071
+ 132 15072
+ 132 15073
+ 117 15074
+ 117 15075
+ 117 15076
+ 17 15077
+ 17 15078
+ 17 15079
+ 17 15080
+ 17 15081
+ 17 15082
+ 12263 517
= 1 15084
= 15084 1
+ 12272 369
+ 12290 517
= 15088 1
+ 12271 369
+ 17 15090
+ 12289 517
+ 117 15092
= 15093 118
= 15092 1
+ 12270 369
+ 17 15096
+ 12288 517
+ 117 15098
= 15099 118
= 15098 1
+ 12269 369
+ 17 15102
+ 12287 517
+ 117 15104
= 15105 118
= 15104 1
+ 12268 369
+ 17 15108
+ 12286 517
+ 117 15110
= 15111 118
= 15110 1
+ 12267 369
+ 17 15114
+ 12285 517
+ 117 15116
= 15117 118
= 15116 1
+ 12252 369
+ 17 15120
+ 12284 517
+ 117 15122
= 15123 118
= 15122 1
+ 12251 369
+ 117 15126
+ 12283 517
+ 132 15128
= 15129 133
= 15128 1
+ 12250 369
+ 117 15132
+ 12282 517
+ 132 15134
= 15135 133
= 15134 1
+ 12249 369
+ 117 15138
+ 12281 517
+ 132 15140
= 15141 133
= 15140 1
+ 12248 369
+ 132 15144
+ 12280 517
+ 369 15146
= 15147 4117
= 15146 1
+ 12247 369
+ 132 15150
+ 12279 517
+ 369 15152
= 15153 4117
= 15152 1
+ 12246 369
+ 132 15156
+ 12278 517
+ 369 15158
= 15159 4117
= 15158 1
+ 12245 369
+ 132 15162
+ 12277 517
+ 369 15164
= 15165 4117
= 15164 1
+ 12244 369
+ 132 15168
+ 12276 517
+ 369 15170
= 15171 4117
= 15170 1
+ 12243 369
+ 132 15174
+ 12275 517
+ 369 15176
= 15177 4117
= 15176 1
+ 12242 369
+ 369 15180
+ 12274 517
+ 517 15182
= 15183 4193
spec 12443 369 12448
refl 15181
law 15186
subst 15184 15180 12243 15185 15187
spec 12457 369 12458
subst 15179 15181 12639 15188 15189
refl 15175
law 15191
subst 15178 15174 12639 15190 15192
spec 12467 369 12473
subst 15173 15175 15069 15193 15194
refl 15169
law 15196
subst 15172 15168 15069 15195 15197
spec 12482 369 12483
subst 15167 15169 15070 15198 15199
refl 15163
law 15201
subst 15166 15162 15070 15200 15202
spec 12492 369 12493
subst 15161 15163 15071 15203 15204
refl 15157
law 15206
subst 15160 15156 15071 15205 15207
spec 12502 369 12503
subst 15155 15157 15072 15208 15209
refl 15151
law 15211
subst 15154 15150 15072 15210 15212
spec 12512 369 12513
subst 15149 15151 15073 15213 15214
refl 15145
law 15216
subst 15148 15144 15073 15215 15217
spec 12522 369 12523
subst 15143 15145 15074 15218 15219
refl 15139
law 15221
subst 15142 15138 15074 15220 15222
spec 12532 369 12538
subst 15137 15139 15075 15223 15224
refl 15133
law 15226
subst 15136 15132 15075 15225 15227
spec 12546 369 12547
subst 15131 15133 15076 15228 15229
refl 15127
law 15231
subst 15130 15126 15076 15230 15232
spec 12555 369 12556
subst 15125 15127 15077 15233 15234
refl 15121
law 15236
subst 15124 15120 15077 15235 15237
spec 12564 369 12571
subst 15119 15121 15078 15238 15239
refl 15115
law 15241
subst 15118 15114 15078 15240 15242
spec 12579 369 12580
subst 15113 15115 15079 15243 15244
refl 15109
law 15246
subst 15112 15108 15079 15245 15247
spec 12588 369 12589
subst 15107 15109 15080 15248 15249
refl 15103
law 15251
subst 15106 15102 15080 15250 15252
spec 12597 369 12598
subst 15101 15103 15081 15253 15254
refl 15097
law 15256
subst 15100 15096 15081 15255 15257
spec 12606 369 12607
subst 15095 15097 15082 15258 15259
refl 15091
law 15261
subst 15094 15090 15082 15260 15262
spec 12615 369 12616
subst 15089 15091 15083 15263 15264
= 15084 5505
refl 15065
law 15267
subst 15266 12174 12272 14416 15268
subst 15086 15087 15083 15265 15269
subst 15085 15065 15083 15270 15268
+ 17 14757
+ 17 15272
+ 17 15273
+ 15074 15274
+ 517 12275
+ 369 15276
+ 369 15277
+ 369 15278
+ 369 15279
+ 369 15280
+ 369 15281
+ 117 14761
+ 117 15283
+ 117 15284
+ 15282 15285
= 15286 1
+ 117 15073
+ 117 15288
+ 117 15289
+ 17 15290
+ 17 15291
+ 17 15292
+ 17 15293
+ 17 15294
+ 17 15295
+ 132 15296
+ 132 15281
+ 132 15298
+ 132 15299
+ 117 15300
+ 117 15301
+ 117 15302
+ 117 15303
+ 117 15304
+ 117 15305
+ 369 15306
= 15307 1
+ 132 15295
+ 17 15309
+ 369 15305
+ 117 15311
= 15312 118
= 15311 1
+ 132 15294
+ 17 15315
+ 369 15304
+ 117 15317
= 15318 118
= 15317 1
+ 132 15293
+ 17 15321
+ 369 15303
+ 117 15323
= 15324 118
= 15323 1
+ 132 15292
+ 17 15327
+ 369 15302
+ 117 15329
= 15330 118
= 15329 1
+ 132 15291
+ 17 15333
+ 369 15301
+ 117 15335
= 15336 118
= 15335 1
+ 132 15290
+ 17 15339
+ 369 15300
+ 117 15341
= 15342 118
= 15341 1
+ 132 15289
+ 117 15345
+ 369 15299
+ 132 15347
= 15348 133
= 15347 1
+ 132 15288
+ 117 15351
+ 369 15298
+ 132 15353
= 15354 133
spec 12351 15073 12357
refl 15352
law 15357
subst 15355 15351 15075 15356 15358
spec 12351 15288 12357
subst 15350 15352 15076 15359 15360
refl 15346
law 15362
subst 15349 15345 15076 15361 15363
spec 12351 15289 12357
subst 15344 15346 15077 15364 15365
refl 15340
law 15367
subst 15343 15339 15077 15366 15368
spec 13428 15290 13429
subst 15338 15340 15078 15369 15370
refl 15334
law 15372
subst 15337 15333 15078 15371 15373
spec 13428 15291 13429
subst 15332 15334 15079 15374 15375
refl 15328
law 15377
subst 15331 15327 15079 15376 15378
spec 13428 15292 13429
subst 15326 15328 15080 15379 15380
refl 15322
law 15382
subst 15325 15321 15080 15381 15383
spec 13428 15293 13429
subst 15320 15322 15081 15384 15385
refl 15316
law 15387
subst 15319 15315 15081 15386 15388
spec 13428 15294 13429
subst 15314 15316 15082 15389 15390
refl 15310
law 15392
subst 15313 15309 15082 15391 15393
spec 13428 15295 13429
subst 15308 15310 15083 15394 15395
+ 15073 15274
+ 132 15397
+ 15281 15285
+ 369 15399
= 15400 4117
= 15399 1
+ 117 15072
+ 117 15403
+ 117 15404
+ 17 15405
+ 17 15406
+ 17 15407
+ 17 15408
+ 17 15409
+ 17 15410
+ 132 15411
+ 132 15280
+ 132 15413
+ 132 15414
+ 117 15415
+ 117 15416
+ 117 15417
+ 117 15418
+ 117 15419
+ 117 15420
+ 369 15421
= 15422 1
+ 132 15410
+ 17 15424
+ 369 15420
+ 117 15426
= 15427 118
= 15426 1
+ 132 15409
+ 17 15430
+ 369 15419
+ 117 15432
= 15433 118
= 15432 1
+ 132 15408
+ 17 15436
+ 369 15418
+ 117 15438
= 15439 118
= 15438 1
+ 132 15407
+ 17 15442
+ 369 15417
+ 117 15444
= 15445 118
= 15444 1
+ 132 15406
+ 17 15448
+ 369 15416
+ 117 15450
= 15451 118
= 15450 1
+ 132 15405
+ 17 15454
+ 369 15415
+ 117 15456
= 15457 118
= 15456 1
+ 132 15404
+ 117 15460
+ 369 15414
+ 132 15462
= 15463 133
= 15462 1
+ 132 15403
+ 117 15466
+ 369 15413
+ 132 15468
= 15469 133
spec 12351 15072 12357
refl 15467
law 15472
subst 15470 15466 15288 15471 15473
spec 12351 15403 12357
subst 15465 15467 15289 15474 15475
refl 15461
law 15477
subst 15464 15460 15289 15476 15478
spec 12351 15404 12357
subst 15459 15461 15290 15479 15480
refl 15455
law 15482
subst 15458 15454 15290 15481 15483
spec 13428 15405 13429
subst 15453 15455 15291 15484 15485
refl 15449
law 15487
subst 15452 15448 15291 15486 15488
spec 13428 15406 13429
subst 15447 15449 15292 15489 15490
refl 15443
law 15492
subst 15446 15442 15292 15491 15493
spec 13428 15407 13429
subst 15441 15443 15293 15494 15495
refl 15437
law 15497
subst 15440 15436 15293 15496 15498
spec 13428 15408 13429
subst 15435 15437 15294 15499 15500
refl 15431
law 15502
subst 15434 15430 15294 15501 15503
spec 13428 15409 13429
subst 15429 15431 15295 15504 15505
refl 15425
law 15507
subst 15428 15424 15295 15506 15508
spec 13428 15410 13429
subst 15423 15425 15296 15509 15510
+ 15072 15274
+ 132 15512
+ 15280 15285
+ 369 15514
= 15515 4117
= 15514 1
+ 117 15071
+ 117 15518
+ 117 15519
+ 17 15520
+ 17 15521
+ 17 15522
+ 17 15523
+ 17 15524
+ 17 15525
+ 132 15526
+ 132 15279
+ 132 15528
+ 132 15529
+ 117 15530
+ 117 15531
+ 117 15532
+ 117 15533
+ 117 15534
+ 117 15535
+ 369 15536
= 15537 1
+ 132 15525
+ 17 15539
+ 369 15535
+ 117 15541
= 15542 118
= 15541 1
+ 132 15524
+ 17 15545
+ 369 15534
+ 117 15547
= 15548 118
= 15547 1
+ 132 15523
+ 17 15551
+ 369 15533
+ 117 15553
= 15554 118
= 15553 1
+ 132 15522
+ 17 15557
+ 369 15532
+ 117 15559
= 15560 118
= 15559 1
+ 132 15521
+ 17 15563
+ 369 15531
+ 117 15565
= 15566 118
= 15565 1
+ 132 15520
+ 17 15569
+ 369 15530
+ 117 15571
= 15572 118
= 15571 1
+ 132 15519
+ 117 15575
+ 369 15529
+ 132 15577
= 15578 133
= 15577 1
+ 132 15518
+ 117 15581
+ 369 15528
+ 132 15583
= 15584 133
spec 12351 15071 12357
refl 15582
law 15587
subst 15585 15581 15403 15586 15588
spec 12351 15518 12357
subst 15580 15582 15404 15589 15590
refl 15576
law 15592
subst 15579 15575 15404 15591 15593
spec 12351 15519 12357
subst 15574 15576 15405 15594 15595
refl 15570
law 15597
subst 15573 15569 15405 15596 15598
spec 13428 15520 13429
subst 15568 15570 15406 15599 15600
refl 15564
law 15602
subst 15567 15563 15406 15601 15603
spec 13428 15521 13429
subst 15562 15564 15407 15604 15605
refl 15558
law 15607
subst 15561 15557 15407 15606 15608
spec 13428 15522 13429
subst 15556 15558 15408 15609 15610
refl 15552
law 15612
subst 15555 15551 15408 15611 15613
spec 13428 15523 13429
subst 15550 15552 15409 15614 15615
refl 15546
law 15617
subst 15549 15545 15409 15616 15618
spec 13428 15524 13429
subst 15544 15546 15410 15619 15620
refl 15540
law 15622
subst 15543 15539 15410 15621 15623
spec 13428 15525 13429
subst 15538 15540 15411 15624 15625
+ 15071 15274
+ 132 15627
+ 15279 15285
+ 369 15629
= 15630 4117
= 15629 1
+ 117 15070
+ 117 15633
+ 117 15634
+ 17 15635
+ 17 15636
+ 17 15637
+ 17 15638
+ 17 15639
+ 17 15640
+ 132 15641
+ 132 15278
+ 132 15643
+ 132 15644
+ 117 15645
+ 117 15646
+ 117 15647
+ 117 15648
+ 117 15649
+ 117 15650
+ 369 15651
= 15652 1
+ 132 15640
+ 17 15654
+ 369 15650
+ 117 15656
= 15657 118
= 15656 1
+ 132 15639
+ 17 15660
+ 369 15649
+ 117 15662
= 15663 118
= 15662 1
+ 132 15638
+ 17 15666
+ 369 15648
+ 117 15668
= 15669 118
= 15668 1
+ 132 15637
+ 17 15672
+ 369 15647
+ 117 15674
= 15675 118
= 15674 1
+ 132 15636
+ 17 15678
+ 369 15646
+ 117 15680
= 15681 118
= 15680 1
+ 132 15635
+ 17 15684
+ 369 15645
+ 117 15686
= 15687 118
= 15686 1
+ 132 15634
+ 117 15690
+ 369 15644
+ 132 15692
= 15693 133
= 15692 1
+ 132 15633
+ 117 15696
+ 369 15643
+ 132 15698
= 15699 133
spec 12351 15070 12357
refl 15697
law 15702
subst 15700 15696 15518 15701 15703
spec 12351 15633 12357
subst 15695 15697 15519 15704 15705
refl 15691
law 15707
subst 15694 15690 15519 15706 15708
spec 12351 15634 12357
subst 15689 15691 15520 15709 15710
refl 15685
law 15712
subst 15688 15684 15520 15711 15713
spec 13428 15635 13429
subst 15683 15685 15521 15714 15715
refl 15679
law 15717
subst 15682 15678 15521 15716 15718
spec 13428 15636 13429
subst 15677 15679 15522 15719 15720
refl 15673
law 15722
subst 15676 15672 15522 15721 15723
spec 13428 15637 13429
subst 15671 15673 15523 15724 15725
refl 15667
law 15727
subst 15670 15666 15523 15726 15728
spec 13428 15638 13429
subst 15665 15667 15524 15729 15730
refl 15661
law 15732
subst 15664 15660 15524 15731 15733
spec 13428 15639 13429
subst 15659 15661 15525 15734 15735
refl 15655
law 15737
subst 15658 15654 15525 15736 15738
spec 13428 15640 13429
subst 15653 15655 15526 15739 15740
+ 15070 15274
+ 132 15742
+ 15278 15285
+ 369 15744
= 15745 4117
= 15744 1
+ 117 15069
+ 117 15748
+ 117 15749
+ 17 15750
+ 17 15751
+ 17 15752
+ 17 15753
+ 17 15754
+ 17 15755
+ 132 15756
+ 132 15277
+ 132 15758
+ 132 15759
+ 117 15760
+ 117 15761
+ 117 15762
+ 117 15763
+ 117 15764
+ 117 15765
+ 369 15766
= 15767 1
+ 132 15755
+ 17 15769
+ 369 15765
+ 117 15771
= 15772 118
= 15771 1
+ 132 15754
+ 17 15775
+ 369 15764
+ 117 15777
= 15778 118
= 15777 1
+ 132 15753
+ 17 15781
+ 369 15763
+ 117 15783
= 15784 118
= 15783 1
+ 132 15752
+ 17 15787
+ 369 15762
+ 117 15789
= 15790 118
= 15789 1
+ 132 15751
+ 17 15793
+ 369 15761
+ 117 15795
= 15796 118
= 15795 1
+ 132 15750
+ 17 15799
+ 369 15760
+ 117 15801
= 15802 118
= 15801 1
+ 132 15749
+ 117 15805
+ 369 15759
+ 132 15807
= 15808 133
= 15807 1
+ 132 15748
+ 117 15811
+ 369 15758
+ 132 15813
= 15814 133
spec 12351 15069 12357
refl 15812
law 15817
subst 15815 15811 15633 15816 15818
spec 12351 15748 12357
subst 15810 15812 15634 15819 15820
refl 15806
law 15822
subst 15809 15805 15634 15821 15823
spec 12351 15749 12357
subst 15804 15806 15635 15824 15825
refl 15800
law 15827
subst 15803 15799 15635 15826 15828
spec 13428 15750 13429
subst 15798 15800 15636 15829 15830
refl 15794
law 15832
subst 15797 15793 15636 15831 15833
spec 13428 15751 13429
subst 15792 15794 15637 15834 15835
refl 15788
law 15837
subst 15791 15787 15637 15836 15838
spec 13428 15752 13429
subst 15786 15788 15638 15839 15840
refl 15782
law 15842
subst 15785 15781 15638 15841 15843
spec 13428 15753 13429
subst 15780 15782 15639 15844 15845
refl 15776
law 15847
subst 15779 15775 15639 15846 15848
spec 13428 15754 13429
subst 15774 15776 15640 15849 15850
refl 15770
law 15852
subst 15773 15769 15640 15851 15853
spec 13428 15755 13429
subst 15768 15770 15641 15854 15855
+ 15069 15274
+ 132 15857
+ 15277 15285
+ 369 15859
= 15860 4117
= 15859 1
+ 17 13471
+ 17 15863
+ 17 15864
+ 17 15865
+ 17 15866
+ 17 15867
+ 132 15868
+ 132 15276
+ 132 15870
+ 132 15871
+ 117 15872
+ 117 15873
+ 117 15874
+ 117 15875
+ 117 15876
+ 117 15877
+ 369 15878
= 15879 1
+ 132 15867
+ 17 15881
+ 369 15877
+ 117 15883
= 15884 118
= 15883 1
+ 132 15866
+ 17 15887
+ 369 15876
+ 117 15889
= 15890 118
= 15889 1
+ 132 15865
+ 17 15893
+ 369 15875
+ 117 15895
= 15896 118
= 15895 1
+ 132 15864
+ 17 15899
+ 369 15874
+ 117 15901
= 15902 118
= 15901 1
+ 132 15863
+ 17 15905
+ 369 15873
+ 117 15907
= 15908 118
= 15907 1
+ 132 13471
+ 17 15911
+ 369 15872
+ 117 15913
= 15914 118
= 15913 1
+ 132 13470
+ 117 15917
+ 369 15871
+ 132 15919
= 15920 133
= 15919 1
+ 132 13469
+ 117 15923
+ 369 15870
+ 132 15925
= 15926 133
spec 12351 12639 12357
refl 15924
law 15929
subst 15927 15923 15748 15928 15930
spec 12351 13469 12357
subst 15922 15924 15749 15931 15932
refl 15918
law 15934
subst 15921 15917 15749 15933 15935
spec 12351 13470 12357
subst 15916 15918 15750 15936 15937
refl 15912
law 15939
subst 15915 15911 15750 15938 15940
spec 13428 13471 13429
subst 15910 15912 15751 15941 15942
refl 15906
law 15944
subst 15909 15905 15751 15943 15945
spec 13428 15863 13429
subst 15904 15906 15752 15946 15947
refl 15900
law 15949
subst 15903 15899 15752 15948 15950
spec 13428 15864 13429
subst 15898 15900 15753 15951 15952
refl 15894
law 15954
subst 15897 15893 15753 15953 15955
spec 13428 15865 13429
subst 15892 15894 15754 15956 15957
refl 15888
law 15959
subst 15891 15887 15754 15958 15960
spec 13428 15866 13429
subst 15886 15888 15755 15961 15962
refl 15882
law 15964
subst 15885 15881 15755 15963 15965
spec 13428 15867 13429
subst 15880 15882 15756 15966 15967
+ 12639 15274
+ 132 15969
+ 15276 15285
+ 369 15971
= 15972 4117
= 15971 1
+ 17 12623
+ 17 15975
+ 17 15976
+ 17 15977
+ 17 15978
+ 17 15979
+ 369 15980
+ 117 12638
+ 117 15982
+ 117 15983
+ 117 15984
+ 117 15985
+ 117 15986
+ 517 15987
= 15988 1
+ 369 15979
+ 17 15990
+ 517 15986
+ 117 15992
= 15993 118
= 15992 1
+ 369 15978
+ 17 15996
+ 517 15985
+ 117 15998
= 15999 118
= 15998 1
+ 369 15977
+ 17 16002
+ 517 15984
+ 117 16004
= 16005 118
= 16004 1
+ 369 15976
+ 17 16008
+ 517 15983
+ 117 16010
= 16011 118
= 16010 1
+ 369 15975
+ 17 16014
+ 517 15982
+ 117 16016
= 16017 118
= 16016 1
+ 17 13564
+ 517 12638
+ 117 16021
= 16022 118
= 16021 1
+ 517 12637
+ 132 16025
= 16026 133
= 16025 1
+ 517 12636
+ 132 16029
= 16030 133
spec 12414 12243 12420
refl 13577
law 16033
subst 16031 13576 13469 16032 16034
spec 12414 12401 12420
subst 16028 13577 13470 16035 16036
refl 13571
law 16038
subst 16027 13570 13470 16037 16039
spec 12414 12622 12420
subst 16024 13571 13471 16040 16041
refl 16020
law 16043
subst 16023 13564 13471 16042 16044
spec 13013 12623 13014
subst 16019 16020 15863 16045 16046
refl 16015
law 16048
subst 16018 16014 15863 16047 16049
spec 13013 15975 13014
subst 16013 16015 15864 16050 16051
refl 16009
law 16053
subst 16012 16008 15864 16052 16054
spec 13013 15976 13014
subst 16007 16009 15865 16055 16056
refl 16003
law 16058
subst 16006 16002 15865 16057 16059
spec 13013 15977 13014
subst 16001 16003 15866 16060 16061
refl 15997
law 16063
subst 16000 15996 15866 16062 16064
spec 13013 15978 13014
subst 15995 15997 15867 16065 16066
refl 15991
law 16068
subst 15994 15990 15867 16067 16069
spec 13013 15979 13014
subst 15989 15991 15868 16070 16071
+ 12243 15274
+ 369 16073
+ 12275 15285
+ 517 16075
= 16076 4193
= 16075 1
+ 17 13619
+ 17 16079
+ 17 16080
+ 17 16081
+ 17 16082
+ 17 16083
+ 369 16084
+ 117 14240
+ 117 16086
+ 117 16087
+ 117 16088
+ 117 16089
+ 117 16090
+ 517 16091
= 16092 1
+ 369 16083
+ 17 16094
+ 517 16090
+ 117 16096
= 16097 118
= 16096 1
+ 369 16082
+ 17 16100
+ 517 16089
+ 117 16102
= 16103 118
= 16102 1
+ 369 16081
+ 17 16106
+ 517 16088
+ 117 16108
= 16109 118
= 16108 1
+ 369 16080
+ 17 16112
+ 517 16087
+ 117 16114
= 16115 118
= 16114 1
+ 369 16079
+ 17 16118
+ 517 16086
+ 117 16120
= 16121 118
= 16120 1
+ 17 13639
+ 117 14241
= 16125 118
refl 16124
law 16127
subst 16126 13639 12623 14259 16128
spec 13013 13619 13014
subst 16123 16124 15975 16129 16130
refl 16119
law 16132
subst 16122 16118 15975 16131 16133
spec 13013 16079 13014
subst 16117 16119 15976 16134 16135
refl 16113
law 16137
subst 16116 16112 15976 16136 16138
spec 13013 16080 13014
subst 16111 16113 15977 16139 16140
refl 16107
law 16142
subst 16110 16106 15977 16141 16143
spec 13013 16081 13014
subst 16105 16107 15978 16144 16145
refl 16101
law 16147
subst 16104 16100 15978 16146 16148
spec 13013 16082 13014
subst 16099 16101 15979 16149 16150
refl 16095
law 16152
subst 16098 16094 15979 16151 16153
spec 13013 16083 13014
subst 16093 16095 15980 16154 16155
+ 12242 15274
+ 369 16157
+ 12274 15285
+ 517 16159
= 16160 4193
= 16159 1
+ 17 13692
+ 17 16163
+ 17 16164
+ 17 16165
+ 17 16166
+ 17 16167
+ 369 16168
+ 117 14268
+ 117 16170
+ 117 16171
+ 117 16172
+ 117 16173
+ 117 16174
+ 517 16175
= 16176 1
+ 369 16167
+ 17 16178
+ 517 16174
+ 117 16180
= 16181 118
= 16180 1
+ 369 16166
+ 17 16184
+ 517 16173
+ 117 16186
= 16187 118
= 16186 1
+ 369 16165
+ 17 16190
+ 517 16172
+ 117 16192
= 16193 118
= 16192 1
+ 369 16164
+ 17 16196
+ 517 16171
+ 117 16198
= 16199 118
= 16198 1
+ 369 16163
+ 17 16202
+ 517 16170
+ 117 16204
= 16205 118
= 16204 1
+ 17 13712
+ 117 14269
= 16209 118
refl 16208
law 16211
subst 16210 13712 13619 14287 16212
spec 13013 13692 13014
subst 16207 16208 16079 16213 16214
refl 16203
law 16216
subst 16206 16202 16079 16215 16217
spec 13013 16163 13014
subst 16201 16203 16080 16218 16219
refl 16197
law 16221
subst 16200 16196 16080 16220 16222
spec 13013 16164 13014
subst 16195 16197 16081 16223 16224
refl 16191
law 16226
subst 16194 16190 16081 16225 16227
spec 13013 16165 13014
subst 16189 16191 16082 16228 16229
refl 16185
law 16231
subst 16188 16184 16082 16230 16232
spec 13013 16166 13014
subst 16183 16185 16083 16233 16234
refl 16179
law 16236
subst 16182 16178 16083 16235 16237
spec 13013 16167 13014
subst 16177 16179 16084 16238 16239
+ 369 15274
+ 369 16241
+ 517 15285
+ 517 16243
= 16244 4193
= 16243 1
+ 369 15273
+ 17 16247
+ 517 15284
+ 117 16249
= 16250 118
= 16249 1
+ 369 15272
+ 17 16253
+ 517 15283
+ 117 16255
= 16256 118
= 16255 1
+ 369 14757
+ 17 16259
+ 517 14761
+ 117 16261
= 16262 118
= 16261 1
+ 369 14756
+ 17 16265
+ 517 14760
+ 117 16267
= 16268 118
= 16267 1
+ 369 14755
+ 17 16271
+ 517 14759
+ 117 16273
= 16274 118
= 16273 1
+ 17 13772
+ 117 14289
= 16278 118
refl 16277
law 16280
subst 16279 13772 13692 14308 16281
spec 13013 13376 13014
subst 16276 16277 16163 16282 16283
refl 16272
law 16285
subst 16275 16271 16163 16284 16286
spec 13013 14755 13014
subst 16270 16272 16164 16287 16288
refl 16266
law 16290
subst 16269 16265 16164 16289 16291
spec 13013 14756 13014
subst 16264 16266 16165 16292 16293
refl 16260
law 16295
subst 16263 16259 16165 16294 16296
spec 13013 14757 13014
subst 16258 16260 16166 16297 16298
refl 16254
law 16300
subst 16257 16253 16166 16299 16301
spec 13013 15272 13014
subst 16252 16254 16167 16302 16303
refl 16248
law 16305
subst 16251 16247 16167 16304 16306
spec 13013 15273 13014
subst 16246 16248 16168 16307 16308
refl 16242
law 16310
subst 16245 16241 16168 16309 16311
spec 12443 15274 12448
subst 16162 16242 16169 16312 16313
subst 16162 16169 16084 16240 16314
refl 16158
law 16316
subst 16161 16157 16084 16315 16317
spec 12457 15274 12458
subst 16078 16158 16085 16318 16319
subst 16078 16085 15980 16156 16320
refl 16074
law 16322
subst 16077 16073 15980 16321 16323
+ 15276 1
+ 517 12455
= 16325 16326
spec 12446 12243 12447
spec 16327 15274 16328
subst 15974 16074 15981 16324 16329
subst 15974 15981 15868 16072 16330
refl 15970
law 16332
subst 15973 15969 15868 16331 16333
+ 15277 1
+ 369 16325
= 16335 16336
spec 12471 12639 12472
spec 16337 15274 16338
subst 15862 15970 15869 16334 16339
subst 15862 15869 15756 15968 16340
refl 15858
law 16342
subst 15861 15857 15756 16341 16343
+ 15278 1
+ 369 16335
= 16345 16346
spec 12471 15069 12472
spec 16347 15274 16348
subst 15747 15858 15757 16344 16349
subst 15747 15757 15641 15856 16350
refl 15743
law 16352
subst 15746 15742 15641 16351 16353
+ 15279 1
+ 369 16345
= 16355 16356
spec 12471 15070 12472
spec 16357 15274 16358
subst 15632 15743 15642 16354 16359
subst 15632 15642 15526 15741 16360
refl 15628
law 16362
subst 15631 15627 15526 16361 16363
+ 15280 1
+ 369 16355
= 16365 16366
spec 12471 15071 12472
spec 16367 15274 16368
subst 15517 15628 15527 16364 16369
subst 15517 15527 15411 15626 16370
refl 15513
law 16372
subst 15516 15512 15411 16371 16373
+ 15281 1
+ 369 16365
= 16375 16376
spec 12471 15072 12472
spec 16377 15274 16378
subst 15402 15513 15412 16374 16379
subst 15402 15412 15296 15511 16380
refl 15398
law 16382
subst 15401 15397 15296 16381 16383
+ 15282 1
+ 369 16375
= 16385 16386
spec 12471 15073 12472
spec 16387 15274 16388
subst 15287 15398 15297 16384 16389
subst 15287 15297 15083 15396 16390
+ 15074 15063
+ 15282 15066
= 16393 16385
= 15066 1
* 3451 14945
* 3451 14949
= 16397 1
+ 17 14727
+ 14945 16399
+ 117 14731
+ 14949 16401
= 16402 1
+ 1721 16399
+ 17 16404
+ 14948 16401
+ 117 16406
= 16407 118
= 16406 1
+ 117 16399
+ 17 16410
+ 132 16401
+ 117 16412
= 16413 118
= 16412 1
+ 17 14786
+ 117 14788
= 16417 118
refl 16416
law 16419
subst 16418 14786 14757 14813 16420
spec 12696 14727 12701
subst 16415 16416 15272 16421 16422
refl 16411
law 16424
subst 16414 16410 15272 16423 16425
+ 14948 1
= 16427 12695
spec 12569 117 12570
spec 16428 16399 16429
subst 16409 16411 15273 16426 16430
refl 16405
law 16432
subst 16408 16404 15273 16431 16433
+ 14949 1
+ 117 16427
= 16435 16436
spec 12569 1721 12570
spec 16437 16399 16438
subst 16403 16405 15274 16434 16439
* 51 14945
* 3450 14945
+ 16441 16442
* 51 14949
* 3450 14949
+ 16444 16445
= 16446 1
+ 14945 16442
+ 14949 16445
= 16449 16435
= 16445 1
+ 14945 14945
+ 14949 14949
= 16453 1
+ 1721 14945
+ 17 16455
+ 14948 14949
+ 117 16457
= 16458 118
= 16457 1
spec 16428 14945 16429
subst 16460 14954 14727 14972 16461
refl 16456
law 16463
subst 16459 16455 14727 16462 16464
spec 16437 14945 16438
subst 16454 16456 16399 16465 16466
+ 16441 16441
+ 16444 16444
= 16469 1
+ 14945 16441
+ 14949 16444
= 16472 16435
= 16444 1
* 51 1721
+ 3578 16475
* 51 14948
+ 765 16477
= 16478 1
+ 17 16475
+ 117 16477
= 16481 118
= 16477 1
+ 3578 765
+ 765 14119
= 16485 1
+ 17 765
+ 117 14119
= 16488 118
refl 16487
law 16490
subst 16489 765 117 14331 16491
= 16485 14335
refl 16484
law 16494
subst 16493 3578 17 13916 16495
subst 16486 16487 1721 16492 16496
spec 14900 117 14901
subst 16483 16484 1721 16497 16498
refl 16480
law 16500
subst 16482 16475 1721 16499 16501
+ 1 16477
= 16478 16503
refl 16476
law 16505
subst 16504 3578 17 13916 16506
subst 16479 16480 14945 16502 16507
spec 14900 1721 14901
subst 16474 16476 14945 16508 16509
refl 16471
law 16511
subst 16473 16441 14945 16510 16512
+ 1 16444
= 16469 16514
refl 16468
law 16516
subst 16515 16441 14945 16510 16517
subst 16470 16471 16452 16513 16518
spec 13928 14945 13934
subst 16451 16468 16452 16519 16520
subst 16451 16452 16399 16467 16521
refl 16448
law 16523
subst 16450 16442 16399 16522 16524
+ 1 16445
= 16446 16526
refl 16443
law 16528
subst 16527 16441 14945 16510 16529
subst 16447 16448 16400 16525 16530
spec 13947 14945 13948
subst 16398 16443 16400 16531 16532
subst 16398 16400 15274 16440 16533
* 3451 2045
* 3451 11472
= 16536 3456
= 11472 1
= 11472 133
= 2032 1
= 2032 13996
refl 2044
law 16542
subst 16541 763 3450 3508 16543
subst 16540 13901 13369 13936 16544
refl 2045
law 16546
subst 16539 2044 13369 16545 16547
subst 16538 14981 14945 14998 16548
refl 16535
law 16550
subst 16537 2045 14945 16549 16551
* 1 11472
= 15066 16553
refl 15063
law 16555
subst 16554 875 3451 3513 16556
subst 16395 16535 16396 16552 16557
subst 16395 16396 15274 16534 16558
refl 16392
law 16560
subst 16394 15063 15274 16559 16561
+ 1 15066
= 15067 16563
= 15051 1
* 3450 12888
* 3450 12901
= 16567 1
+ 12888 12888
+ 12901 12901
= 16570 1
+ 12887 12888
+ 132 16572
+ 12900 12901
+ 369 16574
= 16575 4117
= 16574 1
+ 12886 12888
+ 132 16578
+ 12899 12901
+ 369 16580
= 16581 4117
= 16580 1
+ 12242 12888
+ 132 16584
+ 12274 12901
+ 369 16586
= 16587 4117
= 16586 1
+ 369 12246
+ 517 12278
= 16591 1
+ 369 12245
+ 132 16593
+ 517 12277
+ 369 16595
= 16596 4117
= 16595 1
+ 369 12244
+ 132 16599
+ 517 12276
+ 369 16601
= 16602 4117
spec 12980 12243 12981
refl 16600
law 16605
subst 16603 16599 15069 16604 16606
spec 12980 12244 12981
subst 16598 16600 15070 16607 16608
refl 16594
law 16610
subst 16597 16593 15070 16609 16611
spec 12980 12245 12981
subst 16592 16594 15071 16612 16613
+ 369 12961
+ 517 12963
= 16616 4193
refl 16615
law 16618
subst 16617 12961 12246 12992 16619
spec 12443 12888 12448
subst 16589 16615 16590 16620 16621
subst 16589 16590 15071 16614 16622
refl 16585
law 16624
subst 16588 16584 15071 16623 16625
+ 12899 1
+ 369 12441
= 16627 16628
spec 12471 12242 12472
spec 16629 12888 16630
subst 16583 16585 15072 16626 16631
refl 16579
law 16633
subst 16582 16578 15072 16632 16634
+ 12900 1
+ 369 16627
= 16636 16637
spec 12471 12886 12472
spec 16638 12888 16639
subst 16577 16579 15073 16635 16640
refl 16573
law 16642
subst 16576 16572 15073 16641 16643
+ 12901 1
+ 369 16636
= 16645 16646
spec 12471 12887 12472
spec 16647 12888 16648
subst 16571 16573 15074 16644 16649
* 51 12888
+ 16651 16651
* 51 12901
+ 16653 16653
= 16654 1
+ 12888 16651
+ 12901 16653
= 16657 16645
= 16653 1
* 51 12887
+ 14119 16660
* 51 12900
+ 14122 16662
= 16663 1
+ 132 16660
+ 369 16662
= 16666 4117
= 16662 1
* 51 12886
+ 14119 16669
* 51 12899
+ 14122 16671
= 16672 1
+ 132 16669
+ 369 16671
= 16675 4117
= 16671 1
* 51 12242
+ 14119 16678
* 51 12274
+ 14122 16680
= 16681 1
+ 132 16678
+ 369 16680
= 16684 4117
= 16680 1
* 51 4193
+ 14368 55
= 16687 16688
spec 14654 369 14655
spec 16689 369 16690
subst 16686 14158 12242 14388 16691
refl 16683
law 16693
subst 16685 16678 12242 16692 16694
+ 1 16680
= 16681 16696
refl 16679
law 16698
subst 16697 14119 132 14163 16699
subst 16682 16683 12886 16695 16700
spec 14650 12242 14656
subst 16677 16679 12886 16701 16702
refl 16674
law 16704
subst 16676 16669 12886 16703 16705
+ 1 16671
= 16672 16707
refl 16670
law 16709
subst 16708 14119 132 14163 16710
subst 16673 16674 12887 16706 16711
spec 14650 12886 14656
subst 16668 16670 12887 16712 16713
refl 16665
law 16715
subst 16667 16660 12887 16714 16716
+ 1 16662
= 16663 16718
refl 16661
law 16720
subst 16719 14119 132 14163 16721
subst 16664 16665 12888 16717 16722
spec 14650 12887 14656
subst 16659 16661 12888 16723 16724
refl 16656
law 16726
subst 16658 16651 12888 16725 16727
+ 1 16653
= 16654 16729
refl 16652
law 16731
subst 16730 16651 12888 16725 16732
subst 16655 16656 16569 16728 16733
spec 13928 12888 13934
subst 16568 16652 16569 16734 16735
subst 16568 16569 15074 16650 16736
* 3450 877
* 3450 11441
= 16739 13926
= 11441 1
+ 12242 12625
+ 12274 12243
= 16743 1
+ 369 13250
+ 517 13252
= 16746 4193
refl 16745
law 16748
subst 16747 13250 13050 13277 16749
spec 12443 12625 12448
subst 16744 16745 13123 16750 16751
subst 16744 13123 12888 13150 16752
+ 12242 876
+ 12274 11440
= 16755 12441
= 11440 1
= 11440 3706
refl 876
law 16759
subst 16758 875 3451 3513 16760
subst 16757 14139 12625 14185 16761
refl 16754
law 16763
subst 16756 876 12625 16762 16764
+ 1 11440
= 11441 16766
= 2617 1
= 2617 3710
refl 874
law 16770
subst 16769 763 3450 3508 16771
subst 16768 14150 12242 14390 16772
refl 877
law 16774
subst 16767 874 12242 16773 16775
subst 16741 16754 16742 16765 16776
subst 16741 16742 12888 16753 16777
refl 16738
law 16779
subst 16740 877 12888 16778 16780
* 1 11441
= 15051 16782
refl 15062
law 16784
subst 16783 763 3450 3508 16785
subst 16565 16738 16566 16781 16786
subst 16565 16566 15074 16737 16787
refl 15064
law 16789
subst 16564 15062 15074 16788 16790
subst 15068 16392 15275 16562 16791
subst 15068 15275 15083 16391 16792
subst 15068 15083 15065 15271 16793
+ 12235 2606
* 875 2618
+ 16796 2608
= 16795 16797
imp 16798 89
all 16799
imp 16800 89
imp 16801 89
all 16802
imp 16803 89
* 763 2605
+ 16805 2606
+ 15062 2608
= 16806 16807
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
* 763 11537
+ 16815 3424
+ 15051 3188
= 16816 16817
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
+ 12239 3424
= 16825 3426
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
+ 16815 12239
+ 16833 3424
+ 15051 17
+ 16835 3188
= 16834 16836
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16832 16843
imp 16824 16844
* 763 11607
+ 16846 3811
+ 16805 3813
= 16847 16848
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
+ 16846 117
+ 16856 3811
+ 16805 17
+ 16858 3813
= 16857 16859
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 12124 16866
imp 16855 16867
all 16868
* 875 728
+ 11658 16870
* 763 16871
+ 16872 1126
= 16873 9615
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
+ 117 1126
= 16881 1138
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
+ 16872 117
+ 16889 1126
+ 138 1128
= 16890 16891
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16888 16898
imp 16880 16899
all 16900
all 16901
+ 369 9737
= 16903 9748
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
+ 117 9737
+ 17 5119
= 16911 16912
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
+ 2175 9737
+ 138 5119
= 16920 16921
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 16919 16928
imp 16910 16929
all 16930
all 16931
all 16932
spec 2190 517 2936
spec 16933 15062 16934
spec 16902 12234 16935
spec 16869 15063 16936
spec 16845 12235 16937
+ 877 2608
= 2607 16939
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
all 16944
imp 16945 89
+ 763 2606
+ 763 2608
= 16947 16948
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
+ 763 3424
+ 763 3188
= 16956 16957
imp 16958 89
all 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
+ 11537 3424
= 16965 3426
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
+ 2044 3188
= 16816 16973
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 16972 16980
imp 16964 16981
+ 763 3811
+ 763 3813
= 16983 16984
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
+ 2032 3811
+ 2044 3813
= 16992 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 12124 17000
imp 16991 17001
all 17002
+ 763 1126
= 17004 9615
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
+ 2032 1126
+ 151 1128
= 17012 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 16888 17020
imp 17011 17021
all 17022
all 17023
+ 2144 9737
+ 151 5119
= 17025 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 16919 17033
imp 16910 17034
all 17035
all 17036
all 17037
spec 2159 517 2936
spec 17038 763 17039
spec 17024 763 17040
spec 17003 877 17041
spec 16982 2034 17042
= 4458 3426
imp 17044 89
all 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
spec 1905 517 2936
spec 17050 763 17051
mp 16955 17043 17052
+ 117 2606
= 17054 16939
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
+ 132 3188
= 16965 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
all 17067
imp 17068 89
+ 132 3424
= 17070 3426
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
all 17075
imp 17076 89
imp 17077 16972
imp 17069 17078
+ 11607 3811
= 17080 12186
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
= 17080 12117
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 12124 17094
imp 17087 17095
all 17096
= 12205 1138
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 16888 17104
imp 12212 17105
all 17106
all 17107
spec 2095 517 2936
spec 17108 877 17109
spec 17097 5 17110
spec 17079 2034 17111
mp 2638 2936 2936
intro 17113
intro 17114
mp 2648 2936 17115
intro 17116
dne 17117
mp 2638 17112 17118
+ 11441 3424
= 17120 3426
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
+ 11441 3188
= 4458 17128
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17127 17135
+ 17 3811
= 17137 12186
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 12124 17144
all 17145
spec 1263 517 2936
spec 17146 2034 17147
spec 17136 5 17148
mp 2687 2936 2936
intro 17150
intro 17151
mp 2697 2936 17152
intro 17153
dne 17154
mp 2687 17149 17155
mp 17061 17119 17156
mp 16946 17053 17157
mp 16814 16938 17158
+ 2618 2608
= 2688 17160
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
+ 875 2606
+ 875 2608
= 17168 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
+ 875 3424
+ 875 3188
= 17177 17178
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
+ 11450 3424
= 17186 3426
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
+ 2033 3188
= 16825 17194
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17193 17201
imp 17185 17202
+ 875 3811
+ 875 3813
= 17204 17205
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
+ 11462 3811
+ 2033 3813
= 17213 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 12124 17221
imp 17212 17222
all 17223
+ 875 1126
= 17225 9615
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
+ 11462 1126
= 17233 17013
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 16888 17240
imp 17232 17241
all 17242
all 17243
spec 17038 875 17039
spec 17244 875 17245
spec 17224 2045 17246
spec 17203 891 17247
spec 17050 875 17051
mp 17176 17248 17249
+ 891 2608
= 2619 17251
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
+ 11547 3424
= 17259 3426
imp 17260 89
all 17261
imp 17262 89
imp 17263 89
all 17264
imp 17265 89
+ 11547 3188
= 4458 17267
imp 17268 89
all 17269
imp 17270 89
imp 17271 89
all 17272
imp 17273 89
imp 17266 17274
spec 17146 891 17147
spec 17275 2045 17276
= 3523 17251
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
all 17282
imp 17283 89
+ 117 3188
= 17259 17285
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 3433 17266
imp 17292 17293
+ 11616 3811
= 17295 12186
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
= 17295 12117
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 12124 17309
imp 17302 17310
all 17311
spec 17108 891 17109
spec 17312 1 17313
spec 17294 2045 17314
mp 2646 2936 2936
intro 17316
intro 17317
mp 2648 2936 17318
intro 17319
dne 17320
mp 2646 17315 17321
+ 11450 3188
= 4458 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
imp 17193 17330
spec 17146 2045 17147
spec 17331 1 17332
mp 2695 2936 2936
intro 17334
intro 17335
mp 2697 2936 17336
intro 17337
dne 17338
mp 2695 17333 17339
mp 17284 17322 17340
mp 17258 17277 17341
mp 17167 17250 17342
mp 16804 17159 17343
subst 15061 15064 15065 16794 17344
subst 12233 12236 12237 15050 17345
mp 12150 12219 17346
mp 12104 12131 17347
mp 2672 2936 2936
intro 17349
intro 17350
mp 2678 2936 17351
intro 17352
dne 17353
mp 2672 17348 17354
mp 2584 2936 2936
intro 17356
intro 17357
mp 2590 2936 17358
intro 17359
dne 17360
mp 2584 17355 17361
mp 2699 2936 17362
+ 517 2606
= 17364 2620
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
+ 524 3424
= 17372 3426
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
= 918 695
imp 17380 89
all 17381
imp 17382 89
imp 1077 7225
imp 17383 17384
imp 17379 17385
spec 12128 132 12129
spec 17386 17 17387
+ 2603 874
+ 17389 12260
+ 17390 517
+ 17391 2606
+ 17390 132
+ 17393 2608
= 17392 17394
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
+ 17 524
+ 17402 3424
+ 17 369
+ 17404 3188
= 17403 17405
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
+ 369 3188
= 17372 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17412 17420
+ 874 2032
+ 876 2033
+ 17422 17423
+ 12151 3811
= 17425 12177
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
+ 695 3811
= 17433 12186
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17432 17440
all 17441
spec 12215 132 12216
spec 17442 17 17443
spec 17421 17424 17444
+ 11535 2617
+ 17446 12132
+ 17447 524
+ 17448 3424
= 17449 3426
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
all 17454
imp 17455 89
* 763 2045
+ 17457 877
+ 17424 17
* 763 11472
+ 17460 11441
= 17461 1
+ 117 12888
+ 117 17463
+ 17 17464
+ 17 17465
+ 17 17466
+ 17 17467
+ 2617 890
+ 17469 12171
+ 17470 117
= 1 17471
= 17471 1
+ 17467 17
+ 132 12901
+ 132 17475
+ 117 17476
+ 117 17477
+ 117 17478
+ 17479 117
= 17480 1
+ 17466 17
+ 17 17482
+ 17478 117
+ 117 17484
= 17485 118
= 17484 1
+ 17465 17
+ 17 17488
+ 17477 117
+ 117 17490
= 17491 118
= 17490 1
+ 17464 17
+ 17 17494
+ 17476 117
+ 117 17496
= 17497 118
= 17496 1
+ 17 17463
+ 117 17500
spec 12696 17463 12701
+ 17463 17
+ 117 17503
+ 17475 117
+ 132 17505
= 17506 133
= 17505 1
+ 17 12888
+ 117 17509
spec 12696 12888 12701
+ 12888 17
+ 117 17512
+ 12901 117
+ 132 17514
= 17515 133
= 17514 1
+ 17 12887
+ 132 17518
spec 13428 12887 13429
+ 12887 17
+ 132 17521
+ 12900 117
+ 369 17523
= 17524 4117
= 17523 1
+ 17 12886
+ 132 17527
spec 13428 12886 13429
+ 12886 17
+ 132 17530
+ 12899 117
+ 369 17532
= 17533 4117
= 17532 1
+ 17 12242
+ 132 17536
spec 13428 12242 13429
+ 12242 17
+ 132 17539
+ 12274 117
+ 369 17541
= 17542 4117
= 17541 1
+ 369 17404
spec 13013 369 13014
+ 369 4546
+ 517 117
+ 517 17548
= 17549 4193
spec 12435 17 12436
refl 17547
law 17552
subst 17550 4546 17404 17551 17553
spec 12443 17 12448
subst 17544 17547 17545 17554 17555
subst 17544 17545 17536 17546 17556
refl 17540
law 17558
subst 17543 17539 17536 17557 17559
spec 16629 17 16630
subst 17535 17540 17537 17560 17561
subst 17535 17537 17527 17538 17562
refl 17531
law 17564
subst 17534 17530 17527 17563 17565
spec 16638 17 16639
subst 17526 17531 17528 17566 17567
subst 17526 17528 17518 17529 17568
refl 17522
law 17570
subst 17525 17521 17518 17569 17571
spec 16647 17 16648
subst 17517 17522 17519 17572 17573
subst 17517 17519 17509 17520 17574
refl 17513
law 17576
subst 17516 17512 17509 17575 17577
+ 17475 1
+ 132 16645
= 17579 17580
spec 12536 12888 12537
spec 17581 17 17582
subst 17508 17513 17510 17578 17583
subst 17508 17510 17500 17511 17584
refl 17504
law 17586
subst 17507 17503 17500 17585 17587
+ 17476 1
+ 132 17579
= 17589 17590
spec 12536 17463 12537
spec 17591 17 17592
subst 17499 17504 17501 17588 17593
subst 17499 17501 17465 17502 17594
refl 17495
law 17596
subst 17498 17494 17465 17595 17597
+ 17477 1
+ 117 17589
= 17599 17600
spec 12569 17464 12570
spec 17601 17 17602
subst 17493 17495 17466 17598 17603
refl 17489
law 17605
subst 17492 17488 17466 17604 17606
+ 17478 1
+ 117 17599
= 17608 17609
spec 12569 17465 12570
spec 17610 17 17611
subst 17487 17489 17467 17607 17612
refl 17483
law 17614
subst 17486 17482 17467 17613 17615
+ 17479 1
+ 117 17608
= 17617 17618
spec 12569 17466 12570
spec 17619 17 17620
subst 17481 17483 17468 17616 17621
+ 1 117
= 17471 17623
= 17470 1
+ 13618 13540
+ 14239 12623
= 17627 1
+ 17 17500
+ 17 17629
+ 117 17630
+ 117 17475
+ 117 17632
+ 117 17633
+ 132 17634
= 17635 1
+ 117 17629
+ 17 17637
+ 132 17633
+ 117 17639
= 17640 118
= 17639 1
+ 17 17501
+ 132 17632
+ 117 17644
= 17645 118
refl 17643
law 17647
subst 17646 17501 17465 17502 17648
spec 12696 17500 12701
subst 17642 17643 17466 17649 17650
refl 17638
law 17652
subst 17641 17637 17466 17651 17653
spec 12696 17629 12701
subst 17636 17638 17467 17654 17655
+ 12410 13540
+ 117 17657
+ 14238 12623
+ 132 17659
= 17660 133
= 17659 1
+ 17 17509
+ 17 17663
+ 117 17664
+ 117 12901
+ 117 17666
+ 117 17667
+ 132 17668
= 17669 1
+ 117 17663
+ 17 17671
+ 132 17667
+ 117 17673
= 17674 118
= 17673 1
+ 17 17510
+ 132 17666
+ 117 17678
= 17679 118
refl 17677
law 17681
subst 17680 17510 17500 17511 17682
spec 12696 17509 12701
subst 17676 17677 17629 17683 17684
refl 17672
law 17686
subst 17675 17671 17629 17685 17687
spec 12696 17663 12701
subst 17670 17672 17630 17688 17689
+ 12242 13540
+ 117 17691
+ 12274 12623
+ 132 17693
= 17694 133
= 17693 1
+ 17 13050
+ 17 17697
+ 17 17698
+ 369 17699
+ 117 13063
+ 117 17701
+ 117 17702
+ 517 17703
= 17704 1
+ 369 17698
+ 17 17706
+ 517 17702
+ 117 17708
= 17709 118
= 17708 1
+ 369 17697
+ 17 17712
+ 517 17701
+ 117 17714
= 17715 118
= 17714 1
+ 17 13123
+ 117 13125
= 17719 118
refl 17718
law 17721
subst 17720 13123 12888 13150 17722
spec 13013 13050 13014
subst 17717 17718 17509 17723 17724
refl 17713
law 17726
subst 17716 17712 17509 17725 17727
spec 13013 17697 13014
subst 17711 17713 17663 17728 17729
refl 17707
law 17731
subst 17710 17706 17663 17730 17732
spec 13013 17698 13014
subst 17705 17707 17664 17733 17734
+ 369 13540
+ 369 17736
+ 517 12623
+ 517 17738
= 17739 4193
= 17738 1
+ 369 13539
+ 17 17742
+ 517 12622
+ 117 17744
= 17745 118
= 17744 1
+ 369 13538
+ 17 17748
+ 517 12401
+ 117 17750
= 17751 118
= 17750 1
+ 17 13250
+ 117 13252
= 17755 118
refl 17754
law 17757
subst 17756 13250 13050 13277 17758
spec 13013 12625 13014
subst 17753 17754 17697 17759 17760
refl 17749
law 17762
subst 17752 17748 17697 17761 17763
spec 13013 13538 13014
subst 17747 17749 17698 17764 17765
refl 17743
law 17767
subst 17746 17742 17698 17766 17768
spec 13013 13539 13014
subst 17741 17743 17699 17769 17770
refl 17737
law 17772
subst 17740 17736 17699 17771 17773
spec 12443 13540 12448
subst 17696 17737 17700 17774 17775
subst 17696 17700 17664 17735 17776
refl 17692
law 17778
subst 17695 17691 17664 17777 17779
+ 14238 1
+ 132 12441
= 17781 17782
spec 12536 12242 12537
spec 17783 13540 17784
subst 17662 17692 17665 17780 17785
subst 17662 17665 17630 17690 17786
refl 17658
law 17788
subst 17661 17657 17630 17787 17789
+ 14239 1
+ 132 17781
= 17791 17792
spec 12536 12410 12537
spec 17793 13540 17794
subst 17628 17658 17631 17790 17795
subst 17628 17631 17467 17656 17796
+ 13618 17423
+ 14239 12171
= 17799 17791
= 12171 1
+ 12625 13370
= 14235 1
+ 12624 13370
+ 132 17804
= 14261 4117
= 14260 1
+ 132 13770
= 14288 4117
refl 17808
law 17810
subst 17809 13770 13686 13798 17811
spec 13819 13370 13820
subst 17807 17808 13710 17812 17813
subst 17807 13710 13613 13736 17814
refl 17805
law 17816
subst 17806 17804 13613 17815 17817
spec 13829 13370 13830
subst 17803 17805 13637 17818 17819
subst 17803 13637 13540 13663 17820
+ 12625 2033
= 14321 13827
refl 17822
law 17824
subst 17823 2033 13370 15018 17825
= 12171 15022
refl 17423
law 17828
subst 17827 876 12625 16762 17829
subst 17801 17822 17802 17826 17830
subst 17801 17802 13540 17821 17831
refl 17798
law 17833
subst 17800 17423 13540 17832 17834
+ 1 12171
= 17470 17836
= 17469 1
+ 12242 13375
+ 12274 12624
= 17840 1
+ 369 13778
+ 517 14293
= 17843 4193
refl 17842
law 17845
subst 17844 13778 13691 14303 17846
spec 12443 13375 12448
subst 17841 17842 13718 17847 17848
subst 17841 13718 13618 14282 17849
+ 12242 2032
+ 12274 890
= 17852 12441
refl 17851
law 17854
subst 17853 2032 13375 15029 17855
+ 1 890
= 17469 17857
refl 17422
law 17859
subst 17858 874 12242 16773 17860
subst 17838 17851 17839 17856 17861
subst 17838 17839 13618 17850 17862
refl 17424
law 17864
subst 17837 17422 13618 17863 17865
subst 17625 17798 17626 17835 17866
subst 17625 17626 17467 17797 17867
refl 17459
law 17869
subst 17624 17424 17467 17868 17870
subst 17473 17474 17468 17622 17871
subst 17472 17459 17468 17872 17870
+ 16399 12888
+ 16401 12901
= 17875 1
+ 14727 12888
+ 17 17877
+ 14731 12901
+ 117 17879
= 17880 118
= 17879 1
+ 14726 12888
+ 17 17883
+ 14730 12901
+ 117 17885
= 17886 118
= 17885 1
+ 14725 12888
+ 17 17889
+ 14729 12901
+ 117 17891
= 17892 118
= 17891 1
+ 13375 12888
+ 17 17895
+ 12624 12901
+ 117 17897
= 17898 118
spec 14486 12888 14487
refl 17896
law 17901
subst 17899 17895 17464 17900 17902
spec 14825 12888 14826
subst 17894 17896 17465 17903 17904
refl 17890
law 17906
subst 17893 17889 17465 17905 17907
spec 14834 12888 14835
subst 17888 17890 17466 17908 17909
refl 17884
law 17911
subst 17887 17883 17466 17910 17912
spec 14843 12888 14844
subst 17882 17884 17467 17913 17914
refl 17878
law 17916
subst 17881 17877 17467 17915 17917
+ 16401 1
+ 117 14841
= 17919 17920
spec 12569 14727 12570
spec 17921 12888 17922
subst 17876 17878 17468 17918 17923
+ 16399 877
+ 16401 11441
= 17926 17919
refl 17925
law 17928
subst 17927 877 12888 16778 17929
+ 1 11441
= 17461 17931
= 17460 1
* 3450 2045
* 3450 11472
= 17935 13926
refl 17934
law 17937
subst 17936 2045 14945 16549 17938
= 17460 16553
refl 17457
law 17941
subst 17940 763 3450 3508 17942
subst 17933 17934 16442 17939 17943
subst 17933 16442 16399 16522 17944
refl 17458
law 17946
subst 17932 17457 16399 17945 17947
subst 17462 17925 17874 17930 17948
subst 17462 17874 17468 17924 17949
subst 17462 17468 17459 17873 17950
* 763 11450
+ 17952 11537
+ 17953 3188
= 4458 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
* 763 891
+ 17962 2034
+ 17424 132
+ 17952 11463
= 17965 1
+ 117 12889
+ 117 17967
+ 17 17968
+ 17 17969
+ 17 17970
+ 17470 369
= 1 17972
= 17972 1
+ 17467 132
+ 17479 369
= 17976 1
+ 17466 132
+ 17 17978
+ 17478 369
+ 117 17980
= 17981 118
= 17980 1
+ 17465 132
+ 17 17984
+ 17477 369
+ 117 17986
= 17987 118
= 17986 1
+ 17464 132
+ 17 17990
+ 17476 369
+ 117 17992
= 17993 118
= 17992 1
+ 17463 132
+ 117 17996
+ 17475 369
+ 132 17998
= 17999 133
= 17998 1
+ 12888 132
+ 117 18002
+ 12901 369
+ 132 18004
= 18005 133
= 18004 1
+ 12887 132
+ 132 18008
+ 12900 369
+ 369 18010
= 18011 4117
= 18010 1
+ 12886 132
+ 132 18014
+ 12899 369
+ 369 18016
= 18017 4117
= 18016 1
+ 12242 132
+ 132 18020
+ 12274 369
+ 369 18022
= 18023 4117
= 18022 1
+ 369 13262
+ 517 13264
= 18027 4193
refl 18026
law 18029
subst 18028 13262 13048 13267 18030
spec 12443 132 12448
subst 18025 18026 13135 18031 18032
subst 18025 13135 12886 13140 18033
refl 18021
law 18035
subst 18024 18020 12886 18034 18036
spec 16629 132 16630
subst 18019 18021 12887 18037 18038
refl 18015
law 18040
subst 18018 18014 12887 18039 18041
spec 16638 132 16639
subst 18013 18015 12888 18042 18043
refl 18009
law 18045
subst 18012 18008 12888 18044 18046
spec 16647 132 16648
subst 18007 18009 12889 18047 18048
refl 18003
law 18050
subst 18006 18002 12889 18049 18051
spec 17581 132 17582
subst 18001 18003 17967 18052 18053
refl 17997
law 18055
subst 18000 17996 17967 18054 18056
spec 17591 132 17592
subst 17995 17997 17968 18057 18058
refl 17991
law 18060
subst 17994 17990 17968 18059 18061
spec 17601 132 17602
subst 17989 17991 17969 18062 18063
refl 17985
law 18065
subst 17988 17984 17969 18064 18066
spec 17610 132 17611
subst 17983 17985 17970 18067 18068
refl 17979
law 18070
subst 17982 17978 17970 18069 18071
spec 17619 132 17620
subst 17977 17979 17971 18072 18073
= 17972 13785
refl 17964
law 18076
subst 18075 17424 17467 17868 18077
subst 17974 17975 17971 18074 18078
subst 17973 17964 17971 18079 18077
+ 12889 14727
+ 12902 14731
= 18082 1
+ 132 17467
+ 369 17479
= 18085 1
+ 132 17466
+ 17 18087
+ 369 17478
+ 117 18089
= 18090 118
= 18089 1
+ 132 17465
+ 17 18093
+ 369 17477
+ 117 18095
= 18096 118
= 18095 1
+ 132 17464
+ 17 18099
+ 369 17476
+ 117 18101
= 18102 118
= 18101 1
+ 132 17463
+ 117 18105
+ 369 17475
+ 132 18107
= 18108 133
spec 12351 12888 12357
refl 18106
law 18111
subst 18109 18105 17967 18110 18112
spec 12351 17463 12357
subst 18104 18106 17968 18113 18114
refl 18100
law 18116
subst 18103 18099 17968 18115 18117
spec 13428 17464 13429
subst 18098 18100 17969 18118 18119
refl 18094
law 18121
subst 18097 18093 17969 18120 18122
spec 13428 17465 13429
subst 18092 18094 17970 18123 18124
refl 18088
law 18126
subst 18091 18087 17970 18125 18127
spec 13428 17466 13429
subst 18086 18088 17971 18128 18129
+ 12888 14727
+ 132 18131
+ 12901 14731
+ 369 18133
= 18134 4117
= 18133 1
+ 117 12887
+ 117 18137
+ 17 18138
+ 17 18139
+ 17 18140
+ 132 18141
+ 132 12900
+ 132 18143
+ 117 18144
+ 117 18145
+ 117 18146
+ 369 18147
= 18148 1
+ 132 18140
+ 17 18150
+ 369 18146
+ 117 18152
= 18153 118
= 18152 1
+ 132 18139
+ 17 18156
+ 369 18145
+ 117 18158
= 18159 118
= 18158 1
+ 132 18138
+ 17 18162
+ 369 18144
+ 117 18164
= 18165 118
= 18164 1
+ 132 18137
+ 117 18168
+ 369 18143
+ 132 18170
= 18171 133
spec 12351 12887 12357
refl 18169
law 18174
subst 18172 18168 17463 18173 18175
spec 12351 18137 12357
subst 18167 18169 17464 18176 18177
refl 18163
law 18179
subst 18166 18162 17464 18178 18180
spec 13428 18138 13429
subst 18161 18163 17465 18181 18182
refl 18157
law 18184
subst 18160 18156 17465 18183 18185
spec 13428 18139 13429
subst 18155 18157 17466 18186 18187
refl 18151
law 18189
subst 18154 18150 17466 18188 18190
spec 13428 18140 13429
subst 18149 18151 17467 18191 18192
+ 12887 14727
+ 132 18194
+ 12900 14731
+ 369 18196
= 18197 4117
= 18196 1
+ 117 12886
+ 117 18200
+ 17 18201
+ 17 18202
+ 17 18203
+ 132 18204
+ 132 12899
+ 132 18206
+ 117 18207
+ 117 18208
+ 117 18209
+ 369 18210
= 18211 1
+ 132 18203
+ 17 18213
+ 369 18209
+ 117 18215
= 18216 118
= 18215 1
+ 132 18202
+ 17 18219
+ 369 18208
+ 117 18221
= 18222 118
= 18221 1
+ 132 18201
+ 17 18225
+ 369 18207
+ 117 18227
= 18228 118
= 18227 1
+ 132 18200
+ 117 18231
+ 369 18206
+ 132 18233
= 18234 133
spec 12351 12886 12357
refl 18232
law 18237
subst 18235 18231 18137 18236 18238
spec 12351 18200 12357
subst 18230 18232 18138 18239 18240
refl 18226
law 18242
subst 18229 18225 18138 18241 18243
spec 13428 18201 13429
subst 18224 18226 18139 18244 18245
refl 18220
law 18247
subst 18223 18219 18139 18246 18248
spec 13428 18202 13429
subst 18218 18220 18140 18249 18250
refl 18214
law 18252
subst 18217 18213 18140 18251 18253
spec 13428 18203 13429
subst 18212 18214 18141 18254 18255
+ 12886 14727
+ 132 18257
+ 12899 14731
+ 369 18259
= 18260 4117
= 18259 1
+ 17 13618
+ 17 18263
+ 17 18264
+ 132 18265
+ 117 14239
+ 117 18267
+ 117 18268
+ 369 18269
= 18270 1
+ 132 18264
+ 17 18272
+ 369 18268
+ 117 18274
= 18275 118
= 18274 1
+ 132 18263
+ 17 18278
+ 369 18267
+ 117 18280
= 18281 118
= 18280 1
+ 132 13618
+ 17 18284
+ 369 14239
+ 117 18286
= 18287 118
= 18286 1
+ 132 12410
+ 117 18290
+ 369 14238
+ 132 18292
= 18293 133
spec 12351 12242 12357
refl 18291
law 18296
subst 18294 18290 18200 18295 18297
spec 12351 12410 12357
subst 18289 18291 18201 18298 18299
refl 18285
law 18301
subst 18288 18284 18201 18300 18302
spec 13428 13618 13429
subst 18283 18285 18202 18303 18304
refl 18279
law 18306
subst 18282 18278 18202 18305 18307
spec 13428 18263 13429
subst 18277 18279 18203 18308 18309
refl 18273
law 18311
subst 18276 18272 18203 18310 18312
spec 13428 18264 13429
subst 18271 18273 18204 18313 18314
+ 12242 14727
+ 132 18316
+ 12274 14731
+ 369 18318
= 18319 4117
= 18318 1
+ 17 13691
+ 17 18322
+ 17 18323
+ 369 18324
+ 117 14267
+ 117 18326
+ 117 18327
+ 517 18328
= 18329 1
+ 369 18323
+ 17 18331
+ 517 18327
+ 117 18333
= 18334 118
= 18333 1
+ 369 18322
+ 17 18337
+ 517 18326
+ 117 18339
= 18340 118
= 18339 1
+ 17 13718
+ 117 14271
= 18344 118
refl 18343
law 18346
subst 18345 13718 13618 14282 18347
spec 13013 13691 13014
subst 18342 18343 18263 18348 18349
refl 18338
law 18351
subst 18341 18337 18263 18350 18352
spec 13013 18322 13014
subst 18336 18338 18264 18353 18354
refl 18332
law 18356
subst 18335 18331 18264 18355 18357
spec 13013 18323 13014
subst 18330 18332 18265 18358 18359
+ 369 14727
+ 369 18361
+ 517 14731
+ 517 18363
= 18364 4193
= 18363 1
+ 369 14726
+ 17 18367
+ 517 14730
+ 117 18369
= 18370 118
= 18369 1
+ 369 14725
+ 17 18373
+ 517 14729
+ 117 18375
= 18376 118
= 18375 1
+ 17 13778
+ 117 14293
= 18380 118
refl 18379
law 18382
subst 18381 13778 13691 14303 18383
spec 13013 13375 13014
subst 18378 18379 18322 18384 18385
refl 18374
law 18387
subst 18377 18373 18322 18386 18388
spec 13013 14725 13014
subst 18372 18374 18323 18389 18390
refl 18368
law 18392
subst 18371 18367 18323 18391 18393
spec 13013 14726 13014
subst 18366 18368 18324 18394 18395
refl 18362
law 18397
subst 18365 18361 18324 18396 18398
spec 12443 14727 12448
subst 18321 18362 18325 18399 18400
subst 18321 18325 18265 18360 18401
refl 18317
law 18403
subst 18320 18316 18265 18402 18404
spec 16629 14727 16630
subst 18262 18317 18266 18405 18406
subst 18262 18266 18204 18315 18407
refl 18258
law 18409
subst 18261 18257 18204 18408 18410
spec 16638 14727 16639
subst 18199 18258 18205 18411 18412
subst 18199 18205 18141 18256 18413
refl 18195
law 18415
subst 18198 18194 18141 18414 18416
spec 16647 14727 16648
subst 18136 18195 18142 18417 18418
subst 18136 18142 17467 18193 18419
refl 18132
law 18421
subst 18135 18131 17467 18420 18422
+ 12902 1
+ 369 16645
= 18424 18425
spec 12471 12888 12472
spec 18426 14727 18427
subst 18083 18132 18084 18423 18428
subst 18083 18084 17971 18130 18429
+ 12889 2034
+ 12902 11463
= 18432 18424
refl 18431
law 18434
subst 18433 2034 14727 15034 18435
+ 1 11463
= 17965 18437
= 17952 1
* 3450 891
* 3450 11450
= 18441 13926
refl 18440
law 18443
subst 18442 891 13049 14708 18444
= 17952 14712
refl 17962
law 18447
subst 18446 763 3450 3508 18448
subst 18439 18440 14592 18445 18449
subst 18439 14592 12889 14681 18450
refl 17963
law 18452
subst 18438 17962 12889 18451 18453
subst 17966 18431 18081 18436 18454
subst 17966 18081 17971 18430 18455
subst 17966 17971 17964 18080 18456
+ 2605 2608
= 2680 18458
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
* 763 2618
+ 18466 2606
+ 17962 2608
= 18467 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
* 763 11547
+ 18476 3424
+ 17952 3188
= 18477 18478
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
+ 18476 11441
+ 18486 3424
+ 17952 17
+ 18488 3188
= 18487 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 17127 18496
imp 18485 18497
* 763 11616
+ 18499 3811
+ 18466 3813
= 18500 18501
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
+ 18499 117
+ 18509 3811
+ 18466 17
+ 18511 3813
= 18510 18512
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 12124 18519
imp 18508 18520
all 18521
+ 1113 11605
* 763 18523
+ 18524 1126
= 18525 9615
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
+ 18524 117
+ 18533 1126
= 18534 16891
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 16888 18541
imp 18532 18542
all 18543
all 18544
spec 16933 17962 16934
spec 18545 17457 18546
spec 18522 2034 18547
spec 18498 877 18548
= 18477 16973
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 17266 18556
imp 16964 18557
spec 17003 891 17041
spec 18558 2045 18559
mp 16955 18560 17052
mp 17258 18561 17341
mp 18475 18549 18562
+ 11537 3188
= 4458 18564
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 16972 18571
spec 17146 877 17147
spec 18572 2034 18573
mp 16946 18574 17157
mp 18465 18563 18575
subst 17961 17963 17964 18457 18576
subst 17456 17458 17459 17951 18577
mp 17401 17445 18578
mp 17371 17388 18579
mp 2676 2936 2936
intro 18581
intro 18582
mp 2678 2936 18583
intro 18584
dne 18585
mp 2676 18580 18586
mp 2588 2936 2936
intro 18588
intro 18589
mp 2590 2936 18590
intro 18591
dne 18592
mp 2588 18587 18593
mp 2700 17363 18594
intro 18595
intro 18596
intro 18597
intro 18598
intro 18599
gen 18600
gen 18601
gen 18602
gen 18603
gen 18604
gen 18605
gen 18606
mp 2714 12096 18607
intro 18608
imp 1495 8625
imp 18610 89
imp 18611 89
imp 794 18612
imp 18613 89
imp 18614 89
imp 779 18615
imp 18616 89
imp 18617 89
all 18618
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
imp 1550 1320
imp 18629 18630
all 18631
all 18632
all 18633
all 18634
imp 2666 18635
all 18636
+ 877 10464
= 18638 11539
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
+ 891 10464
= 18646 11549
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18645 18654
imp 18655 89
imp 18656 89
imp 5214 18657
imp 18658 89
imp 861 18659
imp 846 18660
imp 830 18661
imp 815 18662
imp 1112 18663
all 18664
all 18665
all 18666
all 18667
all 18668
imp 18669 8754
imp 18670 89
imp 18671 89
imp 794 18672
imp 18673 89
imp 18674 89
imp 779 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
imp 18669 1869
imp 18690 89
imp 18691 89
imp 794 18692
imp 18693 89
imp 18694 89
imp 779 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 1320
imp 18689 18710
all 18711
all 18712
all 18713
all 18714
ind 2666
= 132 1
= 1423 766
imp 18718 89
all 18719
imp 18720 89
+ 771 524
= 132 18722
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 18721 18727
imp 18728 89
imp 18729 1866
imp 18730 89
imp 18731 89
imp 8726 18732
imp 18733 89
imp 18734 89
imp 794 18735
imp 18736 89
imp 18737 89
imp 779 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 6180
imp 8858 1869
imp 18754 89
imp 18755 89
imp 794 18756
imp 18757 89
imp 18758 89
imp 779 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
all 18765
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18773 1892
all 18774
spec 1895 132 2936
spec 18775 5 18776
spec 18753 1 18777
mp 18709 18778 2936
mp 1891 18779 5888
intro 18780
dne 18781
refl 5
law 18783
subst 1222 5 51 18782 18784
imp 8726 8873
imp 18786 89
imp 18787 89
imp 794 18788
imp 18789 89
imp 18790 89
imp 779 18791
imp 18792 89
imp 18793 89
all 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
imp 18805 8896
spec 18775 117 18776
spec 18806 17 18807
mp 18689 18808 2936
mp 8852 18809 8932
intro 18810
dne 18811
subst 18717 51 5 18785 18812
mp 1316 2936 18813
= 117 1
mp 1891 18779 5880
intro 18816
dne 18817
subst 2338 1 0 18818 5456
mp 8852 18809 9417
intro 18820
dne 18821
subst 18815 0 1 18819 18822
mp 1317 18814 18823
intro 18824
intro 18825
intro 18826
gen 18827
gen 18828
gen 18829
gen 18830
mp 18715 18716 18831
= 795 695
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 17383 18837
imp 18838 89
+ 2034 3424
+ 524 3188
= 18840 18841
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
+ 2045 3424
= 18849 12162
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
imp 18848 18857
imp 18858 89
imp 18859 89
imp 18839 18860
imp 18861 89
imp 18862 89
imp 9098 18863
imp 18864 89
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
all 18869
imp 9510 2759
all 18871
all 18872
all 18873
all 18874
all 18875
imp 18876 9551
imp 18877 89
imp 18878 89
imp 794 18879
imp 18880 89
imp 18881 89
imp 779 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
= 1423 728
imp 18897 89
all 18898
imp 18899 89
imp 4187 89
imp 18900 18901
imp 18902 89
+ 695 3813
= 9475 18904
imp 18905 89
all 18906
imp 18907 89
imp 18908 89
all 18909
imp 18910 89
+ 132 3813
= 9484 18912
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 18911 18920
imp 18921 89
imp 18922 89
imp 18903 18923
imp 18924 89
imp 18925 89
imp 9175 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18896 18934
imp 9642 1043
all 18936
all 18937
all 18938
all 18939
all 18940
imp 18941 9683
imp 18942 89
imp 18943 89
imp 794 18944
imp 18945 89
imp 18946 89
imp 779 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
= 567 1113
imp 18962 89
all 18963
imp 18964 89
imp 18965 9602
imp 18966 89
+ 369 1128
= 9605 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
all 18973
imp 18974 89
imp 18975 9623
imp 18976 89
imp 18977 89
imp 18967 18978
imp 18979 89
imp 18980 89
imp 9284 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18961 18989
all 18990
imp 1911 3013
all 18992
all 18993
all 18994
all 18995
all 18996
imp 18997 1952
imp 18998 89
imp 18999 89
imp 794 19000
imp 19001 89
imp 19002 89
imp 779 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 9335 9762
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 19017 19025
all 19026
all 19027
spec 2073 369 2936
spec 19028 132 19029
spec 18991 117 19030
spec 18935 17 19031
mp 18629 19032 2936
= 918 1113
imp 19034 89
all 19035
imp 19036 89
imp 5035 89
imp 19037 19038
imp 19039 89
+ 524 1128
= 9605 19041
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
+ 517 1128
= 9614 19049
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 19048 19057
imp 19058 89
imp 19059 89
imp 19040 19060
imp 19061 89
imp 19062 89
imp 9284 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
= 1405 9651
imp 19071 89
all 19072
imp 19073 89
+ 9656 695
= 132 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 19074 19080
imp 19081 89
= 1423 9666
imp 19083 89
all 19084
imp 19085 89
+ 9671 524
= 17 19087
imp 19088 89
all 19089
imp 19090 89
imp 19091 89
imp 19086 19092
imp 19093 89
imp 19094 89
imp 19082 19095
imp 19096 89
imp 19097 89
imp 18941 19098
imp 19099 89
imp 19100 89
imp 794 19101
imp 19102 89
imp 19103 89
imp 779 19104
imp 19105 89
imp 19106 89
all 19107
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
= 795 6647
imp 19119 89
all 19120
imp 19121 89
imp 19122 3013
all 19123
all 19124
all 19125
all 19126
all 19127
s 1907
* 19129 117
s 19130
= 5431 19131
imp 19132 89
all 19133
imp 19134 89
* 1 19131
+ 19136 728
= 132 19137
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
imp 19135 19142
imp 19143 89
* 19129 5
s 19145
= 795 19146
imp 19147 89
all 19148
imp 19149 89
* 1 19146
+ 19151 369
= 17 19152
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
imp 19150 19157
imp 19158 89
imp 19159 89
imp 19144 19160
imp 19161 89
imp 19162 89
imp 19128 19163
imp 19164 89
imp 19165 89
imp 794 19166
imp 19167 89
imp 19168 89
imp 779 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
= 918 6038
imp 19184 89
all 19185
imp 19186 89
+ 6043 517
= 132 19188
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
imp 19187 19193
imp 19194 89
imp 19195 11764
imp 19196 89
imp 19197 89
imp 10672 19198
imp 19199 89
imp 19200 89
imp 794 19201
imp 19202 89
imp 19203 89
imp 779 19204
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
imp 9955 9734
imp 19219 89
= 9738 9967
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 19227 9756
imp 19228 89
imp 19229 89
imp 19220 19230
imp 19231 89
imp 19232 89
imp 19218 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19183 19241
= 795 8087
imp 19243 89
all 19244
imp 19245 89
imp 19246 3161
all 19247
all 19248
all 19249
all 19250
all 19251
s 5971
* 19253 117
s 19254
= 918 19255
imp 19256 89
all 19257
imp 19258 89
* 1 19255
+ 19260 517
= 132 19261
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
imp 19259 19266
imp 19267 89
* 19253 5
s 19269
= 795 19270
imp 19271 89
all 19272
imp 19273 89
* 1 19270
+ 19275 369
= 17 19276
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
imp 19274 19281
imp 19282 89
imp 19283 89
imp 19268 19284
imp 19285 89
imp 19286 89
imp 19252 19287
imp 19288 89
imp 19289 89
imp 794 19290
imp 19291 89
imp 19292 89
imp 779 19293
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
imp 19304 89
all 19305
imp 19306 89
imp 10868 11806
imp 19308 89
imp 19309 89
imp 794 19310
imp 19311 89
imp 19312 89
imp 779 19313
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
imp 19324 89
all 19325
imp 19326 89
imp 19327 9860
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19307 19335
all 19336
imp 1911 4307
all 19338
all 19339
all 19340
all 19341
all 19342
imp 19343 1952
imp 19344 89
imp 19345 89
imp 794 19346
imp 19347 89
imp 19348 89
imp 779 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 1398 5092
all 19364
all 19365
all 19366
all 19367
all 19368
imp 19369 2000
imp 19370 89
imp 19371 89
imp 794 19372
imp 19373 89
imp 19374 89
imp 779 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 19389 10390
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
imp 19363 19397
all 19398
all 19399
spec 2073 524 2936
spec 19400 517 19401
spec 19337 117 19402
spec 19242 17 19403
mp 19118 19404 2936
imp 2699 89
imp 8256 19406
imp 19407 89
= 524 369
imp 19409 8257
imp 19410 89
= 1127 19041
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
= 1137 19049
imp 19419 89
all 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
imp 19418 19426
imp 19427 89
+ 728 1128
= 1127 19429
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
= 1137 9606
imp 19437 89
all 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
imp 19443 89
imp 19436 19444
imp 19445 89
= 1405 1113
imp 19447 89
all 19448
imp 19449 89
imp 9601 89
imp 19450 19451
imp 19452 89
= 5431 1125
imp 19454 89
all 19455
imp 19456 89
imp 9951 89
imp 19457 19458
imp 19459 89
imp 9955 4342
imp 19461 89
+ 11441 9737
+ 1113 5119
= 19463 19464
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
+ 11450 9737
= 19472 9959
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19471 19480
imp 19481 89
= 19463 9967
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
= 19472 16912
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
all 19494
imp 19495 89
imp 19496 89
imp 19489 19497
imp 19498 89
= 695 517
imp 19500 5413
imp 19501 89
imp 19499 19502
imp 19482 19503
imp 19462 19504
imp 19460 19505
= 6036 1560
imp 19507 89
all 19508
imp 19509 89
imp 10196 89
imp 19510 19511
imp 19512 89
+ 2605 1806
+ 1125 1808
= 19514 19515
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
+ 2618 1806
= 19523 10199
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
imp 19522 19531
imp 19532 89
= 19514 1809
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
= 19523 1818
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
imp 19540 19548
imp 19549 89
= 728 5
imp 19551 7533
imp 19552 89
imp 19550 19553
imp 19533 19554
imp 1805 19555
imp 19513 19556
all 19557
= 6236 796
imp 19559 89
all 19560
imp 19561 89
imp 19562 10363
imp 19563 89
+ 11537 1576
+ 1560 1578
= 19565 19566
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
+ 11547 1576
= 19574 10376
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
imp 19581 89
imp 19573 19582
imp 19583 89
= 19565 1579
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
= 19574 1588
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 19591 19599
imp 19600 89
= 1113 5
imp 19602 1318
imp 19603 89
imp 19601 19604
imp 19584 19605
imp 1575 19606
imp 19564 19607
all 19608
all 19609
+ 11607 10464
= 19611 10467
imp 19612 89
all 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
+ 11616 10464
= 19619 10476
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
imp 19618 19627
imp 19628 89
= 19611 11539
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
= 19619 11549
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 19636 19644
imp 19645 89
imp 19646 1320
imp 19629 19647
imp 5214 19648
imp 10463 19649
all 19650
all 19651
all 19652
+ 11659 879
+ 369 881
= 19654 19655
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
+ 11668 879
+ 132 881
= 19663 19664
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19662 19672
imp 19673 89
= 19654 882
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
all 19679
imp 19680 89
= 19663 893
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19681 19689
imp 19690 89
imp 19691 1320
imp 19674 19692
imp 873 19693
imp 11604 19694
all 19695
all 19696
all 19697
all 19698
+ 2605 2730
+ 369 2732
= 19700 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
+ 2618 2730
+ 132 2732
= 19709 19710
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
imp 19708 19718
imp 19719 89
= 19700 2733
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
= 19709 2742
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 19727 19735
imp 19736 89
imp 19737 1320
imp 19720 19738
imp 2729 19739
imp 11657 19740
all 19741
all 19742
all 19743
all 19744
all 19745
spec 2659 728 2936
spec 19746 117 19747
spec 19699 17 19748
spec 19653 524 19749
spec 19610 517 19750
spec 19558 369 19751
spec 19506 132 19752
mp 19453 19753 2936
mp 19040 19754 2936
mp 19446 19755 2936
+ 2044 11440
+ 19757 9737
= 19758 9967
imp 19759 89
all 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
+ 17 874
+ 19766 9737
+ 524 5119
= 19767 19768
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
imp 19765 19776
imp 19777 89
imp 10672 10794
imp 19779 89
imp 19780 89
imp 794 19781
imp 19782 89
imp 19783 89
imp 779 19784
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
imp 19795 89
all 19796
imp 19797 89
= 1423 6038
imp 19799 89
all 19800
imp 19801 89
+ 6043 524
= 132 19803
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19802 19808
imp 19809 89
imp 19810 11764
imp 19811 89
imp 19812 89
imp 10672 19813
imp 19814 89
imp 19815 89
imp 794 19816
imp 19817 89
imp 19818 89
imp 779 19819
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
imp 18815 89
imp 2700 19834
imp 19835 89
imp 19833 19836
imp 19798 19837
imp 10868 10944
imp 19839 89
imp 19840 89
imp 794 19841
imp 19842 89
imp 19843 89
imp 779 19844
imp 19845 89
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 18717 89
imp 7246 19859
imp 19860 89
imp 19327 19861
imp 19858 19862
all 19863
imp 11018 11091
imp 19865 89
imp 19866 89
imp 794 19867
imp 19868 89
imp 19869 89
imp 779 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
all 19882
imp 19883 89
imp 11066 7269
imp 19884 19885
all 19886
all 19887
imp 11182 6681
imp 19889 89
imp 19890 89
imp 794 19891
imp 19892 89
imp 19893 89
imp 779 19894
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
imp 11230 1320
imp 19908 19909
all 19910
all 19911
all 19912
spec 19913 117 2936
spec 19888 17 19914
spec 19864 5 19915
spec 19838 1 19916
mp 9236 19917 2936
mp 9284 19918 2936
mp 1319 19919 11981
intro 19920
dne 19921
subst 2461 117 5 19922 7358
+ 890 2033
+ 19924 9737
= 19925 9967
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
+ 132 2044
+ 19933 9737
= 19934 19768
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
imp 19932 19942
imp 19943 89
mp 1319 19919 11924
intro 19945
dne 19946
subst 1202 17 1 19947 11929
subst 19944 1 17 19948 2936
subst 19778 5 117 19923 19949
mp 19428 19756 19950
intro 19951
mp 19059 2936 2936
intro 19953
intro 19954
mp 19061 2936 19955
intro 19956
dne 19957
mp 19059 19952 19958
intro 19959
mp 19040 2936 2936
intro 19961
intro 19962
mp 19061 2936 19963
intro 19964
dne 19965
mp 19040 19960 19966
intro 19967
mp 19062 2936 2936
intro 19969
intro 19970
mp 19064 2936 19971
intro 19972
dne 19973
mp 19062 19968 19974
intro 19975
mp 9284 2936 2936
intro 19977
intro 19978
mp 19064 2936 19979
intro 19980
dne 19981
mp 9284 19976 19982
intro 19983
mp 19065 19984 2936
mp 19411 2936 19985
intro 19986
gen 19987
mp 19067 2936 19988
intro 19989
dne 19990
mp 19408 2936 19991
intro 19992
gen 19993
mp 19070 19405 19994
intro 19995
dne 19996
intro 19997
mp 18859 2936 2936
intro 19999
intro 20000
mp 18861 2936 20001
intro 20002
dne 20003
mp 18859 19998 20004
intro 20005
mp 18839 2936 2936
intro 20007
intro 20008
mp 18861 2936 20009
intro 20010
dne 20011
mp 18839 20006 20012
intro 20013
mp 18862 2936 2936
intro 20015
intro 20016
mp 18864 2936 20017
intro 20018
dne 20019
mp 18862 20014 20020
intro 20021
mp 9098 2936 2936
intro 20023
intro 20024
mp 18864 2936 20025
intro 20026
dne 20027
mp 9098 20022 20028
intro 20029
mp 18865 20030 2936
mp 2703 2936 20031
intro 20032
gen 20033
mp 18867 2936 20034
intro 20035
dne 20036
mp 11486 2936 20037
intro 20038
gen 20039
mp 18870 19033 20040
intro 20041
dne 20042
intro 20043
intro 20044
gen 20045
gen 20046
gen 20047
gen 20048
intro 20049
gen 20050
mp 18637 18832 20051
gen 20052
mp 2668 18609 20053
intro 20054
+ 369 2606
= 20056 2631
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
all 20061
imp 20062 89
+ 517 3424
= 20064 3426
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
imp 1077 18717
imp 18836 20072
imp 20071 20073
spec 12128 117 12129
spec 20074 5 20075
= 20056 18458
imp 20077 89
all 20078
imp 20079 89
imp 20080 89
all 20081
imp 20082 89
= 20064 18564
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 16972 20071
imp 20090 20091
+ 524 3811
= 20093 12186
imp 20094 89
all 20095
imp 20096 89
imp 20097 89
all 20098
imp 20099 89
= 20093 12117
imp 20101 89
all 20102
imp 20103 89
imp 20104 89
all 20105
imp 20106 89
imp 12124 20107
imp 20100 20108
all 20109
spec 17108 117 17109
spec 20110 877 20111
spec 20092 5 20112
spec 18572 117 18573
mp 2616 2936 2936
intro 20115
intro 20116
mp 2629 2936 20117
intro 20118
dne 20119
mp 2616 20114 20120
mp 20083 20113 20121
mp 2638 20122 17118
mp 20063 20076 20123
mp 2584 20124 17361
mp 2595 2936 2936
intro 20126
intro 20127
mp 2601 2936 20128
intro 20129
dne 20130
mp 2595 20125 20131
mp 1316 2936 20132
+ 132 2606
= 20134 2639
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
all 20139
imp 20140 89
+ 369 3424
= 20142 3426
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
all 20147
imp 20148 89
imp 1077 18815
imp 3944 20150
imp 20149 20151
spec 12128 17 12129
spec 20152 1 20153
= 20134 17160
imp 20155 89
all 20156
imp 20157 89
imp 20158 89
all 20159
imp 20160 89
= 20142 17267
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
imp 17266 20149
imp 20168 20169
+ 517 3811
= 20171 12186
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
= 20171 12117
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 12124 20185
imp 20178 20186
all 20187
spec 17108 17 17109
spec 20188 891 20189
spec 20170 1 20190
spec 17275 17 17276
mp 2627 2936 2936
intro 20193
intro 20194
mp 2629 2936 20195
intro 20196
dne 20197
mp 2627 20192 20198
mp 20161 20191 20199
mp 2646 20200 17321
mp 20141 20154 20201
mp 2588 20202 18593
mp 2599 2936 2936
intro 20204
intro 20205
mp 2601 2936 20206
intro 20207
dne 20208
mp 2599 20203 20209
mp 1317 20133 20210
intro 20211
intro 20212
intro 20213
intro 20214
intro 20215
gen 20216
gen 20217
gen 20218
gen 20219
gen 20220
gen 20221
gen 20222
mp 2660 20055 20223
intro 20224
imp 209 89
spec 564 1 2936
spec 563 5 20227
mp 20226 20228 2936
mp 191 2936 20229
intro 20230
dne 20231
intro 20232
gen 20233
gen 20234
mp 2580 20225 20235
intro 20236
+ 566 17
+ 20238 1
= 20239 140
imp 20240 89
all 20241
imp 20242 89
= 2566 20238
imp 20244 89
all 20245
imp 20246 89
s 2175
+ 20248 1
+ 568 117
= 20249 20250
imp 20251 89
all 20252
imp 20253 89
+ 20250 1
= 20255 5
imp 20256 89
all 20257
imp 20258 89
= 20249 5
imp 20260 89
all 20261
imp 20262 89
imp 20259 20263
imp 20254 20264
s 12432
+ 20266 1
= 20267 17
imp 20268 89
all 20269
imp 20270 89
= 20267 5
imp 20272 89
all 20273
imp 20274 89
imp 113 20275
imp 20271 20276
all 20277
+ 290 5
s 140
spec 130 20280 2936
spec 20278 20279 20281
spec 20265 25 20282
= 20280 20279
= 2565 1
imp 20285 20263
spec 115 20280 2936
spec 20286 20279 20287
= 1 20238
s 133
= 567 20290
spec 11 117 2936
spec 20291 5 20292
refl 20279
law 20294
subst 20289 20279 20280 20293 20295
mp 20284 20288 20296
mp 20247 20283 20297
= 795 132
imp 20299 89
all 20300
imp 20301 89
= 20255 12565
imp 20303 89
all 20304
imp 20305 89
imp 126 20306
imp 20302 20307
= 918 369
imp 20309 89
all 20310
imp 20311 89
+ 917 17
+ 20313 1
= 20314 480
imp 20315 89
all 20316
imp 20317 89
imp 113 20318
imp 20312 20319
all 20320
= 1423 117
imp 20322 89
all 20323
imp 20324 89
+ 1422 17
+ 20326 1
= 20327 140
imp 20328 89
all 20329
imp 20330 89
imp 113 20331
imp 20325 20332
all 20333
all 20334
spec 149 290 2936
spec 20335 17 20336
spec 20321 5 20337
spec 20308 1 20338
mp 2564 20339 2936
mp 113 20340 2936
mp 20243 20298 20341
intro 20342
intro 20343
gen 20344
gen 20345
gen 20346
gen 20347
mp 2576 20237 20348
intro 20349
imp 516 2531
all 20351
all 20352
= 118 566
imp 20354 89
all 20355
imp 20356 89
imp 2517 20357
imp 20353 20358
all 20359
all 20360
all 20361
imp 2559 20362
all 20363
= 7 0
imp 20365 89
all 20366
imp 20367 89
imp 332 20368
imp 516 20369
all 20370
all 20371
= 118 0
imp 20373 89
all 20374
imp 20375 89
imp 2517 20376
imp 20372 20377
all 20378
all 20379
all 20380
ind 2559
s 3578
= 7 20383
imp 20384 89
all 20385
imp 20386 89
* 1 20383
+ 20388 5
= 117 20389
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
imp 20387 20394
imp 20395 89
imp 20396 89
all 20397
imp 4144 89
all 20399
imp 20400 89
all 20401
spec 342 5 2936
spec 20402 1 20403
spec 340 0 20404
= 133 0
imp 20406 89
all 20407
imp 20408 89
spec 186 1 2936
= 174 0
imp 20411 89
all 20412
imp 20413 89
imp 102 191
imp 20414 20415
spec 5499 0 5500
spec 20416 1 20417
= 221 369
imp 20419 89
all 20420
imp 20421 89
= 7 766
imp 20423 89
all 20424
imp 20425 89
+ 771 5
= 132 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20426 20432
imp 20433 89
imp 20434 20368
imp 20422 20435
imp 752 20368
imp 688 20437
all 20438
spec 20439 0 2936
spec 20436 1 20440
= 0 117
imp 20442 89
= 2 132
imp 20444 89
all 20445
imp 20446 89
spec 3377 117 3378
spec 102 117 2936
mp 20447 20448 20449
subst 196 0 117 2936 3543
mp 10658 2936 20451
intro 20452
mp 20443 20450 20453
mp 364 20441 20454
mp 20396 20455 2936
mp 20368 20418 20456
mp 102 20457 5405
mp 185 20410 20458
intro 20459
dne 20460
mp 20409 2936 20461
intro 20462
gen 20463
mp 20398 20405 20464
intro 20465
dne 20466
mp 20376 2936 20467
intro 20468
subst 1202 17 0 2936 11929
spec 102 0 2936
subst 1686 0 17 20470 20471
mp 20376 2936 20472
intro 20473
mp 8851 20469 20474
intro 20475
dne 20476
intro 20477
intro 20478
gen 20479
gen 20480
gen 20481
mp 20381 20382 20482
= 117 198
imp 20484 89
all 20485
spec 203 17 2936
mp 8851 20487 2936
= 133 568
imp 20489 89
all 20490
imp 20491 89
= 8 917
imp 20493 89
all 20494
imp 20495 89
subst 2461 117 198 2936 7358
= 174 566
imp 20498 89
all 20499
imp 20500 89
= 7 389
imp 20502 89
all 20503
imp 20504 89
* 1 389
+ 20506 5
= 517 20507
imp 20508 89
all 20509
imp 20510 89
imp 20511 89
imp 20505 20512
imp 20513 89
imp 4265 37
imp 20514 20515
imp 20501 20516
imp 2543 20517
all 20518
all 20519
all 20520
imp 752 7561
imp 591 20522
all 20523
all 20524
imp 332 1121
imp 516 20526
all 20527
all 20528
= 118 695
imp 20530 89
all 20531
imp 20532 89
imp 2517 20533
imp 20529 20534
all 20535
all 20536
all 20537
imp 332 4341
imp 516 20539
all 20540
all 20541
= 118 728
imp 20543 89
all 20544
imp 20545 89
imp 2517 20546
imp 20542 20547
all 20548
all 20549
all 20550
= 517 325
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 314 20556
imp 20557 89
imp 20558 5482
imp 20501 20559
all 20560
all 20561
= 670 568
imp 20563 89
all 20564
imp 20565 89
= 524 622
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
imp 621 20571
imp 20572 89
= 524 648
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
imp 646 20578
imp 20579 89
imp 20580 37
imp 20573 20581
imp 2407 20582
imp 20566 20583
all 20584
all 20585
all 20586
imp 20587 2423
imp 20562 20588
imp 20551 20589
imp 332 1802
imp 516 20591
all 20592
all 20593
= 118 1113
imp 20595 89
all 20596
imp 20597 89
imp 2517 20598
imp 20594 20599
all 20600
all 20601
all 20602
= 7 1406
imp 20604 89
all 20605
imp 20606 89
imp 332 20607
imp 2407 20608
all 20609
all 20610
= 670 1422
imp 20612 89
all 20613
imp 20614 89
imp 2539 20615
imp 20611 20616
imp 20603 20617
all 20618
imp 332 1572
imp 516 20620
all 20621
all 20622
= 118 1125
imp 20624 89
all 20625
imp 20626 89
imp 2517 20627
imp 20623 20628
all 20629
all 20630
all 20631
= 7 2863
imp 20633 89
all 20634
imp 20635 89
imp 332 20636
imp 2407 20637
all 20638
all 20639
= 670 919
imp 20641 89
all 20642
imp 20643 89
imp 2539 20644
imp 20640 20645
imp 20632 20646
all 20647
all 20648
spec 2549 132 2936
spec 20649 1 20650
spec 20619 17 20651
spec 20590 5 20652
mp 20538 20653 2936
imp 4265 5482
imp 745 20655
all 20656
all 20657
subst 20658 117 198 2936 2936
mp 20525 20654 20659
= 670 132
imp 20661 89
all 20662
imp 20663 89
imp 533 37
imp 2460 20665
imp 2246 20666
imp 20664 20667
all 20668
all 20669
all 20670
subst 20671 117 198 2936 2936
mp 20521 20660 20672
subst 20496 198 117 20497 20673
mp 20492 2936 20674
intro 20675
gen 20676
mp 20486 20488 20677
intro 20678
dne 20679
mp 20357 2936 20680
intro 20681
= 8 568
imp 20683 89
all 20684
imp 20685 89
spec 102 290 2936
subst 20686 0 17 20470 20687
mp 20357 2936 20688
intro 20689
mp 8851 20682 20690
intro 20691
dne 20692
intro 20693
intro 20694
gen 20695
gen 20696
gen 20697
intro 20698
gen 20699
mp 20364 20483 20700
mp 2560 20350 20701
intro 20702
* 566 17
s 20704
= 7 20705
imp 20706 89
all 20707
imp 20708 89
* 1 20705
+ 20710 5
= 117 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
imp 20709 20716
imp 20717 89
imp 20718 89
all 20719
spec 340 17 20404
= 1 728
= 5 369
imp 20722 20723
imp 20722 89
imp 20725 109
imp 20726 89
imp 20724 20727
imp 20728 89
imp 20729 89
imp 2270 20730
imp 20731 89
imp 20732 89
all 20733
imp 20734 89
imp 332 20735
imp 1073 20736
all 20737
all 20738
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
all 20743
* 290 695
s 20745
= 7 20746
imp 20747 89
all 20748
imp 20749 89
* 1 20746
+ 20751 5
= 728 20752
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
imp 20750 20757
imp 20758 89
= 1 1113
imp 20760 2306
imp 20760 89
imp 20762 109
imp 20763 89
imp 20761 20764
imp 20765 89
imp 20766 89
imp 20759 20767
imp 20768 89
imp 20769 89
all 20770
imp 20771 89
imp 332 20772
imp 516 20773
all 20774
all 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
= 1 1125
imp 20783 2306
imp 20783 89
imp 20785 109
imp 20786 89
imp 20784 20787
imp 20788 89
imp 20789 89
imp 2304 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
imp 332 20795
imp 516 20796
all 20797
all 20798
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
all 20805
* 290 1113
s 20807
= 7 20808
imp 20809 89
all 20810
imp 20811 89
* 1 20808
+ 20813 5
= 1125 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
imp 20812 20819
imp 20820 89
imp 20821 2313
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 332 20826
imp 516 20827
all 20828
all 20829
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
all 20836
all 20837
= 1560 2297
imp 20839 89
all 20840
imp 20841 89
imp 20842 89
imp 2295 20843
imp 20844 89
imp 20845 2313
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
imp 332 20850
imp 516 20851
all 20852
all 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
all 20860
all 20861
all 20862
spec 2353 17 2936
spec 20863 5 20864
spec 20838 132 20865
spec 20806 1 20866
spec 20782 117 20867
= 795 917
imp 20869 89
all 20870
imp 20871 89
= 918 1422
imp 20873 89
all 20874
imp 20875 89
imp 1073 2507
all 20877
all 20878
imp 4192 89
imp 20879 20880
imp 20881 89
= 1423 6
imp 20883 89
all 20884
imp 20885 89
imp 5263 20886
spec 180 369 2936
spec 20887 517 20888
imp 4144 1121
imp 3043 20890
all 20891
all 20892
imp 1117 4168
imp 4517 20894
all 20895
all 20896
all 20897
imp 20898 5421
imp 20893 20899
imp 1117 20539
all 20901
all 20902
imp 4337 2512
imp 9733 20904
all 20905
all 20906
all 20907
= 5266 728
imp 20909 89
all 20910
imp 20911 89
imp 20908 20912
imp 20903 20913
all 20914
spec 20602 369 2936
spec 20915 5 20916
spec 20900 1 20917
mp 20879 20918 2936
mp 4192 20919 2936
mp 5285 20889 20920
intro 20921
mp 4192 2936 2936
intro 20923
intro 20924
mp 20881 2936 20925
intro 20926
dne 20927
mp 4192 20922 20928
intro 20929
mp 20879 2936 2936
intro 20931
intro 20932
mp 20881 2936 20933
intro 20934
dne 20935
mp 20879 20930 20936
intro 20937
* 917 132
s 20939
= 670 20940
imp 20941 89
all 20942
imp 20943 89
* 1 20940
+ 20945 117
= 369 20946
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 20944 20951
imp 20952 89
= 670 1406
imp 20954 89
all 20955
imp 20956 89
imp 5486 2483
imp 20957 20958
all 20959
all 20960
all 20961
imp 533 20607
imp 7565 20963
all 20964
all 20965
imp 704 20636
imp 5486 20967
all 20968
all 20969
= 670 2863
imp 20971 89
all 20972
imp 20973 89
= 174 2863
imp 20975 89
all 20976
imp 20977 89
imp 737 37
imp 20759 20979
imp 20978 20980
imp 20974 20981
all 20982
all 20983
all 20984
* 1422 369
s 20986
= 7 20987
imp 20988 89
all 20989
imp 20990 89
* 1 20987
+ 20992 5
= 517 20993
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
imp 20991 20998
imp 20999 89
imp 20760 2365
imp 21001 20764
imp 21002 89
imp 21003 89
imp 20759 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 752 21009
imp 3043 21010
all 21011
all 21012
imp 752 1121
imp 3043 21014
all 21015
all 21016
imp 1117 20516
imp 4517 21018
all 21019
all 21020
all 21021
imp 21022 89
imp 21017 21023
imp 21024 89
imp 21013 21025
imp 21000 21026
imp 20985 21027
imp 20970 21028
imp 20978 2412
all 21030
all 21031
= 670 3851
imp 21033 89
all 21034
imp 21035 89
= 174 3851
imp 21037 89
all 21038
imp 21039 89
imp 21040 2440
imp 21036 21041
all 21042
all 21043
all 21044
* 919 517
s 21046
= 7 21047
imp 21048 89
all 21049
imp 21050 89
* 1 21047
+ 21052 5
= 524 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 21051 21058
imp 21059 89
imp 4265 2473
imp 1117 21061
all 21062
all 21063
imp 4265 1269
imp 1117 21065
all 21066
all 21067
imp 4337 20666
imp 9733 21069
all 21070
all 21071
all 21072
imp 21073 89
imp 21068 21074
imp 21075 89
imp 21064 21076
imp 21060 21077
imp 21045 21078
imp 21032 21079
all 21080
imp 2438 2411
imp 2407 21082
all 21083
all 21084
* 173 1113
s 21086
= 7 21087
imp 21088 89
all 21089
imp 21090 89
* 1 21087
+ 21092 5
= 1125 21093
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 21091 21098
imp 21099 89
imp 21100 37
imp 20821 21101
imp 2423 21102
imp 2419 21103
all 21104
all 21105
all 21106
imp 20821 2468
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 533 21112
imp 516 21113
all 21114
all 21115
imp 21116 2491
imp 2270 21117
imp 21107 21118
imp 21085 21119
all 21120
all 21121
imp 21100 2411
imp 2407 21123
all 21124
all 21125
* 290 1125
s 21127
= 7 21128
imp 21129 89
all 21130
imp 21131 89
* 1 21128
+ 21133 5
= 1560 21134
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
imp 21132 21139
imp 21140 89
* 173 1125
s 21142
= 7 21143
imp 21144 89
all 21145
imp 21146 89
* 1 21143
+ 21148 5
= 1560 21149
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 21147 21154
imp 21155 89
imp 21156 37
imp 21141 21157
imp 2423 21158
imp 2419 21159
all 21160
all 21161
all 21162
= 695 526
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
imp 523 21168
imp 21169 89
imp 21141 2468
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
imp 21170 21175
imp 516 21176
all 21177
all 21178
imp 21170 1269
imp 516 21180
all 21181
all 21182
= 728 2263
imp 21184 89
all 21185
imp 21186 89
imp 21187 89
imp 2261 21188
imp 21189 89
= 728 697
imp 21191 89
all 21192
imp 21193 89
imp 21194 89
imp 694 21195
imp 21196 89
imp 21197 37
imp 21190 21198
imp 688 21199
imp 2028 21200
all 21201
all 21202
all 21203
imp 21204 89
imp 21183 21205
imp 21206 89
imp 21179 21207
imp 20759 21208
imp 21163 21209
imp 21126 21210
all 21211
all 21212
all 21213
imp 21156 2411
imp 2407 21215
all 21216
all 21217
* 290 1560
s 21219
= 7 21220
imp 21221 89
all 21222
imp 21223 89
* 1 21220
+ 21225 5
= 796 21226
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 21224 21231
imp 21232 89
* 173 1560
s 21234
= 7 21235
imp 21236 89
all 21237
imp 21238 89
* 1 21235
+ 21240 5
= 796 21241
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
imp 21239 21246
imp 21247 89
imp 21248 37
imp 21233 21249
imp 2423 21250
imp 2419 21251
all 21252
all 21253
all 21254
imp 21233 2468
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 533 21260
imp 516 21261
all 21262
all 21263
imp 21264 2491
imp 2304 21265
imp 21255 21266
imp 21218 21267
all 21268
all 21269
all 21270
all 21271
= 796 730
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
imp 727 21277
imp 21278 89
imp 21279 2411
imp 2407 21280
all 21281
all 21282
= 1394 2297
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 2295 21288
imp 21289 89
= 1394 2431
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
imp 2429 21295
imp 21296 89
imp 21297 37
imp 21290 21298
imp 2423 21299
imp 2419 21300
all 21301
all 21302
all 21303
= 1125 2453
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
imp 2451 21309
imp 21310 89
imp 21290 2468
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 533 21316
imp 516 21317
all 21318
all 21319
imp 21320 2491
imp 21311 21321
imp 21304 21322
imp 21283 21323
all 21324
all 21325
all 21326
all 21327
all 21328
spec 2501 132 2936
spec 21329 117 21330
spec 21272 5 21331
spec 21214 1 21332
spec 21122 369 21333
spec 21081 517 21334
spec 21029 17 21335
mp 20966 21336 2936
mp 20962 21337 2936
mp 20953 21338 2936
mp 20739 21339 2936
mp 20882 20938 21340
mp 20876 2936 21341
intro 21342
gen 21343
mp 20741 2936 21344
intro 21345
dne 21346
mp 20872 2936 21347
intro 21348
gen 21349
mp 20744 20868 21350
intro 21351
dne 21352
mp 572 2936 21353
intro 21354
gen 21355
mp 20720 20721 21356
intro 21357
dne 21358
intro 21359
intro 21360
intro 21361
gen 21362
gen 21363
gen 21364
gen 21365
mp 2550 20703 21366
intro 21367
* 566 1113
s 21369
= 7 21370
imp 21371 89
all 21372
imp 21373 89
* 1 21370
+ 21375 5
= 1125 21376
imp 21377 89
all 21378
imp 21379 89
imp 21380 89
imp 21374 21381
imp 21382 89
imp 21383 2279
imp 21384 89
imp 21385 89
all 21386
imp 21387 89
imp 2270 21388
imp 2028 21389
imp 5306 20723
imp 5306 89
imp 21392 109
imp 21393 89
imp 21391 21394
imp 21395 89
imp 21396 89
imp 21141 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 737 21402
imp 2595 21403
all 21404
spec 21405 5 2936
spec 21390 1 21406
mp 516 21407 2936
mp 533 21408 2936
imp 1202 89
= 8 369
imp 21411 89
all 21412
imp 21413 89
= 133 369
imp 21415 89
all 21416
imp 21417 89
= 4117 517
imp 21419 89
all 21420
imp 21421 89
= 25 517
imp 21423 89
all 21424
imp 21425 89
imp 20723 2461
imp 20723 89
imp 21428 2338
imp 21429 89
imp 21427 21430
imp 21431 89
imp 21432 977
imp 2390 21433
imp 21426 21434
imp 21422 21435
= 25 524
imp 21437 89
all 21438
imp 21439 89
imp 2306 2271
imp 2306 89
imp 21442 2338
imp 21443 89
imp 21441 21444
imp 21445 89
imp 21446 2599
imp 21428 21447
imp 21440 21448
imp 5285 21449
all 21450
= 25 695
imp 21452 89
all 21453
imp 21454 89
= 5 524
imp 21456 1222
imp 21456 89
imp 21458 2338
imp 21459 89
imp 21457 21460
imp 21461 89
imp 21462 1077
imp 2364 21463
imp 21455 21464
imp 20533 21465
all 21466
all 21467
spec 2378 132 2936
spec 21468 117 21469
spec 21451 1 21470
spec 21436 5 21471
imp 4125 4121
spec 259 117 2936
spec 21473 132 21474
* 917 728
s 21476
= 567 21477
imp 21478 89
all 21479
imp 21480 89
* 1 21477
+ 21482 132
= 1113 21483
imp 21484 89
all 21485
imp 21486 89
imp 21487 89
imp 21481 21488
imp 21489 89
= 918 917
imp 21491 89
all 21492
imp 21493 89
= 1423 1422
imp 21495 89
all 21496
imp 21497 89
* 1422 1113
s 21499
= 7 21500
imp 21501 89
all 21502
imp 21503 89
* 1 21500
+ 21505 5
= 1125 21506
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
imp 21504 21511
imp 21512 89
imp 21513 2530
imp 21498 21514
imp 21156 7561
imp 7565 21516
all 21517
spec 21518 369 2936
spec 21515 117 21519
spec 97 568 2936
mp 21494 21520 21521
mp 21490 21522 2936
mp 572 21475 21523
mp 21418 21472 21524
= 7 568
imp 21526 89
all 21527
imp 21528 89
spec 259 1 2936
spec 258 132 21530
= 567 1422
imp 21532 89
all 21533
imp 21534 89
imp 21383 2530
imp 21535 21536
spec 21518 17 2936
spec 21537 1 21538
imp 5263 4381
imp 2584 21540
= 795 17
imp 21542 89
all 21543
imp 21544 89
imp 113 4112
imp 21545 21546
all 21547
spec 130 173 2936
spec 21548 369 21549
spec 21541 568 21550
mp 2028 21551 2936
mp 5250 21552 5281
mp 2419 21539 21553
mp 2304 21554 2936
mp 21529 21531 21555
mp 21414 21525 21556
= 17 369
imp 4381 19834
spec 194 17 2936
spec 21559 369 21560
mp 2028 21561 2936
= 567 2291
imp 21563 89
all 21564
imp 21565 89
+ 2296 132
= 1113 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 21566 21572
imp 21573 89
= 117 517
imp 21513 21575
imp 21383 21576
imp 21498 21577
imp 21535 21578
= 795 919
imp 21580 89
all 21581
imp 21582 89
* 568 1125
s 21584
= 7 21585
imp 21586 89
all 21587
imp 21588 89
* 1 21585
+ 21590 5
= 1560 21591
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
imp 21589 21596
imp 21597 89
imp 21156 9176
imp 21598 21599
imp 7565 21600
imp 21583 21601
all 21602
imp 5486 21250
imp 20957 21604
all 21605
all 21606
spec 21607 17 2936
spec 21603 369 21608
spec 21579 117 21609
mp 2419 21610 21553
mp 21494 21611 21521
subst 21383 1 117 2936 2936
mp 21574 21612 21613
mp 21490 21614 2936
mp 21558 21562 21615
intro 21616
mp 21410 21557 21617
mp 2467 21618 2936
intro 21619
mp 2467 2936 2936
intro 21621
intro 21622
mp 2469 2936 21623
intro 21624
dne 21625
mp 2467 21620 21626
intro 21627
mp 2304 2936 2936
intro 21629
intro 21630
mp 2469 2936 21631
intro 21632
dne 21633
mp 2304 21628 21634
intro 21635
mp 2470 21636 2936
mp 516 2936 21637
intro 21638
gen 21639
mp 2472 21409 21640
intro 21641
dne 21642
intro 21643
intro 21644
gen 21645
gen 21646
mp 2481 2936 21647
* 566 695
s 21649
= 7 21650
imp 21651 89
all 21652
imp 21653 89
* 1 21650
+ 21655 5
= 728 21656
imp 21657 89
all 21658
imp 21659 89
imp 21660 89
imp 21654 21661
imp 21662 89
imp 21598 21397
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21663 21668
imp 2584 21669
imp 21233 2313
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 2438 21675
imp 1073 21676
all 21677
spec 21678 17 2936
spec 21670 1 21679
mp 2028 21680 2936
mp 2270 21681 2936
* 566 1125
s 21683
= 7 21684
imp 21685 89
all 21686
imp 21687 89
* 1 21684
+ 21689 5
= 1560 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 21688 21695
imp 21696 89
imp 5306 21558
imp 21392 1317
imp 21699 89
imp 21698 21700
imp 21701 89
imp 21702 89
imp 21697 21703
imp 21704 89
imp 21705 89
all 21706
= 174 20746
imp 21708 89
all 21709
imp 21710 89
+ 20751 17
= 728 21712
imp 21713 89
all 21714
imp 21715 89
imp 21716 89
imp 21711 21717
imp 21718 89
* 566 728
s 21720
= 7 21721
imp 21722 89
all 21723
imp 21724 89
* 1 21721
+ 21726 5
= 1113 21727
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 21725 21732
imp 21733 89
* 568 1560
s 21735
= 7 21736
imp 21737 89
all 21738
imp 21739 89
* 1 21736
+ 21741 5
= 796 21742
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
imp 21740 21747
imp 21748 89
imp 21749 2313
imp 21750 89
imp 21751 89
all 21752
imp 21753 89
imp 21734 21754
imp 3944 21755
* 290 796
s 21757
= 7 21758
imp 21759 89
all 21760
imp 21761 89
* 1 21758
+ 21763 5
= 1394 21764
imp 21765 89
all 21766
imp 21767 89
imp 21768 89
imp 21762 21769
imp 21770 89
= 1 695
imp 21772 21456
imp 21772 89
imp 21774 109
imp 21775 89
imp 21773 21776
imp 21777 89
imp 21778 89
imp 21771 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
imp 21100 21784
imp 3043 21785
all 21786
spec 21787 17 2936
spec 21756 5 21788
mp 2588 21789 2936
mp 21719 21790 2936
= 567 919
imp 21792 89
all 21793
imp 21794 89
= 918 1406
imp 21796 89
all 21797
imp 21798 89
= 795 1406
imp 21800 89
all 21801
imp 21802 89
* 917 1560
s 21804
= 7 21805
imp 21806 89
all 21807
imp 21808 89
* 1 21805
+ 21810 5
= 796 21811
imp 21812 89
all 21813
imp 21814 89
imp 21815 89
imp 21809 21816
imp 21817 89
imp 21749 5236
imp 21818 21819
imp 21803 21820
imp 21799 21821
= 1423 2863
imp 21823 89
all 21824
imp 21825 89
* 1422 796
s 21827
= 7 21828
imp 21829 89
all 21830
imp 21831 89
* 1 21828
+ 21833 5
= 1394 21834
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 21832 21839
imp 21840 89
* 173 796
s 21842
= 7 21843
imp 21844 89
all 21845
imp 21846 89
* 1 21843
+ 21848 5
= 1394 21849
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
imp 21847 21854
imp 21855 89
imp 21856 7267
imp 21841 21857
imp 20978 21858
imp 21826 21859
all 21860
* 290 1394
s 21862
= 7 21863
imp 21864 89
all 21865
imp 21866 89
* 1 21863
+ 21868 5
= 862 21869
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21867 21874
imp 21875 89
* 173 1394
s 21877
= 7 21878
imp 21879 89
all 21880
imp 21881 89
* 1 21878
+ 21883 5
= 862 21884
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
imp 21882 21889
imp 21890 89
imp 21891 37
imp 21876 21892
imp 21040 21893
imp 21036 21894
all 21895
all 21896
spec 21897 132 2936
spec 21861 117 21898
spec 21822 1 21899
= 918 5
imp 21901 89
all 21902
imp 21903 89
imp 7522 21904
imp 9467 21905
= 1423 17
imp 21907 89
all 21908
imp 21909 89
imp 113 5259
imp 21910 21911
all 21912
spec 130 566 2936
spec 21913 524 21914
spec 21906 1422 21915
mp 18836 21916 2936
spec 107 524 2936
mp 7512 21917 21918
mp 21583 21900 21919
imp 7522 4112
imp 9471 21921
= 918 17
imp 21923 89
all 21924
imp 21925 89
imp 113 21904
imp 21926 21927
all 21928
spec 130 290 2936
spec 21929 524 21930
spec 21922 1422 21931
mp 3944 21932 2936
mp 7512 21933 21918
mp 21795 21920 21934
imp 2306 21558
imp 21442 37
imp 21937 89
imp 21936 21938
imp 21939 89
= 17 517
imp 21941 89
= 17 524
imp 21943 5306
imp 21943 89
imp 21945 1222
imp 21946 89
imp 21944 21947
imp 21948 89
imp 21456 5306
imp 21950 21460
imp 21951 89
imp 21952 37
imp 21949 21953
imp 21442 21954
imp 21942 21955
= 117 524
imp 21957 89
= 117 695
imp 21959 2305
imp 21959 89
imp 21961 1202
imp 21962 89
imp 21960 21963
imp 21964 89
= 5 695
imp 21966 2305
imp 21966 89
imp 21968 2338
imp 21969 89
imp 21967 21970
imp 21971 89
imp 21972 1316
imp 21965 21973
imp 21458 21974
imp 21958 21975
all 21976
= 17 695
imp 21978 89
= 17 728
imp 21980 21772
imp 21980 89
imp 21982 1222
imp 21983 89
imp 21981 21984
imp 21985 89
= 5 728
imp 21987 21772
imp 21987 89
imp 21989 2338
imp 21990 89
imp 21988 21991
imp 21992 89
imp 21993 37
imp 21986 21994
imp 21968 21995
imp 21979 21996
all 21997
all 21998
= 17 1113
imp 22000 1202
imp 22000 89
imp 22002 1222
imp 22003 89
imp 22001 22004
imp 22005 89
= 5 1113
imp 22007 1202
imp 22007 89
imp 22009 2338
imp 22010 89
imp 22008 22011
imp 22012 89
imp 22013 37
imp 22006 22014
imp 2367 22015
imp 2381 22016
all 22017
all 22018
all 22019
spec 2402 517 2936
spec 22020 369 22021
spec 21999 5 22022
spec 21977 1 22023
spec 21956 17 22024
= 132 524
imp 21904 7226
spec 194 132 2936
spec 22027 524 22028
mp 18836 22029 2936
* 919 1125
s 22031
= 918 22032
imp 22033 89
all 22034
imp 22035 89
* 1 22032
+ 22037 517
= 1560 22038
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
imp 22036 22043
imp 22044 89
= 918 21585
imp 22046 89
all 22047
imp 22048 89
+ 21590 517
= 1560 22050
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 22049 22055
imp 22056 89
= 1405 919
imp 22058 89
all 22059
imp 22060 89
= 5431 1406
imp 22062 89
all 22063
imp 22064 89
* 1406 1560
s 22066
= 7 22067
imp 22068 89
all 22069
imp 22070 89
* 1 22067
+ 22072 5
= 796 22073
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
imp 22071 22078
imp 22079 89
= 369 695
imp 22080 22081
imp 21818 22082
imp 22065 22083
imp 21799 22084
spec 21861 524 21898
spec 22085 369 22086
mp 21583 22087 21919
spec 97 1422 2936
mp 22061 22088 22089
subst 21818 5 369 2936 2936
mp 22057 22090 22091
mp 22045 22092 2936
mp 22026 22030 22093
intro 22094
mp 21428 22025 22095
imp 4112 19859
spec 194 117 2936
spec 22097 524 22098
mp 3944 22099 2936
= 918 21684
imp 22101 89
all 22102
imp 22103 89
+ 21689 517
= 1560 22105
imp 22106 89
all 22107
imp 22108 89
imp 22109 89
imp 22104 22110
imp 22111 89
= 132 695
imp 22080 22113
imp 21749 22114
imp 22065 22115
imp 21803 22116
= 918 2863
imp 22118 89
all 22119
imp 22120 89
* 917 796
s 22122
= 7 22123
imp 22124 89
all 22125
imp 22126 89
* 1 22123
+ 22128 5
= 1394 22129
imp 22130 89
all 22131
imp 22132 89
imp 22133 89
imp 22127 22134
imp 22135 89
imp 21856 7246
imp 22136 22137
imp 20978 22138
imp 22121 22139
all 22140
spec 21897 117 2936
spec 22141 524 22142
spec 22117 369 22143
mp 21795 22144 21934
mp 22061 22145 22089
subst 21749 1 369 2936 2936
mp 22112 22146 22147
mp 22045 22148 2936
mp 21957 22100 22149
intro 22150
mp 2274 22096 22151
mp 21940 22152 2936
mp 21702 22153 2936
subst 21818 5 1 22154 2936
mp 21598 21935 22155
mp 21697 22156 2936
intro 22157
mp 21702 2936 2936
intro 22159
intro 22160
mp 21704 2936 22161
intro 22162
dne 22163
mp 21702 22158 22164
intro 22165
mp 21697 2936 2936
intro 22167
intro 22168
mp 21704 2936 22169
intro 22170
dne 22171
mp 21697 22166 22172
intro 22173
mp 21705 22174 2936
mp 2335 2936 22175
intro 22176
gen 22177
mp 21707 21791 22178
intro 22179
dne 22180
intro 22181
mp 2278 2936 2936
intro 22183
intro 22184
mp 21384 2936 22185
intro 22186
dne 22187
mp 2278 22182 22188
intro 22189
mp 21383 2936 2936
intro 22191
intro 22192
mp 21384 2936 22193
intro 22194
dne 22195
mp 21383 22190 22196
intro 22197
mp 21385 22198 2936
mp 4974 2936 22199
intro 22200
gen 22201
mp 21387 21682 22202
intro 22203
dne 22204
intro 22205
intro 22206
intro 22207
intro 22208
gen 22209
gen 22210
gen 22211
mp 2488 21648 22212
intro 22213
intro 22214
intro 22215
intro 22216
intro 22217
gen 22218
gen 22219
gen 22220
gen 22221
gen 22222
gen 22223
gen 22224
mp 2502 21368 22225
intro 22226
mp 2391 2936 2936
intro 22228
intro 22229
mp 2393 2936 22230
intro 22231
dne 22232
mp 2390 22233 2936
mp 2385 2936 2936
intro 22235
intro 22236
mp 2387 2936 22237
intro 22238
dne 22239
mp 2384 22240 2936
subst 2338 1 17 22241 5456
subst 18815 1 5 22234 22242
mp 37 2936 22243
intro 22244
mp 2389 2936 2936
intro 22246
intro 22247
mp 2393 2936 22248
intro 22249
dne 22250
mp 2272 22251 2936
subst 18815 1 117 22252 22242
mp 2380 2936 22253
intro 22254
dne 22255
mp 37 2936 22256
intro 22257
mp 2390 22245 22258
intro 22259
dne 22260
mp 37 2936 22261
intro 22262
mp 2383 2936 2936
intro 22264
intro 22265
mp 2387 2936 22266
intro 22267
dne 22268
mp 2382 22269 2936
subst 2338 1 5 22234 5456
subst 1317 1 117 22270 22271
mp 2365 2936 22272
intro 22273
dne 22274
mp 37 2936 22275
intro 22276
subst 1222 5 132 2936 18784
subst 18815 132 5 22278 2936
mp 37 2936 22279
intro 22280
mp 2390 22277 22281
intro 22282
dne 22283
mp 37 2936 22284
intro 22285
mp 2384 22263 22286
intro 22287
dne 22288
intro 22289
intro 22290
intro 22291
intro 22292
gen 22293
gen 22294
gen 22295
gen 22296
gen 22297
mp 2403 22227 22298
intro 22299
mp 2368 2936 2936
intro 22301
intro 22302
mp 2370 2936 22303
intro 22304
dne 22305
mp 2367 22306 2936
subst 2338 1 5 22307 5456
imp 1318 5496
imp 126 22309
spec 215 5 2936
spec 22310 117 22311
mp 2362 22312 2936
mp 2367 22313 2936
subst 1310 5 1 22308 22314
mp 1269 2936 22315
intro 22316
mp 2366 2936 2936
intro 22318
intro 22319
mp 2370 2936 22320
intro 22321
dne 22322
mp 2365 22323 2936
subst 2338 1 17 22324 5456
imp 19834 4381
imp 640 22326
spec 215 17 2936
spec 22327 117 22328
mp 2358 22329 2936
subst 1202 17 117 2936 11929
subst 1317 117 17 22331 2936
mp 2363 2936 22332
intro 22333
mp 2381 22330 22334
subst 1310 17 1 22325 22335
mp 1269 2936 22336
intro 22337
mp 2367 22317 22338
intro 22339
dne 22340
intro 22341
intro 22342
intro 22343
intro 22344
gen 22345
gen 22346
gen 22347
gen 22348
mp 2379 22300 22349
intro 22350
imp 20759 21397
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
imp 22356 89
all 22357
imp 22358 89
imp 384 22359
all 22360
imp 20821 21779
imp 22362 89
imp 22363 89
all 22364
imp 22365 89
imp 332 22366
imp 516 22367
all 22368
all 22369
imp 22370 89
all 22371
imp 22372 89
imp 22373 89
all 22374
imp 22375 89
imp 22361 22376
imp 2305 2272
imp 22378 2310
imp 22379 89
imp 22380 89
imp 2304 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 384 22389
all 22390
imp 20722 2306
imp 22392 20727
imp 22393 89
imp 22394 89
imp 21141 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 332 22400
imp 516 22401
all 22402
all 22403
imp 22404 89
all 22405
imp 22406 89
imp 22407 89
all 22408
imp 22409 89
imp 22391 22410
all 22411
imp 20821 2279
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
all 22418
imp 22419 89
imp 384 22420
all 22421
imp 332 21675
imp 516 22423
all 22424
all 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 22422 22432
all 22433
all 22434
= 1560 2263
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
imp 2261 22440
imp 22441 89
imp 22442 2279
imp 22443 89
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 384 22450
all 22451
imp 21290 2313
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 332 22457
imp 516 22458
all 22459
all 22460
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 22452 22467
all 22468
all 22469
all 22470
spec 2333 132 2936
spec 22471 117 22472
spec 22435 17 22473
spec 22412 5 22474
spec 22377 1 22475
imp 533 89
all 22477
imp 704 89
all 22479
imp 22480 89
= 728 325
imp 22482 89
all 22483
imp 22484 89
imp 22485 89
imp 314 22486
imp 22487 89
imp 22488 89
all 22489
imp 22490 89
all 22491
spec 342 369 2936
spec 22492 132 22493
spec 22481 1 22494
imp 21663 21397
imp 22496 89
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 21432 89
all 22504
imp 21941 2271
imp 21942 2338
imp 22507 89
imp 22506 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 21957 1222
imp 21958 2338
imp 22515 89
imp 22514 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
all 22521
spec 2348 1 2936
spec 2347 132 22523
spec 22522 117 22524
spec 22513 1 22525
* 568 728
s 22527
= 7 22528
imp 22529 89
all 22530
imp 22531 89
* 1 22528
+ 22533 5
= 1113 22534
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 22532 22539
imp 22540 89
imp 22541 2313
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
imp 22546 89
all 22547
imp 22548 89
spec 22547 1 2936
= 174 2257
imp 22551 89
all 22552
imp 22553 89
+ 2262 17
= 695 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 22554 22560
imp 22561 89
imp 22562 22504
imp 22563 89
spec 22498 5 2936
mp 22562 2936 2936
mp 21432 22566 2936
intro 22567
mp 22564 22565 22568
intro 22569
mp 22500 22550 22570
intro 22571
mp 22549 2936 22572
intro 22573
gen 22574
mp 22505 22526 22575
intro 22576
dne 22577
mp 22503 2936 22578
intro 22579
gen 22580
mp 22478 22495 22581
intro 22582
dne 22583
intro 22584
gen 22585
mp 2289 22476 22586
gen 22587
gen 22588
gen 22589
gen 22590
gen 22591
mp 2354 22351 22592
intro 22593
imp 4974 89
imp 4974 2338
= 1 1
imp 22595 22597
imp 22598 89
imp 22596 22599
imp 22600 89
spec 2343 1 2936
mp 4974 2936 2936
intro 22603
dne 22604
intro 22605
mp 22596 2936 22606
intro 5456
mp 22598 22607 22608
intro 22609
mp 22601 22602 22610
intro 22611
mp 2345 2936 22612
intro 22613
= 5 5
imp 4974 22615
imp 22595 109
imp 22617 89
imp 22616 22618
imp 22619 89
spec 2343 5 2936
intro 18784
mp 22616 2936 22622
mp 22617 22623 22606
intro 22624
mp 22620 22621 22625
intro 22626
mp 2345 2936 22627
intro 22628
mp 22595 22614 22629
intro 22630
dne 22631
gen 22632
gen 22633
gen 22634
gen 22635
mp 2349 22594 22636
intro 22637
= 7 173
imp 22639 89
all 22640
imp 22641 89
imp 22642 2287
all 22643
imp 2407 2319
all 22645
all 22646
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
all 22651
imp 22652 89
imp 22644 22653
imp 2329 22654
all 22655
imp 2460 2468
imp 22657 89
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
all 22662
imp 22663 89
imp 20368 22664
all 22665
imp 332 22356
imp 20414 22667
all 22668
all 22669
imp 22670 89
all 22671
imp 22672 89
imp 22673 89
all 22674
imp 22675 89
imp 22666 22676
ind 2329
= 0 325
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
imp 314 22683
imp 22684 89
imp 22685 2284
imp 20414 22686
all 22687
all 22688
imp 22689 89
all 22690
imp 22691 89
spec 22674 0 2936
* 173 0
s 22694
= 7 22695
imp 22696 89
all 22697
imp 22698 89
* 1 22695
+ 22700 5
= 0 22701
imp 22702 89
all 22703
imp 22704 89
imp 22705 89
imp 22699 22706
imp 22707 89
imp 22708 22661
imp 20414 22709
all 22710
all 22711
spec 22690 0 2936
= 174 17
imp 22714 89
all 22715
imp 22716 89
spec 186 5 2936
= 2 17
imp 22719 89
all 22720
imp 22721 89
= 670 0
imp 22723 89
all 22724
imp 22725 89
imp 102 5496
imp 22726 22727
= 567 17
imp 22729 89
all 22730
imp 22731 89
imp 113 4381
imp 22732 22733
all 22734
spec 130 6 2936
spec 22735 0 22736
spec 22728 5 22737
mp 20414 22738 2936
spec 102 5 2936
mp 22722 22739 22740
mp 22717 22718 22741
intro 22742
dne 22743
intro 22744
intro 22745
gen 22746
gen 22747
mp 22712 22713 22748
intro 22749
mp 22692 22693 22750
intro 22751
intro 22752
mp 22677 22678 22753
imp 294 22359
spec 22755 1 2936
= 25 173
imp 22757 89
all 22758
imp 22759 89
imp 126 191
imp 745 22761
spec 5499 5 5500
spec 22762 6 22763
mp 384 22764 2936
spec 107 5 2936
mp 22760 22765 22766
mp 22642 22756 22767
intro 22768
gen 22769
mp 2289 2936 22770
imp 2423 22367
all 22772
all 22773
imp 22774 89
all 22775
imp 22776 89
imp 22777 89
all 22778
imp 22779 89
= 174 1422
imp 22781 89
all 22782
imp 22783 89
imp 20722 21966
imp 22785 20727
imp 22786 89
imp 22787 89
imp 21141 22788
imp 22789 89
imp 22790 89
all 22791
imp 22792 89
imp 332 22793
imp 22784 22794
all 22795
all 22796
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
= 7 802
imp 22804 89
all 22805
imp 22806 89
+ 807 5
= 728 22808
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 22807 22813
imp 22814 89
imp 22815 21397
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 22820 89
all 22821
= 670 290
imp 22823 89
all 22824
imp 22825 89
imp 2318 89
all 22827
imp 22828 89
imp 2411 22829
spec 22830 17 2936
spec 97 173 2936
mp 22826 22831 22832
imp 20760 21987
imp 22834 20764
imp 22835 89
imp 22836 89
imp 21233 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
imp 332 22842
imp 7565 22843
all 22844
all 22845
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
all 22850
imp 22851 89
= 670 5713
imp 22853 89
all 22854
imp 22855 89
+ 5718 117
= 17 22857
imp 22858 89
all 22859
imp 22860 89
imp 22861 89
imp 22856 22862
imp 22863 89
imp 533 332
imp 1073 22865
all 22866
all 22867
imp 22868 89
imp 22864 22869
imp 22870 89
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
all 22875
= 670 1628
imp 22877 89
all 22878
imp 22879 89
+ 1633 117
= 17 22881
imp 22882 89
all 22883
imp 22884 89
imp 22885 89
imp 22880 22886
imp 22887 89
imp 3043 705
all 22889
all 22890
imp 22891 89
imp 22888 22892
imp 22893 89
imp 22894 89
all 22895
imp 22896 89
imp 22897 89
all 22898
imp 22899 89
imp 737 332
imp 688 22901
all 22902
all 22903
imp 22904 89
imp 684 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
imp 22910 89
all 22911
imp 22912 89
all 22913
= 1113 697
imp 22915 89
all 22916
imp 22917 89
imp 22918 89
imp 694 22919
imp 22920 89
imp 22921 332
imp 688 22922
all 22923
all 22924
imp 22925 89
imp 684 22926
imp 22927 89
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
all 22932
imp 22933 89
all 22934
all 22935
spec 720 17 2936
spec 22936 5 22937
spec 22914 117 22938
spec 22900 1 22939
imp 20783 22007
imp 22941 20787
imp 22942 89
imp 22943 89
imp 21771 22944
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
imp 332 22949
imp 5486 22950
all 22951
all 22952
imp 22953 89
all 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
= 1 1560
= 5 1125
imp 22960 22961
imp 22960 89
imp 22963 109
imp 22964 89
imp 22962 22965
imp 22966 89
imp 22967 89
imp 21876 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
imp 332 22973
imp 20978 22974
all 22975
all 22976
imp 22977 89
all 22978
imp 22979 89
imp 22980 89
all 22981
imp 22982 89
imp 4144 22949
imp 5486 22984
all 22985
all 22986
imp 22987 89
all 22988
imp 22989 89
spec 22981 5 2936
spec 22988 1 2936
* 566 796
s 22993
= 7 22994
imp 22995 89
all 22996
imp 22997 89
* 1 22994
+ 22999 5
= 1394 23000
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
imp 22998 23005
imp 23006 89
imp 23007 22944
imp 23008 89
imp 23009 89
all 23010
imp 23011 89
imp 2270 23012
imp 4187 23013
imp 737 22973
imp 1117 23015
all 23016
spec 23017 5 2936
spec 23014 1 23018
mp 1073 23019 2936
imp 737 4265
imp 1117 23021
all 23022
all 23023
imp 2438 533
imp 4337 23025
all 23026
all 23027
imp 629 2270
imp 4187 23029
imp 23028 23030
imp 21100 704
imp 1798 23032
all 23033
all 23034
imp 4265 737
imp 1117 23036
imp 23035 23037
all 23038
imp 21156 737
imp 516 23040
all 23041
all 23042
imp 533 2438
imp 745 23044
imp 23043 23045
all 23046
all 23047
= 1113 526
imp 23049 89
all 23050
imp 23051 89
imp 23052 89
imp 523 23053
imp 23054 89
imp 21248 23055
imp 516 23056
all 23057
all 23058
= 695 648
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
imp 646 23064
imp 23065 89
imp 23066 21100
imp 745 23067
imp 23059 23068
all 23069
all 23070
all 23071
imp 21856 533
imp 516 23073
all 23074
all 23075
imp 752 21156
imp 745 23077
imp 23076 23078
all 23079
all 23080
all 23081
all 23082
= 862 730
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 727 23088
imp 23089 89
imp 23090 533
imp 516 23091
all 23092
all 23093
= 796 526
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
imp 523 23099
imp 23100 89
imp 752 23101
imp 745 23102
imp 23094 23103
all 23104
all 23105
all 23106
all 23107
all 23108
spec 761 517 2936
spec 23109 369 23110
spec 23083 117 23111
spec 23072 17 23112
spec 23048 524 23113
spec 23039 5 23114
spec 23031 1 23115
mp 23024 23116 2936
mp 1073 23117 2936
mp 332 23118 2936
mp 533 23020 23119
intro 23120
spec 22310 524 22311
= 670 6
imp 23123 89
all 23124
imp 23125 89
imp 23126 126
spec 259 5 2936
spec 23127 524 23128
mp 7565 23129 2936
mp 21455 23122 23130
mp 21458 23131 2936
mp 1073 23121 23132
mp 22842 2936 23133
intro 23134
imp 20783 22000
imp 20785 1317
imp 23137 89
imp 23136 23138
imp 23139 89
imp 23140 89
imp 21856 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
subst 1222 5 524 2936 18784
* 2863 796
s 23148
= 7 23149
imp 23150 89
all 23151
imp 23152 89
* 1 23149
+ 23154 5
= 1394 23155
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
imp 23153 23160
imp 23161 89
imp 23162 22944
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
= 7 921
imp 23168 89
all 23169
imp 23170 89
+ 926 5
= 132 23172
imp 23173 89
all 23174
imp 23175 89
imp 23176 89
imp 23171 23177
imp 23178 89
* 1406 132
s 23180
= 918 23181
imp 23182 89
all 23183
imp 23184 89
* 1 23181
+ 23186 517
= 369 23187
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
imp 23185 23192
imp 23193 89
= 7 23181
imp 23195 89
all 23196
imp 23197 89
+ 23186 5
= 369 23199
imp 23200 89
all 23201
imp 23202 89
imp 23203 89
imp 23198 23204
imp 23205 89
imp 23206 7225
imp 23194 23207
* 2863 369
s 23209
= 174 23210
imp 23211 89
all 23212
imp 23213 89
* 1 23210
+ 23215 17
= 517 23216
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
imp 23214 23221
imp 23222 89
= 7 23210
imp 23224 89
all 23225
imp 23226 89
+ 23215 5
= 517 23228
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
imp 23227 23233
imp 23234 89
imp 23235 109
imp 23223 23236
all 23237
= 174 2447
imp 23239 89
all 23240
imp 23241 89
+ 2452 17
= 524 23243
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 23242 23248
imp 23249 89
imp 2460 109
imp 23250 23251
all 23252
all 23253
= 695 467
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
imp 465 23259
imp 23260 89
= 695 622
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
imp 621 23266
imp 23267 89
imp 23268 109
imp 23261 23269
all 23270
all 23271
all 23272
spec 635 117 2936
spec 23273 17 23274
spec 23254 524 23275
spec 23238 132 23276
spec 23208 1 23277
mp 5851 23278 2936
= 174 430
imp 23280 89
all 23281
imp 23282 89
* 1 430
+ 23284 17
= 369 23285
imp 23286 89
all 23287
imp 23288 89
imp 23289 89
imp 23283 23290
imp 23291 89
subst 23292 5 524 2936 2936
mp 23179 23279 23293
subst 23167 132 1 23294 2936
subst 23146 524 5 23147 23295
mp 22842 2936 23296
intro 23297
mp 21458 23135 23298
intro 23299
dne 23300
intro 23301
intro 23302
gen 23303
gen 23304
mp 22846 22992 23305
intro 23306
mp 22990 22991 23307
intro 23308
intro 23309
mp 22868 2936 2936
intro 23311
intro 23312
mp 22870 2936 23313
intro 23314
dne 23315
mp 22868 23310 23316
intro 23317
mp 22864 2936 2936
intro 23319
intro 23320
mp 22870 2936 23321
intro 23322
dne 23323
mp 22864 23318 23324
intro 23325
mp 22871 23326 2936
mp 22983 2936 23327
intro 23328
gen 23329
mp 22873 2936 23330
intro 23331
dne 23332
mp 22959 2936 23333
intro 23334
gen 23335
mp 22876 22940 23336
intro 23337
dne 23338
mp 22852 2936 23339
intro 23340
gen 23341
mp 22822 22833 23342
intro 23343
dne 23344
mp 22803 2936 23345
intro 23346
gen 23347
mp 2324 2936 23348
intro 23349
dne 23350
mp 22780 2936 23351
intro 23352
gen 23353
mp 2327 22771 23354
intro 23355
dne 23356
intro 23357
intro 23358
gen 23359
mp 22656 22754 23360
gen 23361
gen 23362
gen 23363
gen 23364
mp 2334 22638 23365
intro 23366
spec 226 17 2936
= 0 17
imp 23369 89
= 2 117
imp 23371 89
all 23372
imp 23373 89
spec 3377 17 3378
spec 102 17 2936
mp 23374 23375 23376
subst 196 0 17 2936 3543
mp 1201 2936 23378
intro 23379
mp 23370 23377 23380
mp 498 23368 23381
imp 516 89
imp 1300 23383
imp 23384 89
imp 2584 89
imp 2676 23386
imp 23387 89
+ 2034 2606
+ 517 2608
= 23389 23390
imp 23391 89
all 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
+ 2045 2606
= 23398 2609
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
imp 23397 23406
imp 23407 89
imp 23408 89
imp 23388 23409
imp 23410 89
imp 23411 89
imp 3272 23412
imp 23413 89
imp 23414 89
all 23415
imp 23416 89
imp 23417 89
all 23418
= 795 2863
imp 23420 89
all 23421
imp 23422 89
imp 23423 18663
all 23424
all 23425
all 23426
all 23427
all 23428
* 831 117
s 23430
= 1423 23431
imp 23432 89
all 23433
imp 23434 89
* 1 23431
+ 23436 524
= 132 23437
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
imp 23435 23442
imp 23443 89
* 831 5
s 23445
= 918 23446
imp 23447 89
all 23448
imp 23449 89
* 1 23446
+ 23451 517
= 17 23452
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
imp 23450 23457
imp 23458 89
imp 23459 89
imp 23444 23460
imp 23461 89
imp 23462 89
imp 23429 23463
imp 23464 89
imp 23465 89
imp 794 23466
imp 23467 89
imp 23468 89
imp 779 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
= 795 3851
imp 23484 89
all 23485
imp 23486 89
imp 23487 910
all 23488
all 23489
all 23490
all 23491
all 23492
s 917
* 23494 117
s 23495
= 1405 23496
imp 23497 89
all 23498
imp 23499 89
* 1 23496
+ 23501 695
= 132 23502
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
imp 23500 23507
imp 23508 89
* 23494 5
s 23510
= 795 23511
imp 23512 89
all 23513
imp 23514 89
* 1 23511
+ 23516 369
= 17 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
imp 23515 23522
imp 23523 89
imp 23524 89
imp 23509 23525
imp 23526 89
imp 23527 89
imp 23493 23528
imp 23529 89
imp 23530 89
imp 794 23531
imp 23532 89
imp 23533 89
imp 779 23534
imp 23535 89
imp 23536 89
all 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
imp 4152 89
imp 17383 23549
imp 23550 89
= 18849 17062
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
imp 23558 89
imp 18848 23559
imp 23560 89
imp 23561 89
imp 23551 23562
imp 23563 89
imp 23564 89
imp 1069 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23548 23573
imp 1911 2759
all 23575
all 23576
all 23577
all 23578
all 23579
imp 23580 1952
imp 23581 89
imp 23582 89
imp 794 23583
imp 23584 89
imp 23585 89
imp 779 23586
imp 23587 89
imp 23588 89
all 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 23597 89
all 23598
imp 23599 89
imp 1398 3013
all 23601
all 23602
all 23603
all 23604
all 23605
imp 23606 2000
imp 23607 89
imp 23608 89
imp 794 23609
imp 23610 89
imp 23611 89
imp 779 23612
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
imp 5031 18901
imp 23627 89
+ 369 3813
= 9475 23629
imp 23630 89
all 23631
imp 23632 89
imp 23633 89
all 23634
imp 23635 89
imp 23636 18920
imp 23637 89
imp 23638 89
imp 23628 23639
imp 23640 89
imp 23641 89
imp 23626 23642
imp 23643 89
imp 23644 89
all 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23600 23650
all 23651
imp 1911 1043
all 23653
all 23654
all 23655
all 23656
all 23657
imp 23658 1952
imp 23659 89
imp 23660 89
imp 794 23661
imp 23662 89
imp 23663 89
imp 779 23664
imp 23665 89
imp 23666 89
all 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
all 23676
imp 23677 89
imp 4242 18981
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23678 23686
all 23687
all 23688
spec 2073 132 2936
spec 23689 1 23690
spec 23652 17 23691
spec 23574 5 23692
imp 5035 910
all 23694
all 23695
all 23696
all 23697
all 23698
= 1405 5321
imp 23700 89
all 23701
imp 23702 89
+ 5326 695
= 132 23704
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 23703 23709
imp 23710 89
= 1423 5336
imp 23712 89
all 23713
imp 23714 89
+ 5341 524
= 17 23716
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 23715 23721
imp 23722 89
imp 23723 89
imp 23711 23724
imp 23725 89
imp 23726 89
imp 23699 23727
imp 23728 89
imp 23729 89
imp 794 23730
imp 23731 89
imp 23732 89
imp 779 23733
imp 23734 89
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
all 23745
imp 23746 89
subst 23747 117 198 2936 2936
mp 23483 23693 23748
mp 23411 2936 2936
intro 23750
intro 23751
mp 23413 2936 23752
intro 23753
dne 23754
mp 23388 2936 2936
intro 23756
intro 23757
mp 23410 23755 23758
intro 23759
dne 23760
mp 23388 2936 23761
intro 23762
gen 23763
mp 23416 2936 23764
intro 23765
dne 23766
mp 2031 2936 23767
intro 23768
gen 23769
mp 23419 23749 23770
intro 23771
dne 23772
mp 23385 2936 23773
intro 23774
gen 23775
mp 20486 23382 23776
intro 23777
dne 23778
mp 2249 2936 23779
intro 23780
imp 1300 1355
imp 23782 89
imp 1112 1605
all 23784
all 23785
all 23786
all 23787
all 23788
imp 23789 1869
imp 23790 89
imp 23791 89
imp 794 23792
imp 23793 89
imp 23794 89
imp 779 23795
imp 23796 89
imp 23797 89
all 23798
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
imp 18669 18732
imp 23810 89
imp 23811 89
imp 794 23812
imp 23813 89
imp 23814 89
imp 779 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 23826 89
all 23827
imp 23828 89
imp 23829 6180
imp 8726 1869
imp 23831 89
imp 23832 89
imp 794 23833
imp 23834 89
imp 23835 89
imp 779 23836
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
imp 23850 1892
all 23851
spec 1895 117 2936
spec 23852 5 23853
spec 23830 1 23854
imp 5035 18663
all 23856
all 23857
all 23858
all 23859
all 23860
= 1423 5321
imp 23862 89
all 23863
imp 23864 89
+ 5326 524
= 132 23866
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
imp 23865 23871
imp 23872 89
= 918 5336
imp 23874 89
all 23875
imp 23876 89
+ 5341 517
= 17 23878
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
imp 23877 23883
imp 23884 89
imp 23885 89
imp 23873 23886
imp 23887 89
imp 23888 89
imp 23861 23889
imp 23890 89
imp 23891 89
imp 794 23892
imp 23893 89
imp 23894 89
imp 779 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
all 23907
imp 23908 89
subst 23909 17 0 2936 2936
mp 23809 23855 23910
mp 1891 23911 5880
intro 23912
dne 23913
subst 2338 1 0 23914 5456
imp 20422 89
imp 1310 23916
imp 23917 89
mp 1891 23911 5888
intro 23919
dne 23920
subst 1222 5 51 23921 18784
mp 2242 2936 2936
mp 364 23923 3282
intro 23924
subst 23918 51 5 23922 23925
subst 23783 0 1 23915 23926
mp 2249 2936 23927
intro 23928
mp 8851 23781 23929
intro 23930
dne 23931
intro 23932
intro 23933
gen 23934
gen 23935
gen 23936
gen 23937
mp 2255 23367 23938
intro 23939
imp 1972 2233
all 23941
all 23942
imp 2236 23943
all 23944
+ 2205 1241
+ 2209 1243
= 23946 23947
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 1889 23954
all 23955
all 23956
ind 2236
+ 2194 1719
= 23959 2226
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
all 23964
imp 23965 89
subst 2338 1 0 5883 5456
+ 2207 1719
+ 3443 981
= 23968 23969
imp 23970 89
all 23971
imp 23972 89
imp 23973 89
all 23974
imp 23975 89
subst 1222 5 51 5891 18784
* 51 51
+ 23978 1719
= 23979 2076
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
= 23978 1
= 1 3443
subst 23988 3443 51 3522 3520
spec 56 51 2936
subst 23987 51 3443 23989 23990
+ 17 1719
+ 23978 981
= 23992 23993
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
refl 23978
law 24001
= 23992 2076
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
all 24007
imp 24008 89
spec 1905 17 2936
spec 24009 23978 24010
subst 24000 23978 23978 24002 24011
subst 23986 23978 3443 23991 24012
subst 23976 51 5 23977 24013
subst 23966 0 1 23967 24014
intro 24015
imp 23789 18732
imp 24017 89
imp 24018 89
imp 794 24019
imp 24020 89
imp 24021 89
imp 779 24022
imp 24023 89
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
all 24028
imp 24029 89
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
imp 24036 6180
imp 18709 1892
all 24038
spec 1895 17 2936
spec 24039 5 24040
spec 24037 1 24041
mp 1889 24042 2936
mp 1892 24016 24043
intro 24044
gen 24045
gen 24046
mp 23957 23958 24047
= 795 5971
imp 24049 89
all 24050
imp 24051 89
imp 24052 18663
all 24053
all 24054
all 24055
all 24056
all 24057
s 919
* 24059 117
s 24060
= 1423 24061
imp 24062 89
all 24063
imp 24064 89
* 1 24061
+ 24066 524
= 132 24067
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
imp 24065 24072
imp 24073 89
* 24059 5
s 24075
= 795 24076
imp 24077 89
all 24078
imp 24079 89
* 1 24076
+ 24081 369
= 17 24082
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
imp 24080 24087
imp 24088 89
imp 24089 89
imp 24074 24090
imp 24091 89
imp 24092 89
imp 24058 24093
imp 24094 89
imp 24095 89
imp 794 24096
imp 24097 89
imp 24098 89
imp 779 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 24110 89
all 24111
imp 24112 89
imp 2676 2589
imp 24114 89
= 23398 2620
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
imp 23397 24123
imp 24124 89
imp 24125 89
imp 24115 24126
imp 24127 89
imp 24128 89
imp 2917 24129
imp 24130 89
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24113 24137
imp 3944 23549
imp 24139 89
= 18840 17413
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
all 24145
imp 24146 89
imp 24147 23559
imp 24148 89
imp 24149 89
imp 24140 24150
imp 24151 89
imp 24152 89
imp 9098 24153
imp 24154 89
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
all 24159
imp 24160 89
imp 1550 24161
all 24162
all 23652
spec 2073 117 2936
spec 24164 17 24165
spec 24163 5 24166
spec 24138 1 24167
mp 1972 24168 2936
+ 2194 1358
+ 3685 1360
= 24170 24171
imp 24172 89
all 24173
imp 24174 89
imp 24175 89
all 24176
imp 24177 89
+ 2192 1463
+ 2196 1081
= 24179 24180
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
all 24185
imp 24186 89
+ 2205 1463
+ 2209 1081
= 24188 24189
imp 24190 89
all 24191
imp 24192 89
imp 24193 89
all 24194
imp 24195 89
= 3765 3686
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
all 24201
imp 24202 89
+ 11463 2606
= 24204 23390
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
all 24209
imp 24210 89
+ 11472 2606
= 24212 2639
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
imp 24211 24220
imp 24221 89
* 517 517
+ 24223 2606
= 24224 3533
imp 24225 89
all 24226
imp 24227 89
imp 24228 89
all 24229
imp 24230 89
imp 24222 24231
imp 24203 24232
+ 2192 3424
+ 2196 3188
= 24234 24235
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
+ 877 3424
= 24243 17285
imp 24244 89
all 24245
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
+ 891 3424
= 24251 3426
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
imp 24250 24259
imp 24260 89
imp 24261 3782
imp 24242 24262
all 24263
+ 24223 3811
+ 2196 3813
= 24265 24266
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
+ 11560 3811
= 24274 12186
imp 24275 89
all 24276
imp 24277 89
imp 24278 89
all 24279
imp 24280 89
+ 11569 3811
= 24282 12117
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
imp 24281 24290
imp 24291 89
imp 24292 3821
imp 24273 24293
all 24294
all 24295
+ 2192 1126
+ 2196 1128
= 24297 24298
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
+ 2205 1126
+ 2209 1128
= 24306 24307
imp 24308 89
all 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
imp 1148 24314
imp 24305 24315
all 24316
all 24317
all 24318
spec 2223 369 2936
spec 24319 5 24320
spec 24296 1 24321
spec 24264 117 24322
spec 24233 17 24323
imp 8949 2894
imp 24325 89
imp 24326 89
imp 2862 24327
imp 24328 89
imp 24329 89
imp 794 24330
imp 24331 89
imp 24332 89
imp 779 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 3772
imp 9098 3782
all 24349
spec 24350 5 2936
spec 24348 1 24351
mp 2020 24352 2936
mp 24196 24324 24353
mp 2057 24354 2936
intro 24355
mp 2057 2936 2936
intro 24357
intro 24358
mp 2059 2936 24359
intro 24360
dne 24361
mp 2057 24356 24362
intro 24363
mp 2031 2936 2936
intro 24365
intro 24366
mp 2059 2936 24367
intro 24368
dne 24369
mp 2031 24364 24370
intro 24371
mp 2060 2936 2936
intro 24373
intro 24374
mp 2062 2936 24375
intro 24376
dne 24377
mp 2060 24372 24378
intro 24379
mp 2020 2936 2936
intro 24381
intro 24382
mp 2062 2936 24383
intro 24384
dne 24385
mp 2020 24380 24386
intro 24387
mp 2063 24388 2936
mp 24187 2936 24389
intro 24390
gen 24391
mp 2065 2936 24392
intro 24393
dne 24394
mp 24178 2936 24395
intro 24396
gen 24397
mp 2068 24169 24398
intro 24399
dne 24400
intro 24401
gen 24402
gen 24403
intro 24404
gen 24405
mp 23945 24048 24406
gen 24407
mp 2238 23940 24408
intro 24409
* 877 877
+ 24411 1358
= 24412 2210
imp 24413 89
all 24414
imp 24415 89
imp 24416 89
all 24417
imp 24418 89
+ 24411 1360
= 2206 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
all 24425
imp 24426 89
+ 2194 1463
* 11441 11441
+ 24429 1081
= 24428 24430
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
+ 24429 1463
= 24438 1474
imp 24439 89
all 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
= 24428 1474
imp 24446 89
all 24447
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 24445 24452
imp 24437 24453
* 1 1
* 875 24455
+ 51 24456
+ 2192 2606
= 24458 2631
imp 24459 89
all 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
= 17054 2639
imp 24466 89
all 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
= 24458 2639
imp 24473 89
all 24474
imp 24475 89
imp 24476 89
all 24477
imp 24478 89
imp 24472 24479
imp 24465 24480
all 24481
* 2034 2034
= 17070 17285
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 3433 17077
imp 24490 24491
all 24492
all 24493
spec 2095 132 2936
spec 24494 344 24495
spec 24482 24483 24496
spec 24454 24457 24497
+ 877 1360
= 2136 24499
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
all 24504
imp 24505 89
+ 132 1463
+ 11441 1081
= 24507 24508
imp 24509 89
all 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
= 24507 1474
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
* 11441 17
+ 24523 1081
= 24428 24524
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 24522 24531
imp 24515 24532
+ 2144 2606
* 2605 17
+ 24535 2608
= 24534 24536
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
all 24541
imp 24542 89
imp 24472 24543
imp 20083 24544
all 24545
= 20064 17062
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
* 517 117
+ 24554 3424
+ 151 3188
= 24555 24556
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
imp 3433 24563
imp 24553 24564
all 24565
all 24566
+ 369 3811
= 24568 18912
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
+ 2144 3811
+ 151 3813
= 24576 24577
imp 24578 89
all 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 12124 24584
imp 24575 24585
all 24586
all 24587
all 24588
spec 2159 132 2936
spec 24589 5 24590
spec 24567 2034 24591
spec 24546 5 24592
spec 24533 2034 24593
+ 11441 1463
= 24595 1474
imp 24596 89
all 24597
imp 24598 89
imp 24599 89
all 24600
imp 24601 89
+ 17 1463
= 24603 24508
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24602 24610
= 3523 2631
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
all 24616
imp 24617 89
imp 24472 24618
all 24619
spec 1263 132 2936
spec 24620 2034 24621
spec 24611 5 24622
mp 1368 2936 2936
intro 24624
intro 24625
mp 1379 2936 24626
intro 24627
dne 24628
mp 1368 24623 24629
mp 24506 24594 24630
mp 24506 24631 24630
mp 24427 24498 24632
* 891 891
* 875 24634
+ 51 24635
+ 24636 1358
= 24637 2210
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
+ 24636 1360
= 24412 24645
imp 24646 89
all 24647
imp 24648 89
imp 24649 89
all 24650
imp 24651 89
* 11450 11450
* 875 24653
+ 51 24654
+ 24655 1081
= 24438 24656
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
+ 24655 1463
= 24664 1474
imp 24665 89
all 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 24671 24445
imp 24663 24672
* 2605 2605
+ 24674 2606
= 24675 2631
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
all 24680
imp 24681 89
= 24675 2639
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 24472 24689
imp 24682 24690
all 24691
* 2045 2045
* 875 24693
+ 51 24694
spec 24494 24483 24495
spec 24692 24695 24696
spec 24673 24457 24697
+ 2195 24411
+ 24699 1358
+ 2195 24636
+ 24701 1360
= 24700 24702
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
all 24707
imp 24708 89
+ 17 24429
+ 24710 1463
+ 17 24655
+ 24712 1081
= 24711 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 24720 24663
+ 17 24674
+ 24722 2606
+ 1721 2608
= 24723 24724
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 24731 24682
all 24732
+ 1718 3424
+ 1721 3188
= 24734 24735
imp 24736 89
all 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 24742 24490
all 24743
all 24744
spec 1742 132 2936
spec 24745 24483 24746
spec 24733 24695 24747
spec 24721 2208 24748
* 875 2192
+ 24750 24429
+ 24751 1463
= 24752 1474
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
+ 24694 2209
+ 2208 24695
* 11472 11472
* 875 24762
+ 24763 3685
= 24764 1
+ 2205 2205
+ 2205 24766
+ 2113 24767
+ 2113 24768
+ 2113 24769
+ 2113 24770
+ 2113 24771
+ 2113 24772
+ 2113 24773
+ 2113 24774
+ 2113 24775
+ 2113 24776
+ 2113 24777
+ 2113 24778
+ 2207 24779
+ 2207 24780
+ 2207 24781
+ 2207 24782
+ 2207 24783
+ 2207 24784
+ 2207 24785
+ 2207 24786
+ 2207 24787
+ 2207 24788
+ 2207 24789
+ 2207 24790
+ 2207 24791
+ 2207 24792
+ 2207 24793
+ 51 24794
+ 51 24763
+ 3684 24796
= 1 24797
= 24797 1
+ 2207 2207
+ 2207 24800
+ 51 24791
+ 24801 24802
* 117 132
+ 2194 2194
+ 2194 24805
+ 24804 24806
+ 24804 24807
+ 24804 24808
+ 24804 24809
+ 24804 24810
+ 24804 24811
+ 24804 24812
+ 24804 24813
+ 24804 24814
+ 24804 24815
+ 24804 24816
+ 24804 24817
+ 2205 24818
+ 2205 24819
+ 2205 24820
+ 2205 24821
+ 2205 24822
+ 2205 24823
+ 2205 24824
+ 2205 24825
+ 2205 24826
+ 2205 24827
+ 2205 24828
+ 2205 24829
+ 51 24830
+ 24767 24831
= 24832 1
+ 51 24793
+ 2207 24834
+ 2205 221
+ 2205 1
+ 51 24837
= 24836 24838
+ 2194 8
+ 2194 1
+ 5 24841
= 24840 24842
all 24843
spec 34 2207 2936
spec 24844 51 24845
spec 24839 24793 24846
+ 24800 24802
+ 2207 24848
+ 24766 24831
+ 2205 24850
= 24851 24837
= 24850 1
+ 51 24792
+ 2207 24854
spec 24839 24792 24846
+ 2207 24802
+ 2207 24857
+ 2205 24831
+ 2205 24859
= 24860 24837
spec 24839 24791 24846
refl 24858
law 24863
subst 24861 24857 24854 24862 24864
+ 24766 1
+ 2205 24837
= 24866 24867
+ 2194 5
+ 24869 1
= 24870 24840
all 24871
spec 23 2207 2936
spec 24872 2207 24873
spec 24868 24802 24874
subst 24853 24858 24855 24865 24875
subst 24853 24855 24834 24856 24876
refl 24849
law 24878
subst 24852 24848 24834 24877 24879
+ 24767 1
+ 2205 24866
= 24881 24882
spec 24872 24800 24873
spec 24883 24802 24884
subst 24833 24849 24835 24880 24885
subst 24833 24835 24795 24847 24886
+ 24801 24695
+ 24767 24796
= 24889 24881
= 24796 221
= 24763 1
+ 2113 2205
+ 2113 24893
+ 2113 24894
+ 2113 24895
+ 2207 24896
+ 2207 24897
+ 2207 24898
+ 2207 24899
* 3451 24900
+ 24804 2194
+ 24804 24902
+ 24804 24903
+ 24804 24904
+ 2205 24905
+ 2205 24906
+ 2205 24907
+ 2205 24908
* 3451 24909
= 24910 1
+ 2113 24766
+ 2113 24912
+ 2113 24913
+ 2113 24914
+ 2113 24915
+ 2113 24916
+ 2113 24917
+ 2113 24918
+ 2207 24919
+ 2207 24920
+ 2207 24921
+ 2207 24922
+ 2207 24923
+ 2207 24924
+ 2207 24925
+ 2207 24926
+ 24900 24927
+ 24804 24805
+ 24804 24929
+ 24804 24930
+ 24804 24931
+ 24804 24932
+ 24804 24933
+ 24804 24934
+ 24804 24935
+ 2205 24936
+ 2205 24937
+ 2205 24938
+ 2205 24939
+ 2205 24940
+ 2205 24941
+ 2205 24942
+ 2205 24943
+ 24909 24944
= 24945 1
+ 24899 24927
+ 2207 24947
+ 24908 24944
+ 2205 24949
= 24950 24837
= 24949 1
+ 24898 24927
+ 2207 24953
+ 24907 24944
+ 2205 24955
= 24956 24837
= 24955 1
+ 24897 24927
+ 2207 24959
+ 24906 24944
+ 2205 24961
= 24962 24837
= 24961 1
+ 24896 24927
+ 2207 24965
+ 24905 24944
+ 2205 24967
= 24968 24837
= 24967 1
+ 2207 24778
+ 2207 24971
+ 2207 24972
+ 2207 24973
+ 2207 24974
+ 2207 24975
+ 2207 24976
+ 2207 24977
+ 2113 24978
+ 2205 24817
+ 2205 24980
+ 2205 24981
+ 2205 24982
+ 2205 24983
+ 2205 24984
+ 2205 24985
+ 2205 24986
+ 24804 24987
= 24988 1
+ 2113 24977
+ 2207 24990
+ 24804 24986
+ 2205 24992
= 24993 24837
= 24992 1
+ 2113 24976
+ 2207 24996
+ 24804 24985
+ 2205 24998
= 24999 24837
= 24998 1
+ 2113 24975
+ 2207 25002
+ 24804 24984
+ 2205 25004
= 25005 24837
= 25004 1
+ 2113 24974
+ 2207 25008
+ 24804 24983
+ 2205 25010
= 25011 24837
= 25010 1
+ 2113 24973
+ 2207 25014
+ 24804 24982
+ 2205 25016
= 25017 24837
= 25016 1
+ 2113 24972
+ 2207 25020
+ 24804 24981
+ 2205 25022
= 25023 24837
= 25022 1
+ 2113 24971
+ 2207 25026
+ 24804 24980
+ 2205 25028
= 25029 24837
+ 24804 24837
+ 24804 1
+ 2205 25032
= 25031 25033
* 132 369
+ 25035 8
+ 25035 1
+ 5 25037
= 25036 25038
all 25039
spec 34 2113 2936
spec 25040 2207 25041
spec 25034 24778 25042
refl 25027
law 25044
subst 25030 25026 24780 25043 25045
spec 25034 24971 25042
subst 25025 25027 24781 25046 25047
refl 25021
law 25049
subst 25024 25020 24781 25048 25050
spec 25034 24972 25042
subst 25019 25021 24782 25051 25052
refl 25015
law 25054
subst 25018 25014 24782 25053 25055
spec 25034 24973 25042
subst 25013 25015 24783 25056 25057
refl 25009
law 25059
subst 25012 25008 24783 25058 25060
spec 25034 24974 25042
subst 25007 25009 24784 25061 25062
refl 25003
law 25064
subst 25006 25002 24784 25063 25065
spec 25034 24975 25042
subst 25001 25003 24785 25066 25067
refl 24997
law 25069
subst 25000 24996 24785 25068 25070
spec 25034 24976 25042
subst 24995 24997 24786 25071 25072
refl 24991
law 25074
subst 24994 24990 24786 25073 25075
spec 25034 24977 25042
subst 24989 24991 24787 25076 25077
+ 24895 24927
+ 2113 25079
+ 24904 24944
+ 24804 25081
= 25082 25032
= 25081 1
+ 2207 24777
+ 2207 25085
+ 2207 25086
+ 2207 25087
+ 2207 25088
+ 2207 25089
+ 2207 25090
+ 2207 25091
+ 2113 25092
+ 2205 24816
+ 2205 25094
+ 2205 25095
+ 2205 25096
+ 2205 25097
+ 2205 25098
+ 2205 25099
+ 2205 25100
+ 24804 25101
= 25102 1
+ 2113 25091
+ 2207 25104
+ 24804 25100
+ 2205 25106
= 25107 24837
= 25106 1
+ 2113 25090
+ 2207 25110
+ 24804 25099
+ 2205 25112
= 25113 24837
= 25112 1
+ 2113 25089
+ 2207 25116
+ 24804 25098
+ 2205 25118
= 25119 24837
= 25118 1
+ 2113 25088
+ 2207 25122
+ 24804 25097
+ 2205 25124
= 25125 24837
= 25124 1
+ 2113 25087
+ 2207 25128
+ 24804 25096
+ 2205 25130
= 25131 24837
= 25130 1
+ 2113 25086
+ 2207 25134
+ 24804 25095
+ 2205 25136
= 25137 24837
= 25136 1
+ 2113 25085
+ 2207 25140
+ 24804 25094
+ 2205 25142
= 25143 24837
spec 25034 24777 25042
refl 25141
law 25146
subst 25144 25140 24971 25145 25147
spec 25034 25085 25042
subst 25139 25141 24972 25148 25149
refl 25135
law 25151
subst 25138 25134 24972 25150 25152
spec 25034 25086 25042
subst 25133 25135 24973 25153 25154
refl 25129
law 25156
subst 25132 25128 24973 25155 25157
spec 25034 25087 25042
subst 25127 25129 24974 25158 25159
refl 25123
law 25161
subst 25126 25122 24974 25160 25162
spec 25034 25088 25042
subst 25121 25123 24975 25163 25164
refl 25117
law 25166
subst 25120 25116 24975 25165 25167
spec 25034 25089 25042
subst 25115 25117 24976 25168 25169
refl 25111
law 25171
subst 25114 25110 24976 25170 25172
spec 25034 25090 25042
subst 25109 25111 24977 25173 25174
refl 25105
law 25176
subst 25108 25104 24977 25175 25177
spec 25034 25091 25042
subst 25103 25105 24978 25178 25179
+ 24894 24927
+ 2113 25181
+ 24903 24944
+ 24804 25183
= 25184 25032
= 25183 1
+ 2207 24776
+ 2207 25187
+ 2207 25188
+ 2207 25189
+ 2207 25190
+ 2207 25191
+ 2207 25192
+ 2207 25193
+ 2113 25194
+ 2205 24815
+ 2205 25196
+ 2205 25197
+ 2205 25198
+ 2205 25199
+ 2205 25200
+ 2205 25201
+ 2205 25202
+ 24804 25203
= 25204 1
+ 2113 25193
+ 2207 25206
+ 24804 25202
+ 2205 25208
= 25209 24837
= 25208 1
+ 2113 25192
+ 2207 25212
+ 24804 25201
+ 2205 25214
= 25215 24837
= 25214 1
+ 2113 25191
+ 2207 25218
+ 24804 25200
+ 2205 25220
= 25221 24837
= 25220 1
+ 2113 25190
+ 2207 25224
+ 24804 25199
+ 2205 25226
= 25227 24837
= 25226 1
+ 2113 25189
+ 2207 25230
+ 24804 25198
+ 2205 25232
= 25233 24837
= 25232 1
+ 2113 25188
+ 2207 25236
+ 24804 25197
+ 2205 25238
= 25239 24837
= 25238 1
+ 2113 25187
+ 2207 25242
+ 24804 25196
+ 2205 25244
= 25245 24837
spec 25034 24776 25042
refl 25243
law 25248
subst 25246 25242 25085 25247 25249
spec 25034 25187 25042
subst 25241 25243 25086 25250 25251
refl 25237
law 25253
subst 25240 25236 25086 25252 25254
spec 25034 25188 25042
subst 25235 25237 25087 25255 25256
refl 25231
law 25258
subst 25234 25230 25087 25257 25259
spec 25034 25189 25042
subst 25229 25231 25088 25260 25261
refl 25225
law 25263
subst 25228 25224 25088 25262 25264
spec 25034 25190 25042
subst 25223 25225 25089 25265 25266
refl 25219
law 25268
subst 25222 25218 25089 25267 25269
spec 25034 25191 25042
subst 25217 25219 25090 25270 25271
refl 25213
law 25273
subst 25216 25212 25090 25272 25274
spec 25034 25192 25042
subst 25211 25213 25091 25275 25276
refl 25207
law 25278
subst 25210 25206 25091 25277 25279
spec 25034 25193 25042
subst 25205 25207 25092 25280 25281
+ 24893 24927
+ 2113 25283
+ 24902 24944
+ 24804 25285
= 25286 25032
= 25285 1
+ 2207 24775
+ 2207 25289
+ 2207 25290
+ 2207 25291
+ 2207 25292
+ 2207 25293
+ 2207 25294
+ 2207 25295
+ 2113 25296
+ 2205 24814
+ 2205 25298
+ 2205 25299
+ 2205 25300
+ 2205 25301
+ 2205 25302
+ 2205 25303
+ 2205 25304
+ 24804 25305
= 25306 1
+ 2113 25295
+ 2207 25308
+ 24804 25304
+ 2205 25310
= 25311 24837
= 25310 1
+ 2113 25294
+ 2207 25314
+ 24804 25303
+ 2205 25316
= 25317 24837
= 25316 1
+ 2113 25293
+ 2207 25320
+ 24804 25302
+ 2205 25322
= 25323 24837
= 25322 1
+ 2113 25292
+ 2207 25326
+ 24804 25301
+ 2205 25328
= 25329 24837
= 25328 1
+ 2113 25291
+ 2207 25332
+ 24804 25300
+ 2205 25334
= 25335 24837
= 25334 1
+ 2113 25290
+ 2207 25338
+ 24804 25299
+ 2205 25340
= 25341 24837
= 25340 1
+ 2113 25289
+ 2207 25344
+ 24804 25298
+ 2205 25346
= 25347 24837
spec 25034 24775 25042
refl 25345
law 25350
subst 25348 25344 25187 25349 25351
spec 25034 25289 25042
subst 25343 25345 25188 25352 25353
refl 25339
law 25355
subst 25342 25338 25188 25354 25356
spec 25034 25290 25042
subst 25337 25339 25189 25357 25358
refl 25333
law 25360
subst 25336 25332 25189 25359 25361
spec 25034 25291 25042
subst 25331 25333 25190 25362 25363
refl 25327
law 25365
subst 25330 25326 25190 25364 25366
spec 25034 25292 25042
subst 25325 25327 25191 25367 25368
refl 25321
law 25370
subst 25324 25320 25191 25369 25371
spec 25034 25293 25042
subst 25319 25321 25192 25372 25373
refl 25315
law 25375
subst 25318 25314 25192 25374 25376
spec 25034 25294 25042
subst 25313 25315 25193 25377 25378
refl 25309
law 25380
subst 25312 25308 25193 25379 25381
spec 25034 25295 25042
subst 25307 25309 25194 25382 25383
+ 2205 24927
+ 2113 25385
+ 2194 24944
+ 24804 25387
= 25388 25032
= 25387 1
+ 2205 24926
+ 2207 25391
+ 2194 24943
+ 2205 25393
= 25394 24837
= 25393 1
+ 2205 24925
+ 2207 25397
+ 2194 24942
+ 2205 25399
= 25400 24837
= 25399 1
+ 2205 24924
+ 2207 25403
+ 2194 24941
+ 2205 25405
= 25406 24837
= 25405 1
+ 2205 24923
+ 2207 25409
+ 2194 24940
+ 2205 25411
= 25412 24837
= 25411 1
+ 2205 24922
+ 2207 25415
+ 2194 24939
+ 2205 25417
= 25418 24837
= 25417 1
+ 2205 24921
+ 2207 25421
+ 2194 24938
+ 2205 25423
= 25424 24837
= 25423 1
+ 2205 24920
+ 2207 25427
+ 2194 24937
+ 2205 25429
= 25430 24837
= 25429 1
+ 2205 24919
+ 2207 25433
+ 2194 24936
+ 2205 25435
= 25436 24837
= 25435 1
+ 2205 24918
+ 2113 25439
+ 2194 24935
+ 24804 25441
= 25442 25032
= 25441 1
+ 2205 24917
+ 2113 25445
+ 2194 24934
+ 24804 25447
= 25448 25032
= 25447 1
+ 2205 24916
+ 2113 25451
+ 2194 24933
+ 24804 25453
= 25454 25032
= 25453 1
+ 2205 24915
+ 2113 25457
+ 2194 24932
+ 24804 25459
= 25460 25032
= 25459 1
+ 2205 24914
+ 2113 25463
+ 2194 24931
+ 24804 25465
= 25466 25032
= 25465 1
+ 2205 24913
+ 2113 25469
+ 2194 24930
+ 24804 25471
= 25472 25032
= 25471 1
+ 2205 24912
+ 2113 25475
+ 2194 24929
+ 24804 25477
= 25478 25032
+ 2194 25032
+ 24804 24841
= 25480 25481
+ 2192 8
+ 2192 1
+ 5 25484
= 25483 25485
all 25486
spec 34 2205 2936
spec 25487 2113 25488
spec 25482 24766 25489
refl 25476
law 25491
subst 25479 25475 24768 25490 25492
spec 25482 24912 25489
subst 25474 25476 24769 25493 25494
refl 25470
law 25496
subst 25473 25469 24769 25495 25497
spec 25482 24913 25489
subst 25468 25470 24770 25498 25499
refl 25464
law 25501
subst 25467 25463 24770 25500 25502
spec 25482 24914 25489
subst 25462 25464 24771 25503 25504
refl 25458
law 25506
subst 25461 25457 24771 25505 25507
spec 25482 24915 25489
subst 25456 25458 24772 25508 25509
refl 25452
law 25511
subst 25455 25451 24772 25510 25512
spec 25482 24916 25489
subst 25450 25452 24773 25513 25514
refl 25446
law 25516
subst 25449 25445 24773 25515 25517
spec 25482 24917 25489
subst 25444 25446 24774 25518 25519
refl 25440
law 25521
subst 25443 25439 24774 25520 25522
spec 25482 24918 25489
subst 25438 25440 24775 25523 25524
refl 25434
law 25526
subst 25437 25433 24775 25525 25527
+ 2194 24837
+ 2205 24841
= 25529 25530
spec 25487 2207 25488
spec 25531 24919 25532
subst 25432 25434 25289 25528 25533
refl 25428
law 25535
subst 25431 25427 25289 25534 25536
spec 25531 24920 25532
subst 25426 25428 25290 25537 25538
refl 25422
law 25540
subst 25425 25421 25290 25539 25541
spec 25531 24921 25532
subst 25420 25422 25291 25542 25543
refl 25416
law 25545
subst 25419 25415 25291 25544 25546
spec 25531 24922 25532
subst 25414 25416 25292 25547 25548
refl 25410
law 25550
subst 25413 25409 25292 25549 25551
spec 25531 24923 25532
subst 25408 25410 25293 25552 25553
refl 25404
law 25555
subst 25407 25403 25293 25554 25556
spec 25531 24924 25532
subst 25402 25404 25294 25557 25558
refl 25398
law 25560
subst 25401 25397 25294 25559 25561
spec 25531 24925 25532
subst 25396 25398 25295 25562 25563
refl 25392
law 25565
subst 25395 25391 25295 25564 25566
spec 25531 24926 25532
subst 25390 25392 25296 25567 25568
refl 25386
law 25570
subst 25389 25385 25296 25569 25571
+ 24902 1
= 25573 25481
+ 25035 5
+ 25575 1
= 25576 25036
all 25577
spec 23 2113 2936
spec 25578 2205 25579
spec 25574 24927 25580
subst 25288 25386 25297 25572 25581
subst 25288 25297 25194 25384 25582
refl 25284
law 25584
subst 25287 25283 25194 25583 25585
+ 24903 1
+ 24804 25573
= 25587 25588
spec 25578 24893 25579
spec 25589 24927 25590
subst 25186 25284 25195 25586 25591
subst 25186 25195 25092 25282 25592
refl 25182
law 25594
subst 25185 25181 25092 25593 25595
+ 24904 1
+ 24804 25587
= 25597 25598
spec 25578 24894 25579
spec 25599 24927 25600
subst 25084 25182 25093 25596 25601
subst 25084 25093 24978 25180 25602
refl 25080
law 25604
subst 25083 25079 24978 25603 25605
+ 24905 1
+ 24804 25597
= 25607 25608
spec 25578 24895 25579
spec 25609 24927 25610
subst 24970 25080 24979 25606 25611
subst 24970 24979 24787 25078 25612
refl 24966
law 25614
subst 24969 24965 24787 25613 25615
+ 24906 1
+ 2205 25607
= 25617 25618
spec 24872 24896 24873
spec 25619 24927 25620
subst 24964 24966 24788 25616 25621
refl 24960
law 25623
subst 24963 24959 24788 25622 25624
+ 24907 1
+ 2205 25617
= 25626 25627
spec 24872 24897 24873
spec 25628 24927 25629
subst 24958 24960 24789 25625 25630
refl 24954
law 25632
subst 24957 24953 24789 25631 25633
+ 24908 1
+ 2205 25626
= 25635 25636
spec 24872 24898 24873
spec 25637 24927 25638
subst 24952 24954 24790 25634 25639
refl 24948
law 25641
subst 24951 24947 24790 25640 25642
+ 24909 1
+ 2205 25635
= 25644 25645
spec 24872 24899 24873
spec 25646 24927 25647
subst 24946 24948 24791 25643 25648
* 51 24900
* 3450 24900
+ 25650 25651
* 51 24909
* 3450 24909
+ 25653 25654
= 25655 1
+ 24900 25651
+ 24909 25654
= 25658 25644
= 25654 1
+ 24900 24900
+ 24909 24909
= 25662 1
+ 24899 24900
+ 2207 25664
+ 24908 24909
+ 2205 25666
= 25667 24837
= 25666 1
+ 24898 24900
+ 2207 25670
+ 24907 24909
+ 2205 25672
= 25673 24837
= 25672 1
+ 24897 24900
+ 2207 25676
+ 24906 24909
+ 2205 25678
= 25679 24837
= 25678 1
+ 24896 24900
+ 2207 25682
+ 24905 24909
+ 2205 25684
= 25685 24837
= 25684 1
+ 2207 24918
+ 2207 25688
+ 2207 25689
+ 2207 25690
+ 2113 25691
+ 2205 24935
+ 2205 25693
+ 2205 25694
+ 2205 25695
+ 24804 25696
= 25697 1
+ 2113 25690
+ 2207 25699
+ 24804 25695
+ 2205 25701
= 25702 24837
= 25701 1
+ 2113 25689
+ 2207 25705
+ 24804 25694
+ 2205 25707
= 25708 24837
= 25707 1
+ 2113 25688
+ 2207 25711
+ 24804 25693
+ 2205 25713
= 25714 24837
spec 25034 24918 25042
refl 25712
law 25717
subst 25715 25711 24920 25716 25718
spec 25034 25688 25042
subst 25710 25712 24921 25719 25720
refl 25706
law 25722
subst 25709 25705 24921 25721 25723
spec 25034 25689 25042
subst 25704 25706 24922 25724 25725
refl 25700
law 25727
subst 25703 25699 24922 25726 25728
spec 25034 25690 25042
subst 25698 25700 24923 25729 25730
+ 24895 24900
+ 2113 25732
+ 24904 24909
+ 24804 25734
= 25735 25032
= 25734 1
+ 2207 24917
+ 2207 25738
+ 2207 25739
+ 2207 25740
+ 2113 25741
+ 2205 24934
+ 2205 25743
+ 2205 25744
+ 2205 25745
+ 24804 25746
= 25747 1
+ 2113 25740
+ 2207 25749
+ 24804 25745
+ 2205 25751
= 25752 24837
= 25751 1
+ 2113 25739
+ 2207 25755
+ 24804 25744
+ 2205 25757
= 25758 24837
= 25757 1
+ 2113 25738
+ 2207 25761
+ 24804 25743
+ 2205 25763
= 25764 24837
spec 25034 24917 25042
refl 25762
law 25767
subst 25765 25761 25688 25766 25768
spec 25034 25738 25042
subst 25760 25762 25689 25769 25770
refl 25756
law 25772
subst 25759 25755 25689 25771 25773
spec 25034 25739 25042
subst 25754 25756 25690 25774 25775
refl 25750
law 25777
subst 25753 25749 25690 25776 25778
spec 25034 25740 25042
subst 25748 25750 25691 25779 25780
+ 24894 24900
+ 2113 25782
+ 24903 24909
+ 24804 25784
= 25785 25032
= 25784 1
+ 2207 24916
+ 2207 25788
+ 2207 25789
+ 2207 25790
+ 2113 25791
+ 2205 24933
+ 2205 25793
+ 2205 25794
+ 2205 25795
+ 24804 25796
= 25797 1
+ 2113 25790
+ 2207 25799
+ 24804 25795
+ 2205 25801
= 25802 24837
= 25801 1
+ 2113 25789
+ 2207 25805
+ 24804 25794
+ 2205 25807
= 25808 24837
= 25807 1
+ 2113 25788
+ 2207 25811
+ 24804 25793
+ 2205 25813
= 25814 24837
spec 25034 24916 25042
refl 25812
law 25817
subst 25815 25811 25738 25816 25818
spec 25034 25788 25042
subst 25810 25812 25739 25819 25820
refl 25806
law 25822
subst 25809 25805 25739 25821 25823
spec 25034 25789 25042
subst 25804 25806 25740 25824 25825
refl 25800
law 25827
subst 25803 25799 25740 25826 25828
spec 25034 25790 25042
subst 25798 25800 25741 25829 25830
+ 24893 24900
+ 2113 25832
+ 24902 24909
+ 24804 25834
= 25835 25032
= 25834 1
+ 2207 24915
+ 2207 25838
+ 2207 25839
+ 2207 25840
+ 2113 25841
+ 2205 24932
+ 2205 25843
+ 2205 25844
+ 2205 25845
+ 24804 25846
= 25847 1
+ 2113 25840
+ 2207 25849
+ 24804 25845
+ 2205 25851
= 25852 24837
= 25851 1
+ 2113 25839
+ 2207 25855
+ 24804 25844
+ 2205 25857
= 25858 24837
= 25857 1
+ 2113 25838
+ 2207 25861
+ 24804 25843
+ 2205 25863
= 25864 24837
spec 25034 24915 25042
refl 25862
law 25867
subst 25865 25861 25788 25866 25868
spec 25034 25838 25042
subst 25860 25862 25789 25869 25870
refl 25856
law 25872
subst 25859 25855 25789 25871 25873
spec 25034 25839 25042
subst 25854 25856 25790 25874 25875
refl 25850
law 25877
subst 25853 25849 25790 25876 25878
spec 25034 25840 25042
subst 25848 25850 25791 25879 25880
+ 2205 24900
+ 2113 25882
+ 2194 24909
+ 24804 25884
= 25885 25032
= 25884 1
+ 2205 24899
+ 2207 25888
+ 2194 24908
+ 2205 25890
= 25891 24837
= 25890 1
+ 2205 24898
+ 2207 25894
+ 2194 24907
+ 2205 25896
= 25897 24837
= 25896 1
+ 2205 24897
+ 2207 25900
+ 2194 24906
+ 2205 25902
= 25903 24837
= 25902 1
+ 2205 24896
+ 2207 25906
+ 2194 24905
+ 2205 25908
= 25909 24837
= 25908 1
+ 2205 24895
+ 2113 25912
+ 2194 24904
+ 24804 25914
= 25915 25032
= 25914 1
+ 2205 24894
+ 2113 25918
+ 2194 24903
+ 24804 25920
= 25921 25032
= 25920 1
+ 2205 24893
+ 2113 25924
+ 2194 24902
+ 24804 25926
= 25927 25032
spec 25482 2205 25489
refl 25925
law 25930
subst 25928 25924 24912 25929 25931
spec 25482 24893 25489
subst 25923 25925 24913 25932 25933
refl 25919
law 25935
subst 25922 25918 24913 25934 25936
spec 25482 24894 25489
subst 25917 25919 24914 25937 25938
refl 25913
law 25940
subst 25916 25912 24914 25939 25941
spec 25482 24895 25489
subst 25911 25913 24915 25942 25943
refl 25907
law 25945
subst 25910 25906 24915 25944 25946
spec 25531 24896 25532
subst 25905 25907 25838 25947 25948
refl 25901
law 25950
subst 25904 25900 25838 25949 25951
spec 25531 24897 25532
subst 25899 25901 25839 25952 25953
refl 25895
law 25955
subst 25898 25894 25839 25954 25956
spec 25531 24898 25532
subst 25893 25895 25840 25957 25958
refl 25889
law 25960
subst 25892 25888 25840 25959 25961
spec 25531 24899 25532
subst 25887 25889 25841 25962 25963
refl 25883
law 25965
subst 25886 25882 25841 25964 25966
spec 25574 24900 25580
subst 25837 25883 25842 25967 25968
subst 25837 25842 25791 25881 25969
refl 25833
law 25971
subst 25836 25832 25791 25970 25972
spec 25589 24900 25590
subst 25787 25833 25792 25973 25974
subst 25787 25792 25741 25831 25975
refl 25783
law 25977
subst 25786 25782 25741 25976 25978
spec 25599 24900 25600
subst 25737 25783 25742 25979 25980
subst 25737 25742 25691 25781 25981
refl 25733
law 25983
subst 25736 25732 25691 25982 25984
spec 25609 24900 25610
subst 25687 25733 25692 25985 25986
subst 25687 25692 24923 25731 25987
refl 25683
law 25989
subst 25686 25682 24923 25988 25990
spec 25619 24900 25620
subst 25681 25683 24924 25991 25992
refl 25677
law 25994
subst 25680 25676 24924 25993 25995
spec 25628 24900 25629
subst 25675 25677 24925 25996 25997
refl 25671
law 25999
subst 25674 25670 24925 25998 26000
spec 25637 24900 25638
subst 25669 25671 24926 26001 26002
refl 25665
law 26004
subst 25668 25664 24926 26003 26005
spec 25646 24900 25647
subst 25663 25665 24927 26006 26007
+ 25650 25650
+ 25653 25653
= 26010 1
+ 24900 25650
+ 24909 25653
= 26013 25644
= 25653 1
* 51 2207
* 51 24899
+ 26016 26017
* 51 2205
* 51 24908
+ 26019 26020
= 26021 1
+ 2207 26017
+ 2205 26020
= 26024 24837
= 26020 1
* 51 24898
+ 26016 26027
* 51 24907
+ 26019 26029
= 26030 1
+ 2207 26027
+ 2205 26029
= 26033 24837
= 26029 1
* 51 24897
+ 26016 26036
* 51 24906
+ 26019 26038
= 26039 1
+ 2207 26036
+ 2205 26038
= 26042 24837
= 26038 1
* 51 24896
+ 26016 26045
* 51 24905
+ 26019 26047
= 26048 1
+ 2207 26045
+ 2205 26047
= 26051 24837
= 26047 1
* 51 2113
* 51 24895
+ 26054 26055
* 51 24804
* 51 24904
+ 26057 26058
= 26059 1
+ 2113 26055
+ 24804 26058
= 26062 25032
= 26058 1
* 51 24894
+ 26054 26065
* 51 24903
+ 26057 26067
= 26068 1
+ 2113 26065
+ 24804 26067
= 26071 25032
= 26067 1
* 51 24893
+ 26054 26074
* 51 24902
+ 26057 26076
= 26077 1
+ 2113 26074
+ 24804 26076
= 26080 25032
= 26076 1
+ 26054 26019
* 51 2194
+ 26057 26084
= 26085 1
+ 2113 26019
+ 24804 26084
= 26088 25032
spec 56 2205 2936
refl 26087
law 26091
subst 26089 26019 2205 26090 26092
+ 1 26084
= 26085 26094
spec 56 2113 2936
refl 26083
law 26097
subst 26095 26054 2113 26096 26098
subst 26086 26087 24893 26093 26099
* 51 25032
+ 26057 55
= 26101 26102
spec 14654 2113 14655
spec 26103 2205 26104
subst 26082 26083 24893 26100 26105
refl 26079
law 26107
subst 26081 26074 24893 26106 26108
+ 1 26076
= 26077 26110
refl 26075
law 26112
subst 26111 26054 2113 26096 26113
subst 26078 26079 24894 26109 26114
spec 26103 24893 26104
subst 26073 26075 24894 26115 26116
refl 26070
law 26118
subst 26072 26065 24894 26117 26119
+ 1 26067
= 26068 26121
refl 26066
law 26123
subst 26122 26054 2113 26096 26124
subst 26069 26070 24895 26120 26125
spec 26103 24894 26104
subst 26064 26066 24895 26126 26127
refl 26061
law 26129
subst 26063 26055 24895 26128 26130
+ 1 26058
= 26059 26132
refl 26056
law 26134
subst 26133 26054 2113 26096 26135
subst 26060 26061 24896 26131 26136
spec 26103 24895 26104
subst 26053 26056 24896 26137 26138
refl 26050
law 26140
subst 26052 26045 24896 26139 26141
+ 1 26047
= 26048 26143
spec 56 2207 2936
refl 26046
law 26146
subst 26144 26016 2207 26145 26147
subst 26049 26050 24897 26142 26148
* 51 24837
+ 26019 55
= 26150 26151
spec 14654 2207 14655
spec 26152 24896 26153
subst 26044 26046 24897 26149 26154
refl 26041
law 26156
subst 26043 26036 24897 26155 26157
+ 1 26038
= 26039 26159
refl 26037
law 26161
subst 26160 26016 2207 26145 26162
subst 26040 26041 24898 26158 26163
spec 26152 24897 26153
subst 26035 26037 24898 26164 26165
refl 26032
law 26167
subst 26034 26027 24898 26166 26168
+ 1 26029
= 26030 26170
refl 26028
law 26172
subst 26171 26016 2207 26145 26173
subst 26031 26032 24899 26169 26174
spec 26152 24898 26153
subst 26026 26028 24899 26175 26176
refl 26023
law 26178
subst 26025 26017 24899 26177 26179
+ 1 26020
= 26021 26181
refl 26018
law 26183
subst 26182 26016 2207 26145 26184
subst 26022 26023 24900 26180 26185
spec 26152 24899 26153
subst 26015 26018 24900 26186 26187
refl 26012
law 26189
subst 26014 25650 24900 26188 26190
+ 1 25653
= 26010 26192
refl 26009
law 26194
subst 26193 25650 24900 26188 26195
subst 26011 26012 25661 26191 26196
spec 13928 24900 13934
subst 25660 26009 25661 26197 26198
subst 25660 25661 24927 26008 26199
refl 25657
law 26201
subst 25659 25651 24927 26200 26202
+ 1 25654
= 25655 26204
refl 25652
law 26206
subst 26205 25650 24900 26188 26207
subst 25656 25657 24928 26203 26208
spec 13947 24900 13948
subst 24911 25652 24928 26209 26210
subst 24911 24928 24791 25649 26211
* 3451 24693
* 3451 24762
= 26214 3456
= 24762 1
* 14945 14945
* 14949 14949
= 26218 1
+ 2207 2113
+ 2207 26220
+ 2207 24895
+ 2207 26222
+ 26221 26223
+ 2205 24804
+ 2205 26225
+ 2205 24904
+ 2205 26227
+ 26226 26228
= 26229 1
+ 26220 26223
+ 2207 26231
+ 26225 26228
+ 2205 26233
= 26234 24837
= 26233 1
+ 2113 26223
+ 2207 26237
+ 24804 26228
+ 2205 26239
= 26240 24837
= 26239 1
+ 2113 26222
+ 2207 26243
+ 24804 26227
+ 2205 26245
= 26246 24837
spec 25034 24895 25042
refl 26244
law 26249
subst 26247 26243 24897 26248 26250
spec 25034 26222 25042
subst 26242 26244 24898 26251 26252
refl 26238
law 26254
subst 26241 26237 24898 26253 26255
+ 26225 1
= 26257 25033
spec 24872 2113 24873
spec 26258 26223 26259
subst 26236 26238 24899 26256 26260
refl 26232
law 26262
subst 26235 26231 24899 26261 26263
+ 26226 1
+ 2205 26257
= 26265 26266
spec 24872 26220 24873
spec 26267 26223 26268
subst 26230 26232 24900 26264 26269
* 17 14945
* 1721 14945
+ 26271 26272
* 117 14949
* 14948 14949
+ 26274 26275
= 26276 1
+ 26221 26272
+ 26226 26275
= 26279 26265
= 26275 1
+ 26221 24894
+ 26226 24903
= 26283 1
+ 26220 24894
+ 2207 26285
+ 26225 24903
+ 2205 26287
= 26288 24837
spec 26258 24894 26259
refl 26286
law 26291
subst 26289 26285 26222 26290 26292
spec 26267 24894 26268
subst 26284 26286 26223 26293 26294
* 117 14945
+ 26271 26296
* 132 14949
+ 26274 26298
= 26299 1
+ 26221 26296
+ 26226 26298
= 26302 26265
= 26298 1
* 117 1721
+ 353 26305
* 132 14948
+ 1301 26307
= 26308 1
+ 2113 26305
+ 24804 26307
= 26311 25032
= 26307 1
+ 353 2205
+ 1301 2194
+ 1 2194
= 26315 26316
= 1243 14354
spec 66 117 2936
spec 26318 17 26319
refl 26314
law 26321
subst 26317 353 2113 26320 26322
* 132 118
+ 1301 1243
= 26324 26325
* 369 8
+ 1719 981
= 26327 26328
all 26329
spec 74 117 2936
spec 26330 17 26331
spec 26326 117 26332
subst 26313 26314 24893 26323 26333
refl 26310
law 26335
subst 26312 26305 24893 26334 26336
+ 1 26307
= 26308 26338
refl 26306
law 26340
subst 26339 353 2113 26320 26341
subst 26309 26310 24894 26337 26342
spec 26326 1721 26332
subst 26304 26306 24894 26343 26344
refl 26301
law 26346
subst 26303 26296 24894 26345 26347
+ 1 26298
= 26299 26349
= 26274 1
* 17 1721
+ 2207 26352
* 117 14948
+ 2205 26354
= 26355 24837
* 117 118
+ 2205 245
= 26357 26358
* 132 8
+ 1241 1243
= 26360 26361
all 26362
spec 74 17 2936
spec 26363 17 26364
spec 26359 117 26365
refl 26353
law 26367
subst 26356 26352 26220 26366 26368
spec 26359 1721 26365
subst 26351 26353 26221 26369 26370
refl 26297
law 26372
subst 26350 26271 26221 26371 26373
subst 26300 26301 26282 26348 26374
* 14948 1
+ 245 1243
= 26376 26377
* 12565 1
+ 1243 59
= 26379 26380
all 26381
spec 80 17 2936
spec 26382 117 26383
spec 26378 14945 26384
subst 26281 26297 26282 26375 26385
subst 26281 26282 26223 26295 26386
refl 26278
law 26388
subst 26280 26272 26223 26387 26389
+ 1 26275
= 26276 26391
refl 26273
law 26393
subst 26392 26271 26221 26371 26394
subst 26277 26278 26224 26390 26395
* 14949 1
+ 245 26376
= 26397 26398
spec 26382 1721 26383
spec 26399 14945 26400
subst 26219 26273 26224 26396 26401
subst 26219 26224 24900 26270 26402
* 14945 2045
* 14949 11472
= 26405 26397
refl 26404
law 26407
subst 26406 2045 14945 16549 26408
= 24762 16553
refl 24693
law 26411
subst 26410 2045 14945 16549 26412
subst 26216 26404 26217 26409 26413
subst 26216 26217 24900 26403 26414
refl 26213
law 26416
subst 26215 24693 24900 26415 26417
* 1 24762
= 24763 26419
refl 24694
law 26421
subst 26420 875 3451 3513 26422
subst 24892 26213 24901 26418 26423
subst 24892 24901 24791 26212 26424
refl 24695
law 26426
subst 24891 24694 24791 26425 26427
refl 24888
law 26429
subst 24890 24695 24802 26428 26430
+ 1 24796
= 24797 26432
= 3684 1
* 3451 2207
* 3451 2205
= 26436 1
* 3450 2207
+ 26016 26438
* 3450 2205
+ 26019 26440
= 26441 1
+ 2207 26438
+ 2205 26440
= 26444 24837
= 26440 1
+ 26016 26016
+ 26019 26019
= 26448 1
+ 2207 26016
+ 2205 26019
= 26451 24837
refl 26450
law 26453
subst 26452 26016 2207 26145 26454
+ 1 26019
= 26448 26456
refl 26447
law 26458
subst 26457 26016 2207 26145 26459
subst 26449 26450 24800 26455 26460
spec 13928 2207 13934
subst 26446 26447 24800 26461 26462
refl 26443
law 26464
subst 26445 26438 24800 26463 26465
+ 1 26440
= 26441 26467
refl 26439
law 26469
subst 26468 26016 2207 26145 26470
subst 26442 26443 24801 26466 26471
spec 13947 2207 13948
subst 26437 26439 24801 26472 26473
* 1 2205
= 3684 26475
refl 2208
law 26477
subst 26476 875 3451 3513 26478
subst 26434 26435 24801 26474 26479
refl 24761
law 26481
subst 26433 2208 24801 26480 26482
subst 24799 24888 24803 26431 26483
subst 24799 24803 24795 24887 26484
subst 24798 24761 24795 26485 26482
+ 51 24801
+ 24791 26487
+ 51 24767
+ 24830 26489
= 26490 1
+ 24790 26487
+ 2207 26492
+ 24829 26489
+ 2205 26494
= 26495 24837
= 26494 1
+ 24789 26487
+ 2207 26498
+ 24828 26489
+ 2205 26500
= 26501 24837
= 26500 1
+ 24788 26487
+ 2207 26504
+ 24827 26489
+ 2205 26506
= 26507 24837
= 26506 1
+ 51 24790
+ 2207 26510
spec 24839 24790 24846
+ 24787 26487
+ 2207 26513
+ 24826 26489
+ 2205 26515
= 26516 24837
= 26515 1
+ 51 24789
+ 2207 26519
spec 24839 24789 24846
+ 24786 26487
+ 2207 26522
+ 24825 26489
+ 2205 26524
= 26525 24837
= 26524 1
+ 51 24788
+ 2207 26528
spec 24839 24788 24846
+ 24785 26487
+ 2207 26531
+ 24824 26489
+ 2205 26533
= 26534 24837
= 26533 1
+ 51 24787
+ 2207 26537
spec 24839 24787 24846
+ 24784 26487
+ 2207 26540
+ 24823 26489
+ 2205 26542
= 26543 24837
= 26542 1
+ 51 24786
+ 2207 26546
spec 24839 24786 24846
+ 24783 26487
+ 2207 26549
+ 24822 26489
+ 2205 26551
= 26552 24837
= 26551 1
+ 51 24785
+ 2207 26555
spec 24839 24785 24846
+ 24782 26487
+ 2207 26558
+ 24821 26489
+ 2205 26560
= 26561 24837
= 26560 1
+ 51 24784
+ 2207 26564
spec 24839 24784 24846
+ 24781 26487
+ 2207 26567
+ 24820 26489
+ 2205 26569
= 26570 24837
= 26569 1
+ 51 24783
+ 2207 26573
spec 24839 24783 24846
+ 24780 26487
+ 2207 26576
+ 24819 26489
+ 2205 26578
= 26579 24837
= 26578 1
+ 51 24782
+ 2207 26582
spec 24839 24782 24846
+ 24779 26487
+ 2207 26585
+ 24818 26489
+ 2205 26587
= 26588 24837
= 26587 1
+ 51 24973
+ 2113 26591
+ 51 24982
+ 24804 26593
= 26594 1
+ 51 25014
+ 51 25016
= 26597 221
refl 26596
law 26599
subst 26598 25014 24782 25053 26600
+ 24804 221
+ 51 25032
= 26602 26603
spec 25040 51 25041
spec 26604 24973 26605
subst 26595 26596 26582 26601 26606
+ 24778 26487
+ 2113 26608
+ 24817 26489
+ 24804 26610
= 26611 25032
= 26610 1
+ 51 25087
+ 2113 26614
+ 51 25096
+ 24804 26616
= 26617 1
+ 51 25128
+ 51 25130
= 26620 221
refl 26619
law 26622
subst 26621 25128 24973 25155 26623
spec 26604 25087 26605
subst 26618 26619 26591 26624 26625
+ 24777 26487
+ 2113 26627
+ 24816 26489
+ 24804 26629
= 26630 25032
= 26629 1
+ 51 25189
+ 2113 26633
+ 51 25198
+ 24804 26635
= 26636 1
+ 51 25230
+ 51 25232
= 26639 221
refl 26638
law 26641
subst 26640 25230 25087 25257 26642
spec 26604 25189 26605
subst 26637 26638 26614 26643 26644
+ 24776 26487
+ 2113 26646
+ 24815 26489
+ 24804 26648
= 26649 25032
= 26648 1
+ 51 25291
+ 2113 26652
+ 51 25300
+ 24804 26654
= 26655 1
+ 51 25332
+ 51 25334
= 26658 221
refl 26657
law 26660
subst 26659 25332 25189 25359 26661
spec 26604 25291 26605
subst 26656 26657 26633 26662 26663
+ 24775 26487
+ 2113 26665
+ 24814 26489
+ 24804 26667
= 26668 25032
= 26667 1
+ 2207 24774
+ 2207 26671
+ 2207 26672
+ 51 26673
+ 2113 26674
+ 2205 24813
+ 2205 26676
+ 2205 26677
+ 51 26678
+ 24804 26679
= 26680 1
+ 2113 26673
+ 51 26682
+ 24804 26678
+ 51 26684
= 26685 221
= 26684 1
+ 2113 26672
+ 2207 26688
+ 24804 26677
+ 2205 26690
= 26691 24837
= 26690 1
+ 2113 26671
+ 2207 26694
+ 24804 26676
+ 2205 26696
= 26697 24837
spec 25034 24774 25042
refl 26695
law 26700
subst 26698 26694 25289 26699 26701
spec 25034 26671 25042
subst 26693 26695 25290 26702 26703
refl 26689
law 26705
subst 26692 26688 25290 26704 26706
spec 25034 26672 25042
subst 26687 26689 25291 26707 26708
refl 26683
law 26710
subst 26686 26682 25291 26709 26711
spec 26604 26673 26605
subst 26681 26683 26652 26712 26713
+ 24774 26487
+ 2113 26715
+ 24813 26489
+ 24804 26717
= 26718 25032
= 26717 1
+ 2207 24773
+ 2207 26721
+ 2207 26722
+ 51 26723
+ 2113 26724
+ 2205 24812
+ 2205 26726
+ 2205 26727
+ 51 26728
+ 24804 26729
= 26730 1
+ 2113 26723
+ 51 26732
+ 24804 26728
+ 51 26734
= 26735 221
= 26734 1
+ 2113 26722
+ 2207 26738
+ 24804 26727
+ 2205 26740
= 26741 24837
= 26740 1
+ 2113 26721
+ 2207 26744
+ 24804 26726
+ 2205 26746
= 26747 24837
spec 25034 24773 25042
refl 26745
law 26750
subst 26748 26744 26671 26749 26751
spec 25034 26721 25042
subst 26743 26745 26672 26752 26753
refl 26739
law 26755
subst 26742 26738 26672 26754 26756
spec 25034 26722 25042
subst 26737 26739 26673 26757 26758
refl 26733
law 26760
subst 26736 26732 26673 26759 26761
spec 26604 26723 26605
subst 26731 26733 26674 26762 26763
+ 24773 26487
+ 2113 26765
+ 24812 26489
+ 24804 26767
= 26768 25032
= 26767 1
+ 2207 24772
+ 2207 26771
+ 2207 26772
+ 51 26773
+ 2113 26774
+ 2205 24811
+ 2205 26776
+ 2205 26777
+ 51 26778
+ 24804 26779
= 26780 1
+ 2113 26773
+ 51 26782
+ 24804 26778
+ 51 26784
= 26785 221
= 26784 1
+ 2113 26772
+ 2207 26788
+ 24804 26777
+ 2205 26790
= 26791 24837
= 26790 1
+ 2113 26771
+ 2207 26794
+ 24804 26776
+ 2205 26796
= 26797 24837
spec 25034 24772 25042
refl 26795
law 26800
subst 26798 26794 26721 26799 26801
spec 25034 26771 25042
subst 26793 26795 26722 26802 26803
refl 26789
law 26805
subst 26792 26788 26722 26804 26806
spec 25034 26772 25042
subst 26787 26789 26723 26807 26808
refl 26783
law 26810
subst 26786 26782 26723 26809 26811
spec 26604 26773 26605
subst 26781 26783 26724 26812 26813
+ 24772 26487
+ 2113 26815
+ 24811 26489
+ 24804 26817
= 26818 25032
= 26817 1
+ 2207 24771
+ 2207 26821
+ 2207 26822
+ 51 26823
+ 2113 26824
+ 2205 24810
+ 2205 26826
+ 2205 26827
+ 51 26828
+ 24804 26829
= 26830 1
+ 2113 26823
+ 51 26832
+ 24804 26828
+ 51 26834
= 26835 221
= 26834 1
+ 2113 26822
+ 2207 26838
+ 24804 26827
+ 2205 26840
= 26841 24837
= 26840 1
+ 2113 26821
+ 2207 26844
+ 24804 26826
+ 2205 26846
= 26847 24837
spec 25034 24771 25042
refl 26845
law 26850
subst 26848 26844 26771 26849 26851
spec 25034 26821 25042
subst 26843 26845 26772 26852 26853
refl 26839
law 26855
subst 26842 26838 26772 26854 26856
spec 25034 26822 25042
subst 26837 26839 26773 26857 26858
refl 26833
law 26860
subst 26836 26832 26773 26859 26861
spec 26604 26823 26605
subst 26831 26833 26774 26862 26863
+ 24771 26487
+ 2113 26865
+ 24810 26489
+ 24804 26867
= 26868 25032
= 26867 1
+ 2207 24770
+ 2207 26871
+ 2207 26872
+ 51 26873
+ 2113 26874
+ 2205 24809
+ 2205 26876
+ 2205 26877
+ 51 26878
+ 24804 26879
= 26880 1
+ 2113 26873
+ 51 26882
+ 24804 26878
+ 51 26884
= 26885 221
= 26884 1
+ 2113 26872
+ 2207 26888
+ 24804 26877
+ 2205 26890
= 26891 24837
= 26890 1
+ 2113 26871
+ 2207 26894
+ 24804 26876
+ 2205 26896
= 26897 24837
spec 25034 24770 25042
refl 26895
law 26900
subst 26898 26894 26821 26899 26901
spec 25034 26871 25042
subst 26893 26895 26822 26902 26903
refl 26889
law 26905
subst 26892 26888 26822 26904 26906
spec 25034 26872 25042
subst 26887 26889 26823 26907 26908
refl 26883
law 26910
subst 26886 26882 26823 26909 26911
spec 26604 26873 26605
subst 26881 26883 26824 26912 26913
+ 24770 26487
+ 2113 26915
+ 24809 26489
+ 24804 26917
= 26918 25032
= 26917 1
+ 2207 24769
+ 2207 26921
+ 2207 26922
+ 51 26923
+ 2113 26924
+ 2205 24808
+ 2205 26926
+ 2205 26927
+ 51 26928
+ 24804 26929
= 26930 1
+ 2113 26923
+ 51 26932
+ 24804 26928
+ 51 26934
= 26935 221
= 26934 1
+ 2113 26922
+ 2207 26938
+ 24804 26927
+ 2205 26940
= 26941 24837
= 26940 1
+ 2113 26921
+ 2207 26944
+ 24804 26926
+ 2205 26946
= 26947 24837
spec 25034 24769 25042
refl 26945
law 26950
subst 26948 26944 26871 26949 26951
spec 25034 26921 25042
subst 26943 26945 26872 26952 26953
refl 26939
law 26955
subst 26942 26938 26872 26954 26956
spec 25034 26922 25042
subst 26937 26939 26873 26957 26958
refl 26933
law 26960
subst 26936 26932 26873 26959 26961
spec 26604 26923 26605
subst 26931 26933 26874 26962 26963
+ 24769 26487
+ 2113 26965
+ 24808 26489
+ 24804 26967
= 26968 25032
= 26967 1
+ 2207 24768
+ 2207 26971
+ 2207 26972
+ 51 26973
+ 2113 26974
+ 2205 24807
+ 2205 26976
+ 2205 26977
+ 51 26978
+ 24804 26979
= 26980 1
+ 2113 26973
+ 51 26982
+ 24804 26978
+ 51 26984
= 26985 221
= 26984 1
+ 2113 26972
+ 2207 26988
+ 24804 26977
+ 2205 26990
= 26991 24837
= 26990 1
+ 2113 26971
+ 2207 26994
+ 24804 26976
+ 2205 26996
= 26997 24837
spec 25034 24768 25042
refl 26995
law 27000
subst 26998 26994 26921 26999 27001
spec 25034 26971 25042
subst 26993 26995 26922 27002 27003
refl 26989
law 27005
subst 26992 26988 26922 27004 27006
spec 25034 26972 25042
subst 26987 26989 26923 27007 27008
refl 26983
law 27010
subst 26986 26982 26923 27009 27011
spec 26604 26973 26605
subst 26981 26983 26924 27012 27013
+ 24768 26487
+ 2113 27015
+ 24807 26489
+ 24804 27017
= 27018 25032
= 27017 1
+ 2207 24767
+ 2207 27021
+ 2207 27022
+ 51 27023
+ 2113 27024
+ 2205 24806
+ 2205 27026
+ 2205 27027
+ 51 27028
+ 24804 27029
= 27030 1
+ 2113 27023
+ 51 27032
+ 24804 27028
+ 51 27034
= 27035 221
= 27034 1
+ 2113 27022
+ 2207 27038
+ 24804 27027
+ 2205 27040
= 27041 24837
= 27040 1
+ 2113 27021
+ 2207 27044
+ 24804 27026
+ 2205 27046
= 27047 24837
spec 25034 24767 25042
refl 27045
law 27050
subst 27048 27044 26971 27049 27051
spec 25034 27021 25042
subst 27043 27045 26972 27052 27053
refl 27039
law 27055
subst 27042 27038 26972 27054 27056
spec 25034 27022 25042
subst 27037 27039 26973 27057 27058
refl 27033
law 27060
subst 27036 27032 26973 27059 27061
spec 26604 27023 26605
subst 27031 27033 26974 27062 27063
+ 24767 26487
+ 2113 27065
+ 24806 26489
+ 24804 27067
= 27068 25032
= 27067 1
+ 2207 24766
+ 2207 27071
+ 2207 27072
+ 51 27073
+ 2205 27074
+ 2205 24805
+ 2205 27076
+ 2205 27077
+ 51 27078
+ 2194 27079
= 27080 1
+ 2205 27073
+ 51 27082
+ 2194 27078
+ 51 27084
= 27085 221
= 27084 1
+ 2205 27072
+ 2207 27088
+ 2194 27077
+ 2205 27090
= 27091 24837
= 27090 1
+ 2205 27071
+ 2207 27094
+ 2194 27076
+ 2205 27096
= 27097 24837
spec 25531 24766 25532
refl 27095
law 27100
subst 27098 27094 27021 27099 27101
spec 25531 27071 25532
subst 27093 27095 27022 27102 27103
refl 27089
law 27105
subst 27092 27088 27022 27104 27106
spec 25531 27072 25532
subst 27087 27089 27023 27107 27108
refl 27083
law 27110
subst 27086 27082 27023 27109 27111
+ 2194 221
+ 51 24841
= 27113 27114
spec 25487 51 25488
spec 27115 27073 27116
subst 27081 27083 27024 27112 27117
+ 24766 26487
+ 2205 27119
+ 24805 26489
+ 2194 27121
= 27122 24841
= 27121 1
+ 2207 2205
+ 2207 27125
+ 2207 27126
+ 51 27127
+ 2205 27128
+ 2205 2194
+ 2205 27130
+ 2205 27131
+ 51 27132
+ 2194 27133
= 27134 1
+ 2205 27127
+ 51 27136
+ 2194 27132
+ 51 27138
= 27139 221
= 27138 1
+ 2205 27126
+ 2207 27142
+ 2194 27131
+ 2205 27144
= 27145 24837
= 27144 1
+ 2205 27125
+ 2207 27148
+ 2194 27130
+ 2205 27150
= 27151 24837
spec 25531 2205 25532
refl 27149
law 27154
subst 27152 27148 27071 27153 27155
spec 25531 27125 25532
subst 27147 27149 27072 27156 27157
refl 27143
law 27159
subst 27146 27142 27072 27158 27160
spec 25531 27126 25532
subst 27141 27143 27073 27161 27162
refl 27137
law 27164
subst 27140 27136 27073 27163 27165
spec 27115 27127 27116
subst 27135 27137 27074 27166 27167
+ 2205 26487
+ 2205 27169
+ 2194 26489
+ 2194 27171
= 27172 24841
= 27171 1
+ 2205 24801
+ 51 27175
+ 2194 24767
+ 51 27177
= 27178 221
= 27177 1
+ 2205 24800
+ 2207 27181
+ 2194 24766
+ 2205 27183
= 27184 24837
= 27183 1
+ 2205 2207
+ 2207 27187
+ 2194 2205
+ 2205 27189
= 27190 24837
= 24841 26316
spec 15 2205 2936
spec 27192 2207 27193
refl 27188
law 27195
subst 27191 27187 27125 27194 27196
spec 25531 2207 25532
subst 27186 27188 27126 27197 27198
refl 27182
law 27200
subst 27185 27181 27126 27199 27201
spec 25531 24800 25532
subst 27180 27182 27127 27202 27203
refl 27176
law 27205
subst 27179 27175 27127 27204 27206
spec 27115 24801 27116
subst 27174 27176 27128 27207 27208
refl 27170
law 27210
subst 27173 27169 27128 27209 27211
+ 24805 1
+ 2194 24841
= 27213 27214
+ 2192 5
+ 27216 1
= 27217 25483
all 27218
spec 23 2205 2936
spec 27219 2205 27220
spec 27215 26487 27221
subst 27124 27170 27129 27212 27222
subst 27124 27129 27074 27168 27223
refl 27120
law 27225
subst 27123 27119 27074 27224 27226
+ 24806 1
+ 2194 27213
= 27228 27229
spec 27219 24766 27220
spec 27230 26487 27231
subst 27070 27120 27075 27227 27232
subst 27070 27075 27024 27118 27233
refl 27066
law 27235
subst 27069 27065 27024 27234 27236
+ 24807 1
+ 24804 27228
= 27238 27239
spec 25578 24767 25579
spec 27240 26487 27241
subst 27020 27066 27025 27237 27242
subst 27020 27025 26974 27064 27243
refl 27016
law 27245
subst 27019 27015 26974 27244 27246
+ 24808 1
+ 24804 27238
= 27248 27249
spec 25578 24768 25579
spec 27250 26487 27251
subst 26970 27016 26975 27247 27252
subst 26970 26975 26924 27014 27253
refl 26966
law 27255
subst 26969 26965 26924 27254 27256
+ 24809 1
+ 24804 27248
= 27258 27259
spec 25578 24769 25579
spec 27260 26487 27261
subst 26920 26966 26925 27257 27262
subst 26920 26925 26874 26964 27263
refl 26916
law 27265
subst 26919 26915 26874 27264 27266
+ 24810 1
+ 24804 27258
= 27268 27269
spec 25578 24770 25579
spec 27270 26487 27271
subst 26870 26916 26875 27267 27272
subst 26870 26875 26824 26914 27273
refl 26866
law 27275
subst 26869 26865 26824 27274 27276
+ 24811 1
+ 24804 27268
= 27278 27279
spec 25578 24771 25579
spec 27280 26487 27281
subst 26820 26866 26825 27277 27282
subst 26820 26825 26774 26864 27283
refl 26816
law 27285
subst 26819 26815 26774 27284 27286
+ 24812 1
+ 24804 27278
= 27288 27289
spec 25578 24772 25579
spec 27290 26487 27291
subst 26770 26816 26775 27287 27292
subst 26770 26775 26724 26814 27293
refl 26766
law 27295
subst 26769 26765 26724 27294 27296
+ 24813 1
+ 24804 27288
= 27298 27299
spec 25578 24773 25579
spec 27300 26487 27301
subst 26720 26766 26725 27297 27302
subst 26720 26725 26674 26764 27303
refl 26716
law 27305
subst 26719 26715 26674 27304 27306
+ 24814 1
+ 24804 27298
= 27308 27309
spec 25578 24774 25579
spec 27310 26487 27311
subst 26670 26716 26675 27307 27312
subst 26670 26675 26652 26714 27313
refl 26666
law 27315
subst 26669 26665 26652 27314 27316
+ 24815 1
+ 24804 27308
= 27318 27319
spec 25578 24775 25579
spec 27320 26487 27321
subst 26651 26666 26653 27317 27322
subst 26651 26653 26633 26664 27323
refl 26647
law 27325
subst 26650 26646 26633 27324 27326
+ 24816 1
+ 24804 27318
= 27328 27329
spec 25578 24776 25579
spec 27330 26487 27331
subst 26632 26647 26634 27327 27332
subst 26632 26634 26614 26645 27333
refl 26628
law 27335
subst 26631 26627 26614 27334 27336
+ 24817 1
+ 24804 27328
= 27338 27339
spec 25578 24777 25579
spec 27340 26487 27341
subst 26613 26628 26615 27337 27342
subst 26613 26615 26591 26626 27343
refl 26609
law 27345
subst 26612 26608 26591 27344 27346
+ 24818 1
+ 24804 27338
= 27348 27349
spec 25578 24778 25579
spec 27350 26487 27351
subst 26590 26609 26592 27347 27352
subst 26590 26592 26582 26607 27353
refl 26586
law 27355
subst 26589 26585 26582 27354 27356
+ 24819 1
+ 2205 27348
= 27358 27359
spec 24872 24779 24873
spec 27360 26487 27361
subst 26581 26586 26583 27357 27362
subst 26581 26583 26573 26584 27363
refl 26577
law 27365
subst 26580 26576 26573 27364 27366
+ 24820 1
+ 2205 27358
= 27368 27369
spec 24872 24780 24873
spec 27370 26487 27371
subst 26572 26577 26574 27367 27372
subst 26572 26574 26564 26575 27373
refl 26568
law 27375
subst 26571 26567 26564 27374 27376
+ 24821 1
+ 2205 27368
= 27378 27379
spec 24872 24781 24873
spec 27380 26487 27381
subst 26563 26568 26565 27377 27382
subst 26563 26565 26555 26566 27383
refl 26559
law 27385
subst 26562 26558 26555 27384 27386
+ 24822 1
+ 2205 27378
= 27388 27389
spec 24872 24782 24873
spec 27390 26487 27391
subst 26554 26559 26556 27387 27392
subst 26554 26556 26546 26557 27393
refl 26550
law 27395
subst 26553 26549 26546 27394 27396
+ 24823 1
+ 2205 27388
= 27398 27399
spec 24872 24783 24873
spec 27400 26487 27401
subst 26545 26550 26547 27397 27402
subst 26545 26547 26537 26548 27403
refl 26541
law 27405
subst 26544 26540 26537 27404 27406
+ 24824 1
+ 2205 27398
= 27408 27409
spec 24872 24784 24873
spec 27410 26487 27411
subst 26536 26541 26538 27407 27412
subst 26536 26538 26528 26539 27413
refl 26532
law 27415
subst 26535 26531 26528 27414 27416
+ 24825 1
+ 2205 27408
= 27418 27419
spec 24872 24785 24873
spec 27420 26487 27421
subst 26527 26532 26529 27417 27422
subst 26527 26529 26519 26530 27423
refl 26523
law 27425
subst 26526 26522 26519 27424 27426
+ 24826 1
+ 2205 27418
= 27428 27429
spec 24872 24786 24873
spec 27430 26487 27431
subst 26518 26523 26520 27427 27432
subst 26518 26520 26510 26521 27433
refl 26514
law 27435
subst 26517 26513 26510 27434 27436
+ 24827 1
+ 2205 27428
= 27438 27439
spec 24872 24787 24873
spec 27440 26487 27441
subst 26509 26514 26511 27437 27442
subst 26509 26511 24802 26512 27443
refl 26505
law 27445
subst 26508 26504 24802 27444 27446
+ 24828 1
+ 2205 27438
= 27448 27449
spec 24872 24788 24873
spec 27450 26487 27451
subst 26503 26505 24857 27447 27452
subst 26503 24857 24854 24862 27453
refl 26499
law 27455
subst 26502 26498 24854 27454 27456
+ 24829 1
+ 2205 27448
= 27458 27459
spec 24872 24789 24873
spec 27460 26487 27461
subst 26497 26499 24855 27457 27462
subst 26497 24855 24834 24856 27463
refl 26493
law 27465
subst 26496 26492 24834 27464 27466
+ 24830 1
+ 2205 27458
= 27468 27469
spec 24872 24790 24873
spec 27470 26487 27471
subst 26491 26493 24835 27467 27472
subst 26491 24835 24795 24847 27473
+ 24791 2209
+ 24830 3685
= 27476 27468
= 3685 221
refl 2209
law 27479
subst 27478 2208 24801 26480 27480
refl 27475
law 27482
subst 27477 2209 26487 27481 27483
+ 1 3685
= 24764 27485
refl 24760
law 27487
subst 27486 24694 24791 26425 27488
subst 24765 27475 26488 27484 27489
subst 24765 26488 24795 27474 27490
subst 24765 24795 24761 26486 27491
+ 51 24750
+ 24654 27493
+ 27494 1081
= 24603 27495
imp 27496 89
all 27497
imp 27498 89
imp 27499 89
all 27500
imp 27501 89
+ 24694 2205
+ 2208 24483
+ 24763 2194
= 27505 1
+ 2205 24767
+ 2113 27507
+ 2113 27508
+ 2113 27509
+ 2113 27510
+ 2113 27511
+ 2113 27512
+ 2113 27513
+ 2113 27514
+ 2113 27515
+ 2113 27516
+ 2113 27517
+ 2113 27518
+ 2207 27519
+ 2207 27520
+ 2207 27521
+ 2207 27522
+ 2207 27523
+ 2207 27524
+ 2207 27525
+ 2207 27526
+ 2207 27527
+ 2207 27528
+ 2207 27529
+ 2207 27530
* 11463 11463
+ 3684 27532
= 1 27533
= 27533 1
+ 24801 27528
+ 2194 24806
+ 24804 27537
+ 24804 27538
+ 24804 27539
+ 24804 27540
+ 24804 27541
+ 24804 27542
+ 24804 27543
+ 24804 27544
+ 24804 27545
+ 24804 27546
+ 24804 27547
+ 24804 27548
+ 2205 27549
+ 2205 27550
+ 2205 27551
+ 2205 27552
+ 2205 27553
+ 2205 27554
+ 2205 27555
+ 2205 27556
+ 2205 27557
+ 24767 27558
= 27559 1
+ 24800 27528
+ 2207 27561
+ 24766 27558
+ 2205 27563
= 27564 24837
spec 24868 27528 24874
refl 27562
law 27567
subst 27565 27561 27530 27566 27568
spec 24883 27528 24884
subst 27560 27562 27531 27569 27570
+ 24801 24483
+ 24767 27532
= 27573 24881
= 27532 1
* 14727 14727
* 14731 14731
= 27577 1
+ 2113 2113
+ 2207 27579
+ 2207 27580
+ 2207 27581
+ 2207 27517
+ 2207 27583
+ 2207 27584
+ 2207 27585
+ 2207 27586
+ 2207 27587
+ 27582 27588
+ 24804 24804
+ 2205 27590
+ 2205 27591
+ 2205 27592
+ 2205 27547
+ 2205 27594
+ 2205 27595
+ 2205 27596
+ 2205 27597
+ 2205 27598
+ 27593 27599
= 27600 1
+ 27581 27588
+ 2207 27602
+ 27592 27599
+ 2205 27604
= 27605 24837
= 27604 1
+ 27580 27588
+ 2207 27608
+ 27591 27599
+ 2205 27610
= 27611 24837
= 27610 1
+ 27579 27588
+ 2207 27614
+ 27590 27599
+ 2205 27616
= 27617 24837
= 27616 1
+ 2207 27518
+ 2207 27620
+ 2207 27621
+ 2207 27622
+ 2207 27623
+ 2207 27624
+ 2113 27625
+ 2205 27548
+ 2205 27627
+ 2205 27628
+ 2205 27629
+ 2205 27630
+ 2205 27631
+ 24804 27632
= 27633 1
+ 2113 27624
+ 2207 27635
+ 24804 27631
+ 2205 27637
= 27638 24837
= 27637 1
+ 2113 27623
+ 2207 27641
+ 24804 27630
+ 2205 27643
= 27644 24837
= 27643 1
+ 2113 27622
+ 2207 27647
+ 24804 27629
+ 2205 27649
= 27650 24837
= 27649 1
+ 2113 27621
+ 2207 27653
+ 24804 27628
+ 2205 27655
= 27656 24837
= 27655 1
+ 2113 27620
+ 2207 27659
+ 24804 27627
+ 2205 27661
= 27662 24837
spec 25034 27518 25042
refl 27660
law 27665
subst 27663 27659 27520 27664 27666
spec 25034 27620 25042
subst 27658 27660 27521 27667 27668
refl 27654
law 27670
subst 27657 27653 27521 27669 27671
spec 25034 27621 25042
subst 27652 27654 27522 27672 27673
refl 27648
law 27675
subst 27651 27647 27522 27674 27676
spec 25034 27622 25042
subst 27646 27648 27523 27677 27678
refl 27642
law 27680
subst 27645 27641 27523 27679 27681
spec 25034 27623 25042
subst 27640 27642 27524 27682 27683
refl 27636
law 27685
subst 27639 27635 27524 27684 27686
spec 25034 27624 25042
subst 27634 27636 27525 27687 27688
+ 2113 27588
+ 2113 27690
+ 24804 27599
+ 24804 27692
= 27693 25032
= 27692 1
+ 2113 27587
+ 2207 27696
+ 24804 27598
+ 2205 27698
= 27699 24837
= 27698 1
+ 2113 27586
+ 2207 27702
+ 24804 27597
+ 2205 27704
= 27705 24837
= 27704 1
+ 2113 27585
+ 2207 27708
+ 24804 27596
+ 2205 27710
= 27711 24837
= 27710 1
+ 2113 27584
+ 2207 27714
+ 24804 27595
+ 2205 27716
= 27717 24837
= 27716 1
+ 2113 27583
+ 2207 27720
+ 24804 27594
+ 2205 27722
= 27723 24837
spec 25034 27517 25042
refl 27721
law 27726
subst 27724 27720 27620 27725 27727
spec 25034 27583 25042
subst 27719 27721 27621 27728 27729
refl 27715
law 27731
subst 27718 27714 27621 27730 27732
spec 25034 27584 25042
subst 27713 27715 27622 27733 27734
refl 27709
law 27736
subst 27712 27708 27622 27735 27737
spec 25034 27585 25042
subst 27707 27709 27623 27738 27739
refl 27703
law 27741
subst 27706 27702 27623 27740 27742
spec 25034 27586 25042
subst 27701 27703 27624 27743 27744
refl 27697
law 27746
subst 27700 27696 27624 27745 27747
spec 25034 27587 25042
subst 27695 27697 27625 27748 27749
refl 27691
law 27751
subst 27694 27690 27625 27750 27752
+ 27590 1
+ 24804 25032
= 27754 27755
spec 25578 2113 25579
spec 27756 27588 27757
subst 27619 27691 27626 27753 27758
subst 27619 27626 27525 27689 27759
refl 27615
law 27761
subst 27618 27614 27525 27760 27762
+ 27591 1
+ 2205 27754
= 27764 27765
spec 24872 27579 24873
spec 27766 27588 27767
subst 27613 27615 27526 27763 27768
refl 27609
law 27770
subst 27612 27608 27526 27769 27771
+ 27592 1
+ 2205 27764
= 27773 27774
spec 24872 27580 24873
spec 27775 27588 27776
subst 27607 27609 27527 27772 27777
refl 27603
law 27779
subst 27606 27602 27527 27778 27780
+ 27593 1
+ 2205 27773
= 27782 27783
spec 24872 27581 24873
spec 27784 27588 27785
subst 27601 27603 27528 27781 27786
* 17 14727
* 14726 14727
+ 27788 27789
* 117 14731
* 14730 14731
+ 27791 27792
= 27793 1
+ 27582 27789
+ 27593 27792
= 27796 27782
= 27792 1
+ 2207 27515
+ 2207 27799
+ 2207 27800
+ 27582 27801
+ 2205 27545
+ 2205 27803
+ 2205 27804
+ 27593 27805
= 27806 1
+ 27581 27801
+ 2207 27808
+ 27592 27805
+ 2205 27810
= 27811 24837
= 27810 1
+ 27580 27801
+ 2207 27814
+ 27591 27805
+ 2205 27816
= 27817 24837
= 27816 1
+ 27579 27801
+ 2207 27820
+ 27590 27805
+ 2205 27822
= 27823 24837
= 27822 1
+ 2207 27516
+ 2207 27826
+ 2207 27827
+ 2113 27828
+ 2205 27546
+ 2205 27830
+ 2205 27831
+ 24804 27832
= 27833 1
+ 2113 27827
+ 2207 27835
+ 24804 27831
+ 2205 27837
= 27838 24837
= 27837 1
+ 2113 27826
+ 2207 27841
+ 24804 27830
+ 2205 27843
= 27844 24837
spec 25034 27516 25042
refl 27842
law 27847
subst 27845 27841 27583 27846 27848
spec 25034 27826 25042
subst 27840 27842 27584 27849 27850
refl 27836
law 27852
subst 27839 27835 27584 27851 27853
spec 25034 27827 25042
subst 27834 27836 27585 27854 27855
+ 2113 27801
+ 2113 27857
+ 24804 27805
+ 24804 27859
= 27860 25032
= 27859 1
+ 2113 27800
+ 2207 27863
+ 24804 27804
+ 2205 27865
= 27866 24837
= 27865 1
+ 2113 27799
+ 2207 27869
+ 24804 27803
+ 2205 27871
= 27872 24837
spec 25034 27515 25042
refl 27870
law 27875
subst 27873 27869 27826 27874 27876
spec 25034 27799 25042
subst 27868 27870 27827 27877 27878
refl 27864
law 27880
subst 27867 27863 27827 27879 27881
spec 25034 27800 25042
subst 27862 27864 27828 27882 27883
refl 27858
law 27885
subst 27861 27857 27828 27884 27886
spec 27756 27801 27757
subst 27825 27858 27829 27887 27888
subst 27825 27829 27585 27856 27889
refl 27821
law 27891
subst 27824 27820 27585 27890 27892
spec 27766 27801 27767
subst 27819 27821 27586 27893 27894
refl 27815
law 27896
subst 27818 27814 27586 27895 27897
spec 27775 27801 27776
subst 27813 27815 27587 27898 27899
refl 27809
law 27901
subst 27812 27808 27587 27900 27902
spec 27784 27801 27785
subst 27807 27809 27588 27903 27904
* 14725 14727
+ 27788 27906
* 14729 14731
+ 27791 27908
= 27909 1
+ 27582 27906
+ 27593 27908
= 27912 27782
= 27908 1
+ 27582 27513
+ 27593 27543
= 27916 1
+ 27581 27513
+ 2207 27918
+ 27592 27543
+ 2205 27920
= 27921 24837
= 27920 1
+ 27580 27513
+ 2207 27924
+ 27591 27543
+ 2205 27926
= 27927 24837
= 27926 1
+ 27579 27513
+ 2207 27930
+ 27590 27543
+ 2205 27932
= 27933 24837
spec 27756 27513 27757
refl 27931
law 27936
subst 27934 27930 27515 27935 27937
spec 27766 27513 27767
subst 27929 27931 27799 27938 27939
refl 27925
law 27941
subst 27928 27924 27799 27940 27942
spec 27775 27513 27776
subst 27923 27925 27800 27943 27944
refl 27919
law 27946
subst 27922 27918 27800 27945 27947
spec 27784 27513 27785
subst 27917 27919 27801 27948 27949
* 13375 14727
+ 27788 27951
* 12624 14731
+ 27791 27953
= 27954 1
+ 27582 27951
+ 27593 27953
= 27957 27782
= 27953 1
+ 24914 24914
+ 24931 24931
= 27961 1
+ 24913 24914
+ 2113 27963
+ 24930 24931
+ 24804 27965
= 27966 25032
= 27965 1
+ 24912 24914
+ 2113 27969
+ 24929 24931
+ 24804 27971
= 27972 25032
= 27971 1
+ 24766 24914
+ 2113 27975
+ 24805 24931
+ 24804 27977
= 27978 25032
= 27977 1
+ 2205 24770
+ 2194 24809
= 27982 1
+ 2205 24769
+ 2113 27984
+ 2194 24808
+ 24804 27986
= 27987 25032
= 27986 1
+ 2205 24768
+ 2113 27990
+ 2194 24807
+ 24804 27992
= 27993 25032
spec 25482 24767 25489
refl 27991
law 27996
subst 27994 27990 27508 27995 27997
spec 25482 24768 25489
subst 27989 27991 27509 27998 27999
refl 27985
law 28001
subst 27988 27984 27509 28000 28002
spec 25482 24769 25489
subst 27983 27985 27510 28003 28004
+ 2205 25463
+ 2194 25465
= 28007 24841
refl 28006
law 28009
subst 28008 25463 24770 25500 28010
spec 27215 24914 27221
subst 27980 28006 27981 28011 28012
subst 27980 27981 27510 28005 28013
refl 27976
law 28015
subst 27979 27975 27510 28014 28016
+ 24929 1
+ 24804 27213
= 28018 28019
spec 25578 24766 25579
spec 28020 24914 28021
subst 27974 27976 27511 28017 28022
refl 27970
law 28024
subst 27973 27969 27511 28023 28025
+ 24930 1
+ 24804 28018
= 28027 28028
spec 25578 24912 25579
spec 28029 24914 28030
subst 27968 27970 27512 28026 28031
refl 27964
law 28033
subst 27967 27963 27512 28032 28034
+ 24931 1
+ 24804 28027
= 28036 28037
spec 25578 24913 25579
spec 28038 24914 28039
subst 27962 27964 27513 28035 28040
* 117 14727
+ 28042 28042
* 132 14731
+ 28044 28044
= 28045 1
+ 24914 28042
+ 24931 28044
= 28048 28036
= 28044 1
* 117 14726
+ 353 28051
* 132 14730
+ 1301 28053
= 28054 1
+ 2113 28051
+ 24804 28053
= 28057 25032
= 28053 1
* 117 14725
+ 353 28060
* 132 14729
+ 1301 28062
= 28063 1
+ 2113 28060
+ 24804 28062
= 28066 25032
= 28062 1
* 117 13375
+ 353 28069
* 132 12624
+ 1301 28071
= 28072 1
+ 2113 28069
+ 24804 28071
= 28075 25032
* 132 133
+ 2194 1243
= 28077 28078
spec 26330 117 26331
spec 28079 117 28080
refl 28074
law 28082
subst 28076 28069 24766 28081 28083
+ 1 28071
= 28072 28085
refl 28070
law 28087
subst 28086 353 2113 26320 28088
subst 28073 28074 24912 28084 28089
spec 26326 13375 26332
subst 28068 28070 24912 28090 28091
refl 28065
law 28093
subst 28067 28060 24912 28092 28094
+ 1 28062
= 28063 28096
refl 28061
law 28098
subst 28097 353 2113 26320 28099
subst 28064 28065 24913 28095 28100
spec 26326 14725 26332
subst 28059 28061 24913 28101 28102
refl 28056
law 28104
subst 28058 28051 24913 28103 28105
+ 1 28053
= 28054 28107
refl 28052
law 28109
subst 28108 353 2113 26320 28110
subst 28055 28056 24914 28106 28111
spec 26326 14726 26332
subst 28050 28052 24914 28112 28113
refl 28047
law 28115
subst 28049 28042 24914 28114 28116
+ 1 28044
= 28045 28118
refl 28043
law 28120
subst 28119 28042 24914 28114 28121
subst 28046 28047 27960 28117 28122
* 12624 1
+ 1243 1243
= 28124 28125
* 480 1
+ 981 59
= 28127 28128
all 28129
spec 80 117 2936
spec 28130 117 28131
spec 28126 14727 28132
subst 27959 28043 27960 28123 28133
subst 27959 27960 27513 28041 28134
refl 27956
law 28136
subst 27958 27951 27513 28135 28137
+ 1 27953
= 27954 28139
= 27791 1
* 17 14726
+ 2207 28142
* 117 14730
+ 2205 28144
= 28145 24837
= 28144 1
* 17 14725
+ 2207 28148
* 117 14729
+ 2205 28150
= 28151 24837
= 28150 1
* 17 13375
+ 2207 28154
* 117 12624
+ 2205 28156
= 28157 24837
* 117 133
+ 24804 245
= 28159 28160
spec 26363 117 26364
spec 28161 117 28162
refl 28155
law 28164
subst 28158 28154 27579 28163 28165
spec 26359 13375 26365
subst 28153 28155 27580 28166 28167
refl 28149
law 28169
subst 28152 28148 27580 28168 28170
spec 26359 14725 26365
subst 28147 28149 27581 28171 28172
refl 28143
law 28174
subst 28146 28142 27581 28173 28175
spec 26359 14726 26365
subst 28141 28143 27582 28176 28177
refl 27952
law 28179
subst 28140 27788 27582 28178 28180
subst 27955 27956 27915 28138 28181
* 14729 1
+ 245 28124
= 28183 28184
spec 26382 13375 26383
spec 28185 14727 28186
subst 27914 27952 27915 28182 28187
subst 27914 27915 27801 27950 28188
refl 27911
law 28190
subst 27913 27906 27801 28189 28191
+ 1 27908
= 27909 28193
refl 27907
law 28195
subst 28194 27788 27582 28178 28196
subst 27910 27911 27802 28192 28197
* 14730 1
+ 245 28183
= 28199 28200
spec 26382 14725 26383
spec 28201 14727 28202
subst 27798 27907 27802 28198 28203
subst 27798 27802 27588 27905 28204
refl 27795
law 28206
subst 27797 27789 27588 28205 28207
+ 1 27792
= 27793 28209
refl 27790
law 28211
subst 28210 27788 27582 28178 28212
subst 27794 27795 27589 28208 28213
* 14731 1
+ 245 28199
= 28215 28216
spec 26382 14726 26383
spec 28217 14727 28218
subst 27578 27790 27589 28214 28219
subst 27578 27589 27528 27787 28220
* 14727 2034
* 14731 11463
= 28223 28215
refl 28222
law 28225
subst 28224 2034 14727 15034 28226
= 27532 15038
refl 24483
law 28229
subst 28228 2034 14727 15034 28230
subst 27575 28222 27576 28227 28231
subst 27575 27576 27528 28221 28232
refl 27572
law 28234
subst 27574 24483 27528 28233 28235
+ 1 27532
= 27533 28237
refl 27504
law 28239
subst 28238 2208 24801 26480 28240
subst 27535 27572 27536 28236 28241
subst 27535 27536 27531 27571 28242
subst 27534 27504 27531 28243 28240
+ 24791 2205
+ 24830 2194
= 28246 1
+ 24790 2205
+ 2207 28248
+ 24829 2194
+ 2205 28250
= 28251 24837
= 28250 1
+ 24789 2205
+ 2207 28254
+ 24828 2194
+ 2205 28256
= 28257 24837
= 28256 1
+ 24788 2205
+ 2207 28260
+ 24827 2194
+ 2205 28262
= 28263 24837
= 28262 1
+ 24787 2205
+ 2207 28266
+ 24826 2194
+ 2205 28268
= 28269 24837
= 28268 1
+ 24786 2205
+ 2207 28272
+ 24825 2194
+ 2205 28274
= 28275 24837
= 28274 1
+ 24785 2205
+ 2207 28278
+ 24824 2194
+ 2205 28280
= 28281 24837
= 28280 1
+ 24784 2205
+ 2207 28284
+ 24823 2194
+ 2205 28286
= 28287 24837
= 28286 1
+ 24783 2205
+ 2207 28290
+ 24822 2194
+ 2205 28292
= 28293 24837
= 28292 1
+ 24782 2205
+ 2207 28296
+ 24821 2194
+ 2205 28298
= 28299 24837
= 28298 1
+ 24781 2205
+ 2207 28302
+ 24820 2194
+ 2205 28304
= 28305 24837
= 28304 1
+ 24780 2205
+ 2207 28308
+ 24819 2194
+ 2205 28310
= 28311 24837
= 28310 1
+ 24779 2205
+ 2207 28314
+ 24818 2194
+ 2205 28316
= 28317 24837
= 28316 1
+ 24778 2205
+ 2113 28320
+ 24817 2194
+ 24804 28322
= 28323 25032
= 28322 1
+ 24777 2205
+ 2113 28326
+ 24816 2194
+ 24804 28328
= 28329 25032
= 28328 1
+ 24776 2205
+ 2113 28332
+ 24815 2194
+ 24804 28334
= 28335 25032
= 28334 1
+ 24775 2205
+ 2113 28338
+ 24814 2194
+ 24804 28340
= 28341 25032
= 28340 1
+ 24774 2205
+ 2113 28344
+ 24813 2194
+ 24804 28346
= 28347 25032
= 28346 1
+ 24773 2205
+ 2113 28350
+ 24812 2194
+ 24804 28352
= 28353 25032
= 28352 1
+ 24772 2205
+ 2113 28356
+ 24811 2194
+ 24804 28358
= 28359 25032
= 28358 1
+ 24771 2205
+ 2113 28362
+ 24810 2194
+ 24804 28364
= 28365 25032
= 28364 1
+ 24770 2205
+ 2113 28368
+ 24809 2194
+ 24804 28370
= 28371 25032
= 28370 1
+ 24769 2205
+ 2113 28374
+ 24808 2194
+ 24804 28376
= 28377 25032
= 28376 1
+ 24768 2205
+ 2113 28380
+ 24807 2194
+ 24804 28382
= 28383 25032
= 28382 1
+ 24767 2205
+ 2113 28386
+ 24806 2194
+ 24804 28388
= 28389 25032
= 28388 1
+ 24766 2205
+ 2205 28392
+ 24805 2194
+ 2194 28394
= 28395 24841
spec 27215 2205 27221
refl 28393
law 28398
subst 28396 28392 24767 28397 28399
spec 27230 2205 27231
subst 28391 28393 27507 28400 28401
refl 28387
law 28403
subst 28390 28386 27507 28402 28404
spec 27240 2205 27241
subst 28385 28387 27508 28405 28406
refl 28381
law 28408
subst 28384 28380 27508 28407 28409
spec 27250 2205 27251
subst 28379 28381 27509 28410 28411
refl 28375
law 28413
subst 28378 28374 27509 28412 28414
spec 27260 2205 27261
subst 28373 28375 27510 28415 28416
refl 28369
law 28418
subst 28372 28368 27510 28417 28419
spec 27270 2205 27271
subst 28367 28369 27511 28420 28421
refl 28363
law 28423
subst 28366 28362 27511 28422 28424
spec 27280 2205 27281
subst 28361 28363 27512 28425 28426
refl 28357
law 28428
subst 28360 28356 27512 28427 28429
spec 27290 2205 27291
subst 28355 28357 27513 28430 28431
refl 28351
law 28433
subst 28354 28350 27513 28432 28434
spec 27300 2205 27301
subst 28349 28351 27514 28435 28436
refl 28345
law 28438
subst 28348 28344 27514 28437 28439
spec 27310 2205 27311
subst 28343 28345 27515 28440 28441
refl 28339
law 28443
subst 28342 28338 27515 28442 28444
spec 27320 2205 27321
subst 28337 28339 27516 28445 28446
refl 28333
law 28448
subst 28336 28332 27516 28447 28449
spec 27330 2205 27331
subst 28331 28333 27517 28450 28451
refl 28327
law 28453
subst 28330 28326 27517 28452 28454
spec 27340 2205 27341
subst 28325 28327 27518 28455 28456
refl 28321
law 28458
subst 28324 28320 27518 28457 28459
spec 27350 2205 27351
subst 28319 28321 27519 28460 28461
refl 28315
law 28463
subst 28318 28314 27519 28462 28464
spec 27360 2205 27361
subst 28313 28315 27520 28465 28466
refl 28309
law 28468
subst 28312 28308 27520 28467 28469
spec 27370 2205 27371
subst 28307 28309 27521 28470 28471
refl 28303
law 28473
subst 28306 28302 27521 28472 28474
spec 27380 2205 27381
subst 28301 28303 27522 28475 28476
refl 28297
law 28478
subst 28300 28296 27522 28477 28479
spec 27390 2205 27391
subst 28295 28297 27523 28480 28481
refl 28291
law 28483
subst 28294 28290 27523 28482 28484
spec 27400 2205 27401
subst 28289 28291 27524 28485 28486
refl 28285
law 28488
subst 28288 28284 27524 28487 28489
spec 27410 2205 27411
subst 28283 28285 27525 28490 28491
refl 28279
law 28493
subst 28282 28278 27525 28492 28494
spec 27420 2205 27421
subst 28277 28279 27526 28495 28496
refl 28273
law 28498
subst 28276 28272 27526 28497 28499
spec 27430 2205 27431
subst 28271 28273 27527 28500 28501
refl 28267
law 28503
subst 28270 28266 27527 28502 28504
spec 27440 2205 27441
subst 28265 28267 27528 28505 28506
refl 28261
law 28508
subst 28264 28260 27528 28507 28509
spec 27450 2205 27451
subst 28259 28261 27529 28510 28511
refl 28255
law 28513
subst 28258 28254 27529 28512 28514
spec 27460 2205 27461
subst 28253 28255 27530 28515 28516
refl 28249
law 28518
subst 28252 28248 27530 28517 28519
spec 27470 2205 27471
subst 28247 28249 27531 28520 28521
= 27505 26316
refl 27503
law 28524
subst 28523 24694 24791 26425 28525
subst 27506 28245 27531 28522 28526
subst 27506 27531 27504 28244 28527
+ 24635 1358
+ 24635 1360
= 28529 28530
imp 28531 89
all 28532
imp 28533 89
imp 28534 89
all 28535
imp 28536 89
+ 24654 1463
+ 24654 1081
= 28538 28539
imp 28540 89
all 28541
imp 28542 89
imp 28543 89
all 28544
imp 28545 89
+ 24223 1463
= 28547 1474
imp 28548 89
all 28549
imp 28550 89
imp 28551 89
all 28552
imp 28553 89
+ 24654 24223
+ 28555 1463
+ 24654 17
+ 28557 1081
= 28556 28558
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 28554 28565
imp 28546 28566
* 2618 2618
* 875 28568
+ 28569 2606
+ 28569 2608
= 28570 28571
imp 28572 89
all 28573
imp 28574 89
imp 28575 89
all 28576
imp 28577 89
+ 28569 117
+ 28579 2606
+ 28569 17
+ 28581 2608
= 28580 28582
imp 28583 89
all 28584
imp 28585 89
imp 28586 89
all 28587
imp 28588 89
imp 24472 28589
imp 28578 28590
all 28591
* 11547 11547
* 875 28593
+ 28594 3424
= 28595 17062
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
+ 28594 117
+ 28603 3424
+ 138 3188
= 28604 28605
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
all 28610
imp 28611 89
imp 3433 28612
imp 28602 28613
all 28614
all 28615
+ 2175 3811
+ 138 3813
= 28617 28618
imp 28619 89
all 28620
imp 28621 89
imp 28622 89
all 28623
imp 28624 89
imp 12124 28625
imp 24575 28626
all 28627
all 28628
all 28629
spec 2190 132 2936
spec 28630 24694 28631
spec 28616 24694 28632
spec 28592 2205 28633
spec 28567 2209 28634
= 24603 1474
imp 28636 89
all 28637
imp 28638 89
imp 28639 89
all 28640
imp 28641 89
spec 1905 132 2936
spec 28642 24694 28643
mp 28537 28635 28644
mp 2204 28645 2936
subst 27502 27503 27504 28528 28646
subst 24759 24760 24761 27492 28647
mp 24709 24749 28648
mp 24652 24698 28649
+ 2208 1360
= 28529 28651
imp 28652 89
all 28653
imp 28654 89
imp 28655 89
all 28656
imp 28657 89
+ 51 1358
+ 51 1360
= 28659 28660
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
all 28665
imp 28666 89
+ 51 1463
= 28668 3401
imp 28669 89
all 28670
imp 28671 89
imp 28672 89
all 28673
imp 28674 89
= 28538 1474
imp 28676 89
all 28677
imp 28678 89
imp 28679 89
all 28680
imp 28681 89
+ 51 17
+ 28683 1081
= 24664 28684
imp 28685 89
all 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
imp 28682 28691
imp 28675 28692
+ 51 2606
+ 51 2608
= 28694 28695
imp 28696 89
all 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
+ 51 117
+ 28703 2606
+ 28683 2608
= 28704 28705
imp 28706 89
all 28707
imp 28708 89
imp 28709 89
all 28710
imp 28711 89
imp 24472 28712
imp 28702 28713
all 28714
+ 51 3424
= 28716 17062
imp 28717 89
all 28718
imp 28719 89
imp 28720 89
all 28721
imp 28722 89
+ 28703 3424
= 28724 28605
imp 28725 89
all 28726
imp 28727 89
imp 28728 89
all 28729
imp 28730 89
imp 3433 28731
imp 28723 28732
all 28733
all 28734
spec 28630 51 28631
spec 28735 51 28736
spec 28715 24694 28737
spec 28693 24456 28738
spec 28642 51 28643
mp 28667 28739 28740
+ 24634 1358
+ 2207 1360
= 28742 28743
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
+ 875 1358
+ 875 1360
= 28751 28752
imp 28753 89
all 28754
imp 28755 89
imp 28756 89
all 28757
imp 28758 89
+ 875 1463
+ 875 1081
= 28760 28761
imp 28762 89
all 28763
imp 28764 89
imp 28765 89
all 28766
imp 28767 89
+ 24653 1463
= 28769 1474
imp 28770 89
all 28771
imp 28772 89
imp 28773 89
all 28774
imp 28775 89
+ 2033 1081
= 28538 28777
imp 28778 89
all 28779
imp 28780 89
imp 28781 89
all 28782
imp 28783 89
imp 28776 28784
imp 28768 28785
+ 11462 2606
+ 2033 2608
= 28787 28788
imp 28789 89
all 28790
imp 28791 89
imp 28792 89
all 28793
imp 28794 89
imp 24472 28795
imp 17176 28796
all 28797
= 17177 17062
imp 28799 89
all 28800
imp 28801 89
imp 28802 89
all 28803
imp 28804 89
+ 11462 3424
= 28806 24556
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
all 28811
imp 28812 89
imp 3433 28813
imp 28805 28814
all 28815
all 28816
spec 24589 875 24590
spec 28817 875 28818
spec 28798 24693 28819
spec 28786 24455 28820
spec 28642 875 28643
mp 28759 28821 28822
+ 11450 1463
= 28824 1465
imp 28825 89
all 28826
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
= 28824 1474
imp 28832 89
all 28833
imp 28834 89
imp 28835 89
all 28836
imp 28837 89
+ 353 1081
= 28769 28839
imp 28840 89
all 28841
imp 28842 89
imp 28843 89
all 28844
imp 28845 89
imp 28838 28846
imp 28831 28847
* 2618 117
+ 28849 2606
+ 151 2608
= 28850 28851
imp 28852 89
all 28853
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
imp 24472 28858
imp 2627 28859
all 28860
= 17259 17062
imp 28862 89
all 28863
imp 28864 89
imp 28865 89
all 28866
imp 28867 89
* 11547 117
+ 28869 3424
= 28870 24556
imp 28871 89
all 28872
imp 28873 89
imp 28874 89
all 28875
imp 28876 89
imp 3433 28877
imp 28868 28878
all 28879
all 28880
spec 24589 2045 24590
spec 28881 1 28882
spec 28861 2045 28883
spec 28848 1 28884
mp 1377 2936 2936
intro 28886
intro 28887
mp 1379 2936 28888
intro 28889
dne 28890
mp 1377 28885 28891
mp 1377 28892 28891
mp 28750 28823 28893
mp 28658 28741 28894
mp 24644 28650 28895
mp 24419 24633 28896
intro 28897
intro 28898
gen 28899
gen 28900
gen 28901
gen 28902
gen 28903
mp 2224 24410 28904
intro 28905
+ 14988 1358
= 28907 2177
imp 28908 89
all 28909
imp 28910 89
imp 28911 89
all 28912
imp 28913 89
+ 14988 1360
= 2176 28915
imp 28916 89
all 28917
imp 28918 89
imp 28919 89
all 28920
imp 28921 89
+ 12432 1463
+ 13262 1081
= 28923 28924
imp 28925 89
all 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
+ 13262 1463
= 28932 1474
imp 28933 89
all 28934
imp 28935 89
imp 28936 89
all 28937
imp 28938 89
= 28923 1474
imp 28940 89
all 28941
imp 28942 89
imp 28943 89
all 28944
imp 28945 89
imp 28939 28946
imp 28931 28947
+ 524 369
+ 28949 2606
= 28950 2631
imp 28951 89
all 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
= 28950 2639
imp 28958 89
all 28959
imp 28960 89
imp 28961 89
all 28962
imp 28963 89
imp 24472 28964
imp 28957 28965
all 28966
spec 24494 140 24495
spec 28967 18 28968
spec 28948 25 28969
+ 517 1463
= 28971 2036
imp 28972 89
all 28973
imp 28974 89
imp 28975 89
all 28976
imp 28977 89
+ 517 17
+ 28979 1463
+ 4546 1081
= 28980 28981
imp 28982 89
all 28983
imp 28984 89
imp 28985 89
all 28986
imp 28987 89
imp 28978 28988
= 12097 2631
imp 28990 89
all 28991
imp 28992 89
imp 28993 89
all 28994
imp 28995 89
+ 524 17
+ 28997 2606
+ 1752 2608
= 28998 28999
imp 29000 89
all 29001
imp 29002 89
imp 29003 89
all 29004
imp 29005 89
imp 28996 29006
all 29007
+ 138 3424
+ 1752 3188
= 29009 29010
imp 29011 89
all 29012
imp 29013 89
imp 29014 89
all 29015
imp 29016 89
imp 24490 29017
all 29018
all 29019
spec 2173 132 2936
spec 29020 117 29021
spec 29008 17 29022
spec 28989 5 29023
mp 2135 29024 2936
mp 28922 28970 29025
= 24507 1465
imp 29027 89
all 29028
imp 29029 89
imp 29030 89
all 29031
imp 29032 89
+ 1718 1463
+ 1721 1081
= 29034 29035
imp 29036 89
all 29037
imp 29038 89
imp 29039 89
all 29040
imp 29041 89
imp 29033 29042
+ 17404 2606
= 29044 24724
imp 29045 89
all 29046
imp 29047 89
imp 29048 89
all 29049
imp 29050 89
imp 20063 29051
all 29052
imp 24490 24742
all 29054
all 29055
spec 1747 132 2936
spec 29056 5 29057
spec 29053 1 29058
spec 29043 17 29059
mp 2143 29060 2936
mp 28914 29026 29061
intro 29062
intro 29063
gen 29064
gen 29065
gen 29066
gen 29067
gen 29068
mp 2191 28906 29069
intro 29070
* 517 17
+ 2175 29072
= 29073 28915
imp 29074 89
all 29075
imp 29076 89
spec 28929 5 2936
spec 29075 1 2936
= 29073 1
+ 1730 17
+ 369 29072
+ 29082 117
= 29083 1
+ 1731 17
+ 132 1358
+ 29086 117
= 29087 1
+ 3706 1721
= 1 28907
= 28907 1
+ 1721 3706
* 5 517
+ 14948 29093
= 29094 1
+ 3706 117
+ 17 29096
+ 29093 1
+ 117 29098
+ 29093 118
= 29099 29100
+ 5 133
= 12567 29102
all 29103
spec 34 17 2936
spec 29104 3706 29105
spec 29101 117 29106
+ 117 3706
+ 17 29108
+ 132 29093
+ 117 29110
= 29111 118
spec 14991 3706 14992
refl 29109
law 29114
subst 29112 29108 29096 29113 29115
spec 16428 3706 16429
subst 29095 29109 29097 29116 29117
subst 29095 29097 29089 29107 29118
+ 14948 1358
= 29120 16427
refl 1722
law 29122
subst 29121 981 3706 3713 29123
+ 1 1358
= 28907 29125
refl 2162
law 29127
subst 29126 1752 1721 14993 29128
subst 29091 1722 29092 29124 29129
subst 29091 29092 29089 29119 29130
subst 29090 2162 29089 29131 29128
+ 29096 17
+ 29093 132
+ 29134 117
= 29135 1
+ 3706 1752
+ 29093 14988
= 29138 29098
refl 29137
law 29140
subst 29139 1752 1721 14993 29141
+ 29134 1
+ 29093 133
= 29143 29144
* 17 524
+ 29146 5
+ 29147 1
+ 29146 8
= 29148 29149
all 29150
spec 23 3706 2936
spec 29151 117 29152
spec 29145 17 29153
subst 29136 29137 29089 29142 29154
= 29087 17623
= 29086 1
= 29086 133
refl 1731
law 29159
subst 29158 981 3706 3713 29160
subst 29157 29108 29096 29113 29161
refl 29085
law 29163
subst 29156 1731 29096 29162 29164
subst 29088 29133 29089 29155 29165
subst 29088 29089 2162 29132 29166
= 29083 17623
refl 29081
law 29169
subst 29168 1730 1731 2936 29170
subst 29084 29085 2162 29167 29171
* 5 369
+ 29173 1718
= 1 29083
+ 29173 132
+ 29176 17
* 17 517
+ 29178 369
+ 29179 117
= 29180 1
+ 29173 138
+ 29178 2175
+ 29178 1
= 29183 29184
refl 29182
law 29186
subst 29185 138 1718 13788 29187
+ 29179 1
+ 29178 4117
= 29189 29190
* 117 524
+ 29192 5
+ 29193 1
+ 29192 8
= 29194 29195
all 29196
spec 23 29173 2936
spec 29197 132 29198
spec 29191 17 29199
subst 29181 29182 29174 29188 29200
= 29082 1
+ 132 29173
spec 13786 29173 13787
= 29082 4117
spec 3711 5 3712
refl 1730
law 29207
subst 29205 1719 29173 29206 29208
subst 29202 29203 29176 29204 29209
subst 29168 1730 29176 29210 29170
subst 29084 29177 29174 29201 29211
subst 29175 29081 29174 29212 29170
+ 1718 29173
+ 12428 29178
= 29215 1
+ 17 29176
+ 117 29184
+ 29178 118
= 29218 29219
spec 29104 29173 29105
spec 29220 132 29221
+ 17 29203
+ 369 29178
+ 117 29224
= 29225 118
refl 29223
law 29227
subst 29226 29203 29176 29204 29228
+ 12428 1
= 29230 13427
spec 12569 132 12570
spec 29231 29173 29232
subst 29216 29223 29217 29229 29233
subst 29216 29217 29174 29222 29234
+ 12428 29072
= 29236 29230
refl 1720
law 29238
subst 29237 1719 29173 29206 29239
+ 1 29072
= 29073 29241
refl 2161
law 29243
subst 29242 138 1718 13788 29244
subst 29080 1720 29214 29240 29245
subst 29080 29214 29174 29235 29246
subst 29080 29174 29081 29213 29247
subst 29080 29081 2162 29172 29248
mp 2163 29079 29249
intro 29250
mp 29077 29078 29251
intro 29252
mp 28931 2936 29253
intro 29254
gen 29255
mp 1734 2936 29256
intro 29257
dne 29258
mp 28922 2936 29259
intro 29260
gen 29261
mp 1737 2936 29262
intro 29263
dne 29264
intro 29265
gen 29266
gen 29267
gen 29268
gen 29269
mp 2174 29071 29270
intro 29271
+ 1301 1358
= 29273 2146
imp 29274 89
all 29275
imp 29276 89
imp 29277 89
all 29278
imp 29279 89
+ 1301 1360
= 2145 29281
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
all 29286
imp 29287 89
* 517 132
+ 29289 1463
* 369 132
+ 29291 1081
= 29290 29292
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
all 29297
imp 29298 89
+ 29291 1463
= 29300 1474
imp 29301 89
all 29302
imp 29303 89
imp 29304 89
all 29305
imp 29306 89
= 29290 1474
imp 29308 89
all 29309
imp 29310 89
imp 29311 89
all 29312
imp 29313 89
imp 29307 29314
imp 29299 29315
* 524 369
+ 29317 2606
= 29318 2631
imp 29319 89
all 29320
imp 29321 89
imp 29322 89
all 29323
imp 29324 89
= 29318 2639
imp 29326 89
all 29327
imp 29328 89
imp 29329 89
all 29330
imp 29331 89
imp 24472 29332
imp 29325 29333
all 29334
spec 24494 153 24495
spec 29335 69 29336
spec 29316 70 29337
+ 29072 1463
* 369 17
+ 29340 1081
= 29339 29341
imp 29342 89
all 29343
imp 29344 89
imp 29345 89
all 29346
imp 29347 89
imp 28978 29348
+ 3554 2606
+ 353 2608
= 29350 29351
imp 29352 89
all 29353
imp 29354 89
imp 29355 89
all 29356
imp 29357 89
imp 28996 29358
all 29359
+ 151 3424
+ 353 3188
= 29361 29362
imp 29363 89
all 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
imp 24490 29369
all 29370
all 29371
spec 2109 132 2936
spec 29372 117 29373
spec 29360 17 29374
spec 29349 5 29375
mp 2135 29376 2936
mp 29288 29338 29377
+ 2111 1463
+ 2113 1081
= 29379 29380
imp 29381 89
all 29382
imp 29383 89
imp 29384 89
all 29385
imp 29386 89
imp 29033 29387
* 17 369
+ 29389 2606
+ 2113 2608
= 29390 29391
imp 29392 89
all 29393
imp 29394 89
imp 29395 89
all 29396
imp 29397 89
imp 20063 29398
all 29399
+ 2111 3424
+ 2113 3188
= 29401 29402
imp 29403 89
all 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 24490 29409
all 29410
all 29411
spec 2125 132 2936
spec 29412 5 29413
spec 29400 1 29414
spec 29388 17 29415
mp 2143 29416 2936
mp 29280 29378 29417
intro 29418
intro 29419
gen 29420
gen 29421
gen 29422
gen 29423
gen 29424
mp 2160 29272 29425
intro 29426
* 117 369
+ 29428 1358
+ 24804 1360
= 29429 29430
imp 29431 89
all 29432
imp 29433 89
imp 29434 89
all 29435
imp 29436 89
* 132 517
+ 29438 1463
+ 25035 1081
= 29439 29440
imp 29441 89
all 29442
imp 29443 89
imp 29444 89
all 29445
imp 29446 89
* 517 353
+ 29428 29448
= 29449 29430
imp 29450 89
all 29451
imp 29452 89
spec 29445 69 2936
* 369 69
+ 2111 29455
* 369 70
+ 2113 29457
= 29456 29458
spec 29451 70 2936
= 29449 1
* 17 1730
* 117 29082
= 29463 1
* 17 1731
* 117 29086
= 29466 1
* 1 29389
+ 29468 2113
* 517 153
+ 24804 29470
= 1 29471
= 29471 1
+ 2113 29468
+ 1 24804
= 25032 29475
spec 15 2113 2936
spec 29476 29468 29477
= 29471 25032
= 29470 1
* 1 17
* 369 29481
* 5 117
* 517 29483
= 29484 1
* 1 29340
* 5 24554
= 29487 59
spec 3711 17 3712
refl 29486
law 29490
subst 29488 29340 29389 29489 29491
* 3706 17
* 29093 1
* 5 1360
= 29494 29495
spec 86 1 2936
spec 85 369 29497
spec 29496 17 29498
* 981 17
* 1358 117
= 29501 13996
refl 29500
law 29503
subst 29502 981 3706 3713 29504
= 1 29501
* 1358 1
* 517 59
= 29507 29508
* 1463 1
* 524 59
= 29510 29511
all 29512
spec 86 369 2936
spec 29513 1 29514
spec 29509 17 29515
subst 29506 29500 29482 29516 29504
subst 29485 29500 29493 29505 29517
subst 29485 29493 29486 29499 29518
subst 29485 29486 29468 29492 29519
= 29470 1360
= 245 13996
spec 66 17 2936
spec 29522 1 29523
refl 29457
law 29525
subst 29521 70 29481 29524 29526
subst 29480 29482 29468 29520 29527
refl 29458
law 29529
subst 29479 29457 29468 29528 29530
subst 29473 29474 29469 29478 29531
subst 29472 29458 29469 29532 29530
* 17 29096
* 117 29134
= 29535 1
* 17 3706
+ 29537 2113
* 117 29093
+ 29539 24804
= 29540 29475
= 29539 1
* 29481 369
* 29483 1
* 5 245
= 29544 29545
spec 85 17 29497
spec 29546 369 29547
* 70 369
* 153 517
= 29550 3710
refl 29549
law 29552
subst 29551 70 29481 29524 29553
= 1 29550
* 153 1
* 117 59
= 29556 29557
* 1241 1
* 132 59
= 29559 29560
all 29561
spec 86 17 2936
spec 29562 1 29563
spec 29558 369 29564
subst 29555 29549 29537 29565 29553
subst 29542 29549 29543 29554 29566
subst 29542 29543 29468 29548 29567
refl 29538
law 29569
subst 29541 29537 29468 29568 29570
* 117 29098
+ 29539 245
= 29572 29573
spec 26363 3706 26364
spec 29574 117 29575
subst 29536 29538 29469 29571 29576
= 29466 245
refl 29465
law 29579
subst 29578 1731 29096 29162 29580
subst 29467 29534 29469 29577 29581
subst 29467 29469 29458 29533 29582
= 29463 245
refl 29462
law 29585
subst 29584 1730 1731 2936 29586
subst 29464 29465 29458 29583 29587
* 5 29389
+ 29589 2111
= 1 29463
* 17 29176
* 117 29179
= 29593 1
* 17 29173
+ 29595 2111
* 117 29178
+ 29597 29428
+ 1 29428
= 29598 29599
= 29597 1
* 5 17
* 29602 369
* 2113 1
* 17 245
= 29604 29605
all 29558
spec 86 5 2936
spec 29607 17 29608
spec 29606 369 29609
* 69 369
* 353 517
= 29612 3710
spec 29522 5 29523
refl 29611
law 29615
subst 29613 69 29602 29614 29616
= 1 29612
* 353 1
* 117 70
= 29619 29620
spec 29562 5 29563
spec 29621 369 29622
subst 29618 29611 29595 29623 29616
subst 29601 29611 29603 29617 29624
subst 29601 29603 29589 29610 29625
refl 29596
law 29627
subst 29600 29595 29589 29626 29628
* 117 29184
+ 29597 245
= 29630 29631
spec 26363 29173 26364
spec 29632 132 29633
subst 29594 29596 29590 29629 29634
subst 29584 1730 29176 29210 29586
subst 29464 29592 29590 29635 29636
subst 29591 29462 29590 29637 29586
+ 2111 29589
+ 29428 1
= 29640 29599
spec 15 2111 2936
spec 29641 29589 29642
= 29449 29640
= 29448 1
* 369 29602
* 517 2113
= 29647 1
* 5 29340
* 17 24554
= 29650 70
refl 29649
law 29652
subst 29651 29340 29389 29489 29653
* 29173 17
* 29178 1
* 17 1360
= 29656 29657
spec 29607 369 29608
spec 29658 17 29659
* 1719 17
* 29072 117
= 29662 13996
refl 29661
law 29664
subst 29663 1719 29173 29206 29665
= 1 29662
* 29072 1
* 517 70
= 29668 29669
spec 29513 5 29514
spec 29670 17 29671
subst 29667 29661 29646 29672 29665
subst 29648 29661 29655 29666 29673
subst 29648 29655 29649 29660 29674
subst 29648 29649 29589 29654 29675
= 29448 1360
refl 29455
law 29678
subst 29677 69 29602 29614 29679
subst 29645 29646 29589 29676 29680
refl 29456
law 29682
subst 29644 29455 29589 29681 29683
subst 29461 29639 29590 29643 29684
subst 29461 29590 29462 29638 29685
subst 29461 29462 29458 29588 29686
mp 29459 29460 29687
intro 29688
mp 29453 29454 29689
intro 29690
mp 29447 2936 29691
intro 29692
gen 29693
mp 1734 2936 29694
intro 29695
dne 29696
mp 29437 2936 29697
intro 29698
gen 29699
mp 1737 2936 29700
intro 29701
dne 29702
intro 29703
gen 29704
gen 29705
gen 29706
gen 29707
mp 2126 29427 29708
intro 29709
+ 2144 29448
= 29711 29281
imp 29712 89
all 29713
imp 29714 89
spec 29297 69 2936
+ 151 29455
+ 353 29457
= 29717 29718
spec 29713 70 2936
= 29711 1
* 1730 17
* 29082 117
= 29723 1
* 1731 17
* 29086 117
= 29726 1
+ 1301 29470
= 1 29728
= 29728 1
+ 1 29470
= 29728 29731
refl 29718
law 29733
subst 29732 353 2113 26320 29734
subst 29730 29458 29474 29531 29735
subst 29730 29474 29469 29478 29736
subst 29729 29718 29469 29737 29734
* 29096 17
* 29134 117
= 29740 1
+ 29493 353
* 29093 117
+ 29743 1301
= 29744 1
+ 29468 353
* 117 517
* 5 29747
+ 29748 1301
+ 29748 1
= 29749 29750
refl 29746
law 29752
subst 29751 353 2113 26320 29753
+ 1 1301
= 29744 29755
= 29743 1
subst 29757 29486 29468 29492 29499
refl 29742
law 29759
subst 29756 29493 29468 29758 29760
subst 29745 29746 29469 29754 29761
* 29134 1
+ 29494 1243
= 29763 29764
* 29147 1
* 29146 1
+ 29767 59
= 29766 29768
all 29769
spec 80 3706 2936
spec 29770 117 29771
spec 29765 17 29772
subst 29741 29742 29469 29762 29773
= 29726 13996
refl 29725
law 29776
subst 29775 1731 29096 29162 29777
subst 29727 29739 29469 29774 29778
subst 29727 29469 29718 29738 29779
= 29723 13996
refl 29722
law 29782
subst 29781 1730 1731 2936 29783
subst 29724 29725 29718 29780 29784
= 1 29723
* 29176 17
* 29179 117
= 29788 1
+ 29655 151
* 29178 117
+ 29791 2144
= 29792 1
+ 29589 151
* 17 29747
+ 29795 2144
+ 29795 1
= 29796 29797
= 981 3706
spec 66 132 2936
spec 29799 17 29800
refl 29794
law 29802
subst 29798 151 2111 29801 29803
+ 1 2144
= 29792 29805
= 29791 1
subst 29807 29649 29589 29654 29660
refl 29790
law 29809
subst 29806 29655 29589 29808 29810
subst 29793 29794 29590 29804 29811
* 29179 1
+ 29656 981
= 29813 29814
* 29193 1
* 29192 1
+ 29817 59
= 29816 29818
all 29819
spec 80 29173 2936
spec 29820 132 29821
spec 29815 17 29822
subst 29789 29790 29590 29812 29823
subst 29781 1730 29176 29210 29783
subst 29724 29787 29590 29824 29825
subst 29786 29722 29590 29826 29783
+ 1 29448
= 29711 29828
refl 29717
law 29830
subst 29829 151 2111 29801 29831
subst 29721 29456 29639 29684 29832
subst 29721 29639 29590 29643 29833
subst 29721 29590 29722 29827 29834
subst 29721 29722 29718 29785 29835
mp 29719 29720 29836
intro 29837
mp 29715 29716 29838
intro 29839
mp 29299 2936 29840
intro 29841
gen 29842
mp 1734 2936 29843
intro 29844
dne 29845
mp 29288 2936 29846
intro 29847
gen 29848
mp 1737 2936 29849
intro 29850
dne 29851
intro 29852
gen 29853
gen 29854
gen 29855
gen 29856
mp 2110 29710 29857
intro 29858
= 2127 1361
imp 29860 89
all 29861
imp 29862 89
imp 29863 89
all 29864
imp 29865 89
= 28971 2047
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
+ 369 1463
= 29874 2047
imp 29875 89
all 29876
imp 29877 89
imp 29878 89
all 29879
* 695 138
+ 524 29881
= 29882 2609
imp 29883 89
all 29884
imp 29885 89
spec 12167 140 2936
* 524 140
+ 517 29888
* 524 25
+ 132 29890
= 29889 29891
spec 29884 25 2936
= 29882 1
* 524 117
+ 517 29895
+ 29896 1463
* 695 132
+ 524 29898
* 695 17
+ 29899 29900
= 29901 1
+ 369 3554
+ 29903 1463
* 695 117
+ 517 29905
+ 29906 29900
= 29907 1
+ 29874 3554
+ 517 29900
+ 29910 29905
= 29911 1
+ 2047 3554
+ 20056 29905
= 29914 1
* 1 524
+ 29146 132
+ 29916 29917
* 695 140
+ 369 29919
= 1 29920
= 29920 1
+ 29916 29146
+ 132 29923
* 5 695
* 117 695
+ 29925 29926
+ 369 29927
= 29928 1
+ 132 29146
+ 29916 29930
+ 369 29926
+ 29925 29932
+ 29925 1
= 29933 29934
spec 13786 29146 13787
refl 29931
law 29937
subst 29935 29930 29917 29936 29938
+ 369 29934
+ 29925 4117
= 29940 29941
spec 12355 29916 12356
spec 29942 29146 29943
subst 29929 29931 29918 29939 29944
= 29920 4117
= 29919 1
* 524 42
* 695 1779
= 29949 1
+ 1081 3554
+ 2606 29905
= 29952 1
+ 29916 3554
+ 29925 29905
= 29955 29934
= 2608 4460
spec 66 524 2936
spec 29957 17 29958
refl 29954
law 29960
subst 29956 3554 29146 29959 29961
+ 1 29905
= 29952 29963
spec 29957 1 29958
refl 29951
law 29966
subst 29964 1081 29916 29965 29967
subst 29953 29954 29923 29962 29968
* 695 8
+ 2606 2608
= 29970 29971
* 728 8
+ 3424 3188
= 29973 29974
all 29975
spec 74 524 2936
spec 29976 1 29977
spec 29972 17 29978
subst 29950 29951 29923 29969 29979
= 29919 2608
= 118 17623
spec 15 17 2936
spec 29982 1 29983
refl 29890
law 29985
subst 29981 25 42 29984 29986
subst 29947 29948 29923 29980 29987
refl 29891
law 29989
subst 29946 29890 29923 29988 29990
subst 29922 29924 29918 29945 29991
subst 29921 29891 29918 29992 29990
+ 29916 132
+ 29994 29146
+ 29925 369
+ 29996 29926
= 29997 1
+ 29996 1
= 29999 29941
* 17 728
+ 30001 5
+ 30002 1
+ 30001 8
= 30003 30004
all 30005
spec 23 29916 2936
spec 30006 132 30007
spec 30000 29146 30008
subst 29998 29931 29918 29939 30009
+ 29994 3554
+ 29996 29905
= 30012 29999
refl 30011
law 30014
subst 30013 3554 29146 29959 30015
= 29914 29963
= 20056 1
+ 132 29916
spec 13786 29916 13787
= 20056 4117
refl 2047
law 30022
subst 30021 1081 29916 29965 30023
subst 30018 30019 29994 30020 30024
refl 29913
law 30026
subst 30017 2047 29994 30025 30027
subst 29915 30011 29995 30016 30028
subst 29915 29995 29918 30010 30029
subst 29915 29918 29891 29993 30030
= 29911 29963
refl 29909
law 30033
subst 30032 29874 2047 2936 30034
subst 29912 29913 29891 30031 30035
* 5 524
+ 29146 369
+ 30037 30038
= 1 29911
+ 30037 369
+ 30041 29146
* 17 695
+ 30043 517
+ 30044 29926
= 30045 1
+ 369 29146
+ 30037 30047
+ 517 29926
+ 30043 30049
+ 30043 1
= 30050 30051
spec 12435 29146 12436
refl 30048
law 30054
subst 30052 30047 30038 30053 30055
+ 30044 1
+ 30043 4193
= 30057 30058
* 117 728
+ 30060 5
+ 30061 1
+ 30060 8
= 30062 30063
all 30064
spec 23 30037 2936
spec 30065 369 30066
spec 30059 29146 30067
subst 30046 30048 30039 30056 30068
+ 30041 3554
+ 30044 29905
= 30071 30057
refl 30070
law 30073
subst 30072 3554 29146 29959 30074
= 29910 1
+ 369 30037
spec 12435 30037 12436
= 29910 4193
spec 29957 5 29958
refl 29874
law 30081
subst 30079 1463 30037 30080 30082
subst 30076 30077 30041 30078 30083
subst 30032 29874 30041 30084 30034
subst 29912 30070 30042 30075 30085
subst 29912 30042 30039 30069 30086
subst 30040 29909 30039 30087 30034
+ 30038 30037
+ 29926 517
+ 30090 30043
= 30091 1
+ 29146 30041
+ 29926 30051
+ 29926 1
+ 30043 30095
= 30094 30096
* 132 728
+ 30098 8
+ 30098 1
+ 5 30100
= 30099 30101
all 30102
spec 34 29146 2936
spec 30103 30037 30104
spec 30097 369 30105
+ 29146 30077
+ 517 30043
+ 29926 30108
= 30109 30095
refl 30107
law 30111
subst 30110 30077 30041 30078 30112
+ 30090 1
+ 29926 4193
= 30114 30115
+ 30098 5
+ 30117 1
= 30118 30099
all 30119
spec 23 29146 2936
spec 30120 369 30121
spec 30116 30037 30122
subst 30092 30107 30093 30113 30123
subst 30092 30093 30039 30106 30124
+ 30038 1463
+ 30090 29900
= 30127 30114
refl 30126
law 30129
subst 30128 1463 30037 30080 30130
+ 1 29900
= 29907 30132
= 29906 1
= 29906 4193
refl 29903
law 30136
subst 30135 3554 29146 29959 30137
subst 30134 30047 30038 30053 30138
refl 29904
law 30140
subst 30133 29903 30038 30139 30141
subst 29908 30126 30089 30131 30142
subst 29908 30089 30039 30125 30143
subst 29908 30039 29909 30088 30144
subst 29908 29909 29891 30036 30145
= 29901 30132
refl 29897
law 30148
subst 30147 29896 29903 2936 30149
subst 29902 29904 29891 30146 30150
+ 29192 517
+ 30037 30152
= 1 29901
+ 30152 30037
* 132 695
+ 30156 524
+ 30157 30043
= 30158 1
+ 30037 517
+ 29192 30160
+ 30156 30051
+ 30156 1
+ 30043 30163
= 30162 30164
* 369 728
+ 30166 8
+ 30166 1
+ 5 30168
= 30167 30169
all 30170
spec 34 29192 2936
spec 30171 30037 30172
spec 30165 517 30173
+ 517 30037
+ 29192 30175
+ 524 30043
+ 30156 30177
= 30178 30163
spec 5513 30037 5514
refl 30176
law 30181
subst 30179 30175 30160 30180 30182
+ 30157 1
+ 30156 5251
= 30184 30185
+ 30166 5
+ 30187 1
= 30188 30167
all 30189
spec 23 29192 2936
spec 30190 517 30191
spec 30186 30037 30192
subst 30159 30176 30161 30183 30193
subst 30159 30161 30153 30174 30194
+ 30152 1463
+ 30157 29900
= 30197 30184
refl 30196
law 30199
subst 30198 1463 30037 30080 30200
= 29899 1
+ 517 29192
spec 5513 29192 5514
= 29899 5251
spec 29957 117 29958
refl 29896
law 30207
subst 30205 29895 29192 30206 30208
subst 30202 30203 30152 30204 30209
subst 30147 29896 30152 30210 30149
subst 29902 30196 30155 30201 30211
subst 29902 30155 30153 30195 30212
subst 30154 29897 30153 30213 30149
+ 30037 29192
+ 517 30215
+ 30043 30156
+ 524 30217
= 30218 1
+ 30037 30203
+ 524 30156
+ 30043 30221
= 30222 30051
refl 30220
law 30224
subst 30223 30203 30152 30204 30225
+ 524 30051
+ 30043 5251
= 30227 30228
spec 10581 30037 10582
spec 30229 29192 30230
subst 30219 30220 30153 30226 30231
= 29882 5251
= 29881 1
* 524 1779
* 695 1718
= 30236 1
+ 1463 29895
+ 29900 29898
= 30239 1
+ 30037 29895
+ 30043 29898
= 30242 30051
refl 30241
law 30244
subst 30243 29895 29192 30206 30245
+ 1 29898
= 30239 30247
refl 30238
law 30249
subst 30248 1463 30037 30080 30250
subst 30240 30241 30215 30246 30251
* 695 25
+ 29900 2608
= 30253 30254
spec 29976 5 29977
spec 30255 117 30256
subst 30237 30238 30215 30252 30257
= 29881 2608
spec 14991 5 14992
refl 29888
law 30261
subst 30259 140 1779 30260 30262
subst 30234 30235 30215 30258 30263
refl 29889
law 30265
subst 30233 29888 30215 30264 30266
subst 29894 30216 30153 30232 30267
subst 29894 30153 29897 30214 30268
subst 29894 29897 29891 30151 30269
mp 29892 29893 30270
intro 30271
mp 29886 29887 30272
intro 30273
mp 12169 2936 30274
intro 30275
gen 30276
mp 29877 2936 30277
intro 30278
dne 30279
mp 12104 2936 30280
intro 30281
gen 30282
mp 29880 2936 30283
intro 30284
dne 30285
mp 29873 2936 30286
intro 30287
gen 30288
mp 1734 2936 30289
intro 30290
dne 30291
mp 29866 2936 30292
intro 30293
gen 30294
mp 1737 2936 30295
intro 30296
dne 30297
intro 30298
intro 30299
gen 30300
gen 30301
gen 30302
gen 30303
mp 2096 29859 30304
intro 30305
imp 2917 23412
imp 30307 89
imp 30308 89
all 30309
imp 30310 89
imp 30311 89
all 30312
imp 30313 89
imp 18870 89
imp 9467 89
imp 18900 30316
imp 30317 89
= 9484 9476
imp 30319 89
all 30320
imp 30321 89
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
imp 18911 30326
imp 30327 89
imp 30328 89
imp 30318 30329
imp 30330 89
imp 30331 89
imp 9175 30332
imp 30333 89
imp 30334 89
all 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
= 9605 19429
imp 30341 89
all 30342
imp 30343 89
imp 30344 89
all 30345
imp 30346 89
= 9614 9606
imp 30348 89
all 30349
imp 30350 89
imp 30351 89
all 30352
imp 30353 89
imp 30354 89
imp 30347 30355
imp 30356 89
imp 30357 89
imp 19453 30358
imp 30359 89
imp 30360 89
imp 9284 30361
imp 30362 89
imp 30363 89
all 30364
imp 30365 89
imp 30366 89
all 30367
imp 30368 89
* 919 132
s 30370
= 7 30371
imp 30372 89
all 30373
imp 30374 89
* 1 30371
+ 30376 5
= 369 30377
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
imp 30375 30382
imp 30383 89
imp 30384 89
all 30385
imp 4265 89
all 30387
imp 30388 89
= 524 325
imp 30390 89
all 30391
imp 30392 89
imp 30393 89
imp 314 30394
imp 30395 89
imp 30396 89
all 30397
imp 30398 89
all 30399
spec 342 117 2936
spec 30400 17 30401
spec 30389 517 30402
= 9738 19464
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
all 30408
imp 30409 89
= 9747 9959
imp 30411 89
all 30412
imp 30413 89
imp 30414 89
all 30415
imp 30416 89
imp 30417 89
imp 30410 30418
imp 30419 89
imp 30420 89
imp 19460 30421
imp 30422 89
imp 30423 89
imp 19218 30424
imp 30425 89
imp 30426 89
all 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
= 7 1408
imp 30433 89
all 30434
imp 30435 89
+ 1413 5
= 132 30437
imp 30438 89
all 30439
imp 30440 89
imp 30441 89
imp 30436 30442
imp 30443 89
imp 30444 89
all 30445
imp 752 89
all 30447
imp 30448 89
imp 20558 89
all 30450
imp 30451 89
all 30452
spec 342 17 2936
spec 30453 5 30454
spec 30449 524 30455
= 9836 19515
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
all 30461
imp 30462 89
= 9845 10199
imp 30464 89
all 30465
imp 30466 89
imp 30467 89
all 30468
imp 30469 89
imp 30470 89
imp 30463 30471
imp 30472 89
imp 30473 89
imp 19513 30474
imp 30475 89
imp 30476 89
imp 19327 30477
imp 30478 89
imp 30479 89
all 30480
imp 30481 89
imp 30482 89
all 30483
imp 30484 89
= 19925 19464
imp 30486 89
all 30487
imp 30488 89
imp 30489 89
all 30490
imp 30491 89
= 19934 9959
imp 30493 89
all 30494
imp 30495 89
imp 30496 89
all 30497
imp 30498 89
imp 30499 89
imp 30492 30500
imp 30501 89
imp 30502 89
imp 19460 30503
imp 30504 89
imp 30505 89
imp 19833 30506
imp 30507 89
imp 30508 89
all 30509
imp 30510 89
spec 30483 5 2936
spec 30509 1 2936
= 728 772
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
imp 770 30518
imp 30519 89
= 1394 808
imp 30521 89
all 30522
imp 30523 89
imp 30524 89
imp 806 30525
imp 30526 89
= 1394 839
imp 30528 89
all 30529
imp 30530 89
imp 30531 89
imp 837 30532
imp 30533 89
imp 30534 3010
imp 830 30535
imp 30527 30536
imp 6939 30537
all 30538
all 30539
all 30540
all 30541
all 30542
= 795 6947
imp 30544 89
all 30545
imp 30546 89
+ 6952 369
= 728 30548
imp 30549 89
all 30550
imp 30551 89
imp 30552 89
imp 30547 30553
imp 30554 89
= 567 6962
imp 30556 89
all 30557
imp 30558 89
+ 6967 132
= 17 30560
imp 30561 89
all 30562
imp 30563 89
imp 30564 89
imp 30559 30565
imp 30566 89
imp 30567 89
imp 30555 30568
imp 30569 89
imp 30570 89
imp 30543 30571
imp 30572 89
imp 30573 89
imp 794 30574
imp 30575 89
imp 30576 89
imp 30520 30577
imp 30578 89
imp 30579 89
all 30580
imp 30581 89
imp 30582 89
all 30583
imp 30584 89
imp 30585 89
all 30586
imp 30587 89
spec 9282 369 2936
* 51 524
s 30590
= 764 30591
imp 30592 89
all 30593
imp 30594 89
* 1 30591
+ 30596 51
= 695 30597
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 30595 30602
imp 30603 89
= 567 21736
imp 30605 89
all 30606
imp 30607 89
+ 21741 132
= 796 30609
imp 30610 89
all 30611
imp 30612 89
imp 30613 89
imp 30608 30614
imp 30615 89
* 831 1560
s 30617
= 174 30618
imp 30619 89
all 30620
imp 30621 89
* 1 30618
+ 30623 17
= 796 30624
imp 30625 89
all 30626
imp 30627 89
imp 30628 89
imp 30622 30629
imp 30630 89
imp 30631 1040
imp 830 30632
imp 30616 30633
imp 3844 30634
all 30635
all 30636
all 30637
all 30638
all 30639
* 3851 524
s 30641
= 567 30642
imp 30643 89
all 30644
imp 30645 89
* 1 30642
+ 30647 132
= 695 30648
imp 30649 89
all 30650
imp 30651 89
imp 30652 89
imp 30646 30653
imp 30654 89
= 670 3868
imp 30656 89
all 30657
imp 30658 89
+ 3873 117
= 17 30660
imp 30661 89
all 30662
imp 30663 89
imp 30664 89
imp 30659 30665
imp 30666 89
imp 30667 89
imp 30655 30668
imp 30669 89
imp 30670 89
imp 30640 30671
imp 30672 89
imp 30673 89
imp 794 30674
imp 30675 89
imp 30676 89
imp 30604 30677
imp 30678 89
imp 30679 89
all 30680
imp 30681 89
imp 30682 89
all 30683
imp 30684 89
spec 30586 132 2936
s 14368
= 764 30687
imp 30688 89
all 30689
imp 30690 89
* 1 30687
+ 30692 51
= 524 30693
imp 30694 89
all 30695
imp 30696 89
imp 30697 89
imp 30691 30698
imp 30699 89
= 369 787
imp 30701 89
all 30702
imp 30703 89
imp 30704 89
imp 785 30705
imp 30706 89
= 567 21585
imp 30708 89
all 30709
imp 30710 89
+ 21590 132
= 1560 30712
imp 30713 89
all 30714
imp 30715 89
imp 30716 89
imp 30711 30717
imp 30718 89
= 1113 823
imp 30720 89
all 30721
imp 30722 89
imp 30723 89
imp 821 30724
imp 30725 89
* 831 1125
s 30727
= 174 30728
imp 30729 89
all 30730
imp 30731 89
* 1 30728
+ 30733 17
= 1560 30734
imp 30735 89
all 30736
imp 30737 89
imp 30738 89
imp 30732 30739
imp 30740 89
= 1113 854
imp 30742 89
all 30743
imp 30744 89
imp 30745 89
imp 852 30746
imp 30747 89
imp 30748 2755
imp 30741 30749
imp 30726 30750
imp 30719 30751
imp 2856 30752
all 30753
all 30754
all 30755
all 30756
all 30757
* 2863 517
s 30759
= 670 30760
imp 30761 89
all 30762
imp 30763 89
* 1 30760
+ 30765 117
= 524 30766
imp 30767 89
all 30768
imp 30769 89
imp 30770 89
imp 30764 30771
imp 30772 89
= 174 2880
imp 30774 89
all 30775
imp 30776 89
+ 2885 17
= 369 30778
imp 30779 89
all 30780
imp 30781 89
imp 30782 89
imp 30777 30783
imp 30784 89
imp 30785 89
imp 30773 30786
imp 30787 89
imp 30788 89
imp 30758 30789
imp 30790 89
imp 30791 89
imp 30707 30792
imp 30793 89
imp 30794 89
imp 30700 30795
imp 30796 89
imp 30797 89
all 30798
imp 30799 89
spec 30683 117 2936
s 14122
= 764 30802
imp 30803 89
all 30804
imp 30805 89
* 1 30802
+ 30807 51
= 517 30808
imp 30809 89
all 30810
imp 30811 89
imp 30812 89
imp 30806 30813
imp 30814 89
= 221 766
imp 30816 89
all 30817
imp 30818 89
+ 771 0
= 132 30820
imp 30821 89
all 30822
imp 30823 89
imp 30824 89
imp 30819 30825
imp 30826 89
* 568 1113
s 30828
= 567 30829
imp 30830 89
all 30831
imp 30832 89
* 1 30829
+ 30834 132
= 1125 30835
imp 30836 89
all 30837
imp 30838 89
imp 30839 89
imp 30833 30840
imp 30841 89
= 670 802
imp 30843 89
all 30844
imp 30845 89
+ 807 117
= 728 30847
imp 30848 89
all 30849
imp 30850 89
imp 30851 89
imp 30846 30852
imp 30853 89
* 831 1113
s 30855
= 174 30856
imp 30857 89
all 30858
imp 30859 89
* 1 30856
+ 30861 17
= 1125 30862
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
imp 30860 30867
imp 30868 89
= 7 833
imp 30870 89
all 30871
imp 30872 89
+ 838 5
= 728 30874
imp 30875 89
all 30876
imp 30877 89
imp 30878 89
imp 30873 30879
imp 30880 89
imp 30881 906
imp 30869 30882
imp 30854 30883
imp 30842 30884
imp 1398 30885
all 30886
all 30887
all 30888
all 30889
all 30890
* 1406 369
s 30892
= 174 30893
imp 30894 89
all 30895
imp 30896 89
* 1 30893
+ 30898 17
= 517 30899
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
imp 30897 30904
imp 30905 89
imp 30906 30445
imp 30907 89
imp 30908 89
imp 30891 30909
imp 30910 89
imp 30911 89
imp 30827 30912
imp 30913 89
imp 30914 89
imp 30815 30915
imp 30916 89
spec 30798 17 2936
mp 30815 2936 2936
mp 30827 2936 2936
= 918 6237
imp 30921 89
all 30922
imp 30923 89
* 917 1125
s 30925
= 795 30926
imp 30927 89
all 30928
imp 30929 89
* 1 30926
+ 30931 369
= 1560 30932
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
imp 30930 30937
imp 30938 89
* 23494 1125
s 30940
= 670 30941
imp 30942 89
all 30943
imp 30944 89
* 1 30941
+ 30946 117
= 1560 30947
imp 30948 89
all 30949
imp 30950 89
imp 30951 89
imp 30945 30952
imp 30953 89
* 23494 728
s 30955
= 7 30956
imp 30957 89
all 30958
imp 30959 89
* 1 30956
+ 30961 5
= 1113 30962
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
imp 30960 30967
imp 30968 89
imp 11654 2727
imp 30970 89
+ 11441 2730
= 30972 19710
imp 30973 89
all 30974
imp 30975 89
imp 30976 89
all 30977
imp 30978 89
+ 11450 2730
= 30980 2742
imp 30981 89
all 30982
imp 30983 89
imp 30984 89
all 30985
imp 30986 89
imp 30987 89
imp 30979 30988
imp 30989 89
imp 30990 89
imp 30971 30991
imp 30992 89
imp 30969 30993
imp 30954 30994
imp 21490 30995
imp 30939 30996
imp 30924 30997
= 1423 6442
imp 30999 89
all 31000
imp 31001 89
* 1422 1560
s 31003
= 918 31004
imp 31005 89
all 31006
imp 31007 89
* 1 31004
+ 31009 517
= 796 31010
imp 31011 89
all 31012
imp 31013 89
imp 31014 89
imp 31008 31015
imp 31016 89
= 795 21500
imp 31018 89
all 31019
imp 31020 89
+ 21505 369
= 1125 31022
imp 31023 89
all 31024
imp 31025 89
imp 31026 89
imp 31021 31027
imp 31028 89
* 1918 1560
s 31030
= 174 31031
imp 31032 89
all 31033
imp 31034 89
* 1 31031
+ 31036 17
= 796 31037
imp 31038 89
all 31039
imp 31040 89
imp 31041 89
imp 31035 31042
imp 31043 89
* 1918 1113
s 31045
= 7 31046
imp 31047 89
all 31048
imp 31049 89
* 1 31046
+ 31051 5
= 1125 31052
imp 31053 89
all 31054
imp 31055 89
imp 31056 89
imp 31050 31057
imp 31058 89
imp 11727 89
imp 1012 31060
imp 31061 89
imp 31059 31062
imp 31044 31063
imp 31029 31064
imp 31017 31065
imp 31002 31066
all 31067
= 1405 6647
imp 31069 89
all 31070
imp 31071 89
* 919 796
s 31073
= 1423 31074
imp 31075 89
all 31076
imp 31077 89
* 1 31074
+ 31079 524
= 1394 31080
imp 31081 89
all 31082
imp 31083 89
imp 31084 89
imp 31078 31085
imp 31086 89
= 670 22032
imp 31088 89
all 31089
imp 31090 89
+ 22037 117
= 1560 31092
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
imp 31091 31097
imp 31098 89
* 24059 796
s 31100
= 174 31101
imp 31102 89
all 31103
imp 31104 89
* 1 31101
+ 31106 17
= 1394 31107
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
imp 31105 31112
imp 31113 89
* 24059 1125
s 31115
= 7 31116
imp 31117 89
all 31118
imp 31119 89
* 1 31116
+ 31121 5
= 1560 31122
imp 31123 89
all 31124
imp 31125 89
imp 31126 89
imp 31120 31127
imp 31128 89
+ 11535 876
+ 31130 2984
= 31131 2987
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
all 31136
imp 31137 89
+ 695 890
+ 31139 2984
= 31140 2996
imp 31141 89
all 31142
imp 31143 89
imp 31144 89
all 31145
imp 31146 89
imp 31147 89
imp 31138 31148
imp 31149 89
imp 31150 89
imp 2982 31151
imp 31152 89
imp 31129 31153
imp 31114 31154
imp 31099 31155
imp 31087 31156
imp 31072 31157
all 31158
all 31159
= 5431 8087
imp 31161 89
all 31162
imp 31163 89
* 1406 1394
s 31165
= 567 31166
imp 31167 89
all 31168
imp 31169 89
* 1 31166
+ 31171 132
= 862 31172
imp 31173 89
all 31174
imp 31175 89
imp 31176 89
imp 31170 31177
imp 31178 89
= 670 22067
imp 31180 89
all 31181
imp 31182 89
+ 22072 117
= 796 31184
imp 31185 89
all 31186
imp 31187 89
imp 31188 89
imp 31183 31189
imp 31190 89
* 1496 1394
s 31192
= 174 31193
imp 31194 89
all 31195
imp 31196 89
* 1 31193
+ 31198 17
= 862 31199
imp 31200 89
all 31201
imp 31202 89
imp 31203 89
imp 31197 31204
imp 31205 89
* 1496 1560
s 31207
= 7 31208
imp 31209 89
all 31210
imp 31211 89
* 1 31208
+ 31213 5
= 796 31214
imp 31215 89
all 31216
imp 31217 89
imp 31218 89
imp 31212 31219
imp 31220 89
imp 31221 3157
imp 31206 31222
imp 31191 31223
imp 31179 31224
imp 31164 31225
all 31226
all 31227
all 31228
s 2983
= 795 31230
imp 31231 89
all 31232
imp 31233 89
* 568 862
s 31235
= 567 31236
imp 31237 89
all 31238
imp 31239 89
* 1 31236
+ 31241 132
= 878 31242
imp 31243 89
all 31244
imp 31245 89
imp 31246 89
imp 31240 31247
imp 31248 89
* 568 796
s 31250
= 670 31251
imp 31252 89
all 31253
imp 31254 89
* 1 31251
+ 31256 117
= 1394 31257
imp 31258 89
all 31259
imp 31260 89
imp 31261 89
imp 31255 31262
imp 31263 89
* 831 862
s 31265
= 174 31266
imp 31267 89
all 31268
imp 31269 89
* 1 31266
+ 31271 17
= 878 31272
imp 31273 89
all 31274
imp 31275 89
imp 31276 89
imp 31270 31277
imp 31278 89
* 831 796
s 31280
= 7 31281
imp 31282 89
all 31283
imp 31284 89
* 1 31281
+ 31286 5
= 1394 31287
imp 31288 89
all 31289
imp 31290 89
imp 31291 89
imp 31285 31292
imp 31293 89
imp 31294 4303
imp 31279 31295
imp 31264 31296
imp 31249 31297
imp 31234 31298
all 31299
all 31300
all 31301
all 31302
spec 31303 132 2936
spec 31229 117 31304
spec 31160 17 31305
spec 31068 5 31306
spec 30998 1 31307
+ 1394 1
= 31309 1485
imp 31310 89
all 31311
imp 31312 89
+ 862 1
= 31314 5
imp 31315 89
all 31316
imp 31317 89
imp 31318 21904
imp 7337 31319
spec 21913 796 21914
spec 31320 5971 31321
mp 1398 31322 2936
spec 107 796 2936
mp 31313 31323 31324
mp 1489 31308 31325
mp 30842 31326 2936
mp 30854 31327 2936
mp 30869 31328 2936
mp 30881 31329 2936
intro 31330
intro 31331
intro 31332
intro 31333
intro 31334
gen 31335
gen 31336
gen 31337
gen 31338
gen 31339
mp 30891 2936 31340
mp 30906 2936 2936
mp 30444 31342 2936
intro 31343
mp 30908 31341 31344
intro 31345
mp 30911 30920 31346
intro 31347
mp 30914 30919 31348
intro 31349
mp 30917 30918 31350
intro 31351
mp 30800 30801 31352
intro 31353
mp 30685 30686 31354
intro 31355
mp 30588 30589 31356
intro 31357
mp 9284 2936 31358
= 1423 1498
imp 31360 89
all 31361
imp 31362 89
+ 1503 524
= 132 31364
imp 31365 89
all 31366
imp 31367 89
imp 31368 89
imp 31363 31369
imp 31370 89
* 1496 369
s 31372
= 1405 31373
imp 31374 89
all 31375
imp 31376 89
* 1 31373
+ 31378 695
= 517 31379
imp 31380 89
all 31381
imp 31382 89
imp 31383 89
imp 31377 31384
imp 31385 89
= 6036 2863
imp 31387 89
all 31388
imp 31389 89
* 2863 132
s 31391
= 174 31392
imp 31393 89
all 31394
imp 31395 89
* 1 31392
+ 31397 17
= 369 31398
imp 31399 89
all 31400
imp 31401 89
imp 31402 89
imp 31396 31403
imp 31404 89
* 9517 517
s 31406
= 5431 31407
imp 31408 89
all 31409
imp 31410 89
* 1 31407
+ 31412 728
= 524 31413
imp 31414 89
all 31415
imp 31416 89
imp 31417 89
imp 31411 31418
imp 31419 89
* 9517 132
s 31421
= 7 31422
imp 31423 89
all 31424
imp 31425 89
* 1 31422
+ 31427 5
= 369 31428
imp 31429 89
all 31430
imp 31431 89
imp 31432 89
imp 31426 31433
imp 31434 89
imp 19457 4342
imp 31436 89
+ 11463 9737
= 31438 19464
imp 31439 89
all 31440
imp 31441 89
imp 31442 89
all 31443
imp 31444 89
+ 11472 9737
= 31446 16912
imp 31447 89
all 31448
imp 31449 89
imp 31450 89
all 31451
imp 31452 89
imp 31453 89
imp 31445 31454
imp 31455 89
imp 31456 89
imp 31437 31457
imp 31458 89
imp 31435 31459
imp 31420 31460
imp 31405 31461
imp 30773 31462
imp 31390 31463
= 6236 3851
imp 31465 89
all 31466
imp 31467 89
* 3851 369
s 31469
= 670 31470
imp 31471 89
all 31472
imp 31473 89
* 1 31470
+ 31475 117
= 517 31476
imp 31477 89
all 31478
imp 31479 89
imp 31480 89
imp 31474 31481
imp 31482 89
* 9649 524
s 31484
= 174 31485
imp 31486 89
all 31487
imp 31488 89
* 1 31485
+ 31490 17
= 695 31491
imp 31492 89
all 31493
imp 31494 89
imp 31495 89
imp 31489 31496
imp 31497 89
* 9649 369
s 31499
= 7 31500
imp 31501 89
all 31502
imp 31503 89
* 1 31500
+ 31505 5
= 517 31506
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
imp 31504 31511
imp 31512 89
imp 31513 1831
imp 31498 31514
imp 31483 31515
imp 30655 31516
imp 31468 31517
all 31518
= 6441 1907
imp 31520 89
all 31521
imp 31522 89
* 1907 695
s 31524
= 795 31525
imp 31526 89
all 31527
imp 31528 89
* 1 31525
+ 31530 369
= 728 31531
imp 31532 89
all 31533
imp 31534 89
imp 31535 89
imp 31529 31536
imp 31537 89
* 1907 517
s 31539
= 670 31540
imp 31541 89
all 31542
imp 31543 89
* 1 31540
+ 31545 117
= 524 31546
imp 31547 89
all 31548
imp 31549 89
imp 31550 89
imp 31544 31551
imp 31552 89
* 19129 695
s 31554
= 174 31555
imp 31556 89
all 31557
imp 31558 89
* 1 31555
+ 31560 17
= 728 31561
imp 31562 89
all 31563
imp 31564 89
imp 31565 89
imp 31559 31566
imp 31567 89
* 19129 517
s 31569
= 7 31570
imp 31571 89
all 31572
imp 31573 89
* 1 31570
+ 31575 5
= 524 31576
imp 31577 89
all 31578
imp 31579 89
imp 31580 89
imp 31574 31581
imp 31582 89
+ 11560 1576
= 31584 1579
imp 31585 89
all 31586
imp 31587 89
imp 31588 89
all 31589
imp 31590 89
+ 11569 1576
= 31592 1588
imp 31593 89
all 31594
imp 31595 89
imp 31596 89
all 31597
imp 31598 89
imp 31599 89
imp 31591 31600
imp 31601 89
imp 31602 89
imp 1575 31603
imp 31604 89
imp 31583 31605
imp 31568 31606
imp 31553 31607
imp 31538 31608
imp 31523 31609
all 31610
all 31611
= 7845 5971
imp 31613 89
all 31614
imp 31615 89
* 5971 728
s 31617
= 567 31618
imp 31619 89
all 31620
imp 31621 89
* 1 31618
+ 31623 132
= 1113 31624
imp 31625 89
all 31626
imp 31627 89
imp 31628 89
imp 31622 31629
imp 31630 89
* 5971 524
s 31632
= 670 31633
imp 31634 89
all 31635
imp 31636 89
* 1 31633
+ 31638 117
= 695 31639
imp 31640 89
all 31641
imp 31642 89
imp 31643 89
imp 31637 31644
imp 31645 89
* 19253 728
s 31647
= 174 31648
imp 31649 89
all 31650
imp 31651 89
* 1 31648
+ 31653 17
= 1113 31654
imp 31655 89
all 31656
imp 31657 89
imp 31658 89
imp 31652 31659
imp 31660 89
* 19253 524
s 31662
= 7 31663
imp 31664 89
all 31665
imp 31666 89
* 1 31663
+ 31668 5
= 695 31669
imp 31670 89
all 31671
imp 31672 89
imp 31673 89
imp 31667 31674
imp 31675 89
imp 31676 18659
imp 31661 31677
imp 31646 31678
imp 31631 31679
imp 31616 31680
all 31681
all 31682
all 31683
imp 1489 30885
all 31685
all 31686
all 31687
all 31688
spec 31689 695 2936
spec 31684 5 31690
spec 31612 1 31691
spec 31519 524 31692
spec 31464 517 31693
spec 97 919 2936
mp 22065 31694 31695
mp 30906 31696 2936
mp 30444 31697 2936
mp 31386 31698 2936
mp 31371 31699 2936
mp 30360 31359 31700
intro 31701
mp 30363 30513 31702
intro 31703
mp 30511 30512 31704
intro 31705
mp 30485 2936 31706
intro 31707
gen 31708
mp 30446 30456 31709
intro 31710
dne 31711
mp 30432 2936 31712
intro 31713
gen 31714
mp 30386 30403 31715
intro 31716
dne 31717
intro 31718
mp 1948 2936 2936
intro 31720
intro 31721
mp 1950 2936 31722
intro 31723
dne 31724
mp 1948 31719 31725
intro 31726
mp 1933 2936 2936
intro 31728
intro 31729
mp 1950 2936 31730
intro 31731
dne 31732
mp 1933 31727 31733
intro 31734
mp 1951 2936 2936
intro 31736
intro 31737
mp 1953 2936 31738
intro 31739
dne 31740
mp 1951 31735 31741
intro 31742
mp 1917 2936 2936
intro 31744
intro 31745
mp 1953 2936 31746
intro 31747
dne 31748
mp 1917 31743 31749
intro 31750
mp 1954 2936 2936
intro 31752
intro 31753
mp 1956 2936 31754
intro 31755
dne 31756
mp 1954 31751 31757
intro 31758
mp 794 2936 2936
intro 31760
intro 31761
mp 1956 2936 31762
intro 31763
dne 31764
mp 794 31759 31765
intro 31766
mp 1957 2936 2936
intro 31768
intro 31769
mp 1959 2936 31770
intro 31771
dne 31772
mp 1957 31767 31773
intro 31774
mp 779 2936 2936
intro 31776
intro 31777
mp 1959 2936 31778
intro 31779
dne 31780
mp 779 31775 31781
intro 31782
mp 1960 31783 2936
mp 30369 2936 31784
intro 31785
gen 31786
mp 1962 2936 31787
intro 31788
dne 31789
mp 30340 2936 31790
intro 31791
gen 31792
mp 1965 2936 31793
intro 31794
dne 31795
mp 30315 2936 31796
intro 31797
gen 31798
mp 1968 2936 31799
intro 31800
dne 31801
mp 30314 2936 31802
intro 31803
gen 31804
mp 1971 2936 31805
intro 31806
dne 31807
intro 31808
gen 31809
gen 31810
gen 31811
gen 31812
mp 2074 30306 31813
intro 31814
* 17 0
+ 5 31816
+ 5 70
= 31817 31818
imp 31819 89
all 31820
imp 31821 89
spec 1902 0 2936
* 5 0
+ 1 31824
= 31825 31825
spec 31820 0 2936
refl 31825
law 31828
mp 31826 31827 31829
intro 31830
mp 31822 31823 31831
intro 31832
gen 31833
gen 31834
mp 1906 31815 31835
intro 31836
s 14119
= 1423 31838
imp 31839 89
all 31840
imp 31841 89
* 1 31838
+ 31843 524
= 369 31844
imp 31845 89
all 31846
imp 31847 89
imp 31848 89
imp 31842 31849
imp 31850 89
= 7 31838
imp 31852 89
all 31853
imp 31854 89
+ 31843 5
= 369 31856
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
imp 31855 31861
imp 31862 89
imp 31863 5286
imp 31851 31864
= 174 30802
imp 31866 89
all 31867
imp 31868 89
+ 30807 17
= 517 31870
imp 31871 89
all 31872
imp 31873 89
imp 31874 89
imp 31869 31875
imp 31876 89
= 7 30802
imp 31878 89
all 31879
imp 31880 89
+ 30807 5
= 517 31882
imp 31883 89
all 31884
imp 31885 89
imp 31886 89
imp 31881 31887
imp 31888 89
imp 31889 109
imp 31877 31890
all 31891
spec 23254 0 23275
spec 31892 369 31893
spec 31865 51 31894
mp 1853 31895 2936
mp 779 31896 2936
mp 10662 2936 31897
= 918 20383
imp 31899 89
all 31900
imp 31901 89
+ 20388 517
= 117 31903
imp 31904 89
all 31905
imp 31906 89
imp 31907 89
imp 31902 31908
imp 31909 89
imp 20396 7225
imp 31910 31911
= 174 766
imp 31913 89
all 31914
imp 31915 89
+ 771 17
= 132 31917
imp 31918 89
all 31919
imp 31920 89
imp 31921 89
imp 31916 31922
imp 31923 89
imp 20434 109
imp 31924 31925
all 31926
= 517 467
imp 31928 89
all 31929
imp 31930 89
imp 31931 89
imp 465 31932
imp 31933 89
imp 4159 109
imp 31934 31935
all 31936
all 31937
all 31938
spec 635 5 2936
spec 31939 1 31940
spec 633 0 31941
spec 31927 132 31942
spec 31912 0 31943
mp 1865 31944 2936
mp 794 31945 2936
mp 10663 31898 31946
intro 31947
intro 31948
mp 1865 2936 2936
intro 31950
intro 31951
mp 1867 2936 31952
intro 31953
dne 31954
mp 1865 31949 31955
intro 31956
mp 1853 2936 2936
intro 31958
intro 31959
mp 1867 2936 31960
intro 31961
dne 31962
mp 1853 31957 31963
intro 31964
mp 1868 2936 2936
intro 31966
intro 31967
mp 1870 2936 31968
intro 31969
dne 31970
mp 1868 31965 31971
intro 31972
mp 1841 2936 2936
intro 31974
intro 31975
mp 1870 2936 31976
intro 31977
dne 31978
mp 1841 31973 31979
intro 31980
mp 1871 2936 2936
intro 31982
intro 31983
mp 1873 2936 31984
intro 31985
dne 31986
mp 1871 31981 31987
intro 31988
mp 1873 2936 31762
intro 31990
dne 31991
mp 794 31989 31992
intro 31993
mp 1874 2936 2936
intro 31995
intro 31996
mp 1876 2936 31997
intro 31998
dne 31999
mp 1874 31994 32000
intro 32001
mp 1876 2936 31778
intro 32003
dne 32004
mp 779 32002 32005
intro 32006
mp 1877 32007 2936
mp 10666 2936 32008
intro 32009
gen 32010
mp 1879 2936 32011
intro 32012
dne 32013
mp 10661 2936 32014
intro 32015
gen 32016
mp 1882 2936 32017
intro 32018
dne 32019
mp 9880 2936 32020
intro 32021
gen 32022
mp 1885 2936 32023
intro 32024
dne 32025
mp 9879 2936 32026
intro 32027
gen 32028
mp 1888 2936 32029
intro 32030
dne 32031
intro 32032
gen 32033
gen 32034
gen 32035
mp 1896 31837 32036
intro 32037
imp 271 1317
imp 126 32039
spec 219 5 2936
spec 32040 1 32041
+ 5 132
= 670 32043
imp 32044 89
all 32045
imp 32046 89
imp 32047 126
imp 2090 32048
+ 5 369
= 174 32050
imp 32051 89
all 32052
imp 32053 89
imp 32054 113
imp 2143 32055
all 32056
spec 1787 17 2936
spec 32057 5 32058
spec 32049 1 32059
mp 1251 32060 2936
= 118 1779
imp 32062 89
all 32063
imp 32064 89
imp 640 5496
imp 20664 32066
spec 22735 17 22736
spec 32067 42 32068
mp 745 32069 2936
spec 32063 1 2936
mp 3717 32071 29984
intro 32072
mp 32065 32070 32073
mp 1783 32061 32074
mp 113 32042 32075
= 7 1721
imp 32077 89
all 32078
imp 32079 89
= 174 32043
imp 32081 89
all 32082
imp 32083 89
imp 32084 113
imp 2083 32085
spec 32057 1 32058
spec 32086 5 32087
+ 132 981
= 23992 32089
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
all 32094
imp 32095 89
imp 2090 32096
= 3704 1361
imp 32098 89
all 32099
imp 32100 89
imp 32101 89
all 32102
imp 32103 89
imp 2143 32104
all 32105
spec 1263 17 2936
spec 32106 5 32107
spec 32097 1 32108
mp 1251 32109 2936
mp 1260 32088 32110
= 118 1721
imp 32112 89
all 32113
imp 32114 89
imp 640 191
imp 2246 32116
+ 5 17
spec 5499 17 5500
spec 32117 32118 32119
mp 428 32120 2936
= 18 32118
spec 32113 5 2936
spec 29982 5 29983
mp 32122 32123 32124
intro 32125
mp 32115 32121 32126
mp 32080 32111 32127
mp 209 32076 32128
intro 32129
intro 32130
intro 32131
gen 32132
gen 32133
gen 32134
mp 1794 32038 32135
intro 32136
+ 1779 1
= 32138 17
imp 32139 89
all 32140
imp 32141 89
= 670 1718
imp 32143 89
all 32144
imp 32145 89
+ 1718 1
= 32147 5
imp 32148 89
all 32149
imp 32150 89
imp 32151 5496
imp 32146 32152
spec 22735 42 22736
spec 32153 5 32154
mp 1783 32155 2936
imp 191 32151
imp 2083 32157
+ 17404 1
= 32159 5
imp 32160 89
all 32161
imp 32162 89
imp 191 32163
imp 2143 32164
all 32165
spec 1777 17 2936
spec 32166 1 32167
spec 32158 5 32168
mp 1260 32169 32110
imp 279 428
spec 564 5 2936
spec 32171 1 32172
mp 205 32173 2936
mp 384 32170 32174
mp 32142 32156 32175
mp 22717 22718 32176
intro 32177
dne 32178
intro 32179
intro 32180
gen 32181
gen 32182
gen 32183
mp 1788 32137 32184
intro 32185
= 118 290
imp 32187 89
all 32188
imp 32189 89
imp 5496 126
imp 32190 32191
= 133 17
imp 32193 89
all 32194
imp 32195 89
imp 113 640
imp 32196 32197
all 32198
spec 130 5 2936
spec 32199 6 32200
spec 32192 1 32201
mp 22760 32202 22766
mp 191 32203 2936
= 16427 17
imp 32205 89
all 32206
imp 32207 89
= 164 17
imp 32209 89
all 32210
imp 32211 89
= 16427 140
imp 32213 89
all 32214
imp 32215 89
+ 13048 1
= 32217 138
imp 32218 89
all 32219
imp 32220 89
= 139 5
imp 32222 89
all 32223
imp 32224 89
= 32217 5
imp 32226 89
all 32227
imp 32228 89
imp 32225 32229
imp 32221 32230
= 14577 17
imp 32232 89
all 32233
imp 32234 89
= 14577 5
imp 32236 89
all 32237
imp 32238 89
imp 113 32239
imp 32235 32240
all 32241
spec 130 1721 2936
spec 32242 25 32243
spec 32231 5 32244
= 118 117
imp 32246 89
all 32247
imp 32248 89
= 133 132
imp 32250 89
all 32251
imp 32252 89
= 32217 12565
imp 32254 89
all 32255
imp 32256 89
imp 4121 32257
imp 32253 32258
= 4117 369
imp 32260 89
all 32261
imp 32262 89
+ 4546 1
= 32264 480
imp 32265 89
all 32266
imp 32267 89
imp 113 32268
imp 32263 32269
all 32270
= 4193 117
imp 32272 89
all 32273
imp 32274 89
+ 28979 1
= 32276 140
imp 32277 89
all 32278
imp 32279 89
imp 113 32280
imp 32275 32281
all 32282
all 32283
spec 149 17 2936
spec 32284 17 32285
spec 32271 117 32286
spec 32259 1 32287
spec 97 17 2936
mp 32249 32288 32289
= 1243 5
imp 32291 89
all 32292
imp 32293 89
= 981 5
imp 32295 89
all 32296
imp 32297 89
imp 197 4121
imp 32298 32299
spec 1681 117 2936
spec 32300 1 32301
+ 138 981
= 1730 32303
imp 32304 89
all 32305
imp 32306 89
imp 32307 89
all 32308
imp 32309 89
imp 32310 32294
imp 32294 32310
imp 32312 89
imp 32311 32313
+ 4546 1360
= 2127 32315
imp 32316 89
all 32317
imp 32318 89
imp 32319 89
all 32320
imp 32321 89
imp 32322 32298
imp 32298 32322
imp 32324 89
imp 32323 32325
imp 32326 89
+ 117 1463
+ 1752 1081
= 32328 32329
imp 32330 89
all 32331
imp 32332 89
imp 32333 89
all 32334
imp 32335 89
= 1360 5
imp 32337 89
all 32338
imp 32339 89
imp 32336 32340
imp 32340 32336
imp 32342 89
imp 32341 32343
imp 32344 89
all 32345
spec 1767 117 2936
spec 32346 17 32347
spec 32327 1 32348
mp 32311 2936 2936
intro 32350
intro 32351
mp 32314 32349 32352
intro 32353
dne 32354
= 2127 1370
imp 32356 89
all 32357
imp 32358 89
imp 32359 89
all 32360
imp 32361 89
= 1 140
refl 25
law 32364
subst 32363 25 5 2936 32365
subst 32362 5 25 32366 2936
mp 32310 32355 32367
mp 32294 32302 32368
mp 197 32369 2936
mp 640 32290 32370
mp 32216 32245 32371
= 140 1
imp 32373 32225
spec 115 25 2936
spec 32374 5 32375
mp 110 32376 2936
mp 32212 32372 32377
intro 32378
spec 21559 5 21560
mp 5492 32380 2936
+ 17 0
+ 117 0
= 32383 1
= 32383 118
refl 32382
law 32386
subst 32385 0 1 5457 32387
subst 32384 25 5 2936 32388
= 1 32383
add0 17
law 32391
subst 32390 32382 17 32392 32387
subst 18815 32382 5 32389 32393
mp 37 32381 32394
intro 32395
mp 197 32379 32396
mp 32208 2936 32397
intro 32398
gen 32399
mp 112 32204 32400
intro 32401
dne 32402
intro 32403
intro 32404
gen 32405
gen 32406
gen 32407
mp 1778 32186 32408
intro 32409
+ 0 1243
= 1252 32411
imp 32412 89
all 32413
imp 32414 89
imp 32415 89
all 32416
imp 32417 89
+ 0 981
= 23992 32419
imp 32420 89
all 32421
imp 32422 89
imp 32423 89
all 32424
imp 32425 89
imp 32426 32294
spec 1716 17 2936
spec 32427 1 32428
+ 1752 1241
+ 32383 1243
= 32430 32431
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
all 32436
imp 32437 89
+ 1721 1719
+ 32382 981
= 32439 32440
imp 32441 89
all 32442
imp 32443 89
imp 32444 89
all 32445
imp 32446 89
= 2075 32419
imp 32448 89
all 32449
imp 32450 89
imp 32451 89
all 32452
imp 32453 89
imp 32447 32454
+ 1718 1358
+ 1721 1360
= 32456 32457
imp 32458 89
all 32459
imp 32460 89
imp 32461 89
all 32462
imp 32463 89
= 29086 1361
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
all 32469
imp 32470 89
imp 32464 32471
all 32472
imp 29042 29033
all 32474
all 32475
spec 1742 17 2936
spec 32476 1 32477
spec 32473 0 32478
spec 32455 5 32479
+ 14988 1719
= 32481 2076
imp 32482 89
all 32483
imp 32484 89
imp 32485 89
all 32486
imp 32487 89
= 1 32382
add0 5
law 32490
refl 4656
law 32492
subst 32489 4656 5 32491 32493
refl 8
law 32495
spec 32097 8 32108
mp 1760 32497 2936
subst 32096 8 8 32496 32498
subst 32488 5 4656 32494 32499
mp 32438 32480 32500
mp 32418 32429 32501
intro 32502
mp 1761 2936 32503
= 32430 1253
imp 32505 89
all 32506
imp 32507 89
imp 32508 89
all 32509
imp 32510 89
+ 14988 981
= 23992 32512
imp 32513 89
all 32514
imp 32515 89
imp 32516 89
all 32517
imp 32518 89
imp 32488 32519
spec 32106 8 32107
spec 32520 5 32521
+ 132 0
+ 32523 981
= 23992 32524
imp 32525 89
all 32526
imp 32527 89
imp 32528 89
all 32529
imp 32530 89
imp 32454 32447
imp 32471 32464
all 32533
all 29043
all 32535
spec 1747 17 2936
spec 32536 1 32537
spec 32534 0 32538
spec 32532 5 32539
imp 32294 32426
spec 1750 17 2936
spec 32541 1 32542
mp 1696 32543 2936
mp 32418 32540 32544
subst 32531 8 8 32496 32545
subst 32488 4656 5 32491 32546
mp 32511 32522 32547
intro 32548
mp 1762 32504 32549
intro 32550
gen 32551
gen 32552
gen 32553
mp 1768 32410 32554
intro 32555
= 1242 32411
imp 32557 89
all 32558
imp 32559 89
imp 32560 89
all 32561
imp 32562 89
* 117 0
+ 17 32564
= 32565 1707
imp 32566 89
all 32567
imp 32568 89
spec 32561 0 2936
+ 0 70
= 31817 32571
spec 32567 1 2936
= 32565 1
= 153 1
+ 0 153
= 1 32576
= 32576 1
+ 0 29481
spec 3 29481 2936
= 32576 2
refl 32571
law 32582
subst 32581 70 29481 29524 32583
subst 32578 32579 29481 32580 32584
subst 32577 32571 29481 32585 32583
subst 32575 29481 32571 32586 29524
= 1 153
refl 70
law 32589
subst 32588 70 5 2936 32590
subst 1317 70 32571 32587 32591
= 32565 25
mul0 17
law 32594
refl 31817
law 32596
subst 32593 31816 0 32595 32597
subst 32574 4656 5 32491 32598
subst 32574 5 32571 32592 32599
mp 32572 32573 32600
intro 32601
mp 32569 32570 32602
intro 32603
mp 32563 2936 32604
intro 32605
gen 32606
mp 1677 2936 32607
intro 32608
dne 32609
intro 32610
gen 32611
gen 32612
mp 1751 32556 32613
intro 32614
+ 12428 1358
+ 14948 1360
= 32616 32617
imp 32618 89
all 32619
imp 32620 89
imp 32621 89
all 32622
imp 32623 89
+ 14266 1463
+ 13048 1081
= 32625 32626
imp 32627 89
all 32628
imp 32629 89
imp 32630 89
all 32631
imp 32632 89
= 29236 32617
imp 32634 89
all 32635
imp 32636 89
spec 32631 5 2936
spec 32635 1 2936
= 29236 1
+ 17 1730
+ 117 29082
= 32642 1
+ 17 1731
+ 117 29086
= 32645 1
= 1 29120
= 29120 1
subst 32648 29092 29089 29119 29124
subst 32647 1722 29089 32649 29123
= 32645 118
refl 32644
law 32652
subst 32651 1731 29096 29162 32653
subst 32646 29097 29089 29107 32654
subst 32646 29089 1722 32650 32655
= 32642 118
refl 32641
law 32658
subst 32657 1730 1731 2936 32659
subst 32643 32644 1722 32656 32660
= 1 32642
subst 32657 1730 29176 29210 32659
subst 32643 29217 29174 29222 32663
subst 32662 32641 29174 32664 32659
subst 32640 29214 29174 29235 29240
subst 32640 29174 32641 32665 32666
subst 32640 32641 1722 32661 32667
mp 1723 32639 32668
intro 32669
mp 32637 32638 32670
intro 32671
mp 32633 2936 32672
intro 32673
gen 32674
mp 1734 2936 32675
intro 32676
dne 32677
mp 32624 2936 32678
intro 32679
gen 32680
mp 1737 2936 32681
intro 32682
dne 32683
intro 32684
gen 32685
gen 32686
gen 32687
gen 32688
mp 1748 32615 32689
intro 32690
= 29082 2128
imp 32692 89
all 32693
imp 32694 89
spec 28976 5 2936
spec 32693 1 2936
= 32641 32644
+ 1 29082
+ 1 29086
= 32699 32700
= 29082 29086
imp 32701 32702
+ 1 29896
= 32704 13
= 29896 5
imp 32705 32706
all 32707
spec 46 1730 2936
spec 32708 1731 32709
spec 32703 17 32710
= 1 32645
subst 32712 32644 29089 32655 32653
subst 32648 29089 32644 32713 32649
subst 32640 1722 32644 32714 2936
= 1 29236
subst 32716 1720 29174 32666 29239
subst 32643 29174 1720 32717 32664
subst 32643 1720 32644 32715 32718
mp 32698 32711 32719
mp 1732 32697 32720
intro 32721
mp 32695 32696 32722
intro 32723
mp 28978 2936 32724
intro 32725
gen 32726
mp 1725 2936 32727
intro 32728
dne 32729
mp 2135 2936 32730
intro 32731
gen 32732
mp 1728 2936 32733
intro 32734
dne 32735
intro 32736
gen 32737
gen 32738
gen 32739
gen 32740
mp 1743 32691 32741
intro 32742
= 1243 117
imp 32744 89
all 32745
imp 32746 89
+ 117 151
= 1243 32748
imp 32749 89
all 32750
imp 32751 89
= 1243 151
imp 32753 89
all 32754
imp 32755 89
= 981 12565
imp 32757 89
all 32758
imp 32759 89
= 981 132
imp 32761 89
all 32762
imp 32763 89
imp 32760 32764
imp 32298 32765
= 1360 18
imp 32767 89
all 32768
imp 32769 89
= 1360 17
imp 32771 89
all 32772
imp 32773 89
imp 32770 32774
imp 32340 32775
all 32776
spec 1705 117 2936
spec 32777 17 32778
spec 32766 153 32779
= 153 153
spec 32754 5 2936
refl 153
law 32783
mp 32781 32782 32784
intro 32785
mp 32756 32780 32786
= 245 1342
spec 32750 1 2936
= 1241 1
= 1 32748
refl 1342
law 32792
subst 32791 1342 1707 2936 32793
+ 0 1241
= 1 32795
= 32795 1
+ 0 13996
spec 3 13996 2936
= 32795 2
spec 26318 1 26319
refl 1707
law 32802
subst 32800 245 13996 32801 32803
subst 32797 32798 13996 32799 32804
subst 32796 1707 13996 32805 32803
subst 32790 13996 1707 32806 32801
subst 32790 1707 1342 32794 32807
mp 32788 32789 32808
intro 32809
mp 32752 32787 32810
mp 32747 2936 32811
intro 32812
gen 32813
mp 1710 2936 32814
intro 32815
dne 32816
mp 249 2936 32817
intro 32818
gen 32819
mp 1713 2936 32820
intro 32821
dne 32822
intro 32823
gen 32824
gen 32825
mp 1717 32743 32826
intro 32827
= 245 32118
imp 32829 89
all 32830
imp 32831 89
= 1243 17
imp 32833 89
all 32834
imp 32835 89
= 1243 18
imp 32837 89
all 32838
imp 32839 89
imp 32840 32294
imp 32836 32841
= 981 17
imp 32843 89
all 32844
imp 32845 89
= 981 18
imp 32847 89
all 32848
imp 32849 89
imp 32850 32298
imp 32846 32851
all 32852
spec 1700 17 2936
spec 32853 1 32854
spec 32842 5 32855
mp 1696 32856 2936
spec 3717 1 3718
subst 32294 8 13 32858 2936
mp 32832 32857 32859
intro 32860
intro 32861
gen 32862
gen 32863
gen 32864
mp 1706 32828 32865
intro 32866
= 1243 1752
imp 32868 89
all 32869
= 981 117
imp 32871 89
all 32872
imp 32873 89
+ 14988 1
= 32875 132
imp 32876 89
all 32877
imp 32878 89
spec 92 132 2936
subst 32340 0 17 20470 32880
intro 32881
spec 1687 17 2936
= 16427 9403
imp 32884 89
all 32885
imp 32886 89
+ 0 5
= 12566 32888
imp 32889 89
all 32890
imp 32891 89
imp 32892 20409
= 12533 18
imp 32894 89
all 32895
imp 32896 89
= 4117 17
imp 32898 89
all 32899
imp 32900 89
imp 32897 32901
all 32902
spec 171 17 2936
spec 32903 0 32904
spec 32893 117 32905
= 32875 9403
imp 32907 89
all 32908
imp 32909 89
= 16427 14988
imp 32911 89
all 32912
imp 32913 89
= 32217 13262
imp 32915 89
all 32916
imp 32917 89
+ 13262 1
= 32919 5
imp 32920 89
all 32921
imp 32922 89
imp 32923 32229
imp 32918 32924
+ 0 117
spec 32242 1752 32243
spec 32925 32926 32927
= 1721 1752
= 14948 1
imp 32930 32229
spec 115 1721 2936
spec 32931 1752 32932
= 1 14988
refl 1752
law 32935
subst 32934 1752 1721 14993 32936
mp 32929 32933 32937
mp 32914 32928 32938
= 133 9403
imp 32940 89
all 32941
imp 32942 89
= 32919 369
imp 32944 89
all 32945
imp 32946 89
imp 4121 32923
imp 32947 32948
+ 13264 1
= 32950 17
imp 32951 89
all 32952
imp 32953 89
= 32950 5
imp 32955 89
all 32956
imp 32957 89
imp 113 32958
imp 32954 32959
all 32960
spec 130 1752 2936
spec 32961 117 32962
spec 32949 32926 32963
mp 32879 32964 2936
= 117 32926
imp 18717 4121
spec 115 117 2936
spec 32967 32926 32968
= 1 9403
spec 3 117 2936
refl 32926
law 32972
subst 32970 32926 117 32971 32973
mp 32966 32969 32974
mp 32943 32965 32975
mp 32910 32939 32976
mp 32887 32906 32977
mp 20376 32883 32978
mp 1201 32882 32979
intro 32980
+ 1719 1
= 32982 132
imp 32983 89
all 32984
imp 32985 89
= 32875 1719
imp 32987 89
all 32988
imp 32989 89
= 32919 29072
imp 32991 89
all 32992
imp 32993 89
+ 29072 1
= 32995 5
imp 32996 89
all 32997
imp 32998 89
imp 32999 32923
imp 32994 33000
spec 32961 1243 32962
spec 33001 117 33002
= 1752 1243
= 14988 1
imp 33005 32923
spec 115 1752 2936
spec 33006 1243 33007
= 1 1719
refl 1243
law 33010
subst 33009 1243 1752 2936 33011
mp 33004 33008 33012
mp 32990 33003 33013
+ 29340 1
= 33015 132
imp 33016 89
all 33017
imp 33018 89
= 32982 29340
imp 33020 89
all 33021
imp 33022 89
= 32995 24554
imp 33024 89
all 33025
imp 33026 89
+ 24554 1
= 33028 5
imp 33029 89
all 33030
imp 33031 89
imp 33032 32999
imp 33027 33033
+ 29895 1
= 33035 17
imp 33036 89
all 33037
imp 33038 89
= 33035 5
imp 33040 89
all 33041
imp 33042 89
imp 113 33043
imp 33039 33044
all 33045
spec 130 1243 2936
spec 33046 1241 33047
spec 33034 117 33048
= 4193 517
imp 33050 89
all 33051
imp 33052 89
= 32995 1358
imp 33054 89
all 33055
imp 33056 89
imp 113 33057
imp 33053 33058
= 5251 524
imp 33060 89
all 33061
imp 33062 89
= 3559 1463
imp 33064 89
all 33065
imp 33066 89
imp 113 33067
imp 33063 33068
all 33069
= 5266 117
imp 33071 89
all 33072
imp 33073 89
+ 29900 1
= 33075 153
imp 33076 89
all 33077
imp 33078 89
imp 113 33079
imp 33074 33080
all 33081
all 33082
spec 162 132 2936
spec 33083 132 33084
spec 33070 1 33085
spec 33059 5 33086
spec 97 132 2936
mp 32263 33087 33088
imp 279 271
spec 211 5 2936
spec 33090 1 33091
mp 205 33092 2936
mp 209 33089 33093
mp 33023 33049 33094
= 1241 117
= 29340 1
imp 33097 33032
spec 115 1241 2936
spec 33098 117 33099
mp 33096 33100 2936
mp 33019 33095 33101
mp 32986 33014 33102
mp 32879 32981 33103
mp 32874 2936 33104
intro 33105
= 1360 132
imp 33107 89
all 33108
imp 33109 89
spec 33108 1 2936
= 32089 14988
= 29125 12619
= 1358 132
imp 33113 33114
+ 1 3554
= 33116 13
= 3554 5
imp 33117 33118
all 33119
spec 46 981 2936
spec 33120 117 33121
spec 33115 132 33122
= 2127 1
+ 29340 981
+ 24554 1358
= 33126 1
* 369 25
* 517 140
= 33129 1
= 33129 1360
refl 33128
law 33132
subst 33131 25 5 2936 33133
subst 33130 1719 14988 2936 33134
= 1 33129
* 517 118
+ 24554 1360
= 33137 33138
* 524 8
+ 1463 1081
= 33140 33141
all 33142
spec 74 369 2936
spec 33143 17 33144
spec 33139 1 33145
subst 33136 33128 33125 33146 33133
subst 33127 33128 14988 33135 33147
= 2127 29125
= 1 24554
refl 29340
law 33151
subst 33150 29340 132 2936 33152
refl 32089
law 33154
subst 33149 132 29340 33153 33155
subst 33124 33125 14988 33148 33156
mp 33112 33123 33157
mp 32871 33111 33158
intro 33159
mp 33110 2936 33160
intro 33161
gen 33162
mp 112 2936 33163
intro 33164
dne 33165
mp 32874 2936 33166
intro 33167
mp 205 33106 33168
intro 33169
dne 33170
mp 32874 2936 33171
intro 33172
gen 33173
mp 32870 2936 33174
intro 33175
dne 33176
mp 32836 2936 33177
intro 33178
gen 33179
mp 248 2936 33180
intro 33181
dne 33182
intro 33183
intro 33184
gen 33185
gen 33186
gen 33187
mp 1701 32867 33188
intro 33189
spec 219 1 2936
spec 218 0 33191
mp 1686 33192 2936
mp 102 33193 5405
intro 33194
gen 33195
mp 1688 33190 33196
intro 33197
+ 153 1
= 33199 17
imp 33200 89
all 33201
imp 33202 89
= 118 153
imp 33204 89
all 33205
imp 33206 89
= 133 151
imp 33208 89
all 33209
imp 33210 89
= 152 5
imp 33212 89
all 33213
imp 33214 89
imp 33215 640
imp 33211 33216
imp 113 4121
imp 32901 33218
all 33219
spec 130 17 2936
spec 33220 70 33221
spec 33217 5 33222
= 133 1241
imp 33224 89
all 33225
imp 33226 89
imp 225 33227
spec 266 17 2936
spec 33228 1 33229
mp 196 2936 5470
intro 33231
mp 3375 5406 33232
mp 225 33230 33233
mp 33207 33223 33234
imp 32575 33215
spec 115 70 2936
spec 33236 5 33237
mp 1675 33238 2936
mp 33203 33235 33239
intro 33240
= 153 245
subst 33242 1 0 2936 32590
subst 32575 31816 0 32595 33243
subst 1317 70 0 33244 32591
mp 1221 2936 33245
intro 33246
mp 197 33241 33247
mp 122 2936 33248
intro 33249
gen 33250
mp 1677 2936 33251
intro 33252
dne 33253
intro 33254
intro 33255
gen 33256
gen 33257
mp 1682 33198 33258
intro 33259
imp 1972 89
all 33261
imp 33262 89
imp 33263 89
all 33264
imp 33265 89
imp 1671 33266
all 33267
imp 1889 89
all 33269
imp 33270 89
imp 33271 89
all 33272
imp 33273 89
ind 1671
+ 117 5119
= 11415 33276
imp 33277 89
all 33278
imp 33279 89
imp 33280 89
all 33281
imp 33282 89
= 11423 16912
imp 33284 89
all 33285
imp 33286 89
imp 33287 89
all 33288
imp 33289 89
imp 33290 89
imp 33283 33291
imp 33292 89
imp 33293 89
imp 4344 33294
imp 33295 89
imp 861 33296
imp 846 33297
imp 830 33298
imp 815 33299
imp 1112 33300
all 33301
all 33302
all 33303
all 33304
all 33305
imp 779 1866
imp 33307 89
imp 33308 89
imp 33306 33309
imp 33310 89
imp 33311 89
imp 794 33312
imp 33313 89
imp 33314 89
imp 779 33315
imp 33316 89
imp 33317 89
all 33318
imp 33319 89
imp 33320 89
all 33321
imp 33322 89
imp 33323 89
all 33324
imp 33325 89
imp 33326 89
all 33327
imp 33328 89
imp 33329 89
all 33330
imp 33331 89
spec 33272 51 2936
spec 33330 0 2936
spec 1185 1 2936
mp 1185 33334 33335
intro 33336
mp 33332 33333 33337
intro 33338
mp 33274 33275 33339
= 918 24061
imp 33341 89
all 33342
imp 33343 89
+ 24066 517
= 132 33345
imp 33346 89
all 33347
imp 33348 89
imp 33349 89
imp 33344 33350
imp 33351 89
imp 33352 24090
imp 33353 89
imp 33354 89
imp 24058 33355
imp 33356 89
imp 33357 89
imp 794 33358
imp 33359 89
imp 33360 89
imp 779 33361
imp 33362 89
imp 33363 89
all 33364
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
imp 33378 89
all 33379
imp 33380 89
imp 1550 89
all 33382
imp 33383 89
imp 33384 89
all 33385
imp 33386 89
imp 1484 89
imp 980 33388
imp 33389 89
imp 33390 89
all 33391
imp 33392 89
imp 33393 89
all 33394
+ 11560 2606
= 33396 2631
imp 33397 89
all 33398
imp 33399 89
imp 33400 89
all 33401
imp 33402 89
+ 11569 2606
= 33404 2639
imp 33405 89
all 33406
imp 33407 89
imp 33408 89
all 33409
imp 33410 89
imp 33411 89
imp 33403 33412
imp 33413 89
imp 33414 89
imp 2602 33415
imp 33416 89
imp 33417 89
all 33418
imp 33419 89
imp 33420 89
all 33421
imp 33422 89
imp 20422 33423
imp 24261 89
imp 1080 33425
imp 33426 89
imp 33427 89
all 33428
imp 33429 89
imp 33430 89
all 33431
imp 33432 89
imp 3399 33433
all 33434
spec 1392 117 2936
spec 33435 5 33436
spec 33424 1 33437
mp 364 33438 2936
= 918 9519
imp 33440 89
all 33441
imp 33442 89
+ 9524 517
= 132 33444
imp 33445 89
all 33446
imp 33447 89
imp 33448 89
imp 33443 33449
imp 33450 89
imp 33451 9548
imp 33452 89
imp 33453 89
imp 18876 33454
imp 33455 89
imp 33456 89
imp 794 33457
imp 33458 89
imp 33459 89
imp 779 33460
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
imp 33471 89
all 33472
imp 33473 89
imp 33474 89
all 33475
imp 33476 89
imp 33477 89
all 33478
imp 33479 89
imp 18961 89
all 33481
imp 33482 89
imp 33483 89
all 33484
imp 33485 89
= 1423 9519
imp 33487 89
all 33488
imp 33489 89
+ 9524 524
= 132 33491
imp 33492 89
all 33493
imp 33494 89
imp 33495 89
imp 33490 33496
imp 33497 89
imp 33498 9548
imp 33499 89
imp 33500 89
imp 18876 33501
imp 33502 89
imp 33503 89
imp 794 33504
imp 33505 89
imp 33506 89
imp 779 33507
imp 33508 89
imp 33509 89
all 33510
imp 33511 89
imp 33512 89
all 33513
imp 33514 89
imp 33515 89
all 33516
imp 33517 89
imp 33518 89
all 33519
imp 33520 89
imp 33521 89
all 33522
imp 33523 89
spec 33484 5 2936
spec 33522 1 2936
= 1405 2880
imp 33527 89
all 33528
imp 33529 89
+ 2885 695
= 17 33531
imp 33532 89
all 33533
imp 33534 89
imp 33535 89
imp 33530 33536
imp 33537 89
imp 33538 89
imp 8997 33539
imp 33540 89
imp 33541 89
imp 2862 33542
imp 33543 89
imp 33544 89
imp 794 33545
imp 33546 89
imp 33547 89
imp 779 33548
imp 33549 89
imp 33550 89
all 33551
imp 33552 89
imp 33553 89
all 33554
imp 33555 89
imp 33556 89
all 33557
imp 33558 89
imp 33559 89
all 33560
imp 33561 89
imp 2588 2600
imp 33563 89
+ 11441 2606
= 33565 2620
imp 33566 89
all 33567
imp 33568 89
imp 33569 89
all 33570
imp 33571 89
+ 11450 2606
= 33573 2639
imp 33574 89
all 33575
imp 33576 89
imp 33577 89
all 33578
imp 33579 89
imp 33580 89
imp 33572 33581
imp 33582 89
imp 33583 33521
imp 33564 33584
imp 33562 33585
= 6036 3853
imp 33587 89
all 33588
imp 33589 89
+ 3858 1113
= 132 33591
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
imp 33590 33596
imp 33597 89
= 5431 3868
imp 33599 89
all 33600
imp 33601 89
+ 3873 728
= 17 33603
imp 33604 89
all 33605
imp 33606 89
imp 33607 89
imp 33602 33608
imp 33609 89
imp 33610 89
imp 33598 33611
imp 33612 89
imp 33613 89
imp 9030 33614
imp 33615 89
imp 33616 89
imp 794 33617
imp 33618 89
imp 33619 89
imp 779 33620
imp 33621 89
imp 33622 89
all 33623
imp 33624 89
imp 33625 89
all 33626
imp 33627 89
imp 33628 89
all 33629
imp 33630 89
imp 33631 89
all 33632
imp 33633 89
+ 2605 3424
= 33635 17285
imp 33636 89
all 33637
imp 33638 89
imp 33639 89
all 33640
imp 33641 89
+ 2618 3424
= 33643 3426
imp 33644 89
all 33645
imp 33646 89
imp 33647 89
all 33648
imp 33649 89
imp 33650 89
imp 33642 33651
imp 33652 89
imp 33653 18961
imp 1080 33654
imp 33634 33655
all 33656
= 6236 6947
imp 33658 89
all 33659
imp 33660 89
+ 6952 1125
= 132 33662
imp 33663 89
all 33664
imp 33665 89
imp 33666 89
imp 33661 33667
imp 33668 89
imp 33669 9132
imp 33670 89
imp 33671 89
imp 9107 33672
imp 33673 89
imp 33674 89
imp 794 33675
imp 33676 89
imp 33677 89
imp 779 33678
imp 33679 89
imp 33680 89
all 33681
imp 33682 89
imp 33683 89
all 33684
imp 33685 89
imp 33686 89
all 33687
imp 33688 89
imp 33689 89
all 33690
imp 33691 89
+ 31130 3811
= 33693 12186
imp 33694 89
all 33695
imp 33696 89
imp 33697 89
all 33698
imp 33699 89
+ 31139 3811
= 33701 12117
imp 33702 89
all 33703
imp 33704 89
imp 33705 89
all 33706
imp 33707 89
imp 33708 89
imp 33700 33709
imp 33710 89
= 918 19131
imp 33712 89
all 33713
imp 33714 89
+ 19136 517
= 132 33716
imp 33717 89
all 33718
imp 33719 89
imp 33720 89
imp 33715 33721
imp 33722 89
imp 33723 19160
imp 33724 89
imp 33725 89
imp 19128 33726
imp 33727 89
imp 33728 89
imp 794 33729
imp 33730 89
imp 33731 89
imp 779 33732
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
imp 33711 33746
imp 3046 33747
imp 33692 33748
all 33749
all 33750
imp 1148 19307
imp 1124 33752
imp 9236 33753
all 33754
all 33755
all 33756
imp 1489 4307
all 33758
all 33759
all 33760
all 33761
all 33762
imp 33763 1530
imp 33764 89
imp 33765 89
imp 794 33766
imp 33767 89
imp 33768 89
imp 779 33769
imp 33770 89
imp 33771 89
all 33772
imp 33773 89
imp 33774 89
all 33775
imp 33776 89
imp 33777 89
all 33778
imp 33779 89
imp 33780 89
all 33781
imp 33782 89
imp 33293 33783
imp 4344 33784
imp 9315 33785
all 33786
all 33787
all 33788
all 33789
spec 1558 369 2936
spec 33790 132 33791
spec 33757 117 33792
spec 33751 17 33793
spec 33657 5 33794
spec 33586 1 33795
mp 1462 33796 2936
mp 980 33797 2936
mp 1484 33798 2936
mp 1550 33526 33799
intro 33800
mp 33524 33525 33801
intro 33802
intro 33803
mp 1484 2936 2936
intro 33805
intro 33806
mp 33389 2936 33807
intro 33808
dne 33809
mp 1484 33804 33810
intro 33811
mp 980 2936 2936
intro 33813
intro 33814
mp 33389 2936 33815
intro 33816
dne 33817
mp 980 33812 33818
intro 33819
mp 33390 33820 2936
mp 33486 2936 33821
intro 33822
gen 33823
mp 33392 2936 33824
intro 33825
dne 33826
mp 33480 2936 33827
intro 33828
gen 33829
mp 33395 33439 33830
intro 33831
dne 33832
mp 33387 2936 33833
intro 33834
gen 33835
mp 1667 2936 33836
intro 33837
dne 33838
mp 33381 2936 33839
intro 33840
gen 33841
mp 1670 2936 33842
intro 33843
dne 33844
intro 33845
gen 33846
mp 33268 33340 33847
intro 33848
gen 33849
mp 1674 33260 33850
intro 33851
= 918 9534
imp 33853 89
all 33854
imp 33855 89
+ 9539 517
= 17 33857
imp 33858 89
all 33859
imp 33860 89
imp 33861 89
imp 33856 33862
imp 33863 89
imp 33864 89
imp 33498 33865
imp 33866 89
imp 33867 89
imp 18876 33868
imp 33869 89
imp 33870 89
imp 794 33871
imp 33872 89
imp 33873 89
imp 779 33874
imp 33875 89
imp 33876 89
all 33877
imp 33878 89
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
all 33883
imp 33884 89
imp 33885 89
all 33886
imp 33887 89
= 1405 19146
imp 33889 89
all 33890
imp 33891 89
+ 19151 695
= 17 33893
imp 33894 89
all 33895
imp 33896 89
imp 33897 89
imp 33892 33898
imp 33899 89
imp 33900 89
imp 19144 33901
imp 33902 89
imp 33903 89
imp 19128 33904
imp 33905 89
imp 33906 89
imp 794 33907
imp 33908 89
imp 33909 89
imp 779 33910
imp 33911 89
imp 33912 89
all 33913
imp 33914 89
imp 33915 89
all 33916
imp 33917 89
imp 33918 89
all 33919
imp 33920 89
imp 33921 89
all 33922
imp 33923 89
= 6036 19255
imp 33925 89
all 33926
imp 33927 89
+ 19260 1113
= 132 33929
imp 33930 89
all 33931
imp 33932 89
imp 33933 89
imp 33928 33934
imp 33935 89
= 5431 19270
imp 33937 89
all 33938
imp 33939 89
+ 19275 728
= 17 33941
imp 33942 89
all 33943
imp 33944 89
imp 33945 89
imp 33940 33946
imp 33947 89
imp 33948 89
imp 33936 33949
imp 33950 89
imp 33951 89
imp 19252 33952
imp 33953 89
imp 33954 89
imp 794 33955
imp 33956 89
imp 33957 89
imp 779 33958
imp 33959 89
imp 33960 89
all 33961
imp 33962 89
imp 33963 89
all 33964
imp 33965 89
imp 33966 89
all 33967
imp 33968 89
imp 33969 89
all 33970
imp 33971 89
= 1405 9666
imp 33973 89
all 33974
imp 33975 89
+ 9671 695
= 17 33977
imp 33978 89
all 33979
imp 33980 89
imp 33981 89
imp 33976 33982
imp 33983 89
= 174 5971
imp 33985 89
all 33986
imp 33987 89
imp 33988 705
all 33989
all 33990
imp 33991 89
imp 33984 33992
imp 33993 89
imp 33994 89
all 33995
imp 33996 89
imp 33997 89
all 33998
= 670 19146
imp 34000 89
all 34001
imp 34002 89
+ 19151 117
= 17 34004
imp 34005 89
all 34006
imp 34007 89
imp 34008 89
imp 34003 34009
imp 34010 89
= 174 1485
imp 34012 89
all 34013
imp 34014 89
imp 34015 22901
all 34016
all 34017
imp 34018 89
imp 34011 34019
imp 34020 89
imp 34021 89
all 34022
imp 34023 89
imp 34024 89
all 34025
imp 34026 89
imp 2438 332
imp 688 34028
all 34029
all 34030
imp 34031 89
imp 684 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
imp 34037 89
all 34038
imp 34039 89
all 34040
= 1125 697
imp 34042 89
all 34043
imp 34044 89
imp 34045 89
imp 694 34046
imp 34047 89
imp 34048 332
imp 688 34049
all 34050
all 34051
imp 34052 89
imp 684 34053
imp 34054 89
imp 34055 89
all 34056
imp 34057 89
imp 34058 89
all 34059
imp 34060 89
all 34061
all 34062
spec 720 117 2936
spec 34063 17 34064
spec 34041 919 34065
spec 34027 369 34066
imp 31234 4307
all 34068
all 34069
all 34070
all 34071
all 34072
s 1485
* 34074 117
s 34075
= 6236 34076
imp 34077 89
all 34078
imp 34079 89
* 1 34076
+ 34081 1125
= 132 34082
imp 34083 89
all 34084
imp 34085 89
imp 34086 89
imp 34080 34087
imp 34088 89
* 34074 5
s 34090
= 6036 34091
imp 34092 89
all 34093
imp 34094 89
* 1 34091
+ 34096 1113
= 17 34097
imp 34098 89
all 34099
imp 34100 89
imp 34101 89
imp 34095 34102
imp 34103 89
imp 34104 89
imp 34089 34105
imp 34106 89
imp 34107 89
imp 34073 34108
imp 34109 89
imp 34110 89
imp 794 34111
imp 34112 89
imp 34113 89
imp 779 34114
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
s 3131
= 795 34129
imp 34130 89
all 34131
imp 34132 89
imp 34133 4926
all 34134
all 34135
all 34136
all 34137
all 34138
s 6237
* 34140 117
s 34141
= 6441 34142
imp 34143 89
all 34144
imp 34145 89
* 1 34142
+ 34147 1560
= 132 34148
imp 34149 89
all 34150
imp 34151 89
imp 34152 89
imp 34146 34153
imp 34154 89
* 34140 5
s 34156
= 6236 34157
imp 34158 89
all 34159
imp 34160 89
* 1 34157
+ 34162 1125
= 17 34163
imp 34164 89
all 34165
imp 34166 89
imp 34167 89
imp 34161 34168
imp 34169 89
imp 34170 89
imp 34155 34171
imp 34172 89
imp 34173 89
imp 34139 34174
imp 34175 89
imp 34176 89
imp 794 34177
imp 34178 89
imp 34179 89
imp 779 34180
imp 34181 89
imp 34182 89
all 34183
imp 34184 89
imp 34185 89
all 34186
imp 34187 89
imp 34188 89
all 34189
imp 34190 89
imp 34191 89
all 34192
imp 34193 89
= 174 6237
imp 34195 89
all 34196
imp 34197 89
imp 34198 705
all 34199
all 34200
imp 34201 89
imp 33948 34202
imp 34203 89
imp 34204 89
all 34205
imp 34206 89
imp 34207 89
all 34208
= 670 34091
imp 34210 89
all 34211
imp 34212 89
+ 34096 117
= 17 34214
imp 34215 89
all 34216
imp 34217 89
imp 34218 89
imp 34213 34219
imp 34220 89
= 174 6442
imp 34222 89
all 34223
imp 34224 89
imp 34225 22901
all 34226
all 34227
imp 34228 89
imp 34221 34229
imp 34230 89
imp 34231 89
all 34232
imp 34233 89
imp 34234 89
all 34235
imp 34236 89
spec 34041 2863 34065
spec 34237 517 34238
s 4277
= 795 34240
imp 34241 89
all 34242
imp 34243 89
imp 34244 5092
all 34245
all 34246
all 34247
all 34248
all 34249
s 6442
* 34251 117
s 34252
= 7845 34253
imp 34254 89
all 34255
imp 34256 89
* 1 34253
+ 34258 796
= 132 34259
imp 34260 89
all 34261
imp 34262 89
imp 34263 89
imp 34257 34264
imp 34265 89
* 34251 5
s 34267
= 6441 34268
imp 34269 89
all 34270
imp 34271 89
* 1 34268
+ 34273 1560
= 17 34274
imp 34275 89
all 34276
imp 34277 89
imp 34278 89
imp 34272 34279
imp 34280 89
imp 34281 89
imp 34266 34282
imp 34283 89
imp 34284 89
imp 34250 34285
imp 34286 89
imp 34287 89
imp 794 34288
imp 34289 89
imp 34290 89
imp 779 34291
imp 34292 89
imp 34293 89
all 34294
imp 34295 89
imp 34296 89
all 34297
imp 34298 89
imp 34299 89
all 34300
imp 34301 89
imp 34302 89
all 34303
imp 34304 89
s 4896
= 795 34306
imp 34307 89
all 34308
imp 34309 89
imp 34310 5177
all 34311
all 34312
all 34313
all 34314
all 34315
s 6647
* 34317 117
s 34318
= 7970 34319
imp 34320 89
all 34321
imp 34322 89
* 1 34319
+ 34324 1394
= 132 34325
imp 34326 89
all 34327
imp 34328 89
imp 34329 89
imp 34323 34330
imp 34331 89
* 34317 5
s 34333
= 7845 34334
imp 34335 89
all 34336
imp 34337 89
* 1 34334
+ 34339 796
= 17 34340
imp 34341 89
all 34342
imp 34343 89
imp 34344 89
imp 34338 34345
imp 34346 89
imp 34347 89
imp 34332 34348
imp 34349 89
imp 34350 89
imp 34316 34351
imp 34352 89
imp 34353 89
imp 794 34354
imp 34355 89
imp 34356 89
imp 779 34357
imp 34358 89
imp 34359 89
all 34360
imp 34361 89
imp 34362 89
all 34363
imp 34364 89
imp 34365 89
all 34366
imp 34367 89
imp 34368 89
all 34369
imp 34370 89
= 524 772
imp 34372 89
all 34373
imp 34374 89
imp 34375 89
imp 770 34376
imp 34377 89
= 1560 808
imp 34379 89
all 34380
imp 34381 89
imp 34382 89
imp 806 34383
imp 34384 89
= 1560 839
imp 34386 89
all 34387
imp 34388 89
imp 34389 89
imp 837 34390
imp 34391 89
imp 34392 5089
imp 830 34393
imp 34385 34394
imp 34244 34395
all 34396
all 34397
all 34398
all 34399
all 34400
= 524 34259
imp 34402 89
all 34403
imp 34404 89
imp 34405 89
imp 34257 34406
imp 34407 89
imp 34408 34282
imp 34409 89
imp 34410 89
imp 34401 34411
imp 34412 89
imp 34413 89
imp 794 34414
imp 34415 89
imp 34416 89
imp 34378 34417
imp 34418 89
imp 34419 89
all 34420
imp 34421 89
imp 34422 89
all 34423
imp 34424 89
imp 34425 89
all 34426
imp 34427 89
spec 34369 117 2936
imp 30869 4923
imp 830 34430
imp 30842 34431
imp 34133 34432
all 34433
all 34434
all 34435
all 34436
all 34437
* 34140 369
s 34439
= 6441 34440
imp 34441 89
all 34442
imp 34443 89
* 1 34440
+ 34445 1560
= 517 34446
imp 34447 89
all 34448
imp 34449 89
imp 34450 89
imp 34444 34451
imp 34452 89
imp 34453 34171
imp 34454 89
imp 34455 89
imp 34438 34456
imp 34457 89
imp 34458 89
imp 794 34459
imp 34460 89
imp 34461 89
imp 30815 34462
imp 34463 89
imp 34464 89
all 34465
imp 34466 89
imp 34467 89
all 34468
imp 34469 89
spec 34426 17 2936
= 764 31838
imp 34472 89
all 34473
imp 34474 89
+ 31843 51
= 369 34476
imp 34477 89
all 34478
imp 34479 89
imp 34480 89
imp 34475 34481
imp 34482 89
= 117 787
imp 34484 89
all 34485
imp 34486 89
imp 34487 89
imp 785 34488
imp 34489 89
= 567 22528
imp 34491 89
all 34492
imp 34493 89
+ 22533 132
= 1113 34495
imp 34496 89
all 34497
imp 34498 89
imp 34499 89
imp 34494 34500
imp 34501 89
= 695 823
imp 34503 89
all 34504
imp 34505 89
imp 34506 89
imp 821 34507
imp 34508 89
* 831 728
s 34510
= 174 34511
imp 34512 89
all 34513
imp 34514 89
* 1 34511
+ 34516 17
= 1113 34517
imp 34518 89
all 34519
imp 34520 89
imp 34521 89
imp 34515 34522
imp 34523 89
= 695 854
imp 34525 89
all 34526
imp 34527 89
imp 34528 89
imp 852 34529
imp 34530 89
imp 34531 4303
imp 34524 34532
imp 34509 34533
imp 34502 34534
imp 31234 34535
all 34536
all 34537
all 34538
all 34539
all 34540
* 34074 132
s 34542
= 6236 34543
imp 34544 89
all 34545
imp 34546 89
* 1 34543
+ 34548 1125
= 369 34549
imp 34550 89
all 34551
imp 34552 89
imp 34553 89
imp 34547 34554
imp 34555 89
= 117 34097
imp 34557 89
all 34558
imp 34559 89
imp 34560 89
imp 34095 34561
imp 34562 89
imp 34563 89
imp 34556 34564
imp 34565 89
imp 34566 89
imp 34541 34567
imp 34568 89
imp 34569 89
imp 34490 34570
imp 34571 89
imp 34572 89
imp 34483 34573
imp 34574 89
imp 34575 89
all 34576
imp 34577 89
spec 34468 5 2936
spec 34576 1 2936
= 221 5971
imp 34581 89
all 34582
imp 34583 89
= 221 1485
imp 34585 89
all 34586
imp 34587 89
* 51 695
s 34589
= 7 34590
imp 34591 89
all 34592
imp 34593 89
* 1 34590
+ 34595 5
= 728 34596
imp 34597 89
all 34598
imp 34599 89
imp 34600 89
imp 34594 34601
imp 34602 89
imp 34603 31863
imp 34588 34604
imp 2438 4265
imp 34198 34606
all 34607
spec 34608 0 2936
spec 34605 51 34609
spec 243 1560 2936
mp 34584 34610 34611
mp 30604 34612 2936
mp 779 2936 34613
= 221 30802
imp 34615 89
all 34616
imp 34617 89
+ 30807 0
= 517 34619
imp 34620 89
all 34621
imp 34622 89
imp 34623 89
imp 34618 34624
imp 34625 89
= 7 30687
imp 34627 89
all 34628
imp 34629 89
+ 30692 5
= 524 34631
imp 34632 89
all 34633
imp 34634 89
imp 34635 89
imp 34630 34636
imp 34637 89
imp 34638 20396
imp 34588 34639
spec 34200 0 2936
spec 34640 0 34641
mp 34584 34642 34611
mp 34626 34643 2936
mp 794 2936 34644
= 132 1001
imp 34646 89
= 7 30856
imp 34648 89
all 34649
imp 34650 89
+ 30861 5
= 1125 34652
imp 34653 89
all 34654
imp 34655 89
imp 34656 89
imp 34651 34657
imp 34658 89
= 670 30829
imp 34660 89
all 34661
imp 34662 89
+ 30834 117
= 1125 34664
imp 34665 89
all 34666
imp 34667 89
imp 34668 89
imp 34663 34669
imp 34670 89
= 918 2983
imp 34672 89
all 34673
imp 34674 89
= 795 22123
imp 34676 89
all 34677
imp 34678 89
+ 22128 369
= 1394 34680
imp 34681 89
all 34682
imp 34683 89
imp 34684 89
imp 34679 34685
imp 34686 89
= 567 30926
imp 34688 89
all 34689
imp 34690 89
+ 30931 132
= 1560 34692
imp 34693 89
all 34694
imp 34695 89
imp 34696 89
imp 34691 34697
imp 34698 89
* 23494 796
s 34700
= 670 34701
imp 34702 89
all 34703
imp 34704 89
* 1 34701
+ 34706 117
= 1394 34707
imp 34708 89
all 34709
imp 34710 89
imp 34711 89
imp 34705 34712
imp 34713 89
= 7 30941
imp 34715 89
all 34716
imp 34717 89
+ 30946 5
= 1560 34719
imp 34720 89
all 34721
imp 34722 89
imp 34723 89
imp 34718 34724
imp 34725 89
= 670 3131
imp 34727 89
all 34728
imp 34729 89
imp 34730 4274
imp 34731 89
+ 11441 4278
+ 132 4280
= 34733 34734
imp 34735 89
all 34736
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
+ 11450 4278
= 34742 4290
imp 34743 89
all 34744
imp 34745 89
imp 34746 89
all 34747
imp 34748 89
imp 34749 89
imp 34741 34750
imp 34751 89
imp 34752 89
imp 34732 34753
imp 34754 89
imp 34726 34755
imp 34714 34756
imp 34699 34757
imp 34687 34758
imp 34675 34759
= 1423 3131
imp 34761 89
all 34762
imp 34763 89
* 1422 1394
s 34765
= 918 34766
imp 34767 89
all 34768
imp 34769 89
* 1 34766
+ 34771 517
= 862 34772
imp 34773 89
all 34774
imp 34775 89
imp 34776 89
imp 34770 34777
imp 34778 89
= 795 31004
imp 34780 89
all 34781
imp 34782 89
+ 31009 369
= 796 34784
imp 34785 89
all 34786
imp 34787 89
imp 34788 89
imp 34783 34789
imp 34790 89
* 1918 1394
s 34792
= 174 34793
imp 34794 89
all 34795
imp 34796 89
* 1 34793
+ 34798 17
= 862 34799
imp 34800 89
all 34801
imp 34802 89
imp 34803 89
imp 34797 34804
imp 34805 89
= 7 31031
imp 34807 89
all 34808
imp 34809 89
+ 31036 5
= 796 34811
imp 34812 89
all 34813
imp 34814 89
imp 34815 89
imp 34810 34816
imp 34817 89
+ 2605 4897
= 34819 4900
imp 34820 89
all 34821
imp 34822 89
imp 34823 89
all 34824
imp 34825 89
+ 2618 4897
= 34827 4909
imp 34828 89
all 34829
imp 34830 89
imp 34831 89
all 34832
imp 34833 89
imp 34834 89
imp 34826 34835
imp 34836 89
imp 34837 89
imp 4895 34838
imp 34839 89
imp 34818 34840
imp 34806 34841
imp 34791 34842
imp 34779 34843
imp 34764 34844
all 34845
= 1405 4277
imp 34847 89
all 34848
imp 34849 89
* 919 862
s 34851
= 1423 34852
imp 34853 89
all 34854
imp 34855 89
* 1 34852
+ 34857 524
= 878 34858
imp 34859 89
all 34860
imp 34861 89
imp 34862 89
imp 34856 34863
imp 34864 89
= 670 31074
imp 34866 89
all 34867
imp 34868 89
+ 31079 117
= 1394 34870
imp 34871 89
all 34872
imp 34873 89
imp 34874 89
imp 34869 34875
imp 34876 89
* 24059 862
s 34878
= 174 34879
imp 34880 89
all 34881
imp 34882 89
* 1 34879
+ 34884 17
= 878 34885
imp 34886 89
all 34887
imp 34888 89
imp 34889 89
imp 34883 34890
imp 34891 89
= 7 31101
imp 34893 89
all 34894
imp 34895 89
+ 31106 5
= 1394 34897
imp 34898 89
all 34899
imp 34900 89
imp 34901 89
imp 34896 34902
imp 34903 89
+ 31130 5063
= 34905 5066
imp 34906 89
all 34907
imp 34908 89
imp 34909 89
all 34910
imp 34911 89
+ 31139 5063
= 34913 5075
imp 34914 89
all 34915
imp 34916 89
imp 34917 89
all 34918
imp 34919 89
imp 34920 89
imp 34912 34921
imp 34922 89
imp 34923 89
imp 5061 34924
imp 34925 89
imp 34904 34926
imp 34892 34927
imp 34877 34928
imp 34865 34929
imp 34850 34930
all 34931
all 34932
= 5431 4896
imp 34934 89
all 34935
imp 34936 89
* 1406 878
s 34938
= 567 34939
imp 34940 89
all 34941
imp 34942 89
* 1 34939
+ 34944 132
= 1001 34945
imp 34946 89
all 34947
imp 34948 89
imp 34949 89
imp 34943 34950
imp 34951 89
= 670 31166
imp 34953 89
all 34954
imp 34955 89
+ 31171 117
= 862 34957
imp 34958 89
all 34959
imp 34960 89
imp 34961 89
imp 34956 34962
imp 34963 89
* 1496 878
s 34965
= 174 34966
imp 34967 89
all 34968
imp 34969 89
* 1 34966
+ 34971 17
= 1001 34972
imp 34973 89
all 34974
imp 34975 89
imp 34976 89
imp 34970 34977
imp 34978 89
= 7 31193
imp 34980 89
all 34981
imp 34982 89
+ 31198 5
= 862 34984
imp 34985 89
all 34986
imp 34987 89
imp 34988 89
imp 34983 34989
imp 34990 89
imp 34991 5173
imp 34979 34992
imp 34964 34993
imp 34952 34994
imp 34937 34995
all 34996
all 34997
all 34998
* 568 1001
s 35000
= 567 35001
imp 35002 89
all 35003
imp 35004 89
* 1 35001
+ 35006 132
= 1013 35007
imp 35008 89
all 35009
imp 35010 89
imp 35011 89
imp 35005 35012
imp 35013 89
= 670 31236
imp 35015 89
all 35016
imp 35017 89
+ 31241 117
= 878 35019
imp 35020 89
all 35021
imp 35022 89
imp 35023 89
imp 35018 35024
imp 35025 89
* 831 1001
s 35027
= 174 35028
imp 35029 89
all 35030
imp 35031 89
* 1 35028
+ 35033 17
= 1013 35034
imp 35035 89
all 35036
imp 35037 89
imp 35038 89
imp 35032 35039
imp 35040 89
= 7 31266
imp 35042 89
all 35043
imp 35044 89
+ 31271 5
= 878 35046
imp 35047 89
all 35048
imp 35049 89
imp 35050 89
imp 35045 35051
imp 35052 89
imp 35053 5563
imp 35041 35054
imp 35026 35055
imp 35014 35056
imp 8080 35057
all 35058
all 35059
all 35060
all 35061
spec 35062 132 2936
spec 34999 117 35063
spec 34933 17 35064
spec 34846 5 35065
spec 34760 1 35066
mp 5964 35067 2936
= 174 34129
imp 35069 89
all 35070
imp 35071 89
imp 21891 21100
imp 35072 35073
all 35074
all 35075
= 174 34240
imp 35077 89
all 35078
imp 35079 89
* 173 862
s 35081
= 7 35082
imp 35083 89
all 35084
imp 35085 89
* 1 35082
+ 35087 5
= 878 35088
imp 35089 89
all 35090
imp 35091 89
imp 35092 89
imp 35086 35093
imp 35094 89
imp 35095 21156
imp 35080 35096
all 35097
all 35098
= 918 31230
imp 35100 89
all 35101
imp 35102 89
= 7 21477
imp 35104 89
all 35105
imp 35106 89
+ 21482 5
= 1113 35108
imp 35109 89
all 35110
imp 35111 89
imp 35112 89
imp 35107 35113
imp 35114 89
imp 35115 22136
imp 35103 35116
imp 35099 35117
= 174 34306
imp 35119 89
all 35120
imp 35121 89
* 173 878
s 35123
= 7 35124
imp 35125 89
all 35126
imp 35127 89
* 1 35124
+ 35129 5
= 1001 35130
imp 35131 89
all 35132
imp 35133 89
imp 35134 89
imp 35128 35135
imp 35136 89
imp 35137 21248
imp 35122 35138
all 35139
all 35140
imp 21100 21891
imp 35072 35142
imp 35141 35143
all 35144
* 173 1001
s 35146
= 7 35147
imp 35148 89
all 35149
imp 35150 89
* 1 35147
+ 35152 5
= 1013 35153
imp 35154 89
all 35155
imp 35156 89
imp 35157 89
imp 35151 35158
imp 35159 89
imp 35160 21856
imp 516 35161
all 35162
all 35163
imp 21156 35095
imp 745 35165
imp 35164 35166
all 35167
all 35168
* 173 1013
s 35170
= 7 35171
imp 35172 89
all 35173
imp 35174 89
* 1 35171
+ 35176 5
= 2983 35177
imp 35178 89
all 35179
imp 35180 89
imp 35181 89
imp 35175 35182
imp 35183 89
= 862 526
imp 35185 89
all 35186
imp 35187 89
imp 35188 89
imp 523 35189
imp 35190 89
imp 35184 35191
imp 516 35192
all 35193
all 35194
= 796 648
imp 35196 89
all 35197
imp 35198 89
imp 35199 89
imp 646 35200
imp 35201 89
imp 35202 35137
imp 745 35203
imp 35195 35204
all 35205
all 35206
all 35207
* 173 2983
s 35209
= 7 35210
imp 35211 89
all 35212
imp 35213 89
* 1 35210
+ 35215 5
= 3131 35216
imp 35217 89
all 35218
imp 35219 89
imp 35220 89
imp 35214 35221
imp 35222 89
imp 35223 533
imp 516 35224
all 35225
all 35226
imp 752 35160
imp 745 35228
imp 35227 35229
all 35230
all 35231
all 35232
all 35233
= 4277 730
imp 35235 89
all 35236
imp 35237 89
imp 35238 89
imp 727 35239
imp 35240 89
imp 35241 533
imp 516 35242
all 35243
all 35244
= 2983 526
imp 35246 89
all 35247
imp 35248 89
imp 35249 89
imp 523 35250
imp 35251 89
imp 752 35252
imp 745 35253
imp 35245 35254
all 35255
all 35256
all 35257
all 35258
all 35259
spec 761 1560 2936
spec 35260 1125 35261
spec 35234 695 35262
spec 35208 524 35263
spec 35169 6647 35264
spec 35145 132 35265
spec 35118 117 35266
mp 35076 35267 2936
+ 1013 1
= 35269 8087
imp 35270 89
all 35271
imp 35272 89
+ 2983 1
= 35274 5
imp 35275 89
all 35276
imp 35277 89
imp 35278 21904
imp 34675 35279
spec 21913 1001 21914
spec 35280 6647 35281
mp 5964 35282 2936
spec 107 1001 2936
mp 35273 35283 35284
mp 19246 35268 35285
mp 815 35286 2936
mp 30616 35068 35287
imp 21248 737
imp 35072 35289
all 35290
all 35291
imp 21856 2438
imp 35080 35293
all 35294
all 35295
* 917 524
s 35297
= 7 35298
imp 35299 89
all 35300
imp 35301 89
* 1 35298
+ 35303 5
= 695 35304
imp 35305 89
all 35306
imp 35307 89
imp 35308 89
imp 35302 35309
imp 35310 89
= 7 30926
imp 35312 89
all 35313
imp 35314 89
+ 30931 5
= 1560 35316
imp 35317 89
all 35318
imp 35319 89
imp 35320 89
imp 35315 35321
imp 35322 89
imp 35311 35323
imp 35103 35324
imp 35296 35325
imp 35122 35073
all 35327
all 35328
imp 737 21248
imp 35072 35330
imp 35329 35331
all 35332
imp 516 35096
all 35334
all 35335
imp 2438 21856
imp 745 35337
imp 35336 35338
all 35339
all 35340
imp 35137 23101
imp 516 35342
all 35343
all 35344
= 1125 648
imp 35346 89
all 35347
imp 35348 89
imp 35349 89
imp 646 35350
imp 35351 89
imp 35352 21891
imp 745 35353
imp 35345 35354
all 35355
all 35356
all 35357
imp 35160 533
imp 516 35359
all 35360
all 35361
imp 752 35095
imp 745 35363
imp 35362 35364
all 35365
all 35366
all 35367
all 35368
= 2983 730
imp 35370 89
all 35371
imp 35372 89
imp 35373 89
imp 727 35374
imp 35375 89
imp 35376 533
imp 516 35377
all 35378
all 35379
= 1001 526
imp 35381 89
all 35382
imp 35383 89
imp 35384 89
imp 523 35385
imp 35386 89
imp 752 35387
imp 745 35388
imp 35380 35389
all 35390
all 35391
all 35392
all 35393
all 35394
spec 761 1113 2936
spec 35395 728 35396
spec 35369 517 35397
spec 35358 369 35398
spec 35341 6647 35399
spec 35333 132 35400
spec 35326 17 35401
mp 35292 35402 2936
mp 19246 35403 35285
mp 830 35404 2936
mp 34671 35288 35405
+ 831 1
= 35407 8087
imp 35408 89
all 35409
imp 35410 89
+ 23494 1
= 35412 31230
imp 35413 89
all 35414
imp 35415 89
= 7 34701
imp 35417 89
all 35418
imp 35419 89
+ 34706 5
= 1394 35421
imp 35422 89
all 35423
imp 35424 89
imp 35425 89
imp 35420 35426
imp 35427 89
imp 30969 35428
imp 35416 35429
imp 35099 35430
spec 35145 566 35265
spec 35431 5 35432
mp 35076 35433 2936
= 35412 6
imp 35435 89
all 35436
imp 35437 89
imp 21904 35438
spec 180 566 2936
spec 35439 1001 35440
mp 5964 35441 2936
mp 35411 35434 35442
mp 846 35443 2936
mp 30631 35406 35444
* 23494 524
s 35446
= 7 35447
imp 35448 89
all 35449
imp 35450 89
* 1 35447
+ 35452 5
= 695 35453
imp 35454 89
all 35455
imp 35456 89
imp 35457 89
imp 35451 35458
imp 35459 89
imp 35460 34726
imp 35416 35461
imp 35296 35462
spec 35333 566 35400
spec 35463 1 35464
mp 35292 35465 2936
mp 35411 35466 35442
mp 861 35467 2936
mp 34659 35445 35468
intro 35469
= 4117 1013
imp 35471 89
all 35472
imp 35473 89
= 4193 5
imp 35475 89
all 35476
imp 35477 89
imp 7226 21904
imp 35478 35479
spec 215 132 2936
spec 35480 1001 35481
= 918 6
imp 35483 89
all 35484
imp 35485 89
imp 35486 35478
spec 259 132 2936
spec 35487 1001 35488
mp 19246 35489 2936
mp 35474 35482 35490
mp 34647 35491 2936
mp 5964 35470 35492
mp 3157 2936 35493
intro 35494
= 7970 848
imp 35496 89
all 35497
imp 35498 89
+ 853 1394
= 524 35500
imp 35501 89
all 35502
imp 35503 89
imp 35504 89
imp 35499 35505
imp 35506 89
= 174 35447
imp 35508 89
all 35509
imp 35510 89
+ 35452 17
= 695 35512
imp 35513 89
all 35514
imp 35515 89
imp 35516 89
imp 35511 35517
imp 35518 89
imp 35460 109
imp 35519 35520
* 1918 695
s 35522
= 174 35523
imp 35524 89
all 35525
imp 35526 89
* 1 35523
+ 35528 17
= 728 35529
imp 35530 89
all 35531
imp 35532 89
imp 35533 89
imp 35527 35534
imp 35535 89
= 7 35523
imp 35537 89
all 35538
imp 35539 89
+ 35528 5
= 728 35541
imp 35542 89
all 35543
imp 35544 89
imp 35545 89
imp 35540 35546
imp 35547 89
imp 35548 109
imp 35536 35549
all 35550
= 174 2291
imp 35552 89
all 35553
imp 35554 89
+ 2296 17
= 1113 35556
imp 35557 89
all 35558
imp 35559 89
imp 35560 89
imp 35555 35561
imp 35562 89
imp 2304 109
imp 35563 35564
all 35565
all 35566
= 1125 467
imp 35568 89
all 35569
imp 35570 89
imp 35571 89
imp 465 35572
imp 35573 89
= 1125 622
imp 35575 89
all 35576
imp 35577 89
imp 35578 89
imp 621 35579
imp 35580 89
imp 35581 109
imp 35574 35582
all 35583
all 35584
all 35585
spec 635 517 2936
spec 35586 369 35587
spec 35567 566 35588
spec 35551 1 35589
spec 35521 796 35590
mp 861 35591 2936
+ 6237 1
s 6
* 35594 524
s 35595
= 35593 35596
imp 35597 89
all 35598
imp 35599 89
* 1 35596
+ 35601 862
= 695 35602
imp 35603 89
all 35604
imp 35605 89
imp 35606 89
imp 35600 35607
imp 35608 89
subst 2271 132 1001 2936 7415
subst 35609 1001 132 35610 2936
mp 35507 35592 35611
subst 2338 1 796 35612 5456
= 35593 3131
imp 35614 89
all 35615
imp 35616 89
imp 35617 89
imp 4273 35618
imp 35619 89
= 34733 4290
imp 35621 89
all 35622
imp 35623 89
imp 35624 89
all 35625
imp 35626 89
+ 878 4280
= 34742 35628
imp 35629 89
all 35630
imp 35631 89
imp 35632 89
all 35633
imp 35634 89
imp 35635 89
imp 35627 35636
imp 35637 89
imp 35638 89
imp 35620 35639
imp 35640 89
= 35593 833
imp 35642 89
all 35643
imp 35644 89
+ 838 862
= 728 35646
imp 35647 89
all 35648
imp 35649 89
imp 35650 89
imp 35645 35651
imp 35652 89
= 670 30956
imp 35654 89
all 35655
imp 35656 89
+ 30961 117
= 1113 35658
imp 35659 89
all 35660
imp 35661 89
imp 35662 89
imp 35657 35663
imp 35664 89
imp 30969 1317
imp 35665 35666
= 174 31046
imp 35668 89
all 35669
imp 35670 89
+ 31051 17
= 1125 35672
imp 35673 89
all 35674
imp 35675 89
imp 35676 89
imp 35671 35677
imp 35678 89
imp 31059 109
imp 35679 35680
all 35681
= 174 21128
imp 35683 89
all 35684
imp 35685 89
+ 21133 17
= 1560 35687
imp 35688 89
all 35689
imp 35690 89
imp 35691 89
imp 35686 35692
imp 35693 89
imp 21141 109
imp 35694 35695
all 35696
all 35697
= 796 467
imp 35699 89
all 35700
imp 35701 89
imp 35702 89
imp 465 35703
imp 35704 89
= 796 622
imp 35706 89
all 35707
imp 35708 89
imp 35709 89
imp 621 35710
imp 35711 89
imp 35712 109
imp 35705 35713
all 35714
all 35715
all 35716
spec 635 695 2936
spec 35717 524 35718
spec 35698 566 35719
spec 35682 5 35720
spec 35667 1394 35721
mp 846 35722 2936
+ 6442 1
* 35594 728
s 35725
= 35724 35726
imp 35727 89
all 35728
imp 35729 89
* 1 35726
+ 35731 878
= 1113 35732
imp 35733 89
all 35734
imp 35735 89
imp 35736 89
imp 35730 35737
imp 35738 89
subst 35739 1001 132 35610 2936
mp 35653 35723 35740
subst 1222 5 1394 35741 18784
= 35724 3131
imp 35743 89
all 35744
imp 35745 89
imp 35746 35618
imp 35747 89
+ 2617 2033
+ 35749 4278
+ 1001 4280
= 35750 35751
imp 35752 89
all 35753
imp 35754 89
imp 35755 89
all 35756
imp 35757 89
+ 517 2044
+ 35759 4278
= 35760 35628
imp 35761 89
all 35762
imp 35763 89
imp 35764 89
all 35765
imp 35766 89
imp 35767 89
imp 35758 35768
imp 35769 89
imp 35770 89
imp 35748 35771
imp 35772 89
= 35724 817
imp 35774 89
all 35775
imp 35776 89
+ 822 878
= 524 35778
imp 35779 89
all 35780
imp 35781 89
imp 35782 89
imp 35777 35783
imp 35784 89
= 567 35298
imp 35786 89
all 35787
imp 35788 89
+ 35303 132
= 695 35790
imp 35791 89
all 35792
imp 35793 89
imp 35794 89
imp 35789 35795
imp 35796 89
imp 35311 18815
imp 35797 35798
* 1422 695
s 35800
= 174 35801
imp 35802 89
all 35803
imp 35804 89
* 1 35801
+ 35806 17
= 728 35807
imp 35808 89
all 35809
imp 35810 89
imp 35811 89
imp 35805 35812
imp 35813 89
= 7 35801
imp 35815 89
all 35816
imp 35817 89
+ 35806 5
= 728 35819
imp 35820 89
all 35821
imp 35822 89
imp 35823 89
imp 35818 35824
imp 35825 89
imp 35826 109
imp 35814 35827
all 35828
spec 35567 132 35588
spec 35829 17 35830
spec 35799 862 35831
mp 830 35832 2936
+ 6647 1
* 6 524
s 35835
= 35834 35836
imp 35837 89
all 35838
imp 35839 89
* 1 35836
+ 35841 1001
= 695 35842
imp 35843 89
all 35844
imp 35845 89
imp 35846 89
imp 35840 35847
imp 35848 89
* 8087 1113
s 35850
= 35724 35851
imp 35852 89
all 35853
imp 35854 89
* 1 35851
+ 35856 878
= 1125 35857
imp 35858 89
all 35859
imp 35860 89
imp 35861 89
imp 35855 35862
imp 35863 89
+ 8087 1
= 35865 8087
imp 35866 89
all 35867
imp 35868 89
+ 31230 1
= 35870 31230
imp 35871 89
all 35872
imp 35873 89
* 31230 1125
s 35875
= 7 35876
imp 35877 89
all 35878
imp 35879 89
* 1 35876
+ 35881 5
= 1560 35882
imp 35883 89
all 35884
imp 35885 89
imp 35886 89
imp 35880 35887
imp 35888 89
* 31230 524
s 35890
= 7 35891
imp 35892 89
all 35893
imp 35894 89
* 1 35891
+ 35896 5
= 695 35897
imp 35898 89
all 35899
imp 35900 89
imp 35901 89
imp 35895 35902
imp 35903 89
imp 35889 35904
imp 35874 35905
spec 35291 1001 2936
spec 35906 862 35907
spec 97 6647 2936
mp 35869 35908 35909
mp 35864 35910 2936
subst 35849 1001 132 35610 35911
mp 35785 35833 35912
subst 1202 17 862 35913 11929
* 875 1013
+ 2044 35915
+ 35916 4278
= 35917 35751
imp 35918 89
all 35919
imp 35920 89
imp 35921 89
all 35922
imp 35923 89
* 763 1013
+ 17 35925
+ 35926 4278
= 35927 35628
imp 35928 89
all 35929
imp 35930 89
imp 35931 89
all 35932
imp 35933 89
imp 35934 89
imp 35924 35935
imp 35936 89
imp 35937 89
imp 35748 35938
imp 35939 89
= 35834 802
imp 35941 89
all 35942
imp 35943 89
+ 807 1001
= 728 35945
imp 35946 89
all 35947
imp 35948 89
imp 35949 89
imp 35944 35950
imp 35951 89
= 795 21477
imp 35953 89
all 35954
imp 35955 89
+ 21482 369
= 1113 35957
imp 35958 89
all 35959
imp 35960 89
imp 35961 89
imp 35956 35962
imp 35963 89
imp 35115 18717
imp 35964 35965
= 174 21500
imp 35967 89
all 35968
imp 35969 89
+ 21505 17
= 1125 35971
imp 35972 89
all 35973
imp 35974 89
imp 35975 89
imp 35970 35976
imp 35977 89
imp 21513 109
imp 35978 35979
all 35980
spec 35698 132 35719
spec 35981 117 35982
spec 35966 878 35983
mp 815 35984 2936
* 6 728
s 35986
= 35865 35987
imp 35988 89
all 35989
imp 35990 89
* 1 35987
+ 35992 1013
= 1113 35993
imp 35994 89
all 35995
imp 35996 89
imp 35997 89
imp 35991 35998
imp 35999 89
* 8087 1560
s 36001
= 35834 36002
imp 36003 89
all 36004
imp 36005 89
* 1 36002
+ 36007 1001
= 796 36008
imp 36009 89
all 36010
imp 36011 89
imp 36012 89
imp 36006 36013
imp 36014 89
* 31230 796
s 36016
= 7 36017
imp 36018 89
all 36019
imp 36020 89
* 1 36017
+ 36022 5
= 1394 36023
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
imp 36021 36028
imp 36029 89
* 31230 728
s 36031
= 7 36032
imp 36033 89
all 36034
imp 36035 89
* 1 36032
+ 36037 5
= 1113 36038
imp 36039 89
all 36040
imp 36041 89
imp 36042 89
imp 36036 36043
imp 36044 89
imp 36030 36045
imp 35874 36046
spec 35075 1001 2936
spec 36047 878 36048
mp 35869 36049 35909
mp 36015 36050 2936
subst 36000 1001 132 35610 36051
mp 35952 35985 36052
subst 2461 117 878 36053 7358
* 875 1001
+ 35925 36055
+ 36056 3132
+ 878 3134
= 36057 36058
imp 36059 89
all 36060
imp 36061 89
imp 36062 89
all 36063
imp 36064 89
* 763 1001
+ 1013 36066
+ 36067 3132
+ 862 3134
= 36068 36069
imp 36070 89
all 36071
imp 36072 89
imp 36073 89
all 36074
imp 36075 89
imp 36076 89
imp 36065 36077
imp 36078 89
= 35593 2983
imp 36080 89
all 36081
imp 36082 89
= 7970 2983
imp 36084 89
all 36085
imp 36086 89
imp 36087 89
imp 36083 36088
imp 36089 89
mp 36090 2936 2936
mp 36079 36091 2936
intro 36092
subst 35940 878 117 36054 36093
subst 35773 862 17 35914 36094
subst 35641 1394 5 35742 36095
subst 34755 796 1 35613 36096
mp 3157 2936 36097
intro 36098
mp 34647 35495 36099
intro 36100
dne 36101
intro 36102
intro 36103
intro 36104
intro 36105
intro 36106
gen 36107
gen 36108
gen 36109
gen 36110
gen 36111
mp 19252 2936 36112
mp 33936 2936 2936
mp 33948 36114 2936
intro 36115
mp 33951 36113 36116
intro 36117
mp 33954 34645 36118
intro 36119
mp 33957 34614 36120
intro 36121
mp 33960 34580 36122
intro 36123
mp 34578 34579 36124
intro 36125
mp 34470 34471 36126
intro 36127
mp 34428 34429 36128
intro 36129
intro 36130
mp 34201 2936 2936
intro 36132
intro 36133
mp 34203 2936 36134
intro 36135
dne 36136
mp 34201 36131 36137
intro 36138
mp 33948 2936 2936
intro 36140
intro 36141
mp 34203 2936 36142
intro 36143
dne 36144
mp 33948 36139 36145
intro 36146
mp 34204 36147 2936
mp 34371 2936 36148
intro 36149
gen 36150
mp 34206 2936 36151
intro 36152
dne 36153
mp 34305 2936 36154
intro 36155
gen 36156
mp 34209 34239 36157
intro 36158
dne 36159
intro 36160
mp 33991 2936 2936
intro 36162
intro 36163
mp 33993 2936 36164
intro 36165
dne 36166
mp 33991 36161 36167
intro 36168
mp 33984 2936 2936
intro 36170
intro 36171
mp 33993 2936 36172
intro 36173
dne 36174
mp 33984 36169 36175
intro 36176
mp 33994 36177 2936
mp 34194 2936 36178
intro 36179
gen 36180
mp 33996 2936 36181
intro 36182
dne 36183
mp 34128 2936 36184
intro 36185
gen 36186
mp 33999 34067 36187
intro 36188
dne 36189
intro 36190
mp 1438 2936 2936
intro 36192
intro 36193
mp 1440 2936 36194
intro 36195
dne 36196
mp 1438 36191 36197
intro 36198
mp 1421 2936 2936
intro 36200
intro 36201
mp 1440 2936 36202
intro 36203
dne 36204
mp 1421 36199 36205
intro 36206
mp 1441 2936 2936
intro 36208
intro 36209
mp 1443 2936 36210
intro 36211
dne 36212
mp 1441 36207 36213
intro 36214
mp 1404 2936 2936
intro 36216
intro 36217
mp 1443 2936 36218
intro 36219
dne 36220
mp 1404 36215 36221
intro 36222
mp 1444 2936 2936
intro 36224
intro 36225
mp 1446 2936 36226
intro 36227
dne 36228
mp 1444 36223 36229
intro 36230
mp 1446 2936 31762
intro 36232
dne 36233
mp 794 36231 36234
intro 36235
mp 1447 2936 2936
intro 36237
intro 36238
mp 1449 2936 36239
intro 36240
dne 36241
mp 1447 36236 36242
intro 36243
mp 1449 2936 31778
intro 36245
dne 36246
mp 779 36244 36247
intro 36248
mp 1450 36249 2936
mp 33972 2936 36250
intro 36251
gen 36252
mp 1452 2936 36253
intro 36254
dne 36255
mp 33924 2936 36256
intro 36257
gen 36258
mp 1455 2936 36259
intro 36260
dne 36261
mp 19118 2936 36262
intro 36263
gen 36264
mp 1458 2936 36265
intro 36266
dne 36267
mp 33888 2936 36268
intro 36269
gen 36270
mp 1461 2936 36271
intro 36272
dne 36273
intro 36274
intro 36275
intro 36276
gen 36277
gen 36278
gen 36279
gen 36280
gen 36281
gen 36282
mp 1559 33852 36283
intro 36284
* 875 5
+ 2044 36286
= 1 36287
imp 10658 36288
+ 1243 5
= 36290 2034
imp 36291 89
all 36292
imp 36293 89
imp 36294 89
imp 1269 36295
imp 36296 89
imp 364 36297
imp 36298 89
imp 36289 36299
imp 36300 89
imp 36301 89
all 36302
= 1 2034
imp 1221 36304
= 1224 11463
imp 36306 89
all 36307
imp 36308 89
imp 36309 89
imp 384 36310
imp 36311 89
imp 231 36312
imp 36313 89
imp 36305 36314
imp 36315 89
imp 36316 89
all 36317
imp 36318 89
* 763 5
* 875 1
+ 36320 36321
spec 1239 36322 2936
spec 36319 17 36323
= 24595 1465
imp 36325 89
all 36326
imp 36327 89
imp 36328 89
all 36329
imp 36330 89
imp 28838 89
imp 36331 36332
imp 36333 89
imp 36334 89
imp 980 36335
imp 36336 89
imp 36337 89
all 36338
imp 36339 89
imp 36340 89
all 36341
imp 36342 89
= 1 2045
imp 10663 36344
= 982 11472
imp 36346 89
all 36347
imp 36348 89
imp 36349 89
imp 1310 36350
imp 36351 89
imp 20422 36352
imp 36353 89
imp 36345 36354
imp 36355 89
imp 36356 89
all 36357
= 1 11472
imp 1221 36359
= 1224 891
imp 36361 89
all 36362
imp 36363 89
imp 36364 89
imp 384 36365
imp 36366 89
imp 231 36367
imp 36368 89
imp 36360 36369
imp 36370 89
imp 36371 89
all 36372
imp 36373 89
+ 17 36320
spec 1239 36375 2936
spec 36374 117 36376
imp 2649 89
imp 2602 36378
imp 36379 89
imp 36380 89
all 36381
imp 36382 89
imp 36383 89
all 36384
imp 36385 89
imp 2028 978
imp 36387 89
= 24595 2047
imp 36389 89
all 36390
imp 36391 89
imp 36392 89
all 36393
imp 36394 89
imp 36395 36332
imp 36396 89
imp 36397 89
imp 36388 36398
imp 36399 89
imp 36400 89
all 36401
imp 36402 89
spec 36384 5 2936
spec 36401 1 2936
+ 981 17
= 36406 11463
imp 36407 89
all 36408
imp 36409 89
imp 36410 89
imp 516 36411
= 5 2034
imp 10663 36413
imp 36412 89
imp 20422 36415
imp 36416 89
imp 36414 36417
mp 36416 2936 2936
intro 36419
intro 36420
mp 36418 2936 36421
intro 36422
dne 36423
mp 20422 36424 2936
mp 516 2936 2936
intro 36426
intro 36427
mp 36412 36425 36428
intro 36429
dne 36430
mp 516 2936 36431
mp 36353 2936 2936
intro 36433
intro 36434
mp 36355 2936 36435
intro 36436
dne 36437
mp 20422 36438 2936
mp 1310 2936 2936
intro 36440
intro 36441
mp 36351 36439 36442
intro 36443
dne 36444
mp 1310 36432 36445
intro 36446
mp 1357 2936 36447
= 24603 2047
imp 36449 89
all 36450
imp 36451 89
imp 36452 89
all 36453
imp 36454 89
imp 24522 36455
spec 24620 5 24621
spec 36456 2034 36457
imp 36418 89
= 369 0
= 1 11463
imp 36460 36461
= 3096 877
imp 36463 89
all 36464
imp 36465 89
imp 36466 89
imp 977 36467
imp 36468 89
imp 3399 36469
imp 36470 89
imp 36462 36471
imp 36472 89
imp 36473 24610
= 1 877
imp 1221 36475
= 1224 11441
imp 36477 89
all 36478
imp 36479 89
imp 36480 89
imp 384 36481
imp 36482 89
imp 231 36483
imp 36484 89
imp 36476 36485
imp 36486 89
+ 2605 245
= 1342 36488
imp 36489 89
all 36490
imp 36491 89
imp 36492 89
all 36493
imp 36494 89
imp 36487 36495
all 36496
spec 1353 2034 2936
spec 36497 132 36498
spec 36474 5 36499
mp 36459 36500 2936
mp 24506 36458 36501
mp 1368 2936 36502
+ 891 1360
= 3704 36504
imp 36505 89
all 36506
imp 36507 89
imp 36508 89
all 36509
imp 36510 89
= 32328 1474
imp 36512 89
all 36513
imp 36514 89
imp 36515 89
all 36516
imp 36517 89
= 24603 1465
imp 36519 89
all 36520
imp 36521 89
imp 36522 89
all 36523
imp 36524 89
imp 36518 36525
spec 24620 1 24621
spec 36526 2045 36527
imp 36460 36359
= 3096 891
imp 36530 89
all 36531
imp 36532 89
imp 36533 89
imp 977 36534
imp 36535 89
imp 3399 36536
imp 36537 89
imp 36529 36538
imp 36539 89
+ 11450 1081
= 24603 36541
imp 36542 89
all 36543
imp 36544 89
imp 36545 89
all 36546
imp 36547 89
imp 36540 36548
= 1 891
imp 1221 36550
= 1224 11450
imp 36552 89
all 36553
imp 36554 89
imp 36555 89
imp 384 36556
imp 36557 89
imp 231 36558
imp 36559 89
imp 36551 36560
imp 36561 89
+ 2618 245
= 1342 36563
imp 36564 89
all 36565
imp 36566 89
imp 36567 89
all 36568
imp 36569 89
imp 36562 36570
all 36571
spec 1353 2045 2936
spec 36572 132 36573
spec 36549 1 36574
mp 36356 36575 2936
mp 36511 36528 36576
mp 1377 36503 36577
intro 36578
mp 1380 36448 36579
intro 36580
mp 1383 36405 36581
intro 36582
mp 36403 36404 36583
intro 36584
mp 36386 2936 36585
intro 36586
gen 36587
mp 36358 36377 36588
intro 36589
dne 36590
mp 36343 2936 36591
intro 36592
gen 36593
mp 36303 36324 36594
intro 36595
dne 36596
intro 36597
gen 36598
gen 36599
gen 36600
mp 1393 36285 36601
intro 36602
imp 1201 196
= 33199 132
imp 36605 89
imp 1269 36606
imp 36607 89
imp 36608 89
all 36609
imp 36610 89
imp 498 36611
imp 36612 89
imp 36604 36613
imp 36614 89
imp 36615 89
all 36616
= 1187 369
imp 36618 89
imp 428 36619
imp 36620 89
imp 36621 89
all 36622
imp 36623 89
imp 231 36624
imp 36625 89
imp 1287 36626
imp 36627 89
imp 36628 89
all 36629
imp 36630 89
spec 1295 17 2936
spec 36631 5 36632
+ 369 1243
= 1242 36634
imp 36635 89
all 36636
imp 36637 89
imp 36638 89
all 36639
imp 36640 89
spec 36639 1 2936
+ 117 31816
= 31818 36643
spec 1345 0 2936
= 1342 1
+ 153 17
= 36647 1
+ 132 32564
= 1 36649
= 36649 1
add0 117
law 36652
= 36649 133
refl 36643
law 36655
subst 36654 31816 0 32595 36656
subst 36651 32383 117 36653 36657
subst 36650 36643 117 36658 36656
imp 1201 2365
+ 245 17
= 36661 132
imp 36662 89
all 36663
imp 36664 89
imp 36665 89
imp 745 36666
imp 36667 89
imp 498 36668
imp 36669 89
imp 36660 36670
imp 36671 89
imp 10658 1221
= 152 369
imp 36674 89
imp 1310 36675
imp 36676 89
imp 36677 89
all 36678
imp 36679 89
imp 364 36680
imp 36681 89
imp 36673 36682
imp 36683 89
imp 10658 2461
= 36290 369
imp 36686 89
all 36687
imp 36688 89
imp 36689 89
imp 1269 36690
imp 36691 89
imp 364 36692
imp 36693 89
imp 36685 36694
imp 36695 89
imp 36696 36605
imp 36684 36697
imp 10663 1221
= 33015 517
imp 36700 89
imp 977 36701
imp 36702 89
imp 36703 89
all 36704
imp 36705 89
imp 20422 36706
imp 36707 89
imp 36699 36708
imp 36709 89
imp 10663 2271
= 982 517
imp 36712 89
all 36713
imp 36714 89
imp 36715 89
imp 1310 36716
imp 36717 89
imp 20422 36718
imp 36719 89
imp 36711 36720
imp 36721 89
imp 36722 1312
imp 36710 36723
all 36724
= 1270 524
imp 36726 89
imp 1269 36727
imp 36728 89
imp 36729 89
all 36730
imp 36731 89
imp 498 36732
imp 36733 89
imp 1265 36734
imp 36735 89
imp 1201 5306
= 1204 524
imp 36738 89
all 36739
imp 36740 89
imp 36741 89
imp 428 36742
imp 36743 89
imp 498 36744
imp 36745 89
imp 36737 36746
imp 36747 89
= 1187 517
imp 36748 36749
imp 36736 36750
all 36751
all 36752
spec 1340 117 2936
spec 36753 17 36754
spec 36725 1 36755
spec 36698 5 36756
mp 36615 36757 2936
mp 36672 36758 2936
subst 36648 117 36643 36659 36759
+ 29481 5
= 1 36647
= 36647 42
refl 1224
law 36764
subst 36763 70 29481 29524 36765
subst 36762 1224 36761 36766 36765
+ 5 29481
spec 3717 29481 3718
= 1342 25
refl 31818
law 36771
subst 36770 70 29481 29524 36772
subst 36646 36768 36761 36769 36773
subst 36646 36761 1224 36767 36774
subst 36646 1224 36643 36760 36775
mp 36644 36645 36776
intro 36777
mp 1347 36642 36778
intro 36779
mp 36641 2936 36780
intro 36781
gen 36782
mp 36617 36633 36783
intro 36784
dne 36785
intro 36786
gen 36787
gen 36788
gen 36789
mp 1354 36603 36790
intro 36791
imp 10658 1201
+ 1301 1
= 36794 369
imp 36795 89
imp 1310 36796
imp 36797 89
imp 36798 89
all 36799
imp 36800 89
imp 364 36801
imp 36802 89
imp 36793 36803
imp 36804 89
imp 36696 1274
imp 36805 36806
imp 364 36807
imp 36722 1315
imp 36710 36809
imp 20422 36810
all 36811
imp 36749 89
imp 428 36813
imp 36814 89
imp 36748 36815
imp 36736 36816
imp 498 36817
all 36818
all 36819
spec 1334 117 2936
spec 36820 17 36821
spec 36812 5 36822
spec 36808 1 36823
mp 498 36824 23381
mp 1281 36825 2936
mp 1215 36826 2936
mp 1188 2936 2936
intro 36828
intro 36829
mp 1190 36827 36830
intro 36831
dne 36832
mp 1188 2936 36833
intro 36834
= 450 1
mp 1203 2936 2936
intro 36837
intro 36838
mp 1214 2936 36839
intro 36840
dne 36841
mp 1201 36842 2936
spec 3 1 2936
= 450 13
= 353 1
* 0 5
spec 49 5 2936
= 353 29481
refl 69
law 36850
subst 36849 17 0 2936 36851
subst 36846 36847 0 36848 36852
refl 1187
law 36854
subst 36845 69 0 36853 36855
subst 36836 2 1 36844 36856
subst 36836 1 117 36843 36857
mp 1188 2936 36858
intro 36859
mp 8851 36835 36860
intro 36861
dne 36862
intro 36863
intro 36864
gen 36865
gen 36866
gen 36867
gen 36868
mp 1341 36792 36869
intro 36870
mp 1278 2936 2936
intro 36872
intro 36873
mp 1280 2936 36874
intro 36875
dne 36876
mp 498 36877 2936
= 450 132
imp 36879 89
imp 2246 36880
imp 36881 89
+ 1243 17
= 36883 369
imp 36884 89
all 36885
imp 36886 89
imp 36887 89
imp 2246 36888
imp 36889 89
imp 1300 36885
imp 36891 89
+ 29291 1
= 36893 517
imp 36894 89
imp 977 36895
imp 36896 89
imp 18815 2364
+ 1301 5
= 36899 369
imp 36900 89
imp 516 36901
imp 36902 89
+ 29291 17
= 36904 517
imp 36905 89
imp 2028 36906
imp 36907 89
= 32982 517
imp 36909 89
imp 977 36910
imp 36911 89
imp 36912 9178
imp 36908 36913
* 517 369
+ 36915 117
= 36916 524
imp 36917 89
imp 2584 36918
imp 36919 89
= 3545 524
imp 36921 89
imp 2599 36922
imp 36923 89
imp 7246 19834
imp 36925 89
imp 36924 36926
imp 36920 36927
all 36928
* 524 517
+ 36930 17
= 36931 695
imp 36932 89
imp 4152 36933
imp 36934 89
+ 1463 1
= 36936 695
imp 36937 89
imp 1077 36938
imp 36939 89
imp 36940 7269
imp 36935 36941
all 36942
all 36943
+ 29905 17
= 36945 728
imp 36946 89
imp 4187 36947
imp 36948 89
+ 2606 1
= 36950 728
imp 36951 89
imp 2506 36952
imp 36953 89
imp 36954 1320
imp 36949 36955
all 36956
all 36957
all 36958
= 1302 1113
imp 36960 89
imp 1300 36961
imp 36962 89
= 1311 1113
imp 36964 89
imp 1310 36965
imp 36966 89
imp 36967 1320
imp 36963 36968
all 36969
all 36970
all 36971
all 36972
spec 1327 369 2936
spec 36973 132 36974
spec 36959 117 36975
spec 36944 5 36976
spec 36929 1 36977
spec 36914 17 36978
mp 36903 36979 2936
mp 36892 36980 2936
mp 2363 2936 2936
intro 36982
intro 36983
mp 36898 36981 36984
intro 36985
dne 36986
subst 36897 5 17 36987 2936
intro 36988
mp 1300 2936 2936
mp 36884 36990 2936
intro 36991
mp 36892 36989 36992
mp 1306 2936 36993
intro 36994
gen 36995
mp 36886 2936 36996
intro 36997
dne 36998
intro 36999
mp 36887 2936 2936
intro 37001
intro 37002
mp 36889 2936 37003
intro 37004
dne 37005
mp 36887 37000 37006
intro 37007
mp 2246 2936 2936
intro 37009
intro 37010
mp 36889 2936 37011
intro 37012
dne 37013
mp 2246 37008 37014
intro 37015
imp 10658 2272
imp 364 36890
imp 37018 89
imp 37017 37019
mp 37018 2936 2936
intro 37021
intro 37022
mp 37020 2936 37023
intro 37024
dne 37025
mp 364 37026 2936
mp 36890 37016 37027
intro 37028
mp 1271 2936 2936
intro 37030
intro 37031
mp 1273 2936 37032
intro 37033
dne 37034
mp 1271 37029 37035
intro 37036
mp 1269 2936 2936
intro 37038
intro 37039
mp 1273 2936 37040
intro 37041
dne 37042
mp 1269 37037 37043
intro 37044
mp 1274 37045 2936
mp 36882 2936 37046
intro 37047
gen 37048
mp 1276 36878 37049
intro 37050
dne 37051
intro 37052
intro 37053
intro 37054
gen 37055
gen 37056
gen 37057
gen 37058
mp 1335 36871 37059
intro 37060
= 369 198
imp 37062 89
all 37063
spec 226 132 2936
= 221 290
imp 37066 89
all 37067
imp 37068 89
= 221 566
imp 37070 89
all 37071
imp 37072 89
imp 4381 225
imp 37073 37074
spec 2958 173 2959
spec 37075 132 37076
imp 102 243
spec 180 0 2936
spec 37078 17 37079
mp 23374 37080 23376
mp 37069 37077 37081
intro 36990
intro 37083
mp 1305 2936 37084
intro 37085
dne 37086
mp 1300 37082 37087
mp 20422 37065 37088
= 567 6
imp 37090 89
all 37091
imp 37092 89
* 198 132
+ 37094 117
= 37095 517
imp 37096 89
imp 37093 37097
imp 37098 89
* 198 17
+ 37100 5
= 37101 517
imp 37102 89
imp 178 37103
imp 37104 89
= 118 369
imp 37106 89
all 37107
imp 37108 89
= 4117 117
imp 37110 89
all 37111
imp 37112 89
= 8 517
imp 37114 89
all 37115
imp 37116 89
imp 37117 7225
imp 35478 37118
spec 219 132 2936
spec 37119 17 37120
= 670 173
imp 37122 89
all 37123
imp 37124 89
* 6 117
+ 37126 17
= 37127 524
+ 58 132
= 37129 524
imp 37130 368
imp 37128 37131
imp 37125 37132
= 567 290
imp 37134 89
all 37135
imp 37136 89
* 173 5
+ 37138 117
= 37139 695
* 173 1
+ 37141 369
= 37142 695
imp 37143 209
imp 37140 37144
imp 37137 37145
all 37146
= 795 566
imp 37148 89
all 37149
imp 37150 89
* 290 5
+ 37152 132
= 37153 728
= 592 728
imp 37155 209
imp 37154 37156
imp 37151 37157
all 37158
all 37159
= 574 1113
= 577 1113
imp 37162 209
imp 37161 37163
imp 572 37164
all 37165
all 37166
all 37167
= 574 1125
= 577 1125
imp 37170 209
imp 37169 37171
imp 572 37172
all 37173
all 37174
all 37175
all 37176
spec 586 517 2936
spec 37177 1 37178
spec 37168 5 37179
spec 37160 117 37180
spec 37147 17 37181
spec 37133 132 37182
mp 178 37183 2936
mp 37102 37184 2936
mp 37096 37185 2936
mp 37113 37121 37186
= 795 173
imp 37188 89
all 37189
imp 37190 89
* 6 369
+ 37192 132
= 37193 524
+ 58 17
= 37195 524
imp 37196 37117
imp 37194 37197
imp 37191 37198
= 918 290
imp 37200 89
all 37201
imp 37202 89
+ 37138 369
= 37204 695
+ 37141 117
= 37206 695
imp 37207 209
imp 37205 37208
imp 37203 37209
all 37210
= 1423 566
imp 37212 89
all 37213
imp 37214 89
+ 37152 517
= 37216 728
imp 37217 37156
imp 37215 37218
all 37219
all 37220
spec 37168 117 37179
spec 37221 5 37222
spec 37211 132 37223
spec 37199 17 37224
mp 37093 37225 2936
mp 37096 37226 2936
mp 37102 37227 2936
mp 37109 37187 37228
mp 2700 2936 37229
+ 37094 5
= 37095 37231
= 12619 42
imp 37233 2700
= 13785 13
imp 37235 7246
all 37236
spec 46 117 2936
spec 37237 5 37238
spec 37234 37094 37239
= 37193 1
= 37127 37195
subst 2271 132 17 37229 7415
refl 37101
law 37244
subst 37242 17 132 37243 37245
= 1 37127
subst 37247 37101 517 2936 37245
subst 5412 37101 37231 37246 37248
subst 37241 517 37231 37249 2936
mp 37232 37240 37250
mp 1316 37230 37251
intro 37252
intro 37253
mp 37102 2936 2936
intro 37255
intro 37256
mp 37104 2936 37257
intro 37258
dne 37259
mp 37102 37254 37260
intro 37261
mp 178 2936 2936
intro 37263
intro 37264
mp 37104 2936 37265
intro 37266
dne 37267
mp 178 37262 37268
intro 37269
+ 13996 17
= 37271 524
imp 37272 89
imp 5496 37273
imp 37274 89
subst 37275 369 198 2936 2936
mp 37105 37270 37276
intro 37277
mp 37096 2936 2936
intro 37279
intro 37280
mp 37098 2936 37281
intro 37282
dne 37283
mp 37096 37278 37284
intro 37285
mp 37093 2936 2936
intro 37287
intro 37288
mp 37098 2936 37289
intro 37290
dne 37291
mp 37093 37286 37292
intro 37293
+ 3706 132
= 37295 524
imp 37296 89
imp 4112 37297
imp 37298 89
subst 37299 369 198 2936 2936
mp 37099 37294 37300
mp 11486 2936 37301
intro 37302
gen 37303
mp 37064 37089 37304
intro 37305
dne 37306
intro 37307
intro 37308
gen 37309
gen 37310
gen 37311
gen 37312
gen 37313
gen 37314
mp 1328 37061 37315
intro 37316
= 1187 132
imp 37318 89
imp 428 37319
imp 37320 89
imp 37321 89
all 37322
imp 37323 89
imp 37324 89
all 37325
imp 37326 89
imp 225 37327
spec 1199 5 2936
spec 37328 1 37329
mp 225 37330 33233
imp 36617 89
imp 10658 196
imp 1315 89
all 37334
imp 37335 89
imp 364 37336
imp 37337 89
imp 37333 37338
imp 37339 89
imp 37340 89
all 37341
imp 37342 89
spec 37341 5 2936
imp 1274 36805
imp 1315 36710
all 37346
imp 36815 36736
all 37348
all 37349
spec 1285 117 2936
spec 37350 17 37351
spec 37347 5 37352
spec 37345 1 37353
mp 1191 37354 2936
mp 1281 37344 37355
intro 37356
mp 37343 2936 37357
intro 37358
gen 37359
mp 1193 2936 37360
intro 37361
dne 37362
mp 37332 2936 37363
intro 37364
gen 37365
mp 1196 37331 37366
intro 37367
dne 37368
mp 1294 2936 37369
intro 37370
= 0 0
imp 196 37372
+ 31824 1
= 37374 17
imp 37375 89
imp 384 37376
imp 37377 89
imp 37378 89
all 37379
imp 37380 89
imp 225 37381
imp 37382 89
imp 37373 37383
imp 37384 89
spec 1292 0 2936
intro 3543
mp 37373 2936 37387
spec 3387 1 3388
mp 225 37389 2936
mp 3374 37390 5457
intro 37391
dne 37392
intro 37393
mp 37382 37388 37394
intro 37395
mp 37385 37386 37396
intro 37397
mp 1294 2936 37398
intro 37399
mp 197 37371 37400
intro 37401
dne 37402
gen 37403
gen 37404
mp 1296 37317 37405
intro 37406
spec 3387 17 3388
= 221 173
imp 37409 89
all 37410
imp 37411 89
imp 191 225
imp 37412 37413
spec 2958 198 2959
spec 37414 17 37415
spec 37078 1 37079
mp 102 37417 5405
mp 243 37416 37418
mp 428 2936 2936
intro 37420
intro 37421
mp 1190 2936 37422
intro 37423
dne 37424
mp 428 37419 37425
mp 498 37408 37426
mp 23369 37427 20470
intro 37428
dne 37429
intro 37430
mp 1265 2936 37431
spec 1275 1 2936
mp 1191 37433 2936
intro 37434
intro 37435
mp 1278 37432 37436
intro 37437
intro 37438
gen 37439
gen 37440
gen 37441
gen 37442
mp 1286 37407 37443
intro 37444
= 2075 32089
imp 37446 89
all 37447
imp 37448 89
imp 37449 89
all 37450
imp 37451 89
+ 369 1360
= 29086 37453
imp 37454 89
all 37455
imp 37456 89
imp 37457 89
all 37458
imp 37459 89
spec 37458 1 2936
= 1244 1242
spec 37447 5 2936
+ 132 29340
= 1 37464
refl 1242
law 37466
subst 37465 1242 1244 2936 37467
mp 37462 37463 37468
intro 37469
mp 37449 37461 37470
intro 37471
mp 37460 2936 37472
intro 37473
gen 37474
mp 1247 2936 37475
intro 37476
dne 37477
mp 37452 2936 37478
intro 37479
gen 37480
mp 1250 2936 37481
intro 37482
dne 37483
intro 37484
gen 37485
gen 37486
gen 37487
mp 1264 37445 37488
intro 37489
imp 1215 89
all 37491
imp 37492 89
imp 36696 89
all 37494
imp 37495 89
spec 37494 1 2936
imp 1274 36696
imp 1315 36722
all 37499
imp 36815 36748
all 37501
all 37502
spec 1219 117 2936
spec 37503 17 37504
spec 37500 5 37505
spec 37498 1 37506
mp 1191 37507 2936
mp 1215 37497 37508
intro 37509
mp 37496 2936 37510
intro 37511
gen 37512
mp 1193 2936 37513
intro 37514
dne 37515
mp 37493 2936 37516
intro 37517
gen 37518
mp 1196 37331 37519
intro 37520
dne 37521
mp 1238 2936 37522
intro 37523
imp 196 22615
+ 59 17
= 37526 17
imp 37527 89
all 37528
imp 37529 89
imp 37530 89
imp 191 37531
imp 37532 89
imp 225 37533
imp 37534 89
imp 37525 37535
imp 37536 89
spec 1236 5 2936
mp 37525 2936 22622
mp 37534 37539 37394
intro 37540
mp 37537 37538 37541
intro 37542
mp 1238 2936 37543
intro 37544
mp 197 37524 37545
intro 37546
dne 37547
gen 37548
gen 37549
mp 1240 37490 37550
intro 37551
mp 1203 2936 37431
mp 428 2936 37425
spec 1206 5 2936
mp 1190 2936 36830
intro 37556
dne 37557
mp 1188 37555 37558
intro 37559
mp 1208 37554 37560
intro 37561
intro 37562
mp 1212 37553 37563
intro 37564
intro 37565
gen 37566
gen 37567
gen 37568
gen 37569
mp 1220 37552 37570
intro 37571
spec 226 1 2936
mp 225 37573 2936
imp 36611 89
all 37575
imp 37576 89
imp 36624 89
all 37578
imp 37579 89
subst 1222 5 198 2936 18784
+ 37141 5
= 37582 132
imp 37583 89
all 37584
imp 37585 89
imp 37586 89
imp 22642 37587
imp 37588 89
imp 37589 89
all 37590
spec 307 1 2936
spec 306 17 37592
+ 37152 1
= 37594 369
imp 37595 89
imp 2411 37596
imp 37597 89
imp 37598 89
all 37599
imp 37600 89
imp 37601 89
all 37602
imp 37603 89
+ 573 1
= 37605 517
imp 37606 89
imp 21529 37607
imp 37608 89
imp 37609 89
all 37610
imp 37611 89
imp 37612 89
all 37613
imp 37614 89
spec 37613 1 2936
imp 591 37584
imp 37617 89
spec 37599 5 2936
mp 591 2936 2936
mp 37583 37620 2936
intro 37621
mp 37618 37619 37622
intro 37623
mp 37601 37616 37624
intro 37625
mp 37615 2936 37626
intro 37627
gen 37628
mp 37585 2936 37629
intro 37630
dne 37631
intro 37632
mp 37586 2936 2936
intro 37634
intro 37635
mp 37588 2936 37636
intro 37637
dne 37638
mp 37586 37633 37639
intro 37640
mp 22642 2936 2936
intro 37642
intro 37643
mp 37588 2936 37644
intro 37645
dne 37646
mp 22642 37641 37647
intro 37648
mp 37589 37649 2936
mp 37604 2936 37650
intro 37651
gen 37652
mp 37591 37593 37653
intro 37654
dne 37655
subst 37580 198 5 37581 37656
mp 37577 2936 37657
intro 37658
gen 37659
mp 201 37574 37660
intro 37661
dne 37662
intro 37663
gen 37664
gen 37665
mp 1200 37572 37666
intro 37667
= 51 772
imp 37669 89
all 37670
imp 37671 89
imp 37672 89
imp 770 37673
imp 37674 89
= 51 808
imp 37676 89
all 37677
imp 37678 89
imp 37679 89
imp 806 37680
imp 37681 89
= 51 839
imp 37683 89
all 37684
imp 37685 89
imp 37686 89
imp 837 37687
imp 37688 89
+ 877 3811
= 37690 12186
imp 37691 89
all 37692
imp 37693 89
imp 37694 89
all 37695
imp 37696 89
+ 891 3811
= 37698 12117
imp 37699 89
all 37700
imp 37701 89
imp 37702 89
all 37703
imp 37704 89
imp 37705 89
imp 37697 37706
imp 37707 89
imp 37708 89
imp 3046 37709
imp 37710 89
imp 861 37711
imp 37689 37712
imp 830 37713
imp 37682 37714
imp 1112 37715
all 37716
all 37717
all 37718
all 37719
all 37720
imp 37675 1162
imp 37722 89
imp 37723 89
imp 37721 37724
imp 37725 89
imp 37726 89
imp 794 37727
imp 37728 89
imp 37729 89
imp 37675 37730
imp 37731 89
imp 37732 89
all 37733
imp 37734 89
imp 37735 89
all 37736
imp 37737 89
imp 37738 89
all 37739
imp 37740 89
spec 1183 51 2936
s 23978
= 764 37743
imp 37744 89
all 37745
imp 37746 89
* 1 37743
+ 37748 51
= 51 37749
imp 37750 89
all 37751
imp 37752 89
imp 37753 89
imp 37747 37754
imp 37755 89
* 568 51
s 37757
= 567 37758
imp 37759 89
all 37760
imp 37761 89
* 1 37758
+ 37763 132
= 51 37764
imp 37765 89
all 37766
imp 37767 89
imp 37768 89
imp 37762 37769
imp 37770 89
* 831 51
s 37772
= 174 37773
imp 37774 89
all 37775
imp 37776 89
* 1 37773
+ 37778 17
= 51 37779
imp 37780 89
all 37781
imp 37782 89
imp 37783 89
imp 37777 37784
imp 37785 89
imp 861 33427
imp 37786 37787
imp 830 37788
imp 37771 37789
imp 1112 37790
all 37791
all 37792
all 37793
all 37794
all 37795
imp 37756 1162
imp 37797 89
imp 37798 89
imp 37796 37799
imp 37800 89
imp 37801 89
imp 794 37802
imp 37803 89
imp 37804 89
imp 37756 37805
imp 37806 89
imp 37807 89
all 37808
imp 37809 89
imp 37810 89
all 37811
imp 37812 89
spec 37739 51 2936
= 0 787
imp 37815 89
all 37816
imp 37817 89
imp 37818 89
imp 785 37819
imp 37820 89
= 0 823
imp 37822 89
all 37823
imp 37824 89
imp 37825 89
imp 821 37826
imp 37827 89
= 0 854
imp 37829 89
all 37830
imp 37831 89
imp 37832 89
imp 852 37833
imp 37834 89
imp 2698 89
imp 2602 37836
imp 37837 89
imp 37835 37838
imp 37786 37839
imp 37828 37840
imp 37771 37841
imp 1112 37842
all 37843
all 37844
all 37845
all 37846
all 37847
imp 37821 89
imp 37756 37849
imp 37850 89
imp 37851 89
imp 37848 37852
imp 37853 89
imp 37854 89
imp 37821 37855
imp 37856 89
imp 37857 89
imp 37756 37858
imp 37859 89
imp 37860 89
all 37861
imp 37862 89
spec 37811 0 2936
= 221 37743
imp 37865 89
all 37866
imp 37867 89
+ 37748 0
= 0 37869
imp 37870 89
all 37871
imp 37872 89
imp 37873 89
imp 37868 37874
imp 37875 89
= 670 37758
imp 37877 89
all 37878
imp 37879 89
+ 37763 117
= 0 37881
imp 37882 89
all 37883
imp 37884 89
imp 37885 89
imp 37880 37886
imp 37887 89
= 7 37773
imp 37889 89
all 37890
imp 37891 89
+ 37778 5
= 0 37893
imp 37894 89
all 37895
imp 37896 89
imp 37897 89
imp 37892 37898
imp 37899 89
imp 37900 33390
imp 37786 37901
imp 37888 37902
imp 37771 37903
imp 1112 37904
all 37905
all 37906
all 37907
all 37908
all 37909
imp 37876 89
imp 37756 37911
imp 37912 89
imp 37913 89
imp 37910 37914
imp 37915 89
imp 37916 89
imp 37876 37917
imp 37918 89
imp 37919 89
imp 37756 37920
imp 37921 89
spec 37861 51 2936
+ 763 0
= 37924 37743
spec 37745 0 2936
= 37924 1
= 1 37743
= 37743 1
= 37743 198
refl 37743
law 37931
subst 37930 23978 51 23990 37932
subst 37929 763 3450 3508 37933
subst 37928 37743 3450 37934 37932
= 37924 4654
refl 37924
law 37937
subst 37936 763 3450 3508 37938
subst 37927 3481 3450 3485 37939
subst 37927 3450 37743 37935 37940
mp 37925 37926 37941
intro 37942
mp 37747 2936 37943
* 0 37743
+ 37945 51
= 51 37946
spec 37751 0 2936
= 1 37946
= 37946 1
+ 0 51
spec 3 51 2936
= 37946 4648
= 37945 1
* 0 3450
spec 49 3450 2936
= 37945 48
refl 37945
law 37958
subst 37957 37743 3450 37934 37959
subst 37954 37955 0 37956 37960
refl 37946
law 37962
subst 37953 37945 0 37961 37963
subst 37950 37951 51 37952 37964
subst 37949 37946 51 37965 37963
mp 37947 37948 37966
intro 37967
mp 37753 37944 37968
intro 37969
mp 37756 2936 37970
= 3450 37743
spec 37866 51 2936
mp 37972 37973 37935
intro 37974
mp 37868 2936 37975
+ 37945 0
= 0 37977
spec 37871 0 2936
= 1 37977
= 37977 1
+ 0 0
add0 0
law 37983
= 37977 4654
refl 37977
law 37986
subst 37985 37945 0 37961 37987
subst 37981 37982 0 37984 37988
subst 37980 37977 0 37989 37987
mp 37978 37979 37990
intro 37991
mp 37873 37976 37992
intro 37993
mp 37876 2936 37994
= 795 369
imp 37996 89
all 37997
imp 37998 89
spec 186 132 2936
= 2 369
imp 38001 89
all 38002
imp 38003 89
= 918 0
imp 38005 89
all 38006
imp 38007 89
imp 102 21904
imp 38008 38009
spec 21913 0 21914
spec 38010 132 38011
mp 1112 38012 2936
spec 102 132 2936
mp 38004 38013 38014
mp 37999 38000 38015
intro 38016
dne 38017
intro 38018
intro 38019
intro 38020
intro 38021
intro 38022
gen 38023
gen 38024
gen 38025
gen 38026
gen 38027
mp 37910 2936 38028
mp 37876 37971 37994
intro 38030
mp 37913 38029 38031
intro 38032
mp 37916 37995 38033
intro 38034
mp 37919 37971 38035
intro 38036
mp 37922 37923 38037
intro 38038
mp 37863 37864 38039
intro 38040
mp 37813 37814 38041
intro 38042
mp 37741 37742 38043
intro 38044
gen 38045
mp 1186 37668 38046
intro 38047
imp 22642 998
all 38049
imp 2407 1096
all 38051
all 38052
imp 38053 89
all 38054
imp 38055 89
imp 38056 89
all 38057
imp 38058 89
imp 38050 38059
imp 1106 38060
all 38061
imp 800 18663
all 38063
all 38064
all 38065
all 38066
all 38067
imp 38068 953
imp 38069 89
imp 38070 89
imp 794 38071
imp 38072 89
imp 38073 89
imp 779 38074
imp 38075 89
imp 38076 89
all 38077
imp 38078 89
imp 38079 89
all 38080
imp 38081 89
imp 38082 89
all 38083
imp 38084 89
imp 38085 89
all 38086
imp 38087 89
= 173 36290
imp 38089 89
imp 1357 38090
imp 38091 89
imp 38092 89
imp 38088 38093
imp 38094 89
imp 38095 89
all 38096
imp 38097 89
imp 38098 89
all 38099
imp 38100 89
imp 38101 89
all 38102
imp 38103 89
imp 20368 38104
all 38105
imp 332 3109
imp 20414 38107
all 38108
all 38109
imp 38110 89
all 38111
imp 38112 89
imp 38113 89
all 38114
imp 38115 89
imp 38106 38116
ind 1106
imp 22685 995
imp 20414 38119
all 38120
all 38121
imp 38122 89
all 38123
imp 38124 89
spec 38114 0 2936
imp 22708 38101
imp 20414 38127
all 38128
all 38129
spec 38123 0 2936
mp 38130 38131 22748
intro 38132
mp 38125 38126 38133
intro 38134
intro 38135
mp 38117 38118 38136
imp 294 3112
spec 38138 1 2936
mp 22642 38139 22767
intro 38140
gen 38141
mp 1000 2936 38142
imp 2423 3061
all 38144
all 38145
imp 38146 89
all 38147
imp 38148 89
imp 38149 89
all 38150
imp 38151 89
imp 22784 3203
all 38153
all 38154
imp 38155 89
all 38156
imp 38157 89
imp 38158 89
all 38159
imp 38160 89
imp 2917 3101
imp 38162 89
imp 38163 89
all 38164
imp 38165 89
imp 38166 89
all 38167
imp 38168 89
imp 38169 89
all 38170
imp 2411 3117
spec 38172 17 2936
mp 22826 38173 22832
imp 332 4358
imp 7565 38175
all 38176
all 38177
imp 38178 89
all 38179
imp 38180 89
imp 38181 89
all 38182
imp 38183 89
imp 332 4966
imp 5486 38185
all 38186
all 38187
imp 38188 89
all 38189
imp 38190 89
imp 38191 89
all 38192
imp 38193 89
imp 800 5092
all 38195
all 38196
all 38197
all 38198
all 38199
imp 38200 953
imp 38201 89
imp 38202 89
imp 794 38203
imp 38204 89
imp 38205 89
imp 779 38206
imp 38207 89
imp 38208 89
all 38209
imp 38210 89
imp 38211 89
all 38212
imp 38213 89
imp 38214 89
all 38215
imp 38216 89
imp 38217 89
all 38218
imp 38219 89
imp 38220 5125
imp 38221 89
imp 38222 89
all 38223
imp 38224 89
imp 38225 89
all 38226
imp 38227 89
imp 332 38228
imp 20978 38229
all 38230
all 38231
imp 38232 89
all 38233
imp 38234 89
imp 38235 89
all 38236
imp 38237 89
imp 4144 4966
imp 5486 38239
all 38240
all 38241
imp 38242 89
all 38243
imp 38244 89
spec 38236 5 2936
spec 38243 1 2936
imp 9824 4958
imp 38248 89
imp 38249 89
all 38250
imp 38251 89
imp 38252 89
all 38253
imp 38254 89
imp 2270 38255
imp 4187 38256
imp 737 38228
imp 1117 38258
all 38259
spec 38260 5 2936
spec 38257 1 38261
mp 1073 38262 2936
mp 533 38263 23119
intro 38264
mp 1073 38265 23132
mp 4358 2936 38266
intro 38267
imp 1564 4926
all 38269
all 38270
all 38271
all 38272
all 38273
imp 38274 1645
imp 38275 89
imp 38276 89
imp 794 38277
imp 38278 89
imp 38279 89
imp 779 38280
imp 38281 89
imp 38282 89
all 38283
imp 38284 89
imp 38285 89
all 38286
imp 38287 89
imp 38288 89
all 38289
imp 38290 89
imp 38291 89
all 38292
imp 38293 89
= 290 4953
imp 38295 89
imp 1805 38296
imp 38297 89
imp 38298 89
imp 38294 38299
imp 38300 89
imp 38301 89
all 38302
imp 38303 89
imp 38304 89
all 38305
imp 38306 89
imp 19327 4958
imp 38308 89
imp 38309 89
all 38310
imp 38311 89
imp 38312 89
all 38313
imp 38314 89
subst 38315 132 1 23294 2936
subst 38307 524 5 23147 38316
mp 4358 2936 38317
intro 38318
mp 21458 38268 38319
intro 38320
dne 38321
intro 38322
intro 38323
gen 38324
gen 38325
mp 38178 38247 38326
intro 38327
mp 38245 38246 38328
intro 38329
intro 38330
mp 22868 38331 23316
intro 38332
mp 22864 38333 23324
intro 38334
mp 22871 38335 2936
mp 38238 2936 38336
intro 38337
gen 38338
mp 22873 2936 38339
intro 38340
dne 38341
mp 38194 2936 38342
intro 38343
gen 38344
mp 22876 22940 38345
intro 38346
dne 38347
mp 38184 2936 38348
intro 38349
gen 38350
mp 38171 38174 38351
intro 38352
dne 38353
mp 38161 2936 38354
intro 38355
gen 38356
mp 1101 2936 38357
intro 38358
dne 38359
mp 38152 2936 38360
intro 38361
gen 38362
mp 1104 38143 38363
intro 38364
dne 38365
intro 38366
intro 38367
gen 38368
mp 38062 38137 38369
gen 38370
mp 1108 38048 38371
intro 38372
imp 2270 89
all 38374
imp 737 89
all 38376
imp 38377 89
= 1113 325
imp 38379 89
all 38380
imp 38381 89
imp 38382 89
imp 314 38383
imp 38384 89
imp 38385 89
all 38386
imp 38387 89
all 38388
spec 342 517 2936
spec 38389 369 38390
spec 38378 5 38391
= 174 389
imp 38393 89
all 38394
imp 38395 89
+ 20506 17
= 517 38397
imp 38398 89
all 38399
imp 38400 89
imp 38401 89
imp 38396 38402
imp 38403 89
= 174 5014
imp 38405 89
all 38406
imp 38407 89
+ 5019 17
= 524 38409
imp 38410 89
all 38411
imp 38412 89
imp 38413 89
imp 38408 38414
imp 38415 89
= 7 5014
imp 38417 89
all 38418
imp 38419 89
+ 5019 5
= 524 38421
imp 38422 89
all 38423
imp 38424 89
imp 38425 89
imp 38420 38426
imp 38427 89
imp 38428 109
imp 38416 38429
= 174 5037
imp 38431 89
all 38432
imp 38433 89
+ 5042 17
= 695 38435
imp 38436 89
all 38437
imp 38438 89
imp 38439 89
imp 38434 38440
imp 38441 89
imp 5050 109
imp 38442 38443
all 38444
imp 20759 109
imp 21719 38446
all 38447
all 38448
= 1113 467
imp 38450 89
all 38451
imp 38452 89
imp 38453 89
imp 465 38454
imp 38455 89
= 1113 622
imp 38457 89
all 38458
imp 38459 89
imp 38460 89
imp 621 38461
imp 38462 89
imp 38463 109
imp 38456 38464
all 38465
all 38466
all 38467
spec 635 369 2936
spec 38468 132 38469
spec 38449 17 38470
spec 38445 1 38471
spec 38430 5 38472
= 567 369
imp 38474 89
all 38475
imp 38476 89
imp 21663 38428
imp 38477 38478
imp 2438 704
imp 688 38480
all 38481
spec 38482 17 2936
spec 38479 1 38483
mp 20664 38484 2936
mp 2270 38485 2936
mp 20514 38473 38486
mp 38404 38487 2936
subst 21663 1 5 38488 2936
mp 22562 2936 38489
intro 38490
gen 38491
mp 38375 38392 38492
intro 38493
dne 38494
intro 38495
intro 38496
intro 38497
gen 38498
gen 38499
gen 38500
gen 38501
gen 38502
gen 38503
gen 38504
mp 762 38373 38505
intro 38506
imp 368 275
imp 225 38508
all 38509
= 32264 5
imp 38511 89
all 38512
imp 38513 89
imp 38514 89
imp 38510 38515
imp 38516 89
imp 38517 89
imp 225 38518
imp 38519 89
imp 38520 89
all 38521
+ 17548 1
= 38523 5
imp 38524 89
all 38525
imp 38526 89
imp 38527 89
imp 278 38528
imp 38529 89
imp 38530 89
imp 225 38531
imp 38532 89
imp 38533 89
all 38534
imp 38535 89
spec 288 118 2936
spec 38536 5 38537
= 567 5336
imp 38539 89
all 38540
imp 38541 89
+ 5341 132
= 17 38543
imp 38544 89
all 38545
imp 38546 89
imp 38547 89
imp 38542 38548
imp 38549 89
imp 2595 22901
all 38551
all 38552
imp 38553 89
imp 38550 38554
imp 38555 89
imp 38556 89
all 38557
imp 38558 89
imp 38559 89
all 38560
imp 38561 89
imp 704 655
imp 688 38563
all 38564
all 38565
imp 38566 89
all 38567
imp 21414 275
imp 225 38569
all 38570
imp 737 655
imp 2595 38572
all 38573
all 38574
imp 38575 89
all 38576
imp 38577 89
imp 35478 38578
imp 38571 38579
imp 225 38580
imp 2438 655
imp 516 38582
all 38583
all 38584
imp 38585 89
all 38586
imp 38587 89
imp 5263 38588
imp 278 38589
imp 225 38590
all 38591
= 1125 526
imp 38593 89
all 38594
imp 38595 89
imp 38596 89
imp 523 38597
imp 38598 89
imp 38599 655
imp 516 38600
all 38601
all 38602
imp 38603 89
all 38604
imp 38605 89
imp 5274 38606
imp 278 38607
imp 225 38608
all 38609
all 38610
spec 668 132 2936
spec 38611 117 38612
spec 38592 17 38613
spec 38581 1 38614
mp 225 38615 2936
mp 38510 38616 2936
= 4117 4546
imp 38618 89
all 38619
imp 38620 89
= 4193 17548
imp 38622 89
all 38623
imp 38624 89
imp 38527 35478
imp 38625 38626
= 5251 17
imp 38628 89
all 38629
imp 38630 89
imp 113 5263
imp 38631 38632
all 38633
spec 130 132 2936
spec 38634 12565 38635
spec 38627 1 38636
= 12565 12565
spec 38619 5 2936
refl 12565
law 38640
mp 38638 38639 38641
intro 38642
mp 38621 38637 38643
mp 38514 38644 2936
mp 4121 38617 38645
= 795 5713
imp 38647 89
all 38648
imp 38649 89
+ 5718 369
= 17 38651
imp 38652 89
all 38653
imp 38654 89
imp 38655 89
imp 38650 38656
imp 38657 89
imp 1073 34028
all 38659
all 38660
imp 38661 89
imp 38658 38662
imp 38663 89
imp 38664 89
all 38665
imp 38666 89
imp 38667 89
all 38668
imp 38669 89
= 567 5321
imp 38671 89
all 38672
imp 38673 89
+ 5326 132
= 5 38675
imp 38676 89
all 38677
imp 38678 89
imp 38679 89
imp 38674 38680
imp 38681 89
= 132 4258
imp 38683 89
all 38684
imp 38685 89
imp 38686 89
imp 4256 38687
imp 38688 89
= 117 4258
imp 38690 89
all 38691
imp 38692 89
imp 38693 89
imp 4256 38694
imp 38695 89
imp 38689 38696
imp 2595 38697
all 38698
all 38699
imp 38700 89
imp 38682 38701
imp 38702 89
imp 38703 89
all 38704
imp 21414 421
imp 225 38706
all 38707
imp 37117 502
imp 225 38709
all 38710
= 174 20940
imp 38712 89
all 38713
imp 38714 89
+ 20945 17
= 5 38716
imp 38717 89
all 38718
imp 38719 89
imp 38720 89
imp 38715 38721
imp 38722 89
= 369 526
imp 38724 89
all 38725
imp 38726 89
imp 38727 89
imp 523 38728
imp 38729 89
imp 38730 540
imp 1073 38731
all 38732
all 38733
imp 38734 89
imp 38723 38735
imp 38736 89
imp 38737 89
all 38738
imp 38739 89
imp 271 38740
imp 38711 38741
imp 498 38742
imp 271 373
imp 225 38744
all 38745
= 5 38397
imp 38747 89
all 38748
imp 38749 89
imp 38750 89
imp 38396 38751
imp 38752 89
= 517 697
imp 38754 89
all 38755
imp 38756 89
imp 38757 89
imp 694 38758
imp 38759 89
= 117 697
imp 38761 89
all 38762
imp 38763 89
imp 38764 89
imp 694 38765
imp 38766 89
imp 38760 38767
imp 516 38768
all 38769
all 38770
imp 38771 89
imp 38753 38772
imp 38773 89
imp 38774 89
all 38775
imp 38776 89
imp 368 38777
imp 38746 38778
imp 364 38779
all 38780
spec 556 1 2936
spec 555 5 38782
spec 38781 117 38783
spec 38743 17 38784
mp 231 38785 2936
mp 38708 38786 2936
= 38523 17
imp 38788 89
all 38789
imp 38790 89
= 118 17548
imp 38792 89
all 38793
imp 38794 89
+ 524 132
= 133 38796
imp 38797 89
all 38798
imp 38799 89
+ 38796 1
= 38801 5
imp 38802 89
all 38803
imp 38804 89
imp 38805 640
imp 38800 38806
spec 33220 4546 33221
spec 38807 5 38808
= 17404 4546
spec 38793 369 2936
spec 29982 369 29983
mp 38810 38811 38812
intro 38813
mp 38795 38809 38814
mp 38791 38815 2936
mp 122 38787 38816
= 918 1628
imp 38818 89
all 38819
imp 38820 89
+ 1633 517
= 17 38822
imp 38823 89
all 38824
imp 38825 89
imp 38826 89
imp 38821 38827
imp 38828 89
imp 21100 332
imp 3043 38830
all 38831
all 38832
imp 38833 89
imp 38829 38834
imp 38835 89
imp 38836 89
all 38837
imp 38838 89
imp 38839 89
all 38840
imp 38841 89
spec 38840 1 2936
imp 737 38696
imp 2595 38844
all 38845
all 38846
imp 38847 89
imp 38682 38848
imp 38849 89
spec 38665 17 2936
mp 38682 2936 2936
= 369 2453
imp 38853 89
all 38854
imp 38855 89
imp 38856 89
imp 2451 38857
imp 38858 89
= 132 2453
imp 38860 89
all 38861
imp 38862 89
imp 38863 89
imp 2451 38864
imp 38865 89
imp 38859 38866
imp 4152 38867
= 369 697
imp 38869 89
all 38870
imp 38871 89
imp 38872 89
imp 694 38873
imp 38874 89
imp 38760 38875
imp 3043 38876
all 38877
spec 38878 5 2936
spec 38868 1 38879
mp 2595 38880 2936
imp 2304 38859
imp 4152 38882
imp 21100 38760
imp 3043 38884
all 38885
spec 38886 5 2936
spec 38883 1 38887
mp 2595 38888 2936
mp 737 38889 2936
mp 38689 38881 38890
intro 38891
intro 38892
gen 38893
gen 38894
mp 38847 38852 38895
intro 38896
mp 38850 38851 38897
intro 38898
mp 38667 38843 38899
intro 38900
intro 38901
mp 38700 2936 2936
intro 38903
intro 38904
mp 38702 2936 38905
intro 38906
dne 38907
mp 38700 38902 38908
intro 38909
intro 38852
intro 38911
mp 38702 2936 38912
intro 38913
dne 38914
mp 38682 38910 38915
intro 38916
mp 38703 38917 2936
mp 38842 2936 38918
intro 38919
gen 38920
mp 38705 38817 38921
intro 38922
dne 38923
mp 38670 2936 38924
intro 38925
gen 38926
mp 38568 38646 38927
intro 38928
dne 38929
intro 38930
mp 38514 2936 2936
intro 38932
intro 38933
mp 38516 2936 38934
intro 38935
dne 38936
mp 38514 38931 38937
intro 38938
mp 38510 2936 2936
intro 38940
intro 38941
mp 38516 2936 38942
intro 38943
dne 38944
mp 38510 38939 38945
intro 38946
mp 38517 2936 2936
intro 38948
intro 38949
mp 38519 2936 38950
intro 38951
dne 38952
mp 38517 38947 38953
intro 38954
mp 225 2936 2936
intro 38956
intro 38957
mp 38519 2936 38958
intro 38959
dne 38960
mp 225 38955 38961
intro 38962
mp 38520 38963 2936
mp 38562 2936 38964
intro 38965
gen 38966
mp 38522 38538 38967
intro 38968
dne 38969
gen 38970
gen 38971
gen 38972
gen 38973
mp 721 38507 38974
intro 38975
imp 704 38696
imp 2246 38977
all 38978
all 38979
imp 38980 89
all 38981
imp 38982 89
imp 271 38983
all 38984
= 25 17
imp 38986 89
all 38987
imp 38988 89
spec 38984 5 2936
spec 97 5 2936
mp 38989 38990 38991
intro 38992
imp 20501 38977
all 38994
all 38995
imp 38996 89
all 38997
imp 38998 89
imp 428 38999
imp 38984 39000
all 39001
imp 20414 656
all 39003
all 39004
imp 39005 89
all 39006
imp 39007 89
imp 22722 39008
ind 38984
imp 4265 22685
imp 20414 39011
all 39012
all 39013
spec 39006 0 2936
mp 39014 39015 22748
intro 39016
intro 39017
mp 39009 39010 39018
mp 271 2936 2936
imp 737 540
imp 2407 39021
all 39022
all 39023
imp 39024 89
all 39025
imp 39026 89
imp 2460 89
all 39028
spec 22481 5 22494
imp 2438 38767
imp 2423 39031
all 39032
all 39033
imp 39034 89
all 39035
imp 39036 89
= 174 4835
imp 39038 89
all 39039
imp 39040 89
+ 4840 17
= 5 39042
imp 39043 89
all 39044
imp 39045 89
imp 39046 89
imp 39041 39047
imp 39048 89
imp 38875 38767
imp 688 39050
all 39051
all 39052
imp 39053 89
imp 39049 39054
imp 39055 89
imp 39056 89
all 39057
= 59 517
imp 39059 89
all 39060
imp 39061 89
imp 21414 39062
imp 225 39063
all 39064
= 174 817
imp 39066 89
all 39067
imp 39068 89
+ 822 17
= 5 39070
imp 39071 89
all 39072
imp 39073 89
imp 39074 89
imp 39069 39075
imp 39076 89
= 517 730
imp 39078 89
all 39079
imp 39080 89
imp 39081 89
imp 727 39082
imp 39083 89
= 117 730
imp 39085 89
all 39086
imp 39087 89
imp 39088 89
imp 727 39089
imp 39090 89
imp 39084 39091
imp 2595 39092
all 39093
all 39094
imp 39095 89
imp 39077 39096
imp 39097 89
imp 39098 89
all 39099
imp 39100 89
imp 21414 39101
imp 39065 39102
imp 20422 39103
= 59 524
imp 39105 89
all 39106
imp 39107 89
imp 271 39108
imp 225 39109
all 39110
= 5 22555
imp 39112 89
all 39113
imp 39114 89
imp 39115 89
imp 22554 39116
imp 39117 89
= 524 2431
imp 39119 89
all 39120
imp 39121 89
imp 39122 89
imp 2429 39123
imp 39124 89
= 117 2431
imp 39126 89
all 39127
imp 39128 89
imp 39129 89
imp 2429 39130
imp 39131 89
imp 39125 39132
imp 516 39133
all 39134
all 39135
imp 39136 89
imp 39118 39137
imp 39138 89
imp 39139 89
all 39140
imp 39141 89
imp 37117 39142
imp 39111 39143
imp 3399 39144
all 39145
imp 21170 540
imp 516 39147
all 39148
all 39149
imp 39150 89
imp 512 39151
imp 39152 89
imp 39153 89
all 39154
imp 39155 89
imp 271 39156
imp 505 39157
imp 498 39158
all 39159
all 39160
spec 556 5 2936
spec 39161 117 39162
spec 39146 17 39163
spec 39104 1 39164
mp 364 39165 2936
imp 7573 39062
imp 225 39167
spec 39168 1 2936
mp 225 39169 2936
= 133 517
imp 39171 89
all 39172
imp 39173 89
= 25 369
imp 39175 89
all 39176
imp 39177 89
imp 4121 113
imp 39178 39179
spec 129 117 3566
spec 39180 369 39181
mp 368 39182 2936
mp 39174 39183 2936
mp 37117 39170 39184
intro 39185
intro 39186
gen 39187
mp 376 39166 39188
= 5251 132
imp 39190 89
all 39191
imp 39192 89
imp 5274 113
imp 21455 39194
spec 129 517 3566
spec 39195 117 39196
* 566 524
s 39198
= 7 39199
imp 39200 89
all 39201
imp 39202 89
* 1 39199
+ 39204 5
= 695 39205
imp 39206 89
all 39207
imp 39208 89
imp 39209 89
imp 39203 39210
imp 39211 89
imp 39212 5300
imp 737 5440
all 39214
= 8 1113
imp 39216 89
all 39217
imp 39218 89
imp 38385 39219
all 39220
all 39221
spec 561 517 2936
spec 39222 369 39223
spec 39215 17 39224
spec 39213 1 39225
mp 2460 39226 2936
mp 7573 39197 39227
mp 39193 39228 2936
mp 368 39189 39229
imp 21100 39091
imp 22784 39231
all 39232
all 39233
imp 39234 89
all 39235
imp 39236 89
spec 39235 1 2936
= 517 20752
imp 39239 89
all 39240
imp 39241 89
imp 39242 89
imp 20750 39243
imp 39244 89
= 132 20752
imp 39246 89
all 39247
imp 39248 89
imp 39249 89
imp 20750 39250
imp 39251 89
imp 39245 39252
imp 2588 39253
= 369 2431
imp 39255 89
all 39256
imp 39257 89
imp 39258 89
imp 2429 39259
imp 39260 89
imp 39125 39261
imp 1073 39262
all 39263
spec 39264 5 2936
spec 39254 1 39265
mp 688 39266 2936
imp 20821 39245
imp 2588 39268
imp 21156 39125
imp 1073 39270
all 39271
spec 39272 5 2936
spec 39269 1 39273
mp 688 39274 2936
mp 2438 39275 2936
mp 38875 39267 39276
intro 39277
spec 22310 369 22311
spec 23127 369 23128
mp 2423 39280 2936
mp 21426 39279 39281
mp 21428 39282 2936
mp 688 39278 39283
mp 38767 2936 39284
intro 39285
* 6 695
s 39287
= 174 39288
imp 39289 89
all 39290
imp 39291 89
* 1 39288
+ 39293 17
= 132 39294
imp 39295 89
all 39296
imp 39297 89
imp 39298 89
imp 39292 39299
imp 39300 89
subst 1222 5 369 2936 18784
= 132 35819
imp 39303 89
all 39304
imp 39305 89
imp 39306 89
imp 35818 39307
imp 39308 89
imp 21513 18717
imp 31029 39310
= 174 22032
imp 39312 89
all 39313
imp 39314 89
+ 22037 17
= 1560 39316
imp 39317 89
all 39318
imp 39319 89
imp 39320 89
imp 39315 39321
imp 39322 89
= 7 22032
imp 39324 89
all 39325
imp 39326 89
+ 22037 5
= 1560 39328
imp 39329 89
all 39330
imp 39331 89
imp 39332 89
imp 39327 39333
imp 39334 89
imp 39335 109
imp 39323 39336
all 39337
= 174 21220
imp 39339 89
all 39340
imp 39341 89
+ 21225 17
= 796 39343
imp 39344 89
all 39345
imp 39346 89
imp 39347 89
imp 39342 39348
imp 39349 89
imp 21233 109
imp 39350 39351
all 39352
all 39353
= 1394 467
imp 39355 89
all 39356
imp 39357 89
imp 39358 89
imp 465 39359
imp 39360 89
= 1394 622
imp 39362 89
all 39363
imp 39364 89
imp 39365 89
imp 621 39366
imp 39367 89
imp 39368 109
imp 39361 39369
all 39370
all 39371
all 39372
spec 635 728 2936
spec 39373 695 39374
spec 39354 369 39375
spec 39338 117 39376
spec 39311 1 39377
mp 21490 39378 2936
mp 35115 39379 2936
subst 39309 117 1 39380 2936
intro 39381
* 6 1113
s 39383
= 174 39384
imp 39385 89
all 39386
imp 39387 89
* 1 39384
+ 39389 17
= 1125 39390
imp 39391 89
all 39392
imp 39393 89
imp 39394 89
imp 39388 39395
imp 39396 89
subst 5306 369 5 39302 5308
subst 39397 5 369 39398 2936
mp 35115 39382 39399
subst 39301 369 5 39302 39400
mp 38767 2936 39401
intro 39402
mp 21428 39286 39403
intro 39404
dne 39405
intro 39406
intro 39407
gen 39408
gen 39409
mp 39034 39238 39410
intro 39411
intro 39412
mp 39053 2936 2936
intro 39414
intro 39415
mp 39055 2936 39416
intro 39417
dne 39418
mp 39053 39413 39419
intro 39420
mp 39049 2936 2936
intro 39422
intro 39423
mp 39055 2936 39424
intro 39425
dne 39426
mp 39049 39421 39427
intro 39428
mp 39056 39429 2936
mp 39237 2936 39430
intro 39431
gen 39432
mp 39058 39230 39433
intro 39434
dne 39435
mp 39037 2936 39436
intro 39437
gen 39438
mp 39029 39030 39439
intro 39440
dne 39441
mp 39027 2936 39442
intro 39443
gen 39444
mp 38982 39020 39445
intro 39446
dne 39447
intro 39448
imp 191 113
imp 22760 39450
spec 129 198 3566
spec 39451 17 39452
spec 107 1 2936
mp 107 39453 39454
mp 428 39455 2936
mp 271 39449 39456
intro 39457
intro 39458
gen 39459
mp 39002 39019 39460
mp 38985 38993 39461
intro 39462
intro 39463
intro 39464
gen 39465
gen 39466
gen 39467
gen 39468
mp 669 38976 39469
intro 39470
+ 475 5
= 39472 369
imp 39473 89
all 39474
imp 39475 89
imp 39476 89
imp 621 39477
imp 39478 89
+ 475 17
= 39480 369
imp 39481 89
all 39482
imp 39483 89
imp 39484 89
imp 465 39485
imp 39486 89
= 670 4835
imp 39488 89
all 39489
imp 39490 89
* 4835 1
+ 39492 117
= 39493 517
imp 39494 89
all 39495
imp 39496 89
imp 39497 89
imp 39491 39498
imp 39499 89
+ 39492 5
= 39501 517
imp 39502 89
all 39503
imp 39504 89
imp 39505 89
imp 4839 39506
imp 39507 89
imp 39508 1317
imp 39500 39509
* 817 1
+ 39511 17
= 39512 524
imp 39513 89
all 39514
imp 39515 89
imp 39516 89
imp 39069 39517
imp 39518 89
= 7 817
imp 39520 89
all 39521
imp 39522 89
+ 39511 5
= 39524 524
imp 39525 89
all 39526
imp 39527 89
imp 39528 89
imp 39523 39529
imp 39530 89
imp 39531 109
imp 39519 39532
all 39533
= 592 695
imp 39535 89
all 39536
imp 39537 89
imp 39538 89
imp 591 39539
imp 39540 89
= 296 695
imp 39542 89
all 39543
imp 39544 89
imp 39545 89
imp 294 39546
imp 39547 89
imp 39548 109
imp 39541 39549
all 39550
all 39551
spec 611 132 2936
spec 39552 309 39553
spec 39534 5 39554
spec 39510 1 39555
imp 4848 39508
* 519 1
+ 39558 5
= 39559 524
imp 39560 89
all 39561
imp 39562 89
imp 39563 89
imp 523 39564
imp 39565 89
imp 533 39566
all 39567
= 695 325
imp 39569 89
all 39570
imp 39571 89
imp 39572 89
imp 314 39573
imp 39574 89
= 316 695
imp 39576 89
all 39577
imp 39578 89
imp 39579 89
imp 314 39580
imp 39581 89
imp 39575 39582
all 39583
all 39584
spec 616 132 2936
spec 39585 117 39586
spec 39568 17 39587
spec 39557 5 39588
mp 474 39589 2936
mp 39487 39556 39590
spec 39557 1 39588
mp 629 39592 2936
mp 39479 39591 39593
intro 39594
intro 39595
gen 39596
gen 39597
gen 39598
gen 39599
gen 39600
mp 636 39471 39601
intro 39602
mp 314 2936 2936
intro 39604
intro 39605
mp 331 2936 39606
intro 39607
dne 39608
mp 314 2936 39609
mp 329 2936 2936
intro 39611
intro 39612
mp 331 2936 39613
intro 39614
dne 39615
spec 39482 1 2936
* 433 5
+ 39618 17
= 39619 1
subst 2271 132 325 2936 7415
= 39619 42
= 475 466
spec 66 310 2936
spec 39623 1 39624
refl 316
law 39626
subst 39622 315 324 39625 39627
subst 39620 325 132 39621 39628
mp 317 39617 39629
intro 39630
mp 39484 2936 39631
intro 39632
gen 39633
mp 328 39616 39634
intro 39635
dne 39636
mp 320 39610 39637
intro 39638
intro 39639
gen 39640
gen 39641
gen 39642
gen 39643
mp 617 39603 39644
intro 39645
imp 578 89
all 39647
+ 573 17
= 574 39649
= 12619 17623
imp 39651 2335
spec 37237 17 37238
spec 39652 573 39653
* 568 17
+ 39655 132
= 39656 1
* 568 1
+ 39658 117
+ 39655 117
= 39659 39660
= 567 917
imp 39662 89
all 39663
imp 39664 89
+ 5335 117
= 39666 517
+ 39658 132
= 39668 517
imp 39669 209
imp 39667 39670
imp 39665 39671
= 795 1422
imp 39673 89
all 39674
imp 39675 89
+ 5712 132
= 39677 524
* 917 1
+ 39679 369
= 39680 524
imp 39681 209
imp 39678 39682
imp 39676 39683
all 39684
= 918 919
imp 39686 89
all 39687
imp 39688 89
+ 1627 369
= 39690 695
* 1422 1
+ 39692 17
= 39693 695
imp 39694 209
imp 39691 39695
imp 39689 39696
all 39697
all 39698
= 567 1406
imp 39700 89
all 39701
imp 39702 89
+ 935 117
= 39704 728
* 919 1
+ 39706 17
= 39707 728
imp 39708 209
imp 39705 39709
imp 39703 39710
all 39711
all 39712
all 39713
all 37168
spec 586 369 2936
spec 39715 132 39716
spec 39714 17 39717
spec 39699 117 39718
spec 39685 1 39719
spec 39672 5 39720
mp 20566 39721 2936
mp 578 39722 2936
mp 575 39723 2936
mp 113 32042 39724
= 39656 517
= 39659 517
imp 39727 271
imp 39726 39728
imp 20872 39729
+ 5712 369
= 39731 524
+ 39679 132
= 39733 524
imp 39734 209
imp 39732 39735
imp 20876 39736
all 39737
= 1423 919
imp 39739 89
all 39740
imp 39741 89
+ 1627 517
= 39743 695
imp 39744 39695
imp 39742 39745
all 39746
all 39747
spec 39714 117 39717
spec 39748 17 39749
spec 39738 5 39750
spec 39730 1 39751
mp 572 39752 2936
mp 575 39753 2936
mp 578 39754 2936
mp 209 39725 39755
subst 1222 5 1 39756 18784
subst 2338 1 5 39757 5456
refl 39649
law 39759
subst 39661 5 1 39758 39760
= 1 39666
refl 577
law 39763
subst 39762 577 369 2936 39764
subst 5286 577 39649 39761 39765
subst 39657 369 39649 39766 2936
mp 39650 39654 39767
mp 4974 2936 39768
intro 39769
gen 39770
mp 39648 2936 39771
intro 39772
dne 39773
mp 37 2936 39774
intro 39775
gen 39776
mp 595 2936 39777
intro 39778
dne 39779
intro 39780
mp 603 2936 2936
intro 39782
intro 39783
mp 605 2936 39784
intro 39785
dne 39786
mp 603 39781 39787
intro 39788
mp 294 2936 2936
intro 39790
intro 39791
mp 605 2936 39792
intro 39793
dne 39794
mp 294 39789 39795
intro 39796
mp 606 39797 2936
intro 39798
mp 596 2936 2936
intro 39800
intro 39801
mp 598 2936 39802
intro 39803
dne 39804
mp 596 39799 39805
intro 39806
intro 37620
intro 39808
mp 598 2936 39809
intro 39810
dne 39811
mp 591 39807 39812
intro 39813
mp 599 39814 2936
intro 39815
intro 39816
gen 39817
gen 39818
gen 39819
gen 39820
mp 612 39646 39821
intro 39822
s 39656
+ 39824 1
= 39825 39656
imp 39826 89
all 39827
imp 39828 89
spec 186 574 2936
+ 39666 1
= 39831 39656
imp 39832 89
all 39833
imp 39834 89
= 39825 39666
imp 39836 89
all 39837
imp 39838 89
+ 5697 369
s 39840
+ 39841 1
* 917 17
+ 39843 132
= 39842 39844
imp 39845 89
all 39846
imp 39847 89
+ 39844 1
= 39849 5
imp 39850 89
all 39851
imp 39852 89
= 39842 5
imp 39854 89
all 39855
imp 39856 89
imp 39853 39857
imp 39848 39858
* 1422 132
+ 39860 517
s 39861
+ 39862 1
= 39863 17
imp 39864 89
all 39865
imp 39866 89
= 39863 5
imp 39868 89
all 39869
imp 39870 89
imp 113 39871
imp 39867 39872
all 39873
s 574
spec 130 39875 2936
spec 39874 577 39876
spec 39859 574 39877
+ 39655 568
+ 39879 1
= 39880 39666
imp 39881 89
all 39882
imp 39883 89
= 39825 39879
imp 39885 89
all 39886
imp 39887 89
+ 5697 917
= 39842 39889
imp 39890 89
all 39891
imp 39892 89
+ 39889 1
= 39894 5
imp 39895 89
all 39896
imp 39897 89
imp 39898 39857
imp 39893 39899
+ 573 566
spec 39874 39901 39876
spec 39900 577 39902
+ 39655 566
+ 39904 1
= 39905 39879
imp 39906 89
all 39907
imp 39908 89
= 39825 39904
imp 39910 89
all 39911
imp 39912 89
+ 5697 568
= 39842 39914
imp 39915 89
all 39916
imp 39917 89
+ 39914 1
= 39919 5
imp 39920 89
all 39921
imp 39922 89
imp 39923 39857
imp 39918 39924
+ 573 290
spec 39874 39926 39876
spec 39925 39901 39927
= 39875 39926
= 39824 1
imp 39930 39857
spec 115 39875 2936
spec 39931 39926 39932
= 1 39904
addS 573 117
law 39935
refl 39926
law 39937
subst 39934 39926 39875 39936 39938
mp 39929 39933 39939
mp 39913 39928 39940
+ 39655 1
= 39942 39655
imp 39943 89
all 39944
imp 39945 89
+ 5697 1
= 39947 5697
imp 39948 89
all 39949
imp 39950 89
+ 5697 5
= 39919 39952
imp 39953 89
all 39954
imp 39955 89
imp 4112 39956
imp 39951 39957
+ 39860 1
= 39959 39860
imp 39960 89
all 39961
imp 39962 89
+ 39860 17
+ 39964 1
+ 39860 5
= 39965 39966
imp 39967 89
all 39968
imp 39969 89
imp 113 39970
imp 39963 39971
all 39972
* 919 369
+ 39974 1
= 39975 117
imp 39976 89
all 39977
imp 39978 89
+ 39974 17
+ 39980 1
= 39981 140
imp 39982 89
all 39983
imp 39984 89
imp 113 39985
imp 39979 39986
all 39987
all 39988
spec 149 573 2936
spec 39989 573 39990
spec 39973 290 39991
spec 39958 566 39992
spec 97 573 2936
mp 39946 39993 39994
mp 572 39995 2936
mp 39909 39941 39996
mp 39888 39903 39997
+ 5335 1
= 39999 39666
imp 40000 89
all 40001
imp 40002 89
= 39880 5335
imp 40004 89
all 40005
imp 40006 89
= 39894 39843
imp 40008 89
all 40009
imp 40010 89
+ 39843 1
= 40012 5
imp 40013 89
all 40014
imp 40015 89
imp 40016 39898
imp 40011 40017
+ 39860 1422
+ 40019 1
= 40020 17
imp 40021 89
all 40022
imp 40023 89
= 40020 5
imp 40025 89
all 40026
imp 40027 89
imp 113 40028
imp 40024 40029
all 40030
spec 130 39901 2936
spec 40031 576 40032
spec 40018 577 40033
* 568 173
+ 40035 1
= 40036 5335
imp 40037 89
all 40038
imp 40039 89
= 39880 40035
imp 40041 89
all 40042
imp 40043 89
* 917 290
= 39894 40045
imp 40046 89
all 40047
imp 40048 89
+ 40045 1
= 40050 5
imp 40051 89
all 40052
imp 40053 89
imp 40054 39898
imp 40049 40055
* 566 6
spec 40031 40057 40032
spec 40056 576 40058
= 39901 40057
= 39879 1
imp 40061 39898
spec 115 39901 2936
spec 40062 40057 40063
= 1 40035
mulS 566 5
law 40066
refl 40057
law 40068
subst 40065 40057 39901 40067 40069
mp 40060 40064 40070
mp 40044 40059 40071
= 795 568
imp 40073 89
all 40074
imp 40075 89
= 40050 5712
imp 40077 89
all 40078
imp 40079 89
imp 5496 40080
imp 21494 40081
* 1422 17
+ 40083 1
= 40084 1627
imp 40085 89
all 40086
imp 40087 89
imp 113 40088
imp 21498 40089
all 40090
= 1405 117
imp 40092 89
all 40093
imp 40094 89
* 919 17
+ 40096 1
= 40097 153
imp 40098 89
all 40099
imp 40100 89
imp 113 40101
imp 40095 40102
all 40103
all 40104
spec 162 566 2936
spec 40105 566 40106
spec 40091 6 40107
spec 40082 1 40108
spec 97 566 2936
mp 40076 40109 40110
mp 191 40111 2936
mp 40040 40072 40112
mp 40007 40034 40113
= 577 577
spec 40001 17 2936
mp 40115 40116 39764
intro 40117
mp 40003 40114 40118
mp 39884 39998 40119
mp 39839 39878 40120
= 577 574
= 39666 1
imp 40123 39853
spec 115 577 2936
spec 40124 574 40125
= 1 39656
refl 574
law 40128
subst 40127 574 369 2936 40129
subst 40123 369 574 40130 2936
mp 40122 40126 40131
mp 39835 40121 40132
mp 39829 39830 40133
intro 40134
mp 191 40135 20229
intro 40136
dne 40137
intro 40138
intro 40139
intro 40140
gen 40141
gen 40142
gen 40143
gen 40144
gen 40145
gen 40146
mp 587 39823 40147
intro 40148
imp 2338 89
spec 215 1 2936
spec 214 5 40151
mp 209 40152 33093
imp 1317 126
spec 115 5 2936
spec 40154 1 40155
subst 2338 1 5 2936 5456
mp 109 40156 40157
mp 113 2936 40158
intro 40159
mp 40150 40153 40160
intro 40161
gen 40162
gen 40163
mp 565 40149 40164
intro 40165
+ 5 324
= 40167 132
spec 39176 324 2936
* 5 433
+ 17 40170
= 40171 1
spec 3717 324 3718
subst 40172 325 132 39621 40173
mp 40168 40169 40174
intro 40175
mp 39178 2936 40176
intro 40177
gen 40178
mp 328 39616 40179
intro 40180
dne 40181
intro 40182
gen 40183
gen 40184
gen 40185
gen 40186
mp 562 40166 40187
intro 40188
s 37192
* 40190 1
* 4835 17
s 40192
= 40191 40193
imp 40194 89
all 40195
imp 40196 89
imp 1269 40197
all 40198
imp 40199 89
all 40200
imp 209 373
imp 225 40202
all 40203
* 6 517
s 40205
* 40206 1
* 2447 17
s 40208
= 40207 40209
imp 40210 89
all 40211
imp 40212 89
imp 428 40213
all 40214
imp 40215 89
all 40216
imp 40217 89
imp 40204 40218
imp 364 40219
spec 447 17 2936
spec 40220 5 40221
mp 498 40222 2936
mp 505 40223 2936
+ 4840 117
= 5 40225
imp 40226 89
all 40227
imp 40228 89
imp 40229 89
imp 39491 40230
imp 40231 89
imp 704 38767
imp 688 40233
all 40234
all 40235
imp 40236 89
imp 40232 40237
imp 40238 89
imp 40239 89
all 40240
imp 40241 89
s 39618
* 432 369
+ 40244 17
* 40243 40245
+ 369 40246
= 40247 467
imp 40248 89
all 40249
imp 40250 89
imp 40251 89
imp 465 40252
imp 40253 89
* 817 117
s 40255
* 816 524
+ 40257 132
* 40256 40258
+ 524 40259
= 40260 526
imp 40261 89
all 40262
imp 40263 89
imp 40264 89
imp 523 40265
imp 40266 89
imp 533 40267
imp 516 40268
all 40269
all 40270
imp 40271 89
imp 40254 40272
imp 40273 89
s 315
* 309 132
+ 40276 5
* 40275 40277
+ 132 40278
spec 40240 40279 2936
= 25 432
imp 40281 89
all 40282
imp 40283 89
imp 126 23126
spec 180 5 2936
spec 40285 309 40286
= 133 432
imp 40288 89
all 40289
imp 40290 89
imp 4121 126
imp 37109 40292
spec 32199 117 32200
spec 40293 309 40294
mp 2362 40295 2936
+ 14119 1
= 40297 432
imp 40298 89
all 40299
imp 40300 89
= 133 14119
imp 40302 89
all 40303
imp 40304 89
= 4117 14122
imp 40306 89
all 40307
imp 40308 89
+ 14122 1
= 40310 5
imp 40311 89
all 40312
imp 40313 89
imp 40314 4121
imp 40309 40315
= 4193 17
imp 40317 89
all 40318
imp 40319 89
imp 113 35478
imp 40320 40321
all 40322
spec 130 117 2936
spec 40323 765 40324
spec 40316 309 40325
= 117 765
spec 32967 765 32968
= 1 14119
refl 765
law 40330
subst 40329 765 117 14331 40331
mp 40327 40328 40332
mp 40305 40326 40333
= 40310 573
imp 40335 89
all 40336
imp 40337 89
imp 4121 40338
imp 37073 40339
= 221 568
imp 40341 89
all 40342
imp 40343 89
= 3583 5335
imp 40345 89
all 40346
imp 40347 89
imp 113 40348
imp 40344 40349
all 40350
spec 3651 173 3652
spec 40351 117 40352
spec 40340 117 40353
spec 243 17 2936
mp 37069 40354 40355
spec 97 117 2936
mp 32253 40356 40357
mp 40301 40334 40358
mp 40291 40296 40359
mp 40284 40287 40360
mp 465 2936 40361
* 1 40277
+ 40363 132
* 40364 310
+ 40365 5
= 40279 40366
spec 40249 40364 2936
s 475
* 40369 40245
+ 369 40370
* 1 40245
+ 40372 369
* 40373 433
+ 40374 17
= 40371 40375
s 39492
* 4834 517
+ 40378 5
* 40377 40379
+ 517 40380
* 1 40379
+ 40382 517
* 40383 4835
+ 40384 5
= 40381 40385
all 40386
s 39511
* 816 17
+ 40389 5
* 40388 40390
+ 17 40391
* 1 40390
+ 40393 17
* 40394 817
+ 40395 5
= 40392 40396
all 40397
all 40398
spec 460 309 2936
spec 40399 132 40400
spec 40387 5 40401
spec 40376 1 40402
mp 40367 40368 40403
intro 40404
mp 40251 40362 40405
intro 40406
mp 40254 2936 40407
= 39558 40259
imp 40409 89
all 40410
imp 40411 89
* 2257 1
= 40413 5
imp 40414 89
all 40415
imp 40416 89
= 7579 22555
imp 40418 89
all 40419
imp 40420 89
imp 40421 89
imp 22554 40422
imp 40423 89
imp 40417 40424
imp 22562 40425
+ 40378 117
* 40193 40427
= 174 21650
imp 40429 89
all 40430
imp 40431 89
+ 21655 17
= 728 40433
imp 40434 89
all 40435
imp 40436 89
imp 40437 89
imp 40432 40438
imp 40439 89
* 21650 1
= 40441 5
imp 40442 89
all 40443
imp 40444 89
+ 728 5
= 40446 40433
imp 40447 89
all 40448
imp 40449 89
imp 40450 89
imp 40432 40451
imp 40452 89
imp 40445 40453
imp 40440 40454
all 40455
* 2291 1
= 40457 5
imp 40458 89
all 40459
imp 40460 89
= 4523 35556
imp 40462 89
all 40463
imp 40464 89
imp 40465 89
imp 35555 40466
imp 40467 89
imp 40461 40468
imp 35563 40469
all 40470
all 40471
= 4534 467
imp 40473 89
all 40474
imp 40475 89
imp 40476 89
imp 465 40477
imp 40478 89
imp 479 40479
imp 35574 40480
all 40481
all 40482
all 40483
spec 493 517 2936
spec 40484 369 40485
spec 40472 5 40486
spec 40456 1 40487
spec 40426 40428 40488
mp 533 40489 2936
= 39558 40256
imp 40491 89
all 40492
imp 40493 89
* 35298 132
s 40495
= 40413 40496
imp 40497 89
all 40498
imp 40499 89
* 40496 5
= 40413 40501
imp 40502 89
all 40503
imp 40504 89
imp 40500 40505
= 40441 17
imp 40507 89
all 40508
imp 40509 89
= 40441 69
imp 40511 89
all 40512
imp 40513 89
imp 40510 40514
all 40515
spec 256 40190 2936
spec 40516 40193 40517
spec 40506 40427 40518
* 35836 1
= 40520 40496
imp 40521 89
all 40522
imp 40523 89
imp 977 40524
spec 40525 5 2936
mp 516 40526 2936
mp 40494 40519 40527
mp 40412 40490 40528
intro 40529
intro 40530
gen 40531
gen 40532
mp 40271 40408 40533
intro 40534
mp 40274 40280 40535
intro 40536
mp 40242 2936 40537
intro 40538
gen 40539
mp 40201 40224 40540
intro 40541
dne 40542
intro 40543
intro 40544
intro 40545
gen 40546
gen 40547
gen 40548
gen 40549
mp 557 40189 40550
intro 40551
mp 465 2936 2936
intro 40553
intro 40554
mp 473 2936 40555
intro 40556
dne 40557
mp 465 2936 40558
mp 471 2936 2936
intro 40560
intro 40561
mp 473 2936 40562
intro 40563
dne 40564
= 28979 40225
imp 40566 89
all 40567
imp 40568 89
= 39492 17
imp 40570 89
all 40571
+ 524 117
+ 822 132
= 40573 40574
imp 40575 89
all 40576
imp 40577 89
* 8 4835
+ 40579 117
= 28979 40580
spec 40576 8 2936
* 18 817
+ 40583 132
= 17623 40584
* 5 4835
+ 40586 117
subst 2305 517 40587 2936 5448
* 17 817
+ 40589 132
+ 40590 1
= 40591 40584
* 817 5
= 1 40593
refl 39492
law 40595
subst 40594 39492 17 2936 40596
subst 1202 17 39492 40597 11929
+ 40590 40593
= 40599 1
* 1 25035
* 5 25035
+ 29173 117
+ 40602 40603
+ 5 40604
+ 3706 40605
+ 40601 40606
+ 1 40607
= 1 40584
= 40584 1
+ 40602 29173
+ 5 40611
+ 3706 40612
+ 40601 40613
+ 1 40614
+ 40615 117
* 369 517
* 5 40617
* 17 40617
+ 40619 29178
+ 17 40620
+ 29093 40621
+ 40618 40622
+ 5 40623
+ 40624 132
= 40625 1
+ 40614 117
+ 1 40627
+ 40623 132
+ 5 40629
= 40630 8
= 40629 1
+ 40613 117
+ 40601 40633
+ 40622 132
+ 40618 40635
+ 40618 1
= 40636 40637
= 40635 1
+ 40612 117
+ 3706 40640
+ 40621 132
+ 29093 40642
= 40643 29098
= 40642 1
+ 40611 117
+ 5 40646
+ 40620 132
+ 17 40648
= 40649 25
+ 40620 1
+ 40619 29184
= 40651 40652
* 517 524
* 117 40654
+ 40655 5
+ 40656 1
+ 40655 8
= 40657 40658
all 40659
spec 23 40602 2936
spec 40660 29173 40661
spec 40653 117 40662
refl 40647
law 40664
subst 40650 40646 40604 40663 40665
+ 40621 1
+ 17 40651
= 40667 40668
+ 117 8
= 164 40670
all 40671
spec 23 5 2936
spec 40672 40611 40673
spec 40669 117 40674
subst 40645 40647 40605 40666 40675
refl 40641
law 40677
subst 40644 40640 40605 40676 40678
+ 40622 1
+ 29093 40667
= 40680 40681
spec 29151 40612 29152
spec 40682 117 40683
subst 40639 40641 40606 40679 40684
refl 40634
law 40686
subst 40638 40633 40606 40685 40687
+ 40623 1
+ 40618 40680
= 40689 40690
* 17 40654
+ 40692 5
+ 40693 1
+ 40692 8
= 40694 40695
all 40696
spec 23 40601 2936
spec 40697 40613 40698
spec 40691 117 40699
subst 40632 40634 40607 40688 40700
refl 40628
law 40702
subst 40631 40627 40607 40701 40703
+ 40624 1
+ 5 40689
= 40705 40706
spec 23 1 2936
spec 22 40614 40708
spec 40707 117 40709
subst 40626 40628 40608 40704 40710
= 40584 12619
= 40583 1
+ 25035 369
+ 51 40714
* 13 40715
+ 40617 517
+ 51 40717
* 32118 40718
= 40719 1
+ 40601 3706
+ 1 40721
+ 40722 40612
+ 40618 29093
+ 5 40724
+ 40725 40621
= 40726 1
+ 40721 40612
+ 1 40728
+ 40724 40621
+ 5 40730
= 40731 8
+ 40724 1
+ 40618 29098
= 40733 40734
spec 40697 3706 40698
spec 40735 40612 40736
refl 40729
law 40738
subst 40732 40728 40614 40737 40739
+ 40725 1
+ 5 40733
= 40741 40742
spec 22 40721 40708
spec 40743 40612 40744
subst 40727 40729 40615 40740 40745
* 1 40715
* 5 40715
+ 40747 40748
* 5 40718
* 17 40718
+ 40750 40751
= 40752 1
+ 40722 40748
+ 40725 40751
= 40755 40741
= 40751 1
* 5 51
* 5 40714
+ 40758 40759
* 17 51
* 17 40717
+ 40761 40762
= 40763 1
+ 5 40759
+ 17 40762
= 40766 25
+ 40617 1
* 17 40768
+ 40619 70
= 40769 40770
* 117 8
+ 153 245
= 40772 40773
all 40774
spec 74 5 2936
spec 40775 25035 40776
spec 40771 369 40777
refl 40765
law 40779
subst 40767 40759 40611 40778 40780
+ 1 40762
= 40763 40782
spec 53 5 2936
refl 40760
law 40785
subst 40783 40758 5 40784 40786
subst 40764 40765 40612 40781 40787
* 17 221
+ 40761 70
= 40789 40790
spec 40775 51 40776
spec 40791 40714 40792
subst 40757 40760 40612 40788 40793
refl 40754
law 40795
subst 40756 40748 40612 40794 40796
+ 1 40751
= 40752 40798
= 40750 1
* 1 40714
+ 52 40801
* 5 40717
+ 40758 40803
= 40804 1
+ 1 40801
+ 5 40803
= 40807 8
* 5 40768
+ 40618 59
= 40809 40810
spec 74 1 2936
spec 73 25035 40812
spec 40811 369 40813
refl 40806
law 40815
subst 40808 40801 40721 40814 40816
+ 1 40803
= 40804 40818
spec 53 1 2936
refl 40802
law 40821
subst 40819 52 1 40820 40822
subst 40805 40806 40722 40817 40823
* 5 221
+ 40758 59
= 40825 40826
spec 73 51 40812
spec 40827 40714 40828
subst 40800 40802 40722 40824 40829
refl 40749
law 40831
subst 40799 40747 40722 40830 40832
subst 40753 40754 40723 40797 40833
* 32118 1
+ 59 70
= 40835 40836
spec 80 1 2936
spec 79 5 40838
spec 40837 40715 40839
subst 40720 40749 40723 40834 40840
subst 40720 40723 40615 40746 40841
* 13 4835
* 32118 817
= 40844 40835
= 817 1
+ 40714 51
+ 40717 51
= 40848 1
+ 51 369
+ 25035 40850
+ 40617 221
+ 51 40768
= 40852 40853
+ 40654 8
+ 40654 1
+ 5 40856
= 40855 40857
all 40858
spec 34 25035 2936
spec 40859 51 40860
spec 40854 369 40861
+ 369 51
+ 25035 40863
+ 40617 10634
= 40865 40768
spec 12435 51 12436
refl 40864
law 40868
subst 40866 40863 40850 40867 40869
+ 40717 1
+ 40617 4193
= 40871 40872
+ 40654 5
+ 40874 1
= 40875 40855
all 40876
spec 23 25035 2936
spec 40877 369 40878
spec 40873 51 40879
subst 40849 40864 40851 40870 40880
subst 40849 40851 40715 40862 40881
s 40714
= 1 40848
+ 40714 0
s 40885
+ 40717 0
s 40887
= 40888 198
add0 40714
law 40890
refl 40886
law 40892
subst 40889 40885 40714 40891 40893
addS 40714 0
law 40895
subst 40849 40886 40883 40894 40896
refl 40847
law 40898
subst 40884 40847 40883 40897 40899
= 817 198
= 816 1
+ 51 132
* 40903 369
* 40850 517
= 40905 1
+ 369 25035
spec 12435 25035 12436
+ 14122 25035
+ 14368 40617
+ 1 40617
= 40910 40911
refl 40909
law 40913
subst 40912 14122 369 14379 40914
* 40850 1
+ 55 981
= 40916 40917
spec 13932 132 13933
spec 40918 369 40919
subst 40906 40909 40907 40915 40920
subst 40906 40907 40714 40908 40921
= 816 3710
= 568 1
+ 132 51
spec 13786 51 13787
= 1 40863
= 40863 1
s 32523
+ 369 0
s 40930
= 40931 198
add0 132
law 40933
refl 40929
law 40935
subst 40932 32523 132 40934 40936
addS 132 0
law 40938
subst 40928 40929 566 40937 40939
refl 40925
law 40941
subst 40927 40925 566 40940 40942
subst 40924 40925 40903 40926 40943
refl 4834
law 40945
subst 40923 566 40903 40944 40946
subst 40902 40904 40714 40922 40947
refl 4835
law 40949
subst 40901 4834 40714 40948 40950
subst 40846 40883 40847 40900 40951
subst 40846 40847 40715 40882 40952
refl 40843
law 40954
subst 40845 4835 40715 40953 40955
= 40583 822
refl 40579
law 40958
subst 40957 8 13 32858 40959
subst 40713 40843 40716 40956 40960
subst 40713 40716 40615 40842 40961
refl 40580
law 40963
subst 40712 40579 40615 40962 40964
subst 40610 40616 40608 40711 40965
subst 40609 40580 40608 40966 40964
+ 40605 40722
+ 29178 132
+ 40619 40969
+ 17 40970
+ 40971 40725
= 40972 1
+ 3706 40604
+ 40601 40974
+ 1 40975
+ 5 40976
+ 29093 40970
+ 40618 40978
+ 5 40979
+ 17 40980
= 40981 1
+ 5 40975
+ 1 40983
+ 17 40979
+ 5 40985
= 40986 8
= 40985 1
+ 5 40974
+ 40601 40989
+ 17 40978
+ 40618 40991
= 40992 40637
+ 17 29098
+ 29093 25
= 40994 40995
+ 5 118
= 40670 40997
all 40998
spec 34 5 2936
spec 40999 3706 41000
spec 40996 40604 41001
refl 40990
law 41003
subst 40993 40989 40606 41002 41004
+ 17 40637
+ 40618 25
= 41006 41007
spec 40999 40601 41000
spec 41008 40974 41009
subst 40988 40990 40607 41005 41010
refl 40984
law 41012
subst 40987 40983 40607 41011 41013
spec 40999 1 41000
spec 32 40975 41015
subst 40982 40984 40608 41014 41016
+ 40604 40722
+ 5 41018
+ 40970 40725
+ 17 41020
= 41021 25
= 41020 1
+ 3706 40603
+ 40601 41024
+ 1 41025
+ 40602 41026
+ 29093 40969
+ 40618 41028
+ 5 41029
+ 40619 41030
= 41031 1
+ 40602 41025
+ 1 41033
+ 40619 41029
+ 5 41035
= 41036 8
= 41035 1
+ 40602 41024
+ 40601 41039
+ 40619 41028
+ 40618 41041
= 41042 40637
+ 40619 29098
+ 40619 1
+ 29093 41045
= 41044 41046
+ 40655 1
+ 5 41048
= 40658 41049
all 41050
spec 34 40602 2936
spec 41051 3706 41052
spec 41047 40603 41053
refl 41040
law 41055
subst 41043 41039 40974 41054 41056
+ 40619 40637
+ 40618 41045
= 41058 41059
spec 41051 40601 41052
spec 41060 41024 41061
subst 41038 41040 40975 41057 41062
refl 41034
law 41064
subst 41037 41033 40975 41063 41065
+ 40619 8
+ 5 41045
= 41067 41068
spec 41051 1 41052
spec 41069 41025 41070
subst 41032 41034 40976 41066 41071
+ 40603 40722
+ 40602 41073
+ 40969 40725
+ 40619 41075
= 41076 41045
= 41075 1
+ 40601 29096
+ 1 41079
+ 29173 41080
+ 40618 29134
+ 5 41082
+ 29178 41083
= 41084 1
+ 29173 41079
+ 1 41086
+ 29178 41082
+ 5 41088
= 41089 8
= 41088 1
+ 29173 29096
+ 40601 41092
+ 29178 29134
+ 40618 41094
= 41095 40637
+ 29178 29098
+ 29093 29184
= 41097 41098
+ 29192 1
+ 5 41100
= 29195 41101
all 41102
spec 34 29173 2936
spec 41103 3706 41104
spec 41099 117 41105
refl 41093
law 41107
subst 41096 41092 41024 41106 41108
+ 29178 40637
+ 40618 29184
= 41110 41111
spec 41103 40601 41104
spec 41112 29096 41113
subst 41091 41093 41025 41109 41114
refl 41087
law 41116
subst 41090 41086 41025 41115 41117
+ 29178 8
+ 5 29184
= 41119 41120
spec 41103 1 41104
spec 41121 41079 41122
subst 41085 41087 41026 41118 41123
+ 117 40722
+ 29173 41125
+ 132 40725
+ 29178 41127
= 41128 29184
= 41127 1
+ 117 40721
+ 1 41131
+ 132 40724
+ 5 41133
= 41134 8
= 41133 1
+ 40601 29108
+ 40618 29110
= 41138 40637
refl 41137
law 41140
subst 41139 29108 29096 29113 41141
+ 132 40637
+ 40618 133
= 41143 41144
spec 12699 40601 12700
spec 41145 3706 41146
subst 41136 41137 41079 41142 41147
refl 41132
law 41149
subst 41135 41131 41079 41148 41150
spec 12699 1 12700
spec 29103 40721 41152
subst 41130 41132 41080 41151 41153
refl 41126
law 41155
subst 41129 41125 41080 41154 41156
+ 40969 1
+ 29178 133
= 41158 41159
spec 29197 117 29198
spec 41160 40722 41161
subst 41078 41126 41081 41157 41162
subst 41078 41081 41026 41124 41163
refl 41074
law 41165
subst 41077 41073 41026 41164 41166
+ 40970 1
+ 40619 41158
= 41168 41169
spec 40660 40603 40661
spec 41170 40722 41171
subst 41023 41074 41027 41167 41172
subst 41023 41027 40976 41072 41173
refl 41019
law 41175
subst 41022 41018 40976 41174 41176
+ 40971 1
+ 17 41168
= 41178 41179
spec 40672 40604 40673
spec 41180 40722 41181
subst 40973 41019 40977 41177 41182
subst 40973 40977 40608 41017 41183
+ 40605 39492
+ 40971 40593
= 41186 41178
= 40593 1
* 40715 1
* 40718 5
= 41190 1
* 40714 1
+ 55 41192
* 40717 5
+ 780 41194
= 41195 1
+ 1 41192
+ 5 41194
= 41198 8
= 41194 1
* 25035 1
+ 41201 981
* 40617 5
+ 41203 1358
= 41204 1
+ 40601 981
+ 40618 1358
= 41207 40637
refl 41206
law 41209
subst 41208 981 3706 3713 41210
= 41204 29125
= 41203 1
* 132 3706
* 369 29093
= 41215 1
* 14354 369
* 29173 1
* 5 981
= 41218 41219
spec 85 132 29497
spec 41220 369 41221
* 1243 369
* 1719 517
= 41224 3710
spec 29799 1 29800
refl 41223
law 41227
subst 41225 1243 14354 41226 41228
= 1 41224
* 1719 1
* 369 59
= 41231 41232
all 29509
spec 86 132 2936
spec 41234 1 41235
spec 41233 369 41236
subst 41230 41223 41214 41237 41228
subst 41216 41223 41217 41229 41238
subst 41216 41217 40601 41222 41239
* 132 981
* 369 1358
= 41242 981
refl 41241
law 41244
subst 41243 981 3706 3713 41245
* 40617 1
* 369 1360
= 41247 41248
spec 41234 369 41235
spec 41249 1 41250
subst 41213 41241 41214 41246 41251
subst 41213 41214 40601 41240 41252
refl 41202
law 41254
subst 41212 41201 40601 41253 41255
subst 41205 41206 40721 41211 41256
* 40717 1
+ 41247 1360
= 41258 41259
* 40874 1
* 40654 1
+ 41262 59
= 41261 41263
all 41264
spec 80 25035 2936
spec 41265 369 41266
spec 41260 1 41267
subst 41200 41202 40721 41257 41268
refl 41197
law 41270
subst 41199 41192 40721 41269 41271
+ 1 41194
= 41195 41273
refl 41193
law 41275
subst 41274 55 1 3596 41276
subst 41196 41197 40722 41272 41277
* 40718 1
+ 55 41258
= 41279 41280
spec 13932 40714 13933
spec 41281 1 41282
subst 41191 41193 40722 41278 41283
= 40593 64
subst 41285 4835 40715 40953 40596
subst 41188 41189 40722 41284 41286
refl 41185
law 41288
subst 41187 39492 40722 41287 41289
+ 1 40593
= 40599 41291
= 40590 1
= 40590 12619
= 40589 1
= 40589 70
refl 40586
law 41297
subst 41296 4835 40715 40953 41298
subst 41295 40748 40612 40794 41299
refl 40587
law 41301
subst 41294 40586 40612 41300 41302
subst 41293 40640 40605 40676 41303
+ 40587 39492
refl 41305
law 41306
subst 41292 40587 40605 41304 41307
subst 40600 41185 40968 41290 41308
subst 40600 40968 40608 41184 41309
subst 40600 40608 40580 40967 41310
subst 40592 39492 17 40598 41311
subst 40585 40587 517 40588 41312
mp 40581 40582 41313
intro 41314
mp 40578 2936 41315
intro 41316
gen 41317
mp 40572 2936 41318
intro 41319
dne 41320
mp 40569 2936 41321
intro 41322
gen 41323
mp 470 40565 41324
intro 41325
dne 41326
mp 484 40559 41327
intro 41328
intro 41329
intro 41330
gen 41331
gen 41332
gen 41333
gen 41334
gen 41335
mp 494 40552 41336
intro 41337
* 671 1302
+ 117 41339
= 41340 1
* 1 29483
* 1 2113
* 17 2205
* 1 41344
+ 17 2113
+ 5 41346
+ 41345 41347
+ 41343 41348
+ 41342 41349
+ 64 41350
* 5 1302
+ 41352 117
* 41353 566
+ 41354 17
= 1 41355
= 41355 1
+ 41345 41346
+ 41343 41358
+ 41342 41359
+ 64 41360
+ 41361 5
* 5 2111
* 5 24804
* 117 2194
* 5 41365
+ 117 24804
+ 41366 41367
+ 41364 41368
+ 41363 41369
+ 29602 41370
+ 41371 17
= 41372 1
+ 41360 5
+ 64 41374
+ 41370 17
+ 29602 41376
+ 29602 1
= 41377 41378
= 41376 1
+ 41359 5
+ 41342 41381
+ 41369 17
+ 41363 41383
+ 41363 1
= 41384 41385
= 41383 1
+ 41358 5
+ 41343 41388
+ 41368 17
+ 41364 41390
+ 41364 1
= 41391 41392
= 41390 1
+ 41346 5
+ 41345 41395
+ 41367 17
+ 41366 41397
+ 41366 1
= 41398 41399
= 41397 1
+ 5 2113
+ 17 41402
+ 117 25
+ 17 118
= 41404 41405
spec 29104 5 29105
spec 41406 2113 41407
+ 2113 5
+ 17 41409
+ 24804 17
+ 117 41411
= 41412 118
spec 29476 5 29477
refl 41410
law 41415
subst 41413 41409 41402 41414 41416
+ 41367 1
+ 117 25032
= 41418 41419
spec 12569 2113 12570
spec 41420 5 41421
subst 41401 41410 41403 41417 41422
subst 41401 41403 41347 41408 41423
refl 41396
law 41425
subst 41400 41395 41347 41424 41426
+ 41368 1
+ 41366 41418
= 41428 41429
* 132 2192
* 17 41431
+ 41432 5
+ 41433 1
+ 41432 8
= 41434 41435
all 41436
spec 23 41345 2936
spec 41437 41346 41438
spec 41430 5 41439
subst 41394 41396 41348 41427 41440
refl 41389
law 41442
subst 41393 41388 41348 41441 41443
+ 41369 1
+ 41364 41428
= 41445 41446
* 17 25035
+ 41448 5
+ 41449 1
+ 41448 8
= 41450 41451
all 41452
spec 23 41343 2936
spec 41453 41358 41454
spec 41447 5 41455
subst 41387 41389 41349 41444 41456
refl 41382
law 41458
subst 41386 41381 41349 41457 41459
+ 41370 1
+ 41363 41445
= 41461 41462
* 17 29428
+ 41464 5
+ 41465 1
+ 41464 8
= 41466 41467
all 41468
spec 23 41342 2936
spec 41469 41359 41470
spec 41463 5 41471
subst 41380 41382 41350 41460 41472
refl 41375
law 41474
subst 41379 41374 41350 41473 41475
+ 41371 1
+ 29602 41461
= 41477 41478
+ 41409 1
+ 2113 8
= 41480 41481
all 41482
spec 23 64 2936
spec 41483 41360 41484
spec 41479 5 41485
subst 41373 41375 41351 41476 41486
= 41355 42
= 41354 1
+ 41343 17
+ 64 41490
* 41491 28703
+ 41364 117
+ 29602 41493
* 41494 40903
= 41495 1
+ 64 41342
+ 41497 41359
+ 29602 41363
+ 41499 1
+ 29602 41385
= 41500 41501
spec 41483 41342 41484
spec 41502 41359 41503
* 64 28703
* 41490 28703
+ 41505 41506
* 29602 40903
* 41493 40903
+ 41508 41509
= 41510 1
+ 41497 41506
+ 41499 41509
= 41513 41500
= 41509 1
+ 41343 41345
+ 41516 41346
+ 41364 41366
+ 41518 1
+ 41364 41399
= 41519 41520
spec 41453 41345 41454
spec 41521 41346 41522
* 41343 28703
* 17 28703
+ 41524 41525
* 41364 40903
* 117 40903
+ 41527 41528
= 41529 1
+ 41516 41525
+ 41518 41528
= 41532 41519
= 41528 1
+ 40761 2113
* 117 51
+ 41536 24804
= 41537 29475
spec 53 17 2936
refl 41535
law 41540
subst 41538 40761 17 41539 41541
* 117 221
+ 41536 245
= 41543 41544
spec 26363 51 26364
spec 41545 117 41546
subst 41534 41535 41346 41542 41547
refl 41531
law 41549
subst 41533 41525 41346 41548 41550
+ 1 41528
= 41529 41552
= 41527 1
* 41343 51
* 41343 117
+ 41555 41556
* 41364 51
* 41364 132
+ 41558 41559
= 41560 1
+ 41343 41556
+ 41364 41559
= 41563 41392
= 41559 1
* 2113 117
* 1 41566
* 24804 132
* 5 41568
= 41569 59
* 24804 1
* 117 1243
= 41571 41572
spec 29562 117 29563
spec 41573 117 41574
refl 41567
law 41576
subst 41570 41566 41344 41575 41577
* 41364 1
* 5 41571
= 41579 41580
spec 85 2113 29497
spec 41581 117 41582
subst 41565 41567 41345 41578 41583
refl 41562
law 41585
subst 41564 41556 41345 41584 41586
+ 1 41559
= 41560 41588
spec 53 41343 2936
refl 41557
law 41591
subst 41589 41555 41343 41590 41592
subst 41561 41562 41516 41587 41593
* 41364 221
+ 41558 41579
= 41595 41596
* 41448 8
* 41448 5
* 41448 1
+ 41599 41600
= 41598 41601
all 41602
spec 74 41343 2936
spec 41603 51 41604
spec 41597 117 41605
subst 41554 41557 41516 41594 41606
refl 41526
law 41608
subst 41553 41524 41516 41607 41609
subst 41530 41531 41517 41551 41610
* 41493 1
+ 41579 245
= 41612 41613
* 41449 1
+ 41600 59
= 41615 41616
all 41617
spec 80 41343 2936
spec 41618 17 41619
spec 41614 28703 41620
subst 41515 41526 41517 41611 41621
subst 41515 41517 41359 41523 41622
refl 41512
law 41624
subst 41514 41506 41359 41623 41625
+ 1 41509
= 41510 41627
= 41508 1
* 64 51
* 64 117
+ 41630 41631
* 29602 51
* 29602 132
+ 41633 41634
= 41635 1
+ 64 41631
+ 29602 41634
= 41638 41378
* 29602 1
* 5 70
= 41640 41641
spec 85 5 29497
spec 41642 117 41643
refl 41637
law 41645
subst 41639 41631 41342 41644 41646
+ 1 41634
= 41635 41648
spec 53 64 2936
refl 41632
law 41651
subst 41649 41630 64 41650 41652
subst 41636 41637 41497 41647 41653
* 29602 221
+ 41633 41640
= 41655 41656
* 2113 8
* 2113 5
+ 41659 29604
= 41658 41660
all 41661
spec 74 64 2936
spec 41662 51 41663
spec 41657 117 41664
subst 41629 41632 41497 41654 41665
refl 41507
law 41667
subst 41628 41505 41497 41666 41668
subst 41511 41512 41498 41626 41669
* 41494 1
+ 41640 41612
= 41671 41672
* 41409 1
+ 29604 59
= 41674 41675
all 41676
spec 80 64 2936
spec 41677 41490 41678
spec 41673 28703 41679
subst 41496 41507 41498 41670 41680
subst 41496 41498 41361 41504 41681
* 41491 290
* 41494 566
= 41684 41671
= 566 1
+ 117 51
spec 14991 51 14992
= 1 40925
= 40925 1
s 32383
= 40929 198
refl 41691
law 41693
subst 41692 32383 117 36653 41694
addS 117 0
law 41696
subst 41690 41691 290 41695 41697
refl 41687
law 41699
subst 41689 41687 290 41698 41700
subst 41686 41687 28703 41688 41701
refl 41683
law 41703
subst 41685 290 28703 41702 41704
* 1 566
= 41354 41706
= 41353 1
+ 64 41343
+ 41709 17
+ 29602 41364
+ 41711 1
+ 29602 41392
= 41712 41713
spec 41483 41343 41484
spec 41714 17 41715
= 41353 17623
= 41352 1
* 1 41402
* 5 25
+ 29602 59
= 41720 41721
spec 73 5 40812
spec 41722 2113 41723
= 41352 59
= 1302 1
= 1302 42
refl 450
law 41728
subst 41727 353 2113 26320 41729
subst 41726 41409 41402 41414 41730
refl 453
law 41732
subst 41725 450 41402 41731 41733
subst 41718 41719 41709 41724 41734
refl 454
law 41736
subst 41717 453 41709 41735 41737
subst 41708 41710 41491 41716 41738
refl 455
law 41740
subst 41707 454 41491 41739 41741
subst 41489 41683 41492 41705 41742
subst 41489 41492 41361 41682 41743
refl 456
law 41745
subst 41488 455 41361 41744 41746
subst 41357 41362 41351 41487 41747
subst 41356 456 41351 41748 41746
+ 41345 41402
+ 41343 41750
+ 41342 41751
+ 64 41752
+ 17 41753
+ 17 24804
+ 41366 41755
+ 41364 41756
+ 41363 41757
+ 29602 41758
+ 117 41759
= 41760 1
+ 17 41752
+ 64 41762
+ 117 41758
+ 29602 41764
= 41765 41378
= 41764 1
+ 17 41751
+ 41342 41768
+ 117 41757
+ 41363 41770
= 41771 41385
= 41770 1
+ 17 41750
+ 41343 41774
+ 117 41756
+ 41364 41776
= 41777 41392
= 41776 1
+ 41345 41403
+ 117 41755
+ 41366 41781
= 41782 41399
refl 41780
law 41784
subst 41783 41403 41347 41408 41785
+ 117 41399
+ 41366 118
= 41787 41788
spec 29104 41345 29105
spec 41789 41402 41790
subst 41779 41780 41348 41786 41791
refl 41775
law 41793
subst 41778 41774 41348 41792 41794
+ 117 41392
+ 41364 118
= 41796 41797
spec 29104 41343 29105
spec 41798 41750 41799
subst 41773 41775 41349 41795 41800
refl 41769
law 41802
subst 41772 41768 41349 41801 41803
+ 117 41385
+ 41363 118
= 41805 41806
spec 29104 41342 29105
spec 41807 41751 41808
subst 41767 41769 41350 41804 41809
refl 41763
law 41811
subst 41766 41762 41350 41810 41812
+ 117 41378
+ 29602 118
= 41814 41815
spec 29104 64 29105
spec 41816 41752 41817
subst 41761 41763 41351 41813 41818
= 41340 118
= 41339 1
+ 1 13996
+ 51 41822
* 41823 41402
* 5 132
+ 5 41825
+ 51 41826
* 41827 41755
= 41828 1
+ 41342 41516
+ 64 41830
+ 41402 41831
+ 41363 41518
+ 29602 41833
+ 41755 41834
= 41835 1
+ 41345 2113
+ 41343 41837
+ 41342 41838
+ 64 41839
+ 5 41840
+ 41366 24804
+ 41364 41842
+ 41363 41843
+ 29602 41844
+ 17 41845
= 41846 1
+ 5 41839
+ 64 41848
+ 17 41844
+ 29602 41850
= 41851 41378
= 41850 1
+ 5 41838
+ 41342 41854
+ 17 41843
+ 41363 41856
= 41857 41385
= 41856 1
+ 5 41837
+ 41343 41860
+ 17 41842
+ 41364 41862
= 41863 41392
+ 17 41399
+ 41366 25
= 41865 41866
spec 40999 41345 41000
spec 41867 2113 41868
refl 41861
law 41870
subst 41864 41860 41750 41869 41871
+ 17 41392
+ 41364 25
= 41873 41874
spec 40999 41343 41000
spec 41875 41837 41876
subst 41859 41861 41751 41872 41877
refl 41855
law 41879
subst 41858 41854 41751 41878 41880
+ 17 41385
+ 41363 25
= 41882 41883
spec 40999 41342 41000
spec 41884 41838 41885
subst 41853 41855 41752 41881 41886
refl 41849
law 41888
subst 41852 41848 41752 41887 41889
+ 17 41378
+ 29602 25
= 41891 41892
spec 40999 64 41000
spec 41893 41839 41894
subst 41847 41849 41753 41890 41895
+ 2113 41831
+ 5 41897
+ 24804 41834
+ 17 41899
= 41900 25
= 41899 1
+ 2113 41830
+ 64 41903
+ 24804 41833
+ 29602 41905
= 41906 41378
= 41905 1
+ 2113 41516
+ 41342 41909
+ 24804 41518
+ 41363 41911
= 41912 41385
= 41911 1
+ 2113 41345
+ 41343 41915
+ 24804 41366
+ 41364 41917
= 41918 41392
spec 29476 41345 29477
refl 41916
law 41921
subst 41919 41915 41837 41920 41922
+ 24804 41392
+ 41364 25032
= 41924 41925
spec 25040 41343 25041
spec 41926 41345 41927
subst 41914 41916 41838 41923 41928
refl 41910
law 41930
subst 41913 41909 41838 41929 41931
+ 24804 41385
+ 41363 25032
= 41933 41934
spec 25040 41342 25041
spec 41935 41516 41936
subst 41908 41910 41839 41932 41937
refl 41904
law 41939
subst 41907 41903 41839 41938 41940
+ 24804 41378
+ 29602 25032
= 41942 41943
spec 25040 64 25041
spec 41944 41830 41945
subst 41902 41904 41840 41941 41946
refl 41898
law 41948
subst 41901 41897 41840 41947 41949
+ 41755 1
+ 17 25032
= 41951 41952
spec 40672 2113 40673
spec 41953 41831 41954
subst 41836 41898 41841 41950 41955
subst 41836 41841 41753 41896 41956
* 51 41402
* 41822 41402
+ 41958 41959
* 51 41755
* 41826 41755
+ 41961 41962
= 41963 1
+ 41402 41959
+ 41755 41962
= 41966 41951
= 41962 1
+ 41342 41345
+ 41709 41969
+ 41363 41366
+ 41711 41971
= 41972 1
+ 41343 41969
+ 64 41974
+ 41364 41971
+ 29602 41976
= 41977 41378
+ 41364 41385
+ 41363 41392
= 41979 41980
+ 41448 1
+ 5 41982
= 41451 41983
all 41984
spec 34 41343 2936
spec 41985 41342 41986
spec 41981 41345 41987
refl 41975
law 41989
subst 41978 41974 41830 41988 41990
spec 41714 41969 41715
subst 41973 41975 41831 41991 41992
* 13996 41402
+ 41719 41994
* 5 41755
* 41825 41755
+ 41996 41997
= 41998 1
+ 41709 41994
+ 41711 41997
= 42001 41712
= 41997 1
* 13996 5
* 13996 2113
+ 42004 42005
* 41825 17
* 41825 24804
+ 42007 42008
= 42009 1
+ 41342 42005
+ 41363 42008
= 42012 41385
= 42008 1
* 117 2113
* 1 42015
* 132 24804
* 5 42017
= 42018 59
= 42017 1
* 353 117
* 1301 132
= 42022 14354
refl 42021
law 42024
subst 42023 353 2113 26320 42025
= 1 42022
* 1301 1
* 132 245
= 42028 42029
all 41233
spec 86 117 2936
spec 42031 17 42032
spec 42030 117 42033
subst 42027 42021 42015 42034 42025
subst 42020 42021 41566 42026 42035
subst 42020 41566 41344 41575 42036
refl 42016
law 42038
subst 42019 42015 41344 42037 42039
* 41825 1
* 5 1243
= 42041 42042
spec 85 117 29497
spec 42043 2113 42044
subst 42014 42016 41345 42040 42045
refl 42011
law 42047
subst 42013 42005 41345 42046 42048
+ 1 42008
= 42009 42050
= 42007 1
* 1 153
* 5 151
= 42054 59
spec 26318 5 26319
refl 42053
law 42057
subst 42055 153 29483 42056 42058
spec 42043 5 42044
subst 42052 42053 41342 42059 42060
refl 42006
law 42062
subst 42051 42004 41342 42061 42063
subst 42010 42011 41969 42049 42064
* 41825 25
+ 42007 42041
= 42066 42067
* 29389 8
* 29389 5
* 29389 1
+ 42070 42071
= 42069 42072
all 42073
spec 74 13996 2936
spec 42074 5 42075
spec 42068 2113 42076
subst 42003 42006 41969 42065 42077
refl 42000
law 42079
subst 42002 41994 41969 42078 42080
+ 1 41997
= 41998 42082
refl 41995
law 42084
subst 42083 41719 41709 41724 42085
subst 41999 42000 41970 42081 42086
* 41826 1
+ 59 42041
= 42088 42089
spec 79 13996 40838
spec 42090 41402 42091
subst 41968 41995 41970 42087 42092
subst 41968 41970 41831 41993 42093
refl 41965
law 42095
subst 41967 41959 41831 42094 42096
+ 1 41962
= 41963 42098
= 41961 1
+ 780 26054
+ 3578 26057
= 42102 1
+ 5 26054
+ 17 26057
= 42105 25
refl 42104
law 42107
subst 42106 26054 2113 26096 42108
+ 1 26057
= 42102 42110
spec 56 5 2936
refl 42101
law 42113
subst 42111 780 5 42112 42114
subst 42103 42104 41402 42109 42115
* 51 25
+ 3578 55
= 42117 42118
spec 14654 5 14655
spec 42119 2113 42120
subst 42100 42101 41402 42116 42121
refl 41960
law 42123
subst 42099 41958 41402 42122 42124
subst 41964 41965 41832 42097 42125
* 41827 1
+ 55 42088
= 42127 42128
spec 13932 41822 13933
spec 42129 41402 42130
subst 41829 41960 41832 42126 42131
subst 41829 41832 41753 41957 42132
* 41823 450
* 41827 1302
= 42135 42127
refl 42134
law 42137
subst 42136 450 41402 41731 42138
* 1 1302
= 41339 42140
= 671 1
+ 41822 51
+ 41826 51
= 42144 1
+ 51 13996
+ 1 42146
+ 5 221
= 42148 3472
spec 34 1 2936
spec 33 51 42150
spec 42149 13996 42151
+ 13996 51
+ 1 42153
+ 41825 51
+ 5 42155
= 42156 8
+ 41825 1
+ 1 41825
= 42158 42159
spec 15 13996 2936
spec 42160 51 42161
refl 42154
law 42163
subst 42157 42153 42146 42162 42164
+ 41826 1
+ 5 42158
= 42166 42167
spec 22 13996 40708
spec 42168 51 42169
subst 42145 42154 42147 42165 42170
subst 42145 42147 41823 42152 42171
s 41822
= 1 42144
+ 41822 0
s 42175
+ 41826 0
s 42177
= 42178 198
add0 41822
law 42180
refl 42176
law 42182
subst 42179 42175 41822 42181 42183
addS 41822 0
law 42185
subst 42145 42176 42173 42184 42186
refl 42143
law 42188
subst 42174 42143 42173 42187 42189
= 671 198
= 573 1
* 28703 1
* 40903 5
= 42194 1
+ 55 245
+ 780 1241
= 42197 1
+ 1 245
+ 5 1241
= 42200 8
refl 42199
law 42202
subst 42201 245 13996 32801 42203
+ 1 1241
= 42197 42205
refl 42196
law 42207
subst 42206 55 1 3596 42208
subst 42198 42199 41822 42204 42209
* 40903 1
+ 55 1243
= 42211 42212
spec 13932 117 13933
spec 42213 1 42214
subst 42195 42196 41822 42210 42215
= 573 64
refl 295
law 42218
subst 42217 290 28703 41702 42219
subst 42192 42193 41822 42216 42220
refl 449
law 42222
subst 42191 295 41822 42221 42223
subst 42142 42173 42143 42190 42224
subst 42142 42143 41823 42172 42225
refl 451
law 42227
subst 42141 449 41823 42226 42228
subst 41821 42134 41824 42139 42229
subst 41821 41824 41753 42133 42230
refl 452
law 42232
subst 41820 451 41753 42231 42233
subst 41341 41754 41351 41819 42234
subst 41341 41351 456 41749 42235
gen 42236
gen 42237
gen 42238
gen 42239
mp 461 41338 42240
intro 42241
imp 428 40197
all 42243
imp 42244 89
all 42245
imp 42246 89
imp 209 42247
all 42248
spec 42248 1 2936
mp 97 42250 3660
intro 42251
imp 294 40197
all 42253
imp 42254 89
all 42255
imp 42256 89
imp 384 42257
imp 42248 42258
all 42259
imp 20368 439
all 42261
imp 42262 89
all 42263
imp 42264 89
imp 102 42265
ind 42248
s 37126
* 42268 1
* 310 0
s 42270
= 42269 42271
imp 42272 89
all 42273
imp 42274 89
imp 20368 42275
all 42276
spec 42263 0 2936
mp 20368 20418 2936
mp 102 42279 5405
mp 185 20410 42280
intro 42281
dne 42282
intro 42283
gen 42284
mp 42277 42278 42285
intro 42286
intro 42287
mp 42266 42267 42288
spec 39451 5 39452
mp 107 42290 39454
mp 384 42291 2936
mp 209 2936 42292
* 817 17
s 42294
= 40207 42295
imp 42296 89
all 42297
imp 42298 89
imp 2411 42299
all 42300
imp 42301 89
all 42302
imp 42303 89
* 389 5
= 42305 40377
imp 42306 89
all 42307
imp 42308 89
imp 42309 89
all 42310
* 519 5
= 42312 40388
imp 42313 89
all 42314
imp 42315 89
imp 42316 89
all 42317
imp 42318 89
imp 1269 42319
imp 32253 42320
imp 39065 42321
imp 20422 42322
imp 37117 39108
imp 225 42324
all 42325
* 690 5
s 40413
= 42327 42328
imp 42329 89
all 42330
imp 42331 89
imp 42332 89
all 42333
imp 42334 89
imp 384 42335
imp 39178 42336
imp 42326 42337
imp 3399 42338
all 42339
= 59 695
imp 42341 89
all 42342
imp 42343 89
imp 368 42344
imp 225 42345
all 42346
* 723 5
* 20746 1
s 42349
= 42348 42350
imp 42351 89
all 42352
imp 42353 89
imp 42354 89
all 42355
imp 42356 89
imp 384 42357
imp 380 42358
imp 42347 42359
imp 3420 42360
all 42361
all 42362
spec 405 117 2936
spec 42363 17 42364
spec 42340 17 42365
spec 42323 5 42366
mp 364 42367 2936
mp 376 42368 2936
mp 32249 42369 32289
mp 745 42370 2936
* 35298 17
s 42372
= 40520 42373
imp 42374 89
all 42375
imp 42376 89
imp 21529 42377
all 42378
imp 42379 89
all 42380
imp 42381 89
* 39288 1
* 35801 17
s 42384
= 42383 42385
imp 42386 89
all 42387
imp 42388 89
imp 2530 42389
all 42390
imp 42391 89
all 42392
imp 42393 89
* 132 42373
+ 42395 17
* 35298 42396
s 42397
= 40520 42398
imp 42399 89
all 42400
imp 42401 89
imp 21529 42402
all 42403
* 17 40377
+ 42405 1
spec 42392 42406 2936
* 723 1
= 42408 5
imp 42409 89
all 42410
imp 42411 89
s 40593
* 40256 42413
* 117 42413
+ 42415 5
* 817 42416
s 42417
= 1 42398
* 35298 1
s 42420
* 132 42421
+ 42422 1
* 35298 42423
s 42424
* 40496 42421
= 42425 42426
* 35801 1
s 42428
* 5 42429
+ 42430 1
* 35801 42431
s 42432
* 35801 5
s 42434
* 42435 42429
= 42433 42436
all 42437
spec 416 817 2936
spec 42438 117 42439
spec 42427 5 42440
refl 42418
law 42442
subst 42419 42418 42414 42441 42443
* 40496 42373
= 40520 42445
imp 42446 89
all 42447
imp 42448 89
* 35801 369
s 42450
= 42408 42451
imp 42452 89
all 42453
imp 42454 89
* 42451 5
= 42408 42456
imp 42457 89
all 42458
imp 42459 89
imp 42455 42460
= 40457 17
imp 42462 89
all 42463
imp 42464 89
= 40457 69
imp 42466 89
all 42467
imp 42468 89
imp 42465 42469
all 42470
* 198 517
s 42472
spec 256 42473 2936
spec 42471 40256 42474
spec 42461 42413 42475
= 42383 42451
imp 42477 89
all 42478
imp 42479 89
imp 977 42480
spec 42481 1 2936
spec 214 132 40151
mp 21529 21531 2936
mp 21414 42483 42484
mp 2463 42485 2936
mp 1310 42482 42486
mp 40524 42476 42487
mp 42449 2936 42488
intro 42489
* 35801 117
s 42491
* 42451 42492
= 42383 42493
imp 42494 89
all 42495
imp 42496 89
subst 2338 1 132 2936 5456
* 917 695
s 42499
* 42500 1
= 42501 5
imp 42502 89
all 42503
imp 42504 89
* 42413 40256
= 1 42445
* 40496 1
* 1 40496
= 42508 42509
spec 66 40256 2936
spec 42510 42413 42511
refl 42414
law 42513
subst 42507 42414 42506 42512 42514
* 5037 1
= 42516 42373
imp 42517 89
all 42518
imp 42519 89
= 42501 42492
imp 42521 89
all 42522
imp 42523 89
* 42492 5
= 42501 42525
imp 42526 89
all 42527
imp 42528 89
imp 42524 42529
* 1422 728
s 42531
* 42532 1
= 42533 17
imp 42534 89
all 42535
imp 42536 89
= 42533 69
imp 42538 89
all 42539
imp 42540 89
imp 42537 42541
all 42542
spec 256 5014 2936
spec 42543 42413 42544
spec 42530 40256 42545
* 5014 17
= 42547 42413
spec 42518 17 2936
mp 42548 42549 2936
intro 42550
mp 42520 42546 42551
subst 42505 42506 42414 42515 42552
subst 42497 132 1 42498 42553
mp 42449 2936 42554
intro 42555
mp 2463 42490 42556
intro 42557
dne 42558
subst 42412 42414 42418 42444 42559
intro 42560
gen 42561
mp 42404 42407 42562
intro 42563
mp 42394 2936 42564
intro 42565
gen 42566
mp 42308 2936 42567
intro 42568
dne 42569
mp 42382 2936 42570
intro 42571
gen 42572
mp 42311 42371 42573
intro 42574
dne 42575
mp 42304 2936 42576
intro 42577
gen 42578
mp 42246 42293 42579
intro 42580
dne 42581
intro 42582
intro 42583
gen 42584
mp 42260 42289 42585
mp 42249 42252 42586
intro 42587
intro 42588
gen 42589
gen 42590
mp 448 42242 42591
intro 42592
s 153
* 17 42594
+ 42595 5
* 117 42596
s 42597
= 42598 1
* 5 2207
* 1 42600
+ 29481 29602
+ 42601 42602
+ 51 42603
s 353
* 42605 42594
= 1 42606
= 42606 1
+ 51 29602
+ 51 29481
* 42609 42610
+ 51 2113
+ 51 29483
* 42612 42613
= 42614 1
+ 42601 29602
+ 42610 42616
* 5 41344
+ 42618 2113
+ 42613 42619
= 42620 1
+ 29481 42616
+ 51 42622
+ 29483 42619
+ 51 42624
= 42625 221
+ 42618 1
+ 29483 42627
+ 29483 1
+ 42618 42629
= 42628 42630
+ 2111 8
+ 2111 1
+ 5 42633
= 42632 42634
all 42635
spec 34 29481 2936
spec 42636 42601 42637
spec 42631 29602 42638
refl 42623
law 42640
subst 42626 42622 42603 42639 42641
+ 42613 1
+ 51 42629
= 42643 42644
spec 3474 29481 3475
spec 42645 42616 42646
subst 42621 42623 42604 42642 42647
* 51 42610
* 29602 42610
+ 42649 42650
* 51 42613
* 2113 42613
+ 42652 42653
= 42654 1
+ 42610 42650
+ 42613 42653
= 42657 42643
= 42653 1
+ 29602 42601
+ 2113 1
+ 1 2113
= 42661 42662
spec 15 29602 2936
spec 42663 42601 42664
* 29602 29481
+ 41633 42666
* 2113 51
* 2113 29483
+ 42668 42669
= 42670 1
+ 29602 42666
+ 2113 42669
= 42673 42661
= 42669 1
* 1 2207
* 5 42676
* 5 2205
* 17 42678
= 42679 1
* 64 2207
spec 41642 2207 41643
* 59 2207
* 69 2205
= 42684 26475
= 70 29481
spec 66 5 2936
spec 42686 1 42687
refl 42683
law 42689
subst 42685 59 64 42688 42690
= 1 42684
spec 29607 1 29608
spec 84 2207 42693
subst 42692 42683 42677 42694 42690
subst 42680 42683 42681 42691 42695
subst 42680 42681 42601 42682 42696
* 17 29481
* 5 42698
* 117 29483
* 17 42700
= 42701 70
= 42700 1
* 29481 17
spec 29546 17 29547
* 70 17
* 153 117
= 42707 13996
refl 42706
law 42709
subst 42708 70 29481 29524 42710
= 1 42707
spec 29558 17 29564
subst 42712 42706 42698 42713 42710
subst 42703 42706 42704 42711 42714
subst 42703 42704 42676 42705 42715
refl 42699
law 42717
subst 42702 42698 42676 42716 42718
spec 29606 29481 29609
subst 42675 42699 42677 42719 42720
subst 42675 42677 42601 42697 42721
refl 42672
law 42723
subst 42674 42666 42601 42722 42724
+ 1 42669
= 42670 42726
spec 53 29602 2936
refl 42667
law 42729
subst 42727 41633 29602 42728 42730
subst 42671 42672 42660 42725 42731
* 2113 221
+ 42668 29604
= 42733 42734
* 24804 8
* 24804 5
+ 42737 41571
= 42736 42738
all 42739
spec 74 29602 2936
spec 42740 51 42741
spec 42735 29481 42742
subst 42659 42667 42660 42732 42743
subst 42659 42660 42616 42665 42744
refl 42656
law 42746
subst 42658 42650 42616 42745 42747
+ 1 42653
= 42654 42749
= 42652 1
* 51 29481
+ 23978 42752
* 51 29483
+ 23978 42754
= 42755 1
+ 51 42752
+ 51 42754
= 42758 221
spec 56 29481 2936
refl 42757
law 42761
subst 42759 42752 29481 42760 42762
+ 1 42754
= 42755 42764
refl 42753
law 42766
subst 42765 23978 51 23990 42767
subst 42756 42757 42610 42763 42768
* 51 221
+ 23978 55
= 42770 42771
spec 14654 51 14655
spec 42772 29481 42773
subst 42751 42753 42610 42769 42774
refl 42651
law 42776
subst 42750 42649 42610 42775 42777
subst 42655 42656 42617 42748 42778
* 42612 1
+ 55 29604
= 42780 42781
spec 13932 29602 13933
spec 42782 42610 42783
subst 42615 42651 42617 42779 42784
subst 42615 42617 42604 42648 42785
* 42609 407
* 42612 42594
= 42788 42780
= 42594 1
+ 29481 51
+ 1 29483
= 42629 42792
spec 15 29481 2936
spec 42793 51 42794
s 29481
+ 29483 51
= 1 42797
= 42797 1
+ 29481 0
s 42800
+ 29483 0
s 42802
= 42803 198
add0 29481
law 42805
refl 42801
law 42807
subst 42804 42800 29481 42806 42808
addS 29481 0
law 42810
subst 42799 42801 42796 42809 42811
refl 42791
law 42813
subst 42798 42791 42796 42812 42814
= 42594 198
refl 407
law 42817
subst 42816 70 29481 29524 42818
subst 42790 42796 42791 42815 42819
subst 42790 42791 42610 42795 42820
refl 42787
law 42822
subst 42789 407 42610 42821 42823
* 1 42594
= 42606 42825
= 42605 1
+ 29602 51
spec 42663 51 42664
s 29602
+ 2113 51
= 1 42831
= 42831 1
+ 29602 0
s 42834
+ 2113 0
s 42836
= 42837 198
add0 29602
law 42839
refl 42835
law 42841
subst 42838 42834 29602 42840 42842
addS 29602 0
law 42844
subst 42833 42835 42830 42843 42845
refl 42828
law 42847
subst 42832 42828 42830 42846 42848
= 42605 198
refl 412
law 42851
subst 42850 69 29602 29614 42852
subst 42827 42830 42828 42849 42853
subst 42827 42828 42609 42829 42854
refl 413
law 42856
subst 42826 412 42609 42855 42857
subst 42608 42787 42611 42824 42858
subst 42608 42611 42604 42786 42859
subst 42607 413 42604 42860 42857
+ 42603 51
+ 29483 2113
+ 42618 42863
+ 42864 51
= 42865 1
+ 51 42602
+ 42601 42867
+ 42618 221
+ 51 42627
= 42869 42870
* 17 41365
+ 42872 8
+ 42872 1
+ 5 42874
= 42873 42875
all 42876
spec 34 42601 2936
spec 42877 51 42878
spec 42871 42602 42879
+ 42602 51
+ 42601 42881
+ 42863 51
+ 42618 42883
= 42884 42627
= 42883 1
+ 29481 42609
+ 29483 221
= 42888 42644
spec 42636 51 42637
spec 42889 29602 42890
+ 29481 42828
+ 29483 42831
= 42893 42629
refl 42892
law 42895
subst 42894 42828 42609 42829 42896
+ 42863 1
+ 29483 42661
= 42898 42899
+ 2111 5
+ 42901 1
= 42902 42632
all 42903
spec 23 29481 2936
spec 42904 29602 42905
spec 42900 51 42906
subst 42886 42892 42887 42897 42907
subst 42886 42887 42867 42891 42908
refl 42882
law 42910
subst 42885 42881 42867 42909 42911
+ 42864 1
+ 42618 42898
= 42913 42914
+ 42872 5
+ 42916 1
= 42917 42873
all 42918
spec 23 42601 2936
spec 42919 42602 42920
spec 42915 51 42921
subst 42866 42882 42868 42912 42922
subst 42866 42868 42604 42880 42923
s 42603
= 1 42865
+ 42603 0
s 42927
+ 42864 0
s 42929
= 42930 198
add0 42603
law 42932
refl 42928
law 42934
subst 42931 42927 42603 42933 42935
addS 42603 0
law 42937
subst 42866 42928 42925 42936 42938
refl 42862
law 42940
subst 42926 42862 42925 42939 42941
= 42598 198
= 42597 1
* 1 29602
+ 42945 5
+ 1 42946
* 17 42947
* 5 2113
+ 42949 17
+ 5 42950
* 117 42951
= 42952 1
* 17 42946
+ 70 42954
* 117 42950
+ 153 42956
= 42957 1
+ 29481 42954
+ 29483 42956
= 42960 42629
= 42956 1
* 17 42945
+ 42963 69
* 117 42949
+ 42965 353
= 42966 1
+ 42601 69
+ 42618 353
= 42969 42627
refl 42968
law 42971
subst 42970 69 29602 29614 42972
+ 1 353
= 42966 42974
= 42965 1
* 17 29602
* 1 42977
* 5 42015
= 42979 59
= 42015 1
* 29602 17
spec 29606 17 29609
* 69 17
= 42021 13996
refl 42984
law 42986
subst 42985 69 29602 29614 42987
= 1 42021
spec 29621 17 29622
subst 42989 42984 42977 42990 42987
subst 42981 42984 42982 42988 42991
subst 42981 42982 42600 42983 42992
refl 42978
law 42994
subst 42980 42977 42600 42993 42995
* 29481 29602
spec 29546 29602 29547
* 70 29602
* 153 2113
= 43000 41343
refl 42999
law 43002
subst 43001 70 29481 29524 43003
= 1 43000
spec 29558 29602 29564
subst 43005 42999 42963 43006 43003
subst 42976 42999 42997 43004 43007
subst 42976 42997 42978 42998 43008
subst 42976 42978 42601 42996 43009
refl 42964
law 43011
subst 42975 42963 42601 43010 43012
subst 42967 42968 42616 42973 43013
+ 42949 1
* 117 43015
+ 42965 245
= 43016 43017
spec 26363 42945 26364
spec 43018 5 43019
subst 42962 42964 42616 43014 43020
refl 42959
law 43022
subst 42961 42954 42616 43021 43023
+ 1 42956
= 42957 43025
refl 42955
law 43027
subst 43026 70 29481 29524 43028
subst 42958 42959 42622 43024 43029
spec 26363 1 26364
spec 40774 42946 43031
subst 42953 42955 42622 43030 43032
subst 42953 42622 42603 42639 43033
= 42597 245
= 42596 1
+ 42946 1
+ 42950 5
= 43038 1
+ 42945 13
+ 42949 8
+ 5 43015
= 43041 43042
* 17 24804
+ 43044 8
+ 43044 1
+ 5 43046
= 43045 43047
all 43048
spec 34 42945 2936
spec 43049 1 43050
spec 43043 5 43051
+ 42945 8
+ 42949 18
= 43054 43015
refl 43053
law 43056
subst 43055 8 13 32858 43057
+ 42950 1
+ 42949 25
= 43059 43060
+ 43044 5
+ 43062 1
= 43063 43045
all 43064
spec 23 42945 2936
spec 43065 5 43066
spec 43061 1 43067
subst 43039 43053 43040 43058 43068
subst 43039 43040 42947 43052 43069
= 42596 13
= 42595 1
* 5 42610
* 17 42613
= 43074 1
+ 5 42945
spec 3717 42945 3718
* 5 29481
+ 40758 43078
* 17 29483
+ 40761 43080
= 43081 1
+ 5 43078
+ 17 43080
= 43084 25
= 43080 1
* 64 17
spec 41642 17 41643
* 59 17
* 69 117
= 43090 13996
refl 43089
law 43092
subst 43091 59 64 42688 43093
= 1 43090
spec 84 17 42693
subst 43095 43089 43078 43096 43093
subst 43086 43089 43087 43094 43097
subst 43086 43087 42945 43088 43098
refl 43083
law 43100
subst 43085 43078 42945 43099 43101
+ 1 43080
= 43081 43103
refl 43079
law 43105
subst 43104 40758 5 40784 43106
subst 43082 43083 43076 43102 43107
spec 40791 29481 40792
subst 43075 43079 43076 43108 43109
subst 43075 43076 42946 43077 43110
= 42595 70
refl 408
law 43113
subst 43112 407 42610 42821 43114
subst 43072 43073 42946 43111 43115
refl 409
law 43117
subst 43071 408 42946 43116 43118
subst 43036 43037 42947 43070 43119
refl 410
law 43121
subst 43035 409 42947 43120 43122
subst 42944 42948 42603 43034 43123
refl 411
law 43125
subst 42943 410 42603 43124 43126
subst 42599 42925 42862 42942 43127
subst 42599 42862 42604 42924 43128
subst 42599 42604 413 42861 43129
gen 43130
gen 43131
gen 43132
mp 417 42593 43133
intro 43134
* 2447 5
* 5014 1
s 43137
= 43136 43138
imp 43139 89
all 43140
imp 43141 89
imp 43142 89
all 43143
imp 43144 89
= 58 369
imp 43146 89
all 43147
spec 39064 198 2936
spec 243 1 2936
mp 243 43149 43150
spec 32117 117 32119
+ 198 5
= 43153 17
spec 426 5 2936
+ 6 17
= 43156 1
+ 51 13
+ 173 5
= 1 43159
= 43159 1
+ 28683 5
= 43162 1
+ 51 18
= 43164 221
refl 3472
law 43166
subst 43165 8 13 32858 43167
+ 28683 1
+ 51 25
= 43169 43170
spec 3474 5 3475
spec 43171 1 43172
subst 43163 3472 43158 43168 43173
= 43159 13
= 173 1
spec 3717 51 3718
+ 17 51
= 1 43178
= 43178 1
s 32382
= 43181 198
refl 4657
law 43183
subst 43182 4656 5 32491 43184
addS 5 0
law 43186
subst 43180 4657 6 43185 43187
refl 4651
law 43189
subst 43179 4651 6 43188 43190
subst 43176 4651 3470 43177 43191
refl 7
law 43193
subst 43175 6 3470 43192 43194
subst 43161 3471 43158 43174 43195
subst 43160 7 43158 43196 43194
+ 221 5
spec 3474 1 3475
spec 3473 5 43199
= 43156 42
refl 43153
law 43202
subst 43201 198 221 4670 43203
subst 43157 43198 43158 43200 43204
subst 43157 43158 7 43197 43205
subst 43157 7 17 2936 43206
mp 43154 43155 43207
intro 43208
mp 428 43152 43209
mp 2358 43210 2936
mp 1269 43151 43211
* 39199 5
s 42516
= 43213 43214
imp 43215 89
all 43216
imp 43217 89
imp 43218 89
all 43219
imp 43220 89
* 2447 1
* 2446 2446
* 2446 43223
s 43224
= 43222 43225
imp 43226 89
all 43227
= 221 2446
imp 43229 89
all 43230
imp 43231 89
spec 351 385 2936
= 221 573
imp 43234 89
all 43235
imp 43236 89
imp 225 43237
imp 37073 43238
spec 238 173 2936
spec 43239 369 43240
mp 37069 43241 40355
mp 3399 43242 2936
mp 43232 43233 43243
* 802 5
s 42501
= 43245 43246
imp 43247 89
all 43248
imp 43249 89
imp 43250 89
all 43251
imp 43252 89
* 566 39198
* 20704 43254
+ 43255 5
* 39199 43256
= 43257 43214
imp 43258 89
all 43259
imp 43260 89
* 290 2446
* 37152 43262
+ 43263 1
spec 43251 43264 2936
* 2447 43264
* 5014 43263
s 43267
= 43266 43268
spec 43259 43263 2936
= 43257 1
* 2447 43263
+ 43272 43222
* 39199 43255
+ 43274 43213
= 43275 1
+ 43272 43225
* 39198 39198
* 39198 43278
s 43279
+ 43274 43280
= 43281 1
* 518 43263
s 43283
+ 43272 43284
* 2256 43255
s 43286
+ 43274 43287
= 43288 1
+ 2447 518
* 43290 43263
s 43291
+ 39199 2256
* 43293 43255
s 43294
* 1 43255
s 43296
= 43295 43297
= 1 5037
= 5037 1
+ 290 173
* 43301 517
s 43302
+ 566 290
* 43304 524
s 43305
= 43306 1
+ 2446 518
s 43308
= 1 43293
+ 39199 1
+ 39198 1
s 43312
= 43311 43313
spec 11 2446 2936
spec 43314 518 43315
refl 43290
law 43317
subst 43310 43290 43309 43316 43318
= 43306 198
* 43304 1
+ 576 295
= 43321 43322
+ 568 5
* 43324 1
+ 39658 59
= 43325 43326
all 43327
spec 80 290 2936
spec 43328 173 43329
spec 43323 517 43330
refl 43303
law 43332
subst 43320 43302 43308 43331 43333
subst 43307 43309 43290 43319 43334
s 29916
= 5037 43336
+ 290 17
s 43338
= 1 43304
addS 290 17
law 43341
refl 43301
law 43343
subst 43340 43301 43339 43342 43344
= 568 198
+ 566 117
= 1 43347
refl 43338
law 43349
subst 43348 43338 132 2936 43350
refl 566
law 43352
subst 43346 132 43338 43351 43353
subst 40924 43339 43301 43345 43354
refl 5014
law 43356
subst 43337 566 43301 43355 43357
subst 43300 43303 43290 43335 43358
subst 43299 5014 43290 43359 43357
refl 43292
law 43361
subst 43298 43290 5014 43360 43362
+ 43272 43283
s 43364
+ 43274 43286
s 43366
= 43367 198
= 1 43294
* 43293 1
* 39199 1
* 2256 1
+ 43371 43372
= 43370 43373
+ 802 5
* 43375 1
* 802 1
+ 43377 59
= 43376 43378
all 43379
spec 80 2447 2936
spec 43380 518 43381
spec 43374 43263 43382
refl 43291
law 43384
subst 43369 43291 43364 43383 43385
refl 43365
law 43387
subst 43368 43364 43291 43386 43388
addS 43272 43283
law 43390
subst 43289 43365 43292 43389 43391
subst 43289 43292 43268 43363 43392
+ 43274 198
= 43281 43394
= 1 43286
= 43286 1
* 173 37152
* 517 43262
* 43398 43399
* 524 43254
* 1 43401
= 43402 43279
* 290 20704
= 1 43404
= 43404 1
* 290 37138
* 290 17
* 566 43408
= 43409 576
refl 43407
law 43411
subst 43410 37138 517 2936 43412
+ 42949 29483
+ 29602 43414
+ 5 43415
= 1 43409
= 43409 1
+ 5 29602
* 28703 43419
* 40903 41346
= 43421 1
+ 43419 43414
+ 41346 1
+ 17 42661
= 43424 43425
spec 40672 29602 40673
spec 43426 43414 43427
* 51 43419
* 117 43419
+ 43429 43430
* 51 41346
* 132 41346
+ 43432 43433
= 43434 1
+ 43419 43430
+ 41346 43433
= 43437 43424
= 43433 1
+ 29483 42949
+ 1 2111
= 42633 43441
spec 15 29483 2936
spec 43442 42949 43443
* 117 29602
+ 153 43445
* 132 2113
+ 151 43447
= 43448 1
+ 29483 43445
+ 2111 43447
= 43451 42633
= 43447 1
* 5 353
* 17 1301
= 43455 70
refl 43454
law 43457
subst 43456 353 2113 26320 43458
* 29483 17
* 2111 1
* 17 1243
= 43461 43462
spec 29607 117 29608
spec 43463 17 43464
* 153 17
* 151 117
= 43467 13996
refl 43466
law 43469
subst 43468 153 29483 42056 43470
= 1 43467
* 151 1
* 132 70
= 43473 43474
spec 42031 5 42032
spec 43475 17 43476
subst 43472 43466 43445 43477 43470
subst 43453 43466 43460 43471 43478
subst 43453 43460 43454 43465 43479
subst 43453 43454 42949 43459 43480
refl 43450
law 43482
subst 43452 43445 42949 43481 43483
+ 1 43447
= 43448 43485
refl 43446
law 43487
subst 43486 153 29483 42056 43488
subst 43449 43450 43440 43484 43489
* 132 25
+ 151 1243
= 43491 43492
spec 26330 5 26331
spec 43493 29602 43494
subst 43439 43446 43440 43490 43495
subst 43439 43440 43414 43444 43496
refl 43436
law 43498
subst 43438 43430 43414 43497 43499
+ 1 43433
= 43434 43501
= 43432 1
* 51 29602
+ 780 43504
+ 3578 26054
= 43506 1
+ 5 43504
+ 17 26054
= 43509 25
spec 56 29602 2936
refl 43508
law 43512
subst 43510 43504 29602 43511 43513
+ 1 26054
= 43506 43515
refl 43505
law 43517
subst 43516 780 5 42112 43518
subst 43507 43508 43419 43514 43519
spec 42119 29602 42120
subst 43503 43505 43419 43520 43521
refl 43431
law 43523
subst 43502 43429 43419 43522 43524
subst 43435 43436 43423 43500 43525
spec 42213 43419 42214
subst 43422 43431 43423 43526 43527
subst 43422 43423 43416 43428 43528
* 28703 37138
* 40903 43408
= 43531 42211
= 43408 1
* 28683 5
* 28703 17
= 43535 1
+ 780 69
+ 3578 353
= 43538 1
+ 5 69
+ 17 353
= 43541 25
refl 43540
law 43543
subst 43542 69 29602 29614 43544
= 43538 42974
refl 43537
law 43547
subst 43546 780 5 42112 43548
subst 43539 43540 43419 43545 43549
= 42193 42196
spec 13932 17 13933
spec 43551 5 43552
subst 43536 43537 43419 43550 43553
= 43408 29481
= 290 1
spec 29982 51 29983
= 1 41687
= 41687 1
= 41691 198
refl 43181
law 43561
subst 43560 32382 17 32392 43562
addS 17 0
law 43564
subst 43559 43181 173 43563 43565
refl 43178
law 43567
subst 43558 43178 173 43566 43568
subst 43556 43178 28683 43557 43569
refl 37138
law 43571
subst 43555 173 28683 43570 43572
subst 43533 43534 43419 43554 43573
refl 43530
law 43575
subst 43532 37138 43419 43574 43576
* 1 43408
= 43409 43578
subst 43579 290 28703 41702 43412
subst 43418 43530 43420 43577 43580
subst 43418 43420 43416 43529 43581
subst 43417 43407 43416 43582 43412
+ 5 29483
* 28683 43584
+ 17 2111
* 28703 43586
= 43587 1
+ 29602 42949
+ 43584 43589
+ 2113 43044
+ 43586 43591
= 43592 1
+ 29483 43589
+ 5 43594
+ 2111 43591
+ 17 43596
= 43597 25
= 43596 1
+ 29602 43440
+ 2111 43044
+ 2113 43601
= 43602 42661
refl 43600
law 43604
subst 43603 43440 43414 43444 43605
+ 2111 42661
+ 2113 42633
= 43607 43608
+ 29428 8
+ 5 29640
= 43610 43611
all 43612
spec 34 29483 2936
spec 43613 29602 43614
spec 43609 42949 43615
subst 43599 43600 43415 43606 43616
refl 43595
law 43618
subst 43598 43594 43415 43617 43619
+ 43586 1
+ 17 42633
= 43621 43622
spec 40672 29483 40673
spec 43623 43589 43624
subst 43593 43595 43416 43620 43625
* 51 43584
* 17 43584
+ 43627 43628
* 51 43586
* 117 43586
+ 43630 43631
= 43632 1
+ 43584 43628
+ 43586 43631
= 43635 43621
= 43631 1
+ 69 43080
* 117 2111
+ 353 43639
= 43640 1
+ 29602 43080
+ 2113 43639
= 43643 42661
= 43639 1
* 29602 117
spec 29606 117 29609
* 353 132
= 43648 14354
refl 43090
law 43650
subst 43649 69 29602 29614 43651
= 1 43648
spec 29621 117 29622
subst 43653 43090 43080 43654 43651
subst 43645 43090 43646 43652 43655
subst 43645 43646 42949 43647 43656
refl 43642
law 43658
subst 43644 43080 42949 43657 43659
+ 1 43639
= 43640 43661
refl 43638
law 43663
subst 43662 69 29602 29614 43664
subst 43641 43642 43589 43660 43665
* 117 25
+ 353 245
= 43667 43668
spec 26363 5 26364
spec 43669 29483 43670
subst 43637 43638 43589 43666 43671
refl 43634
law 43673
subst 43636 43628 43589 43672 43674
+ 1 43631
= 43632 43676
= 43630 1
+ 780 42754
* 51 2111
+ 3578 43680
= 43681 1
+ 5 42754
+ 17 43680
= 43684 25
spec 56 29483 2936
refl 43683
law 43687
subst 43685 42754 29483 43686 43688
+ 1 43680
= 43681 43690
refl 43679
law 43692
subst 43691 780 5 42112 43693
subst 43682 43683 43584 43689 43694
spec 42119 29483 42120
subst 43678 43679 43584 43695 43696
refl 43629
law 43698
subst 43677 43627 43584 43697 43699
subst 43633 43634 43590 43675 43700
spec 43551 43584 43552
subst 43588 43629 43590 43701 43702
subst 43588 43590 43416 43626 43703
* 28683 37152
* 28703 20704
= 43706 42193
= 20704 1
* 28703 5
* 40903 17
= 43710 1
+ 780 153
+ 3578 151
= 43713 1
+ 5 153
+ 17 151
= 43716 25
refl 43715
law 43718
subst 43717 153 29483 42056 43719
+ 1 151
= 43713 43721
refl 43712
law 43723
subst 43722 780 5 42112 43724
subst 43714 43715 43584 43720 43725
spec 42213 5 42214
subst 43711 43712 43584 43726 43727
= 20704 29481
refl 37152
law 43730
subst 43729 290 28703 41702 43731
subst 43708 43709 43584 43728 43732
refl 43705
law 43734
subst 43707 37152 43584 43733 43735
* 1 20704
= 43404 43737
refl 43398
law 43739
subst 43738 173 28683 43570 43740
subst 43406 43705 43585 43736 43741
subst 43406 43585 43416 43704 43742
subst 43406 43416 43407 43583 43743
subst 43406 43407 2446 43413 43744
subst 43405 43398 2446 43745 43740
* 39198 1
= 43747 43279
= 1 43401
= 43401 1
* 517 290
* 43751 2446
* 524 566
* 43753 39198
* 1 39198
= 43754 43755
= 1081 29916
spec 66 517 2936
spec 43757 290 43758
refl 43752
law 43760
subst 43756 43751 2446 43759 43761
= 1 43754
* 43753 1
* 524 576
= 43764 43765
* 2606 1
* 695 59
= 43767 43768
all 43769
spec 86 517 2936
spec 43770 290 43771
spec 43766 2446 43772
subst 43763 43752 43399 43773 43761
subst 43750 43752 43223 43762 43774
refl 43399
law 43776
subst 43749 43399 43223 43775 43777
refl 43224
law 43779
subst 43748 43223 43399 43778 43780
subst 43403 2446 43398 43746 43781
* 20704 1
* 2256 43783
* 43404 1081
= 43784 43785
* 21649 59
* 573 2608
= 43787 43788
all 43789
* 39655 59
* 5335 70
= 43791 43792
all 43793
all 43794
spec 359 173 2936
spec 43795 517 43796
spec 43790 37152 43797
spec 43786 43262 43798
subst 43397 43400 43224 43782 43799
refl 43283
law 43801
subst 43396 43283 43224 43800 43802
refl 43277
law 43804
subst 43395 43224 43283 43803 43805
subst 43282 43285 43268 43393 43806
+ 43274 1
= 43275 43808
refl 43273
law 43810
subst 43809 43222 43225 2936 43811
subst 43276 43277 43268 43807 43812
+ 43255 1
* 39199 43814
+ 43274 43371
= 43815 43816
* 802 8
+ 43245 43377
= 43818 43819
all 43820
spec 74 2447 2936
spec 43821 43263 43822
spec 43817 1 43823
subst 43271 43273 43268 43813 43824
mp 43269 43270 43825
intro 43826
mp 43261 43265 43827
intro 43828
mp 43253 2936 43829
intro 43830
gen 43831
mp 43228 43244 43832
intro 43833
dne 43834
mp 43221 2936 43835
intro 43836
gen 43837
mp 43148 43212 43838
intro 43839
dne 43840
mp 43145 2936 43841
intro 43842
gen 43843
mp 383 2936 43844
intro 43845
dne 43846
intro 43847
intro 43848
intro 43849
intro 43850
gen 43851
gen 43852
gen 43853
gen 43854
mp 406 43135 43855
intro 43856
* 1301 69
= 43858 1
* 117 83
* 117 69
* 132 43861
= 43862 1
* 117 41641
* 151 153
= 1 43865
spec 43475 70 43476
refl 355
law 43868
subst 43866 355 43864 43867 43869
= 43862 1243
= 43861 1
* 17 153
= 1 43873
= 43873 1
= 43873 70
refl 41641
law 43877
subst 43876 70 29481 29524 43878
subst 43875 43078 42945 43099 43879
subst 43874 41641 42945 43880 43878
* 17 64
= 43445 1
* 1 69
= 43454 59
refl 43884
law 43886
subst 43885 69 29602 29614 43887
* 29481 5
spec 29546 5 29547
* 70 5
= 43466 29481
refl 43891
law 43893
subst 43892 70 29481 29524 43894
= 1 43466
spec 29558 5 29564
subst 43896 43891 43882 43897 43894
subst 43883 43891 43889 43895 43898
subst 43883 43889 43884 43890 43899
subst 43883 43884 42945 43888 43900
= 43861 245
refl 83
law 43903
subst 43902 59 64 42688 43904
subst 43872 43882 42945 43901 43905
subst 43872 42945 41641 43881 43906
refl 43860
law 43908
subst 43871 83 41641 43907 43909
subst 43863 43864 355 43870 43910
spec 42030 59 42033
subst 43859 43860 355 43911 43912
gen 43913
gen 43914
gen 43915
gen 43916
mp 360 43857 43917
intro 43918
* 17 2207
s 43920
= 37141 43921
imp 43922 89
all 43923
imp 43924 89
s 59
* 6 43926
= 43927 346
spec 43923 43926 2936
s 64
* 198 43930
* 1 24455
s 43932
= 43931 43933
* 6 5
s 43935
* 35594 43936
= 43937 1
+ 24455 43932
+ 24455 43939
+ 24455 43940
+ 1 43941
+ 1 43942
+ 1 43943
+ 51 43944
+ 51 43945
* 198 198
* 198 43947
s 43948
* 6 6
* 6 43950
s 43951
= 1 43952
= 43952 1
+ 43945 51
+ 344 345
+ 344 43956
+ 344 43957
+ 5 43958
+ 5 43959
+ 5 43960
+ 51 43961
+ 43962 51
= 43963 1
+ 43944 51
+ 51 43965
+ 43961 51
+ 51 43967
= 43968 221
= 43967 1
+ 51 43943
+ 1 43971
spec 42149 43943 42151
+ 43943 51
+ 1 43974
+ 43960 51
+ 5 43976
= 43977 8
= 43976 1
+ 51 43942
+ 1 43980
spec 42149 43942 42151
+ 43942 51
+ 1 43983
+ 43959 51
+ 5 43985
= 43986 8
= 43985 1
+ 51 43941
+ 1 43989
spec 42149 43941 42151
+ 43941 51
+ 1 43992
+ 43958 51
+ 5 43994
= 43995 8
= 43994 1
+ 51 43940
+ 24455 43998
+ 344 221
+ 344 1
+ 51 44001
= 44000 44002
+ 2207 8
+ 2207 1
+ 5 44005
= 44004 44006
all 44007
spec 34 24455 2936
spec 44008 51 44009
spec 44003 43940 44010
+ 43940 51
+ 24455 44012
+ 43957 51
+ 344 44014
= 44015 44001
= 44014 1
+ 51 43939
+ 24455 44018
spec 44003 43939 44010
+ 43939 51
+ 24455 44021
+ 43956 51
+ 344 44023
= 44024 44001
= 44023 1
+ 51 43932
+ 24455 44027
spec 44003 43932 44010
+ 43932 51
+ 24455 44030
+ 345 51
+ 344 44032
= 44033 44001
+ 345 1
+ 1 345
= 44035 44036
spec 15 43932 2936
spec 44037 51 44038
refl 44031
law 44040
subst 44034 44030 44027 44039 44041
+ 43956 1
+ 344 44035
= 44043 44044
+ 2207 5
+ 44046 1
= 44047 44004
all 44048
spec 23 24455 2936
spec 44049 43932 44050
spec 44045 51 44051
subst 44026 44031 44028 44042 44052
subst 44026 44028 44018 44029 44053
refl 44022
law 44055
subst 44025 44021 44018 44054 44056
+ 43957 1
+ 344 44043
= 44058 44059
spec 44049 43939 44050
spec 44060 51 44061
subst 44017 44022 44019 44057 44062
subst 44017 44019 43998 44020 44063
refl 44013
law 44065
subst 44016 44012 43998 44064 44066
+ 43958 1
+ 344 44058
= 44068 44069
spec 44049 43940 44050
spec 44070 51 44071
subst 43997 44013 43999 44067 44072
subst 43997 43999 43989 44011 44073
refl 43993
law 44075
subst 43996 43992 43989 44074 44076
+ 43959 1
+ 5 44068
= 44078 44079
spec 22 43941 40708
spec 44080 51 44081
subst 43988 43993 43990 44077 44082
subst 43988 43990 43980 43991 44083
refl 43984
law 44085
subst 43987 43983 43980 44084 44086
+ 43960 1
+ 5 44078
= 44088 44089
spec 22 43942 40708
spec 44090 51 44091
subst 43979 43984 43981 44087 44092
subst 43979 43981 43971 43982 44093
refl 43975
law 44095
subst 43978 43974 43971 44094 44096
+ 43961 1
+ 5 44088
= 44098 44099
spec 22 43943 40708
spec 44100 51 44101
subst 43970 43975 43972 44097 44102
subst 43970 43972 43945 43973 44103
refl 43966
law 44105
subst 43969 43965 43945 44104 44106
+ 43962 1
+ 51 44098
= 44108 44109
spec 3474 43944 3475
spec 44110 51 44111
subst 43964 43966 43946 44107 44112
s 43945
= 1 43963
+ 43945 0
s 44116
+ 43962 0
s 44118
= 44119 198
add0 43945
law 44121
refl 44117
law 44123
subst 44120 44116 43945 44122 44124
addS 43945 0
law 44126
subst 43964 44117 44114 44125 44127
refl 43955
law 44129
subst 44115 43955 44114 44128 44130
= 43952 198
= 43951 1
+ 1 24455
+ 1 44134
+ 51 44135
* 221 44136
+ 5 344
+ 5 44138
+ 51 44139
* 3470 44140
= 44141 1
+ 1 43940
+ 44136 44143
+ 5 43957
+ 44140 44145
= 44146 1
+ 44135 44143
+ 51 44148
+ 44139 44145
+ 51 44150
= 44151 221
= 44150 1
+ 44134 44143
+ 1 44154
+ 44138 44145
+ 5 44156
= 44157 8
= 44156 1
+ 24455 44143
+ 1 44160
+ 344 44145
+ 5 44162
= 44163 8
+ 344 8
+ 5 44001
= 44165 44166
spec 44008 1 44009
spec 44167 43940 44168
refl 44161
law 44170
subst 44164 44160 43942 44169 44171
+ 44138 1
= 44173 44166
spec 22 24455 40708
spec 44174 44143 44175
subst 44159 44161 43943 44172 44176
refl 44155
law 44178
subst 44158 44154 43943 44177 44179
+ 44139 1
+ 5 44173
= 44181 44182
spec 22 44134 40708
spec 44183 44143 44184
subst 44153 44155 43944 44180 44185
refl 44149
law 44187
subst 44152 44148 43944 44186 44188
+ 44140 1
+ 51 44181
= 44190 44191
spec 3474 44135 3475
spec 44192 44143 44193
subst 44147 44149 43945 44189 44194
* 51 44136
* 1 44136
+ 44196 44197
* 51 44140
* 5 44140
+ 44199 44200
= 44201 1
+ 44136 44197
+ 44140 44200
= 44204 44190
= 44200 1
* 1 44135
+ 52 44207
* 5 44139
+ 40758 44209
= 44210 1
+ 1 44207
+ 5 44209
= 44213 8
= 44209 1
* 1 44134
+ 24455 44216
* 5 44138
+ 344 44218
= 44219 44001
* 5 8
+ 344 59
= 44221 44222
spec 73 1 40812
spec 44223 24455 44224
refl 44217
law 44226
subst 44220 44216 43939 44225 44227
spec 44223 44134 44224
subst 44215 44217 43940 44228 44229
refl 44212
law 44231
subst 44214 44207 43940 44230 44232
+ 1 44209
= 44210 44234
refl 44208
law 44236
subst 44235 52 1 40820 44237
subst 44211 44212 44143 44233 44238
spec 40827 44135 40828
subst 44206 44208 44143 44239 44240
refl 44203
law 44242
subst 44205 44197 44143 44241 44243
+ 1 44200
= 44201 44245
= 44199 1
* 51 44135
+ 23978 44248
* 51 44139
+ 23978 44250
= 44251 1
+ 51 44248
+ 51 44250
= 44254 221
= 44250 1
* 51 44134
+ 55 44257
* 51 44138
+ 780 44259
= 44260 1
+ 1 44257
+ 5 44259
= 44263 8
= 44259 1
* 51 24455
+ 55 44266
* 51 344
+ 780 44268
= 44269 1
+ 1 44266
+ 5 44268
= 44272 8
spec 56 24455 2936
refl 44271
law 44275
subst 44273 44266 24455 44274 44276
+ 1 44268
= 44269 44278
refl 44267
law 44280
subst 44279 55 1 3596 44281
subst 44270 44271 44134 44277 44282
spec 14654 1 14655
spec 14653 24455 44284
subst 44265 44267 44134 44283 44285
refl 44262
law 44287
subst 44264 44257 44134 44286 44288
+ 1 44259
= 44260 44290
refl 44258
law 44292
subst 44291 55 1 3596 44293
subst 44261 44262 44135 44289 44294
spec 14653 44134 44284
subst 44256 44258 44135 44295 44296
refl 44253
law 44298
subst 44255 44248 44135 44297 44299
+ 1 44250
= 44251 44301
refl 44249
law 44303
subst 44302 23978 51 23990 44304
subst 44252 44253 44136 44300 44305
spec 42772 44135 42773
subst 44247 44249 44136 44306 44307
refl 44198
law 44309
subst 44246 44196 44136 44308 44310
subst 44202 44203 44144 44244 44311
spec 13932 1 13933
spec 13931 44136 44313
subst 44142 44198 44144 44312 44314
subst 44142 44144 43945 44195 44315
* 221 43947
* 3470 43950
= 44318 13929
= 43950 1
* 221 221
* 3470 3470
= 44322 1
+ 221 44134
spec 3473 44134 43199
* 1 221
+ 42770 44326
* 51 3470
* 5 3470
+ 44328 44329
= 44330 1
+ 221 44326
+ 3470 44329
= 44333 3471
= 44329 1
+ 52 24455
+ 40758 344
+ 1 344
= 44337 44338
refl 44336
law 44340
subst 44339 52 1 40820 44341
spec 40827 1 40828
subst 44335 44336 44134 44342 44343
refl 44332
law 44345
subst 44334 44326 44134 44344 44346
+ 1 44329
= 44330 44348
= 44328 1
+ 23978 780
= 44351 1
+ 51 55
+ 51 780
= 44354 221
refl 44353
law 44356
subst 44355 55 1 3596 44357
+ 1 780
= 44351 44359
refl 42771
law 44361
subst 44360 23978 51 23990 44362
subst 44352 44353 221 44358 44363
spec 42772 1 42773
subst 44350 42771 221 44364 44365
refl 44327
law 44367
subst 44349 42770 221 44366 44368
subst 44331 44332 44324 44347 44369
spec 13931 221 44313
subst 44323 44327 44324 44370 44371
subst 44323 44324 44136 44325 44372
* 221 198
* 3470 6
= 44375 13929
refl 44374
law 44377
subst 44376 198 221 4670 44378
* 1 6
= 43950 44380
refl 43947
law 44382
subst 44381 198 221 4670 44383
subst 44320 44374 44321 44379 44384
subst 44320 44321 44136 44373 44385
refl 44317
law 44387
subst 44319 43947 44136 44386 44388
* 1 43950
= 43951 44390
refl 43948
law 44392
subst 44391 198 221 4670 44393
subst 44133 44317 44137 44389 44394
subst 44133 44137 43945 44316 44395
refl 43949
law 44397
subst 44132 43948 43945 44396 44398
subst 43954 44114 43955 44131 44399
subst 43954 43955 43946 44113 44400
subst 43953 43949 43946 44401 44398
+ 51 44134
* 3468 44403
+ 51 3470
+ 51 44138
* 44405 44406
= 44407 1
+ 1 44143
+ 51 44409
+ 44403 44410
+ 5 44145
+ 51 44412
+ 44406 44413
= 44414 1
+ 44134 44410
+ 51 44416
+ 44138 44413
+ 51 44418
= 44419 221
= 44418 1
+ 24455 44410
+ 1 44422
+ 344 44413
+ 5 44424
= 44425 8
= 44424 1
+ 24455 44409
+ 51 44428
+ 344 44412
+ 51 44430
= 44431 221
= 44430 1
spec 44167 44143 44168
subst 44433 44161 43943 44172 44434
refl 44429
law 44436
subst 44432 44428 43943 44435 44437
spec 44003 44409 44010
subst 44427 44429 43971 44438 44439
refl 44423
law 44441
subst 44426 44422 43971 44440 44442
spec 44174 44410 44175
subst 44421 44423 43972 44443 44444
subst 44421 43972 43945 43973 44445
refl 44417
law 44447
subst 44420 44416 43945 44446 44448
+ 44406 1
+ 51 44173
= 44450 44451
spec 3474 44134 3475
spec 44452 44410 44453
subst 44415 44417 43946 44449 44454
* 51 44403
* 221 44403
+ 44456 44457
* 51 44406
* 3470 44406
+ 44459 44460
= 44461 1
+ 44403 44457
+ 44406 44460
= 44464 44450
= 44460 1
+ 1 43939
+ 44403 44467
+ 5 43956
+ 44406 44469
= 44470 1
+ 44134 44467
+ 51 44472
+ 44138 44469
+ 51 44474
= 44475 221
= 44474 1
+ 24455 44467
+ 1 44478
+ 344 44469
+ 5 44480
= 44481 8
spec 44167 43939 44168
refl 44479
law 44484
subst 44482 44478 44143 44483 44485
spec 44174 44467 44175
subst 44477 44479 44409 44486 44487
refl 44473
law 44489
subst 44476 44472 44409 44488 44490
spec 44452 44467 44453
subst 44471 44473 44410 44491 44492
* 1 44403
+ 44456 44494
* 5 44406
+ 44459 44496
= 44497 1
+ 44403 44494
+ 44406 44496
= 44500 44450
= 44496 1
+ 52 44216
+ 40758 44218
= 44504 1
+ 1 44216
+ 5 44218
= 44507 8
refl 44506
law 44509
subst 44508 44216 43939 44225 44510
+ 1 44218
= 44504 44512
refl 44503
law 44514
subst 44513 52 1 40820 44515
subst 44505 44506 44467 44511 44516
spec 40827 44134 40828
subst 44502 44503 44467 44517 44518
refl 44499
law 44520
subst 44501 44494 44467 44519 44521
+ 1 44496
= 44497 44523
= 44459 1
+ 23978 44257
+ 23978 44259
= 44527 1
+ 51 44257
+ 51 44259
= 44530 221
refl 44529
law 44532
subst 44531 44257 44134 44286 44533
= 44527 44290
refl 44526
law 44536
subst 44535 23978 51 23990 44537
subst 44528 44529 44403 44534 44538
spec 42772 44134 42773
subst 44525 44526 44403 44539 44540
refl 44495
law 44542
subst 44524 44456 44403 44541 44543
subst 44498 44499 44468 44522 44544
spec 13931 44403 44313
subst 44466 44495 44468 44545 44546
subst 44466 44468 44410 44493 44547
refl 44463
law 44549
subst 44465 44457 44410 44548 44550
+ 1 44460
= 44461 44552
refl 44458
law 44554
subst 44553 44456 44403 44541 44555
subst 44462 44463 44411 44551 44556
* 44405 1
+ 55 13929
= 44558 44559
spec 13932 221 13933
spec 44560 44403 44561
subst 44408 44458 44411 44557 44562
subst 44408 44411 43946 44455 44563
* 198 1
s 44565
* 3468 44566
* 44405 43936
= 44568 44558
= 43936 1
+ 44134 51
+ 44138 51
= 44572 1
+ 51 24455
+ 1 44574
spec 42149 24455 42151
+ 24455 51
+ 1 44577
+ 344 51
+ 5 44579
= 44580 8
= 44001 44338
spec 15 24455 2936
spec 44582 51 44583
refl 44578
law 44585
subst 44581 44577 44574 44584 44586
spec 44174 51 44175
subst 44573 44578 44575 44587 44588
subst 44573 44575 44403 44576 44589
s 44134
= 1 44572
+ 44134 0
s 44593
+ 44138 0
s 44595
= 44596 198
add0 44134
law 44598
refl 44594
law 44600
subst 44597 44593 44134 44599 44601
addS 44134 0
law 44603
subst 44573 44594 44591 44602 44604
refl 44571
law 44606
subst 44592 44571 44591 44605 44607
= 43936 198
= 43935 1
* 221 1
* 3470 5
= 44612 1
+ 55 24455
+ 780 344
= 44615 44338
refl 44614
law 44617
subst 44616 55 1 3596 44618
spec 13931 1 44313
subst 44613 44614 44134 44619 44620
= 43935 64
refl 44565
law 44623
subst 44622 198 221 4670 44624
subst 44610 44611 44134 44621 44625
refl 44566
law 44627
subst 44609 44565 44134 44626 44628
subst 44570 44591 44571 44608 44629
subst 44570 44571 44403 44590 44630
refl 44567
law 44632
subst 44569 44566 44403 44631 44633
* 1 43936
= 43937 44635
s 198
= 35594 1
+ 221 51
+ 3470 51
= 44640 1
+ 51 4648
+ 51 4651
= 44643 221
refl 44642
law 44645
subst 44644 4648 221 4650 44646
spec 3473 51 43199
subst 44641 44642 3468 44647 44648
s 221
= 1 44640
+ 221 0
s 44652
+ 3470 0
s 44654
= 44655 198
add0 221
law 44657
refl 44653
law 44659
subst 44656 44652 221 44658 44660
addS 221 0
law 44662
subst 44641 44653 44650 44661 44663
refl 44639
law 44665
subst 44651 44639 44650 44664 44666
= 35594 198
refl 44637
law 44669
subst 44668 198 221 4670 44670
subst 44638 44650 44639 44667 44671
subst 44638 44639 3468 44649 44672
* 44637 44566
refl 44674
law 44675
subst 44636 44637 3468 44673 44676
subst 43938 44567 44404 44634 44677
subst 43938 44404 43946 44564 44678
subst 43938 43946 43949 44402 44679
subst 43934 198 5 37581 44680
mp 43928 43929 44681
intro 44682
mp 43925 2936 44683
intro 44684
gen 44685
mp 201 37574 44686
intro 44687
dne 44688
intro 44689
gen 44690
mp 352 43919 44691
intro 44692
imp 323 89
all 44694
= 39472 17
imp 44696 89
all 44697
imp 44698 89
imp 44699 89
imp 621 44700
imp 44701 89
imp 44702 89
all 44703
imp 44704 89
* 198 5
spec 307 44706 2936
spec 44705 17 44707
imp 629 89
all 44709
imp 44710 89
spec 44709 1 2936
imp 39479 629
* 386 1
+ 44714 5
= 44715 517
imp 44716 89
all 44717
imp 44718 89
imp 44719 89
imp 4256 44720
imp 44721 89
imp 44722 4265
all 44723
= 316 524
imp 44725 89
all 44726
imp 44727 89
imp 44728 89
imp 314 44729
imp 44730 89
imp 44731 30396
all 44732
all 44733
spec 336 117 2936
spec 44734 17 44735
spec 44724 5 44736
spec 44713 1 44737
mp 323 44738 2936
mp 332 44712 44739
intro 44740
mp 44711 2936 44741
intro 44742
gen 44743
mp 44695 44708 44744
intro 44745
dne 44746
gen 44747
gen 44748
gen 44749
mp 343 44693 44750
intro 44751
mp 322 2936 39606
intro 44753
dne 44754
mp 314 2936 44755
mp 320 2936 2936
intro 44757
intro 44758
mp 322 2936 44759
intro 44760
dne 44761
spec 469 1 2936
= 1 39619
subst 44764 316 132 2936 39627
subst 7225 316 325 39628 44765
mp 326 44763 44766
intro 44767
mp 471 2936 44768
intro 44769
gen 44770
mp 319 44762 44771
intro 44772
dne 44773
mp 329 44756 44774
intro 44775
intro 44776
gen 44777
gen 44778
gen 44779
gen 44780
mp 337 44752 44781
intro 44782
= 296 173
imp 44784 89
all 44785
imp 44786 89
imp 44787 89
imp 294 44788
imp 44789 89
imp 44790 89
all 44791
imp 44792 89
imp 306 44793
all 44794
= 37582 0
imp 44796 89
all 44797
imp 44798 89
imp 44799 89
imp 22642 44800
imp 44801 89
imp 44802 89
all 44803
imp 44804 89
ind 306
+ 58 0
= 44807 0
imp 44808 89
all 44809
imp 44810 89
imp 44811 89
imp 243 44812
imp 44813 89
spec 44803 0 2936
mp 243 2936 43150
* 198 0
+ 44817 0
= 44818 0
spec 44809 0 2936
* 6 0
+ 44821 0
= 44822 1
mul0 198
law 44824
add0 44817
law 44826
subst 44823 44817 0 44825 44827
mp 44819 44820 44828
intro 44829
mp 44811 44816 44830
intro 44831
mp 44814 44815 44832
intro 44833
mp 44805 44806 44834
+ 576 5
= 44836 290
imp 44837 89
all 44838
imp 44839 89
imp 44840 89
imp 2411 44841
imp 44842 89
imp 44843 89
all 44844
imp 44845 89
mp 300 2936 2936
intro 44847
intro 44848
mp 302 2936 44849
intro 44850
dne 44851
+ 39658 5
= 44853 566
imp 44854 89
all 44855
imp 44856 89
imp 44857 89
imp 21529 44858
imp 44859 89
imp 44860 89
all 44861
imp 44862 89
= 6 290
imp 44864 89
s 173
+ 44866 1
= 44867 566
imp 44868 89
all 44869
imp 44870 89
+ 576 173
= 44872 290
imp 44873 89
all 44874
imp 44875 89
imp 44876 89
imp 44871 44877
imp 44878 89
spec 44861 6 2936
imp 43176 89
= 4367 5
imp 44882 89
all 44883
imp 44884 89
imp 44881 44885
imp 5496 44886
spec 215 6 2936
spec 44887 290 44888
mp 20501 44889 2936
mp 44865 44890 2936
mp 44871 2936 44891
+ 295 6
= 44893 173
spec 44874 1 2936
+ 573 173
= 44896 1
s 296
s 39649
= 44899 198
refl 44898
law 44901
subst 44900 296 17 2936 44902
addS 295 5
law 44904
subst 44897 44898 173 44903 44905
mp 44894 44895 44906
intro 44907
mp 44876 44892 44908
intro 44909
mp 44879 44880 44910
intro 44911
mp 44863 2936 44912
intro 44913
+ 576 0
= 44915 290
imp 44916 89
all 44917
imp 44918 89
imp 44919 89
imp 37073 44920
imp 44921 89
spec 44861 0 2936
spec 243 117 2936
mp 37073 2936 44924
* 290 198
+ 44926 0
= 44927 173
spec 44917 198 2936
+ 40057 0
= 44930 1
+ 295 290
= 39901 1
+ 64 1
+ 64 173
= 44934 44935
= 1 566
= 1 173
refl 6
law 44939
subst 44938 6 290 2936 44940
refl 290
law 44942
subst 44937 290 6 44941 44943
+ 58 6
refl 44945
law 44946
subst 44936 6 290 44944 44947
subst 44933 44893 173 44906 44948
mulS 290 1
law 44950
add0 44926
law 44952
subst 44931 44926 44932 44951 44953
subst 44931 44932 173 44949 44954
mp 44928 44929 44955
intro 44956
mp 44919 44925 44957
intro 44958
mp 44922 44923 44959
intro 44960
mp 44863 2936 44961
intro 44962
mp 44865 44914 44963
intro 44964
dne 44965
mp 44863 2936 44966
intro 44967
gen 44968
mp 299 44852 44969
intro 44970
dne 44971
intro 44972
mp 302 2936 39792
intro 44974
dne 44975
mp 294 44973 44976
mp 44846 2936 44977
intro 44978
gen 44979
mp 305 2936 44980
intro 44981
dne 44982
intro 44983
gen 44984
mp 44795 44835 44985
gen 44986
mp 308 44783 44987
intro 44988
= 8 290
imp 44990 89
all 44991
imp 44992 89
imp 44993 275
imp 225 44994
all 44995
imp 44996 279
imp 44997 89
imp 44998 89
imp 225 44999
imp 45000 89
imp 45001 89
all 45002
imp 45003 89
imp 287 45004
all 45005
imp 1686 275
imp 225 45007
all 45008
imp 45009 205
imp 45010 89
imp 45011 89
imp 225 45012
imp 45013 89
imp 45014 89
all 45015
imp 45016 89
ind 287
= 59 173
imp 45019 89
all 45020
imp 45021 89
imp 1686 45022
imp 225 45023
all 45024
imp 107 89
imp 45025 45026
imp 45027 89
imp 45028 89
imp 243 45029
imp 45030 89
spec 45015 198 2936
= 221 0
imp 45033 89
all 45034
imp 45035 89
spec 186 0 2936
spec 2958 1 2959
spec 2957 0 45038
mp 225 45039 2936
mp 1686 45040 2936
mp 45036 45037 45041
intro 45042
dne 45043
intro 45044
intro 45045
gen 45046
mp 45025 2936 45047
mp 107 45048 39454
intro 45049
mp 45028 44816 45050
intro 45051
mp 45031 45032 45052
intro 45053
mp 45017 45018 45054
= 8 566
imp 45056 89
all 45057
imp 45058 89
imp 45059 275
imp 225 45060
all 45061
imp 640 89
imp 45062 45063
imp 45064 89
imp 45065 89
imp 225 45066
imp 45067 89
imp 45068 89
all 45069
imp 45070 89
* 5 173
= 221 45072
imp 45073 89
all 45074
imp 45075 89
* 17 290
= 59 45077
imp 45078 89
all 45079
imp 45080 89
imp 44993 45081
imp 225 45082
all 45083
= 118 45072
imp 45085 89
all 45086
imp 45087 89
imp 45088 89
imp 45084 45089
imp 45090 89
imp 45091 89
imp 45076 45092
imp 45093 89
spec 45069 44380 2936
spec 238 1 2936
spec 237 6 45096
mp 225 45097 2936
spec 243 5 2936
mp 37412 45098 45099
mp 45076 2936 45100
imp 44938 89
= 70 117
imp 45103 89
all 45104
imp 45105 89
= 70 153
imp 45107 89
all 45108
imp 45109 89
imp 45106 45110
spec 256 1 2936
spec 255 5 45112
spec 45111 173 45113
imp 368 421
imp 225 45115
spec 45116 1 2936
mp 225 45117 2936
spec 258 17 21530
spec 214 173 40151
mp 44993 45120 2936
mp 45102 45121 2936
mp 294 45119 45122
mp 271 45118 45123
mp 275 45114 45124
mp 45081 2936 45125
intro 45126
= 64 45072
spec 45079 5 2936
= 29481 45077
subst 2338 1 173 2936 5456
* 1 290
= 295 45132
spec 66 173 2936
spec 45133 5 45134
subst 45130 173 1 45131 45135
mp 45128 45129 45136
intro 45137
mp 45081 2936 45138
intro 45139
mp 45102 45127 45140
intro 45141
dne 45142
intro 45143
intro 45144
gen 45145
mp 45084 2936 45146
= 8 45072
imp 45148 89
all 45149
imp 45150 89
spec 33220 1 33221
spec 32198 44380 45152
mp 126 45153 2936
spec 266 1 2936
spec 265 6 45155
mp 37412 45156 45099
mp 45151 45154 45157
mp 45088 45147 45158
intro 45159
mp 45091 45101 45160
intro 45161
mp 45094 45095 45162
intro 45163
intro 45164
mp 126 2936 2936
intro 45166
intro 45167
mp 280 2936 45168
intro 45169
dne 45170
mp 126 45165 45171
intro 45172
mp 278 2936 2936
intro 45174
intro 45175
mp 280 2936 45176
intro 45177
dne 45178
mp 278 45173 45179
intro 45180
mp 281 2936 2936
intro 45182
intro 45183
mp 283 2936 45184
intro 45185
dne 45186
mp 281 45181 45187
intro 45188
mp 283 2936 38958
intro 45190
dne 45191
mp 225 45189 45192
intro 45193
mp 284 45194 2936
mp 45071 2936 45195
intro 45196
gen 45197
mp 286 2936 45198
intro 45199
dne 45200
intro 45201
gen 45202
mp 45006 45055 45203
gen 45204
mp 289 44989 45205
intro 45206
+ 40761 1
= 45208 69
imp 45209 89
all 45210
imp 45211 89
= 25 40761
imp 45213 89
all 45214
imp 45215 89
= 118 41536
imp 45217 89
all 45218
imp 45219 89
+ 41536 1
= 45221 5
imp 45222 89
all 45223
imp 45224 89
imp 45225 126
imp 45220 45226
spec 32199 40758 32200
spec 45227 59 45228
= 5 40758
spec 40154 40758 40155
= 1 40761
refl 40758
law 45233
subst 45232 40758 5 40784 45234
mp 45230 45231 45235
mp 45216 45229 45236
= 45221 153
imp 45238 89
all 45239
imp 45240 89
imp 225 45241
imp 32249 45242
= 152 1241
imp 45244 89
all 45245
imp 45246 89
imp 113 45247
imp 32253 45248
all 45249
= 33015 153
imp 45251 89
all 45252
imp 45253 89
imp 113 45254
imp 37113 45255
all 45256
all 45257
spec 162 5 2936
spec 45258 5 45259
spec 45250 51 45260
spec 45243 1 45261
mp 38989 45262 38991
mp 225 45263 2936
mp 45212 45237 45264
intro 45265
gen 45266
gen 45267
mp 267 45207 45268
intro 45269
+ 43178 1
= 45271 4651
imp 45272 89
all 45273
imp 45274 89
= 12566 18
imp 45276 89
all 45277
imp 45278 89
imp 45279 32196
all 45280
spec 171 5 2936
spec 45281 1 45282
spec 169 51 45283
= 174 4651
imp 45285 89
all 45286
imp 45287 89
= 45271 173
imp 45289 89
all 45290
imp 45291 89
+ 41687 1
= 45293 290
imp 45294 89
all 45295
imp 45296 89
= 45293 5
imp 45298 89
all 45299
imp 45300 89
imp 5496 45301
imp 45297 45302
+ 40925 1
= 45304 17
imp 45305 89
all 45306
imp 45307 89
= 45304 5
imp 45309 89
all 45310
imp 45311 89
imp 113 45312
imp 45308 45313
all 45314
spec 130 4651 2936
spec 45315 6 45316
spec 45303 4648 45317
= 4651 6
imp 43180 45301
spec 115 4651 2936
spec 45320 6 45321
subst 44938 6 3470 43192 44940
subst 43180 3470 6 45323 43177
mp 45319 45322 45324
mp 45292 45318 45325
= 7 4651
imp 45327 89
all 45328
imp 45329 89
imp 191 5496
imp 37125 45331
spec 22735 198 22736
spec 45332 4648 45333
mp 178 45334 2936
= 198 4648
imp 4647 191
spec 115 198 2936
spec 45337 4648 45338
subst 4652 4648 221 4650 4668
subst 4647 221 4648 45340 4670
mp 45336 45339 45341
mp 45330 45335 45342
mp 45288 45326 45343
mp 45275 45284 45344
intro 45345
gen 45346
gen 45347
mp 260 45270 45348
intro 45349
= 1243 353
imp 45351 89
all 45352
imp 45353 89
* 117 64
= 45355 69
spec 45352 64 2936
* 132 29602
= 45358 1
* 245 5
* 1241 17
= 45361 29481
refl 45360
law 45363
subst 45362 245 17 2936 45364
= 1 45361
spec 42031 1 42032
spec 29561 5 45367
subst 45366 45360 45355 45368 45364
subst 45359 45360 69 45365 45369
mp 45356 45357 45370
intro 45371
mp 45354 2936 45372
intro 45373
gen 45374
mp 248 2936 45375
intro 45376
dne 45377
intro 45378
gen 45379
gen 45380
gen 45381
mp 257 45350 45382
intro 45383
gen 37418
mp 244 45384 45385
intro 45386
+ 23978 1
= 45388 69
imp 45389 89
all 45390
imp 45391 89
= 221 23978
imp 45393 89
all 45394
imp 45395 89
= 45388 5
imp 45397 89
all 45398
imp 45399 89
imp 45400 225
imp 45396 45401
spec 2958 23978 2959
spec 45402 59 45403
= 51 23978
= 51 1
imp 45406 225
spec 115 51 2936
spec 45407 23978 45408
= 1 23978
subst 45410 23978 51 23990 24002
mp 45405 45409 45411
mp 45396 45404 45412
= 45388 153
imp 45414 89
all 45415
imp 45416 89
imp 225 45417
imp 498 45418
= 3583 1241
imp 45420 89
all 45421
imp 45422 89
imp 113 45423
imp 364 45424
all 45425
spec 3651 5 3652
spec 45426 51 45427
spec 45419 1 45428
mp 231 45429 2936
mp 225 45430 2936
mp 45392 45413 45431
intro 45432
intro 45433
gen 45434
gen 45435
mp 239 45387 45436
intro 45437
spec 203 1 2936
mp 197 45439 37392
intro 45440
gen 45441
mp 227 45438 45442
intro 45443
spec 22735 1 22736
spec 5498 5 45445
spec 22310 1 22311
mp 113 45447 2936
mp 192 45448 2936
mp 191 45446 45449
mp 209 45450 2936
mp 22717 22718 45451
intro 45452
dne 45453
intro 45454
intro 45455
gen 45456
gen 45457
mp 220 45444 45458
intro 45459
mp 197 45439 2936
spec 2562 1 2936
+ 566 5
= 45463 1
= 1 138
refl 140
law 45466
subst 45465 140 17 2936 45467
subst 1202 17 140 45468 11929
= 45463 133
+ 51 17623
+ 117 198
+ 132 6
= 1 45473
= 45473 1
+ 117 221
+ 132 3470
= 45477 1
+ 51 118
+ 51 12565
= 45480 221
spec 14991 1 14992
refl 45479
law 45483
subst 45481 118 17623 45482 45484
+ 132 221
+ 51 133
= 45486 45487
spec 12699 51 12700
spec 45488 1 45489
subst 45478 45479 45471 45485 45490
= 45473 133
refl 45472
law 45493
subst 45492 198 221 4670 45494
subst 45475 45476 45471 45491 45495
subst 45474 45472 45471 45496 45494
+ 28703 1
+ 40903 5
= 45499 1
+ 40903 1
= 45501 45487
spec 3474 117 3475
spec 45502 1 45503
subst 45500 45479 45471 45485 45504
= 45463 13
refl 670
law 45507
subst 45506 290 28703 41702 45508
subst 45464 45498 45471 45505 45509
subst 45464 45471 45472 45497 45510
subst 45470 198 5 37581 45511
subst 45464 140 17 45469 45512
mp 5489 45462 45513
intro 45514
mp 2564 2936 45515
intro 45516
gen 45517
mp 201 45461 45518
intro 45519
dne 45520
mp 5492 2936 45521
intro 45522
= 117 118
subst 45524 0 1 5457 32393
subst 18815 25 5 2936 45525
mp 37 2936 45526
intro 45527
dne 45528
mp 5492 2936 45529
intro 45530
mp 197 45523 45531
intro 45532
dne 45533
mp 5492 2936 45534
intro 45535
gen 45536
mp 112 2936 45537
intro 45538
dne 45539
intro 45540
intro 45541
gen 45542
gen 45543
mp 216 45460 45544
intro 45545
= 8 173
imp 45547 89
all 45548
imp 45549 89
imp 2577 45550
all 45551
imp 211 45552
all 45553
imp 102 89
imp 45555 1686
all 45556
ind 211
mp 102 2936 5405
intro 45559
dne 45560
intro 45561
gen 45562
mp 45557 45558 45563
= 25 290
imp 45565 89
all 45566
imp 45567 89
spec 179 17 5503
imp 45063 368
spec 45570 1 2936
imp 640 37093
spec 180 17 2936
spec 45572 1 45573
mp 126 45574 2936
subst 4381 198 5 37581 45575
mp 5492 2936 45576
intro 45577
mp 279 45571 45578
mp 271 45569 45579
subst 45059 198 5 37581 45580
mp 45568 2936 45581
intro 45582
gen 45583
mp 201 45461 45584
intro 45585
dne 45586
mp 45550 2936 45587
intro 45588
spec 102 6 2936
subst 44993 0 1 5457 45590
mp 45550 2936 45591
intro 45592
mp 197 45589 45593
intro 45594
dne 45595
intro 45596
gen 45597
intro 45598
gen 45599
mp 45554 45564 45600
mp 212 45546 45601
intro 45602
= 198 0
imp 45604 89
= 6 198
imp 45606 89
all 45607
imp 45608 89
imp 45605 45609
imp 203 45610
all 45611
imp 37372 89
= 0 198
imp 45614 89
all 45615
imp 45616 89
imp 45613 45617
ind 203
mp 37372 2936 3543
intro 45620
dne 45621
intro 45622
mp 45618 45619 45623
= 198 198
spec 45607 1 2936
refl 198
law 45627
mp 45625 45626 45628
intro 45629
intro 45630
intro 45631
gen 45632
mp 45612 45624 45633
mp 204 45603 45634
intro 45635
mp 191 45446 2936
spec 114 5 3593
subst 1222 5 1 2936 18784
mp 2338 45638 45639
mp 209 45637 45640
mp 22717 22718 45641
intro 45642
intro 45643
gen 45644
gen 45645
mp 195 45636 45646
intro 45647
nz 1
law 45649
+ 5 198
= 45651 4656
+ 1 6
= 45653 4654
= 6 0
imp 45654 45655
+ 1 173
= 45657 13
= 173 5
imp 45658 45659
all 45660
spec 46 198 2936
spec 45661 0 45662
spec 45656 5 45663
+ 17 6
= 45665 1
subst 43161 5 4656 32494 2936
+ 17 3470
= 45668 1
+ 17 221
= 45670 43170
spec 40999 51 41000
spec 45671 1 45672
subst 45669 3472 43158 43168 45673
= 45665 25
refl 45651
law 45676
subst 45675 198 221 4670 45677
subst 45666 42148 43158 45674 45678
subst 45666 43158 7 43197 45679
subst 45666 7 4656 45667 45680
mp 45652 45664 45681
mp 45604 45650 45682
mp 89 2936 45683
intro 45684
gen 45685
mp 184 2936 45686
intro 45687
dne 45688
intro 45689
gen 45690
mp 187 45648 45691
intro 45692
spec 37123 1 2936
= 20279 198
subst 1222 5 25 32366 18784
= 20279 1
+ 51 42
s 25
= 1 20280
= 20280 1
+ 42 51
+ 1779 51
= 45703 1
+ 1 28683
spec 42149 17 42151
+ 1 43178
+ 5 41687
= 45708 8
refl 45707
law 45710
subst 45709 43178 28683 43557 45711
= 32138 40997
spec 22 17 40708
spec 45713 51 45714
subst 45704 45707 45705 45712 45715
subst 45704 45705 45698 45706 45716
s 42
= 1 45703
+ 42 0
s 45720
+ 1779 0
s 45722
= 45723 198
add0 42
law 45725
refl 45721
law 45727
subst 45724 45720 42 45726 45728
addS 42 0
law 45730
subst 45704 45721 45718 45729 45731
refl 45702
law 45733
subst 45719 45702 45718 45732 45734
= 20280 198
refl 45699
law 45737
subst 45736 25 42 29984 45738
subst 45701 45718 45702 45735 45739
subst 45701 45702 45698 45717 45740
subst 45700 45699 45698 45741 45738
+ 28703 5
= 45743 1
+ 51 140
= 45745 221
refl 43170
law 45747
subst 45746 25 42 29984 45748
= 45498 45479
spec 3474 17 3475
spec 45750 1 45751
subst 45744 43170 45698 45749 45752
= 20279 13
refl 174
law 45755
subst 45754 173 28683 43570 45756
subst 45697 43169 45698 45753 45757
subst 45697 45698 45699 45742 45758
subst 45695 25 5 45696 45759
mp 175 45694 45760
intro 45761
mp 37125 2936 45762
intro 45763
gen 45764
mp 112 2936 45765
intro 45766
dne 45767
intro 45768
gen 45769
gen 45770
mp 181 45693 45771
intro 45772
spec 135 1 2936
+ 118 5
= 45775 18
= 12566 118
= 12565 117
imp 45777 45778
= 32264 8
= 4546 5
imp 45780 45781
all 45782
spec 40 118 2936
spec 45783 17 45784
spec 45779 5 45785
+ 12565 17
= 45787 1
+ 1 1779
+ 138 5
= 1 45790
= 45790 1
+ 1718 5
= 45793 1
+ 5 17623
spec 32 117 41015
+ 17 12565
= 45797 25
refl 40997
law 45799
subst 45798 118 17623 45482 45800
+ 17 133
= 32147 45802
spec 40672 117 40673
spec 45803 1 45804
subst 45794 40997 45795 45801 45805
subst 45794 45795 45789 45796 45806
= 45790 13
refl 164
law 45809
subst 45808 140 1779 30260 45810
subst 45792 32138 45789 45807 45811
subst 45791 164 45789 45812 45810
+ 17623 5
+ 32043 17
= 45815 1
+ 1 140
+ 5 138
= 45818 8
refl 45817
law 45820
subst 45819 140 1779 30260 45821
+ 32043 1
= 45823 29102
spec 22 117 40708
spec 45824 5 45825
subst 45816 45817 45789 45822 45826
= 45787 42
refl 45775
law 45829
subst 45828 118 17623 45482 45830
subst 45788 45814 45789 45827 45831
subst 45788 45789 164 45813 45832
subst 45788 164 18 2936 45833
mp 45776 45786 45834
mp 119 45774 45835
intro 45836
mp 137 2936 45837
intro 45838
gen 45839
mp 167 2936 45840
intro 45841
dne 45842
intro 45843
gen 45844
gen 45845
gen 45846
mp 172 45773 45847
intro 45848
+ 2144 1
= 45850 151
imp 45851 89
all 45852
imp 45853 89
+ 29289 1
= 45855 2144
imp 45856 89
all 45857
imp 45858 89
+ 29483 1243
+ 2144 45860
= 45861 151
spec 45857 45860 2936
+ 2111 64
+ 29289 45864
= 45865 13996
= 1 28979
refl 480
law 45868
subst 45867 480 132 2936 45869
subst 2271 132 480 45870 7415
* 28979 5
+ 2111 45872
+ 29289 45873
* 28979 1
= 45874 45875
= 1 12565
refl 118
law 45878
subst 45877 118 17 2936 45879
subst 1202 17 118 45880 11929
= 45874 1
+ 29483 29428
+ 3706 45883
+ 64 45884
* 480 118
* 28979 12565
= 1 45887
= 45887 1
* 32050 17623
* 12153 32043
= 45891 1
+ 64 29483
+ 3706 29428
+ 45893 45894
+ 29602 2111
+ 29093 29438
+ 45896 45897
= 45898 1
+ 29483 45894
+ 64 45900
+ 2111 45897
+ 29602 45902
= 45903 41378
+ 2111 29098
+ 29093 42633
= 45905 45906
spec 43613 3706 43614
spec 45907 29428 45908
refl 45901
law 45910
subst 45904 45900 45884 45909 45911
+ 45896 1
+ 29602 42633
= 45913 45914
spec 41483 29483 41484
spec 45915 45894 45916
subst 45899 45901 45885 45912 45917
* 5 17623
* 369 17623
+ 45919 45920
* 17 32043
* 517 32043
+ 45922 45923
= 45924 1
+ 45893 45920
+ 45896 45923
= 45927 45913
= 45923 1
+ 981 2144
+ 1358 29289
= 45931 1
+ 3706 2144
+ 29093 29289
= 45934 29098
spec 3711 117 3712
refl 45933
law 45937
subst 45935 2144 29428 45936 45938
+ 1 29289
= 45931 45940
refl 45930
law 45942
subst 45941 981 3706 3713 45943
subst 45932 45933 45894 45939 45944
* 517 8
+ 1358 1360
= 45946 45947
spec 33143 1 33144
spec 45948 117 45949
subst 45929 45930 45894 45945 45950
refl 45926
law 45952
subst 45928 45920 45894 45951 45953
+ 1 45923
= 45924 45955
= 45922 1
+ 59 29483
+ 69 2111
= 45959 43441
refl 45958
law 45961
subst 45960 59 64 42688 45962
spec 40775 1 40776
spec 72 117 45964
subst 45957 45958 45893 45963 45965
refl 45921
law 45967
subst 45956 45919 45893 45966 45968
subst 45925 45926 45895 45954 45969
* 12153 1
+ 70 1360
= 45971 45972
* 140 1
+ 245 59
= 45974 45975
all 45976
spec 80 5 2936
spec 45977 369 45978
spec 45973 17623 45979
subst 45892 45921 45895 45970 45980
subst 45892 45895 45885 45918 45981
* 32050 118
* 12153 12565
= 45984 45971
refl 45983
law 45986
subst 45985 118 17623 45482 45987
* 1 12565
= 45887 45989
spec 12435 5 12436
refl 45886
law 45992
subst 45990 480 32050 45991 45993
subst 45889 45983 45890 45988 45994
subst 45889 45890 45885 45982 45995
subst 45888 45886 45885 45996 45993
+ 3706 29483
+ 64 45998
+ 29428 45999
+ 29093 2111
+ 29602 46001
+ 29438 46002
= 46003 1
+ 29428 45998
+ 64 46005
+ 29438 46001
+ 29602 46007
= 46008 41378
= 46007 1
+ 29428 29483
+ 3706 46011
+ 29438 2111
+ 29093 46013
= 46014 29098
+ 29438 1
+ 1 29438
= 46016 46017
spec 15 29428 2936
spec 46018 29483 46019
refl 46012
law 46021
subst 46015 46011 45883 46020 46022
+ 29438 29098
+ 29093 46016
= 46024 46025
* 369 524
+ 46027 8
+ 46027 1
+ 5 46029
= 46028 46030
all 46031
spec 34 29428 2936
spec 46032 3706 46033
spec 46026 29483 46034
subst 46010 46012 45884 46023 46035
refl 46006
law 46037
subst 46009 46005 45884 46036 46038
+ 29438 41378
+ 29602 46016
= 46040 46041
spec 46032 64 46033
spec 46042 45998 46043
subst 46004 46006 45885 46039 46044
+ 29483 28127
+ 29428 46046
+ 29438 45873
= 46048 46016
= 45873 1
+ 64 3706
+ 29483 46051
+ 29602 29093
+ 2111 46053
= 46054 1
+ 29483 3706
+ 64 46056
+ 2111 29093
+ 29602 46058
= 46059 41378
spec 43442 3706 43443
refl 46057
law 46062
subst 46060 46056 45998 46061 46063
+ 2111 41378
= 46065 45914
spec 43613 64 43614
spec 46066 3706 46067
subst 46055 46057 45999 46064 46068
= 45873 42633
= 45872 1
* 32050 1
* 12153 5
= 46073 1
+ 59 981
+ 69 1358
= 46076 1
+ 64 981
+ 29602 1358
= 46079 41378
refl 46078
law 46081
subst 46080 981 3706 3713 46082
= 46076 29125
refl 46075
law 46085
subst 46084 59 64 42688 46086
subst 46077 46078 46051 46083 46087
spec 45973 1 45979
subst 46074 46075 46051 46088 46089
= 45872 64
refl 28127
law 46092
subst 46091 480 32050 45991 46093
subst 46071 46072 46051 46090 46094
refl 46046
law 46096
subst 46070 28127 46051 46095 46097
subst 46050 46052 45999 46069 46098
refl 46047
law 46100
subst 46049 46046 45999 46099 46101
+ 1 45873
= 45874 46103
+ 2144 46046
refl 46105
law 46106
subst 46104 2144 29428 45936 46107
subst 45882 46047 46000 46102 46108
subst 45882 46000 45885 46045 46109
subst 45882 45885 45886 45997 46110
subst 45876 118 17 45881 46111
subst 45866 480 132 45871 46112
mp 45862 45863 46113
intro 46114
mp 45859 2936 46115
intro 46116
gen 46117
mp 121 2936 46118
intro 46119
dne 46120
mp 45854 2936 46121
intro 46122
gen 46123
mp 136 2936 46124
intro 46125
dne 46126
intro 46127
intro 46128
gen 46129
gen 46130
gen 46131
gen 46132
mp 163 45849 46133
intro 46134
+ 2175 1
= 46136 138
imp 46137 89
all 46138
imp 46139 89
+ 12432 1
= 46141 2175
imp 46142 89
all 46143
imp 46144 89
+ 2175 8
= 46146 138
spec 46143 8 2936
+ 12432 18
= 46149 17623
= 46149 32276
= 46149 1
+ 5 12428
+ 1 46153
+ 480 118
+ 28979 12565
= 1 46156
= 46156 1
+ 32050 17623
+ 12153 32043
= 46160 1
+ 1 12428
+ 5 46162
spec 32 12428 41015
+ 369 17623
+ 5 46165
+ 517 32043
+ 17 46167
= 46168 25
= 46167 1
+ 1 2175
+ 5 12432
= 46172 8
refl 46171
law 46174
subst 46173 2175 12428 12437 46175
spec 12418 1 12419
spec 12354 117 46177
subst 46170 46171 46162 46176 46178
refl 46166
law 46180
subst 46169 46165 46162 46179 46181
+ 12153 1
+ 17 4193
= 46183 46184
spec 40672 369 40673
spec 46185 17623 46186
subst 46161 46166 46163 46182 46187
subst 46161 46163 46154 46164 46188
+ 32050 118
+ 12153 12565
= 46191 46183
refl 46190
law 46193
subst 46192 118 17623 45482 46194
+ 1 12565
= 46156 46196
refl 46155
law 46198
subst 46197 480 32050 45991 46199
subst 46158 46190 46159 46195 46200
subst 46158 46159 46154 46189 46201
subst 46157 46155 46154 46202 46199
+ 12428 13
+ 14266 32118
= 46205 1
+ 1 32050
+ 117 46207
+ 5 12153
+ 132 46209
= 46210 1
+ 117 32050
+ 1 46212
+ 132 12153
+ 5 46214
= 46215 8
+ 132 25
= 46217 45802
spec 12699 5 12700
spec 46218 369 46219
refl 46213
law 46221
subst 46216 46212 46153 46220 46222
spec 29103 32050 41152
subst 46211 46213 46154 46223 46224
+ 369 13
+ 117 46226
+ 517 32118
+ 132 46228
= 46229 133
= 46228 1
+ 1 480
+ 5 28979
= 46233 8
refl 46232
law 46235
subst 46234 480 32050 45991 46236
spec 12354 5 46177
subst 46231 46232 46207 46237 46238
refl 46227
law 46240
subst 46230 46226 46207 46239 46241
+ 14266 1
= 46243 12413
spec 12536 369 12537
spec 46244 13 46245
subst 46206 46227 46208 46242 46246
subst 46206 46208 46154 46225 46247
+ 12428 8
+ 14266 18
= 46250 46243
refl 46249
law 46252
subst 46251 8 13 32858 46253
+ 1 18
= 46149 46255
refl 46146
law 46257
subst 46256 2175 12428 12437 46258
subst 46152 46249 46204 46254 46259
subst 46152 46204 46154 46248 46260
subst 46152 46154 46155 46203 46261
subst 46151 118 17 45881 46262
subst 46150 480 132 45871 46263
mp 46147 46148 46264
intro 46265
mp 46145 2936 46266
intro 46267
gen 46268
mp 121 2936 46269
intro 46270
dne 46271
mp 46140 2936 46272
intro 46273
gen 46274
mp 136 2936 46275
intro 46276
dne 46277
intro 46278
intro 46279
gen 46280
gen 46281
gen 46282
gen 46283
mp 150 46135 46284
intro 46285
= 12567 17
spec 37111 8 2936
+ 369 18
= 46289 1
= 46289 13
= 1 4546
subst 46292 12565 117 2936 38641
subst 2461 117 12565 46293 7358
+ 1 32043
+ 4546 5
= 1 46296
= 46296 1
+ 17404 5
= 46299 1
+ 5 12619
spec 32 132 41015
+ 17 480
= 46303 25
spec 13786 1 13787
refl 29102
law 46306
subst 46304 133 12619 46305 46307
+ 17 4117
= 32159 46309
spec 40672 132 40673
spec 46310 1 46311
subst 46300 29102 46301 46308 46312
subst 46300 46301 46295 46302 46313
= 46296 13
spec 13786 5 13787
refl 12566
law 46317
subst 46315 12565 32043 46316 46318
subst 46298 45823 46295 46314 46319
subst 46297 12566 46295 46320 46318
+ 132 13
+ 369 32118
= 46323 1
+ 5 4546
= 46325 8
refl 46196
law 46327
subst 46326 12565 32043 46316 46328
spec 12355 1 12356
spec 12698 5 46330
subst 46324 46196 46295 46329 46331
= 46289 4117
refl 12567
law 46334
subst 46333 8 13 32858 46335
subst 46290 46322 46295 46332 46336
subst 46290 46295 12566 46321 46337
subst 46291 12565 117 46294 46338
subst 46290 118 17 45881 46339
mp 46287 46288 46340
intro 46341
mp 37113 2936 46342
intro 46343
gen 46344
mp 121 2936 46345
intro 46346
dne 46347
mp 32196 2936 46348
intro 46349
gen 46350
mp 121 2936 46351
intro 46352
dne 46353
intro 46354
intro 46355
gen 46356
gen 46357
gen 46358
mp 131 46286 46359
intro 46360
= 4656 1
spec 111 0 2936
= 32382 1
subst 46364 5 1 2936 32491
mp 46362 46363 46365
intro 46366
intro 46367
gen 46368
gen 46369
mp 116 46361 46370
intro 46371
= 4648 198
spec 105 51 2936
= 1 6
subst 46375 198 221 4670 45628
subst 4653 221 198 46376 4650
mp 46373 46374 46377
intro 46378
gen 46379
mp 108 46372 46380
intro 46381
spec 100 1 2936
mp 3 46383 36844
intro 46384
gen 46385
mp 103 46382 46386
intro 46387
= 4654 1
spec 95 0 2936
mp 46389 46390 4660
intro 46391
gen 46392
mp 98 46388 46393
intro 46394
* 1 0
= 46396 0
spec 90 0 2936
mul0 1
law 46399
mp 46397 46398 46400
intro 46401
gen 46402
mp 93 46395 46403
intro 46404
* 69 198
* 5 198
* 17 46407
= 46406 46408
imp 84 46409
all 46410
* 59 0
* 5 46396
= 46412 46413
ind 84
* 69 0
= 46416 1
= 31816 70
= 1 31824
refl 46396
law 46420
subst 46419 46396 0 46400 46421
refl 31824
law 46423
subst 46418 0 46396 46422 46424
= 1 31816
mul0 5
law 46427
subst 46426 31824 0 46428 46424
subst 3374 31824 46413 46425 46429
mul0 59
law 46431
subst 46417 0 46413 46430 46432
mp 46414 46415 46433
* 353 6
= 46435 1
+ 82 69
* 353 5
+ 46438 353
= 46439 1
+ 83 69
+ 43861 353
= 46442 1
+ 59 5
* 17 46444
+ 69 17
* 117 46446
= 46447 245
* 17 6
= 1 46449
mulS 5 1
law 46451
refl 46407
law 46453
subst 46450 46407 46444 46452 46454
refl 46445
law 46456
subst 46448 46444 46407 46455 46457
= 1 46447
* 117 1187
+ 43861 245
= 46460 46461
spec 26363 59 26364
spec 46462 5 46463
subst 46459 46445 46441 46464 46457
subst 46443 46445 46408 46458 46465
= 46439 42974
refl 46437
law 46468
subst 46467 82 83 2936 46469
subst 46440 46441 46408 46466 46470
mulS 69 1
law 46472
subst 46436 46437 46408 46471 46473
intro 46474
gen 46475
mp 46411 46434 46476
gen 46477
gen 46478
mp 87 46405 46479
intro 46480
* 1752 5
= 46482 1
* 1 18
* 5 1752
= 46485 1
+ 29481 64
+ 29483 29602
= 46488 1
+ 70 64
+ 153 29602
= 46491 33199
spec 66 1 2936
spec 65 5 46493
refl 46490
law 46495
subst 46492 64 59 46494 46496
+ 1 29602
= 46488 46498
spec 65 17 46493
refl 46487
law 46501
subst 46499 29481 70 46500 46502
subst 46489 46490 77 46497 46503
* 5 118
+ 29483 59
= 46505 46506
spec 73 17 40812
spec 46507 5 46508
subst 46486 46487 77 46504 46509
* 1752 1
* 1 1752
= 46511 46512
spec 66 18 2936
spec 46513 1 46514
subst 46483 46484 77 46510 46515
gen 46516
gen 46517
gen 46518
mp 81 46481 46519
intro 46520
* 17 45651
* 17 198
+ 69 46523
= 46522 46524
imp 72 46525
all 46526
* 5 4654
+ 59 31824
= 46528 46529
ind 72
* 17 4656
= 46532 1
= 69 1
+ 59 0
+ 69 0
= 46536 1187
refl 46535
law 46538
subst 46537 0 31824 46429 46539
= 1 46536
add0 59
law 46542
subst 46541 46535 59 46543 46539
subst 46534 46535 46529 46540 46544
= 46532 70
refl 46528
law 46547
subst 46546 4654 1 4660 46548
subst 46533 59 46529 46545 46549
mp 46530 46531 46550
* 117 45665
= 46552 1
* 17 9
s 18
* 117 46555
= 46556 1
+ 68 17
* 117 18
+ 46559 117
= 46560 1
+ 71 17
+ 353 153
+ 46563 117
= 46564 1
+ 70 17
+ 69 46566
+ 153 117
+ 353 46568
= 46569 1270
* 117 6
= 1 46571
mulS 17 1
law 46573
refl 46523
law 46575
subst 46572 46523 46566 46574 46576
refl 46567
law 46578
subst 46570 46566 46523 46577 46579
+ 46563 1
+ 353 33199
= 46581 46582
+ 36899 1
+ 1301 8
= 46584 46585
all 46586
spec 23 69 2936
spec 46587 70 46588
spec 46583 17 46589
subst 46565 46567 46524 46580 46590
= 46560 17623
refl 46558
law 46593
subst 46592 68 71 2936 46594
subst 46561 46562 46524 46591 46595
mulS 17 8
law 46597
subst 46557 46558 46524 46596 46598
= 46552 245
addS 5 1
law 46601
refl 46522
law 46603
subst 46600 45651 9 46602 46604
subst 46553 46554 46524 46599 46605
intro 46606
gen 46607
mp 46527 46551 46608
gen 46609
gen 46610
mp 75 46521 46611
intro 46612
= 46407 44706
imp 65 46614
all 46615
= 46396 48
ind 65
= 31824 1
= 1 36847
spec 49 1 2936
refl 48
law 46622
subst 46620 48 0 46621 46623
subst 46619 0 48 46624 46400
mp 46617 46618 46625
= 46449 1
= 46446 1
+ 64 5
* 6 17
= 1 46630
spec 62 1 2936
spec 61 5 46632
refl 44706
law 46634
subst 46631 44706 46629 46633 46635
= 46446 42
refl 46444
law 46638
subst 46637 59 64 2936 46639
subst 46628 46629 44706 46636 46640
subst 46627 46444 44706 46641 46452
intro 46642
gen 46643
mp 46616 46626 46644
gen 46645
mp 67 46613 46646
intro 46647
* 6 198
+ 46407 198
= 46649 46650
imp 61 46651
all 46652
+ 46396 0
= 44817 46654
ind 61
= 44821 1
+ 31824 0
= 1 46658
add0 46396
law 46660
refl 46654
law 46662
subst 46659 46654 46396 46661 46663
subst 3374 46396 46654 46664 46422
subst 46657 0 46654 46665 44825
mp 46655 46656 46666
* 173 6
= 46668 1
+ 37138 173
= 46670 1
+ 60 6
+ 69 5
+ 46673 173
= 46674 1
+ 60 5
s 46676
+ 46673 17
s 46678
= 46679 1
+ 46444 1
s 46681
+ 46446 5
s 46683
= 46684 1
+ 46444 198
+ 46446 6
= 46687 45653
refl 46686
law 46689
subst 46688 46444 46407 46455 46690
= 1 46687
addS 46444 1
law 46693
subst 46692 46686 46682 46694 46690
subst 46685 46686 46650 46691 46695
= 46679 198
+ 46673 1
+ 1187 5
= 46698 46699
+ 450 1
+ 1270 5
= 46701 46702
all 46703
spec 29 59 2936
spec 46704 1 46705
spec 46700 5 46706
refl 46677
law 46708
subst 46697 46676 46681 46707 46709
subst 46680 46682 46650 46696 46710
addS 60 5
law 46712
subst 46675 46677 46650 46711 46713
= 46670 45657
subst 46715 58 60 2936 44947
subst 46671 46672 46650 46714 46716
mulS 6 1
law 46718
subst 46669 44945 46650 46717 46719
intro 46720
gen 46721
mp 46653 46667 46722
gen 46723
mp 63 46648 46724
intro 46725
* 51 198
= 46727 198
imp 56 46728
all 46729
* 51 0
= 46731 0
ind 56
mul0 51
law 46734
mp 46732 46733 46735
* 51 6
= 46737 1
+ 55 51
+ 780 51
= 46740 1
+ 55 0
s 46742
+ 780 0
s 46744
= 46745 1
s 55
= 781 198
refl 46747
law 46749
subst 46748 55 1 2936 46750
= 46745 198
add0 55
law 46753
refl 46743
law 46755
subst 46752 46742 55 46754 46756
subst 46746 46747 198 46751 46757
addS 55 0
law 46759
subst 46741 46743 198 46758 46760
mulS 51 1
law 46762
subst 46738 46739 198 46761 46763
intro 46764
gen 46765
mp 46730 46736 46766
mp 57 46726 46767
intro 46768
= 40758 1
+ 46396 1
+ 31824 5
= 46772 1
= 46772 13
refl 46771
law 46775
subst 46774 46396 0 46400 46776
subst 46773 2 1 36844 46777
mulS 1 0
law 46779
subst 46770 46771 1 46778 46780
gen 46781
mp 54 46769 46782
intro 46783
* 0 198
= 46785 0
imp 49 46786
all 46787
= 3441 0
ind 49
mp 46789 46790 3459
* 0 6
= 46792 1
+ 48 0
+ 36847 0
= 46795 1
add0 48
law 46797
subst 46796 48 0 2936 46798
mulS 0 1
law 46800
subst 46793 46794 0 46799 46801
intro 46802
gen 46803
mp 46788 46791 46804
mp 50 46784 46805
intro 46806
= 118 25
imp 46808 4974
= 133 8
imp 46810 9176
all 46811
spec 40 17 2936
spec 46812 5 46813
spec 46809 1 46814
= 1779 1
spec 14 5 4649
subst 46816 13 8 46817 2936
subst 32373 42 8 46818 29984
mp 36 46815 46819
intro 46820
gen 46821
gen 46822
gen 46823
mp 47 46807 46824
intro 46825
+ 17 198
= 46827 45651
imp 46828 37
imp 38 46829
all 46830
= 4656 4654
imp 46832 109
ind 38
subst 46364 4654 1 4660 2936
subst 1317 4656 1 46835 32494
intro 46836
mp 46833 46834 46837
= 45699 9
inj 25 8
law 46840
+ 117 6
= 46842 1
subst 46843 45651 9 46602 2936
= 1 46842
addS 17 1
law 46846
refl 46827
law 46848
subst 46845 46827 45699 46847 46849
subst 45701 46827 9 46844 46850
mp 46839 46841 46851
mp 36 2936 46852
intro 46853
intro 46854
gen 46855
mp 46831 46838 46856
gen 46857
gen 46858
mp 41 46826 46859
intro 46860
+ 117 18
= 46862 1
+ 1752 5
= 46864 1
+ 32118 1
= 1769 41405
spec 40672 17 40673
spec 46867 1 46868
= 46864 13
refl 19
law 46871
subst 46870 18 32118 32124 46872
subst 46865 46866 31 46869 46873
= 1 46864
+ 1752 1
= 46876 41404
spec 12569 5 12570
spec 46877 1 46878
subst 46875 19 20 46879 46872
subst 46863 19 31 46874 46880
gen 46881
gen 46882
gen 46883
mp 35 46861 46884
intro 46885
+ 17 13
+ 140 17
= 1 46888
spec 12569 1 12570
spec 40671 5 46890
refl 26
law 46892
subst 46889 26 46887 46891 46893
= 46862 118
refl 20
law 46896
subst 46895 8 13 32858 46897
subst 46863 46887 26 46894 46898
subst 46865 20 26 46899 46879
gen 46900
gen 46901
gen 46902
mp 30 46886 46903
intro 46904
+ 18 198
+ 17 45651
= 46906 46907
imp 21 46908
all 46909
+ 8 0
+ 5 4654
= 46911 46912
ind 21
+ 18 0
= 46915 1
= 18 25
= 1 4656
refl 4654
law 46919
subst 46918 4654 1 4660 46920
subst 46917 1 4654 46921 32496
add0 8
law 46923
subst 46916 8 46912 46922 46924
mp 46913 46914 46925
+ 1752 6
= 46927 1
s 19
s 46864
= 46930 1
s 20
s 46862
= 46933 1
+ 17 9
+ 117 46555
= 46936 118
= 1 45665
subst 46938 45651 9 46602 45677
refl 46935
law 46940
subst 46937 9 45651 46939 46941
= 1 46936
addS 17 8
law 46944
subst 46943 46935 46932 46945 46941
subst 46934 46935 46907 46942 46946
= 46930 198
refl 46929
law 46949
subst 46948 19 20 2936 46950
subst 46931 46932 46907 46947 46951
addS 18 1
law 46953
subst 46928 46929 46907 46952 46954
intro 46955
gen 46956
mp 46910 46926 46957
gen 46958
gen 46959
mp 24 46905 46960
intro 46961
= 45651 43153
imp 14 46963
all 46964
= 4654 2
ind 14
= 1 32888
refl 2
law 46969
subst 46968 2 1 36844 46970
subst 46362 1 2 46971 4660
mp 46966 46967 46972
= 46555 1
s 13
= 1 43156
spec 11 1 2936
spec 10 5 46977
subst 46976 43153 46975 46978 43203
= 46555 198
refl 9
law 46981
subst 46980 8 13 2936 46982
subst 46974 46975 43153 46979 46983
subst 45666 9 43153 46984 46602
intro 46985
gen 46986
mp 46965 46973 46987
gen 46988
mp 16 46962 46989
intro 46990
+ 6 198
s 45651
= 46992 46993
imp 10 46994
all 46995
+ 198 0
= 46997 4655
ind 10
+ 6 0
= 47000 1
subst 45606 1 4654 46921 45628
add0 198
law 47003
subst 47001 198 4655 47002 47004
mp 46998 46999 47005
+ 173 6
= 47007 1
s 7
s 43159
= 47010 1
s 9
s 46555
= 47013 198
refl 47012
law 47015
subst 47014 9 45651 46939 47016
= 47010 198
refl 47009
law 47019
subst 47018 7 9 2936 47020
subst 47011 47012 46993 47017 47021
addS 6 1
law 47023
subst 47008 47009 46993 47022 47024
intro 47025
gen 47026
mp 46996 47006 47027
gen 47028
mp 12 46991 47029
intro 47030
+ 0 198
= 47032 198
imp 3 47033
all 47034
= 37982 0
ind 3
mp 47036 47037 37984
+ 0 6
= 47039 1
s 2
s 32888
= 47042 198
refl 47041
law 47044
subst 47043 2 1 2936 47045
addS 0 1
law 47047
subst 47040 47041 198 47046 47048
intro 47049
gen 47050
mp 47035 47038 47051
mp 4 47031 47052"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 1 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) → False)) → False) → (((∀ n12 : Nat, ((n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n0) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)))) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (n0 * n0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n7) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ n7) * n4))) + n8)))) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n7) * n6))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n4)))) ∧ (∃ n12 : Nat, (n3 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n4))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n0))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)) + (n0 * n12)) = (n10 + (n0 * n13))))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 + ((Nat.succ (Nat.succ 0)) * n9)) + (n0 * n12)) = (n11 + (n0 * n13))))))))))))))))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ n2) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n2) * n4))) + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + 0)))))))))))) → False)))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (n0 * n0))))))) :=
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
