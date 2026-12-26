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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 2 11
imp 9 227
* 196 0
= 229 32
imp 230 6
imp 195 231
imp 232 6
imp 233 6
imp 157 234
imp 235 6
imp 236 6
imp 120 237
imp 238 6
imp 239 6
imp 22 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
imp 18 254
imp 255 6
imp 228 256
imp 257 6
= 10 2
imp 258 259
imp 226 260
all 261
all 262
all 263
all 264
= 3 166
imp 266 6
all 267
imp 268 6
imp 269 227
= 167 0
imp 271 6
all 272
imp 273 6
+ 168 4
= 275 21
s 121
= 43 277
imp 278 6
all 279
imp 280 6
imp 281 85
all 282
all 283
s 130
* 285 10
s 286
= 3 287
imp 288 6
all 289
imp 290 6
* 2 287
+ 292 0
= 32 293
imp 294 6
all 295
imp 296 6
imp 297 6
imp 291 298
imp 299 6
imp 300 6
imp 284 301
imp 302 6
imp 303 6
imp 41 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 309 6
all 310
imp 311 6
imp 312 234
imp 313 6
imp 314 6
imp 120 315
imp 316 6
imp 317 6
imp 276 318
imp 319 6
imp 320 6
all 321
imp 322 6
imp 323 6
all 324
imp 325 6
imp 326 6
all 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 274 332
imp 333 6
imp 270 334
imp 335 6
s 1
+ 337 2
= 338 166
imp 339 6
all 340
imp 341 6
+ 10 2
= 343 11
imp 342 344
= 167 1
imp 346 6
all 347
imp 348 6
s 21
= 275 350
s 44
= 43 352
imp 353 6
all 354
imp 355 6
imp 356 85
all 357
all 358
s 93
* 360 10
s 361
= 91 362
imp 363 6
all 364
imp 365 6
* 2 362
+ 367 89
= 32 368
imp 369 6
all 370
imp 371 6
imp 372 6
imp 366 373
imp 374 6
imp 375 6
imp 359 376
imp 377 6
imp 378 6
imp 41 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 384 6
all 385
imp 386 6
+ 89 0
* 196 388
= 389 32
imp 390 6
imp 195 391
imp 392 6
imp 393 6
imp 312 394
imp 395 6
imp 396 6
imp 387 397
imp 398 6
imp 399 6
imp 351 400
imp 401 6
imp 402 6
all 403
imp 404 6
imp 405 6
all 406
imp 407 6
imp 408 6
all 409
imp 410 6
imp 411 6
all 412
imp 413 6
imp 349 414
imp 415 6
imp 345 416
imp 417 6
imp 336 418
imp 226 419
all 420
all 421
all 422
all 423
imp 265 424"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
* 51 5
s 229
= 228 230
imp 231 89
all 232
imp 233 89
* 1 230
+ 235 51
= 17 236
imp 237 89
all 238
imp 239 89
imp 240 89
imp 234 241
imp 242 89
= 169 0
imp 244 89
all 245
imp 246 89
* 168 112
s 248
= 7 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 5
= 127 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
* 168 5
s 263
+ 264 1
s 168
* 266 112
s 267
= 265 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 263
= 127 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
imp 262 281
imp 247 282
all 283
all 284
imp 243 89
imp 285 286
imp 287 89
imp 288 89
imp 243 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 294 89
all 295
imp 296 89
+ 51 1
= 298 6
imp 299 89
all 300
imp 301 89
all 302
= 298 17
imp 304 89
all 305
imp 306 89
= 298 5
imp 308 89
all 309
imp 310 89
= 298 69
imp 312 89
all 313
imp 314 89
imp 311 315
imp 307 316
all 317
all 318
* 112 1
= 320 17
imp 321 89
all 322
imp 323 89
= 320 69
imp 325 89
all 326
imp 327 89
imp 324 328
all 329
all 330
all 331
imp 173 108
all 333
all 334
= 25 69
imp 336 89
all 337
imp 338 89
imp 311 339
all 340
all 341
= 8 112
imp 343 89
all 344
imp 345 89
= 59 17
imp 347 89
all 348
imp 349 89
imp 346 350
imp 311 351
all 352
imp 121 89
imp 353 354
imp 355 89
imp 356 89
imp 311 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
all 363
s 112
= 7 365
imp 366 89
all 367
imp 368 89
* 365 1
+ 370 5
= 371 17
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
imp 378 89
all 379
imp 380 89
all 381
all 382
* 249 1
+ 384 5
= 385 127
imp 386 89
all 387
imp 388 89
imp 389 89
imp 253 390
imp 391 89
imp 392 262
all 393
all 394
all 395
all 396
imp 262 89
all 398
imp 399 89
all 400
all 401
all 402
imp 311 197
all 404
* 5 5
* 5 406
s 407
= 58 408
imp 409 89
all 410
imp 411 89
imp 311 412
all 413
* 112 17
* 415 59
* 148 70
= 416 417
all 418
all 419
all 420
all 421
= 298 127
imp 423 89
all 424
imp 425 89
= 8 127
imp 427 89
all 428
imp 429 89
v n5
= 59 431
imp 432 89
all 433
imp 434 89
imp 430 435
imp 311 436
all 437
= 25 112
imp 439 89
all 440
imp 441 89
* 168 431
s 443
* 444 5
* 365 431
s 446
* 447 1
s 448
= 445 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 219 456
imp 442 457
imp 438 458
imp 426 459
all 460
all 461
all 462
all 463
s 70
* 5 465
+ 466 1
* 17 467
s 468
s 69
* 470 465
= 469 471
all 472
all 473
all 474
= 59 112
imp 476 89
all 477
imp 478 89
imp 204 479
imp 311 480
all 481
= 7 112
imp 483 89
all 484
imp 485 89
* 6 127
s 487
* 488 1
* 365 127
s 490
* 491 17
s 492
= 489 493
imp 494 89
all 495
imp 496 89
imp 486 497
all 498
imp 499 89
all 500
imp 501 89
imp 482 502
imp 307 503
all 504
all 505
s 370
+ 415 5
* 507 508
+ 17 509
* 1 508
+ 511 17
* 512 365
+ 513 5
= 510 514
all 515
all 516
all 517
all 518
= 169 491
imp 520 89
all 521
imp 522 89
* 1 491
+ 524 17
= 431 525
imp 526 89
all 527
imp 528 89
imp 529 89
imp 523 530
imp 531 89
* 491 1
= 533 5
imp 534 89
all 535
imp 536 89
+ 431 5
= 538 525
imp 539 89
all 540
imp 541 89
imp 542 89
imp 523 543
imp 544 89
imp 537 545
imp 532 546
all 547
all 548
all 549
all 550
all 551
= 298 112
imp 553 89
all 554
imp 555 89
= 59 127
imp 557 89
all 558
imp 559 89
imp 346 560
imp 311 561
all 562
= 5 525
imp 564 89
all 565
imp 566 89
imp 567 89
imp 523 568
imp 569 89
= 169 431
imp 571 89
all 572
imp 573 89
v n6
* 168 575
s 576
= 7 577
imp 578 89
all 579
imp 580 89
v n7
* 1 577
+ 583 5
= 582 584
imp 585 89
all 586
imp 587 89
imp 588 89
imp 581 589
imp 590 89
= 112 584
imp 592 89
all 593
imp 594 89
imp 595 89
imp 581 596
imp 597 89
imp 591 598
imp 574 599
all 600
all 601
imp 602 89
imp 570 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 346 608
imp 563 609
imp 556 610
all 611
all 612
all 613
all 614
imp 262 430
all 616
all 617
all 618
all 619
s 127
+ 621 1
s 431
= 622 623
imp 624 89
all 625
imp 626 89
* 621 5
+ 628 112
= 629 431
* 621 1
+ 631 17
= 632 431
imp 633 204
imp 630 634
imp 627 635
all 636
all 637
all 638
all 639
all 640
all 641
= 169 365
imp 643 89
all 644
imp 645 89
+ 370 17
= 647 127
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
= 371 127
imp 655 89
all 656
imp 657 89
imp 658 89
imp 369 659
imp 660 89
imp 661 104
imp 654 662
all 663
all 664
all 665
all 666
imp 262 392
all 668
all 669
all 670
all 671
= 7 491
imp 673 89
all 674
imp 675 89
+ 524 5
= 431 677
imp 678 89
all 679
imp 680 89
imp 681 89
imp 676 682
imp 683 89
imp 684 104
imp 532 685
all 686
all 687
all 688
all 689
all 690
= 128 5
imp 692 89
all 693
imp 694 89
* 168 127
s 696
= 7 697
imp 698 89
all 699
imp 700 89
* 1 697
+ 702 5
= 112 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 701 708
imp 709 89
imp 591 710
imp 574 711
all 712
all 713
imp 714 89
all 715
imp 716 89
imp 695 717
imp 353 718
imp 311 719
all 720
all 721
all 722
all 723
+ 365 1
s 628
= 725 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 112
= 17 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
= 169 575
imp 740 89
all 741
imp 742 89
* 168 582
s 744
= 7 745
imp 746 89
all 747
imp 748 89
v n8
* 1 745
+ 751 5
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 749 757
imp 758 89
imp 759 262
imp 743 760
all 761
all 762
imp 763 89
imp 739 764
imp 765 89
imp 766 89
all 767
imp 768 89
imp 769 89
all 770
imp 771 89
all 772
all 773
all 774
all 775
* 168 750
s 777
= 7 778
imp 779 89
all 780
imp 781 89
v n9
* 1 778
+ 784 5
= 783 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 782 790
imp 791 89
imp 792 591
imp 574 793
all 794
all 795
= 169 112
imp 797 89
all 798
imp 799 89
= 431 703
imp 801 89
all 802
imp 803 89
imp 804 89
imp 701 805
imp 806 89
imp 807 591
imp 800 808
imp 796 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
imp 743 282
all 818
all 819
imp 739 89
imp 820 821
imp 822 89
imp 823 89
imp 243 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
s 575
= 169 833
imp 834 89
all 835
imp 836 89
imp 837 282
all 838
all 839
* 621 112
s 841
+ 842 1
s 621
* 844 5
s 845
= 843 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 841
= 17 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
imp 859 89
imp 840 860
imp 861 89
imp 862 89
imp 243 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 868 89
all 869
imp 870 89
imp 832 871
all 872
all 873
imp 832 89
all 875
imp 876 89
all 877
+ 431 112
= 879 575
v n11
= 169 881
imp 882 89
all 883
imp 884 89
imp 885 282
all 886
all 887
+ 623 1
s 783
* 890 5
s 891
= 889 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 431
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 905 89
imp 888 906
imp 907 89
imp 908 89
imp 243 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
v n10
= 169 918
imp 919 89
all 920
imp 921 89
imp 922 282
all 923
all 924
s 750
* 926 5
s 927
= 622 928
imp 929 89
all 930
imp 931 89
* 1 928
+ 933 127
= 17 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 932 939
imp 940 89
imp 941 89
imp 925 942
imp 943 89
imp 944 89
imp 243 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
= 169 750
imp 954 89
all 955
imp 956 89
imp 957 282
all 958
all 959
* 833 5
s 961
= 725 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 112
= 17 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
imp 977 89
imp 978 89
imp 243 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
* 59 127
= 988 17
s 582
+ 990 1
= 991 575
imp 992 89
all 993
imp 994 89
= 127 0
imp 995 996
+ 575 1
= 998 582
imp 999 89
all 1000
imp 1001 89
+ 783 112
= 1003 918
v n15
= 169 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 282
all 1010
all 1011
v n13
s 1013
* 1014 5
s 1015
= 889 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 431
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
imp 1029 89
imp 1012 1030
imp 1031 89
imp 1032 89
imp 243 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
v n14
= 169 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 282
all 1047
all 1048
v n12
s 1050
* 1051 5
s 1052
= 622 1053
imp 1054 89
all 1055
imp 1056 89
* 1 1053
+ 1058 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1057 1064
imp 1065 89
imp 1066 89
imp 1049 1067
imp 1068 89
imp 1069 89
imp 243 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
* 59 750
= 1079 17
imp 1080 89
imp 987 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 89
imp 1041 1087
imp 1088 89
imp 1089 89
imp 1004 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1002 1104
imp 1105 89
imp 997 1106
imp 1107 89
imp 989 1108
imp 987 1109
imp 953 1110
imp 917 1111
imp 880 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
= 725 230
imp 1121 89
all 1122
imp 1123 89
+ 235 112
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 285 1133
imp 1134 89
imp 1135 89
imp 243 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
= 1 51
imp 1144 1145
all 1146
= 725 846
imp 1148 89
all 1149
imp 1150 89
+ 851 112
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1151 1157
imp 1158 89
imp 1159 89
imp 840 1160
imp 1161 89
imp 1162 89
imp 243 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
= 169 582
imp 1172 89
all 1173
imp 1174 89
imp 1175 282
all 1176
all 1177
* 623 5
s 1179
= 725 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 112
= 17 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 89
imp 1178 1194
imp 1195 89
imp 1196 89
imp 243 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
* 168 1
= 5 1206
imp 1207 89
imp 1205 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1171 1213
all 1214
all 1215
= 622 1180
imp 1217 89
all 1218
imp 1219 89
+ 1185 127
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1220 1226
imp 1227 89
imp 1228 89
imp 1178 1229
imp 1230 89
imp 1231 89
imp 243 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1205 104
imp 1240 1241
all 1242
all 1243
all 1244
imp 987 989
imp 953 1246
imp 917 1247
imp 880 1248
imp 1108 1249
all 1250
all 1251
all 1252
all 1253
all 1254
all 1255
all 1256
+ 365 17
= 1258 127
= 889 127
imp 1260 89
all 1261
imp 1262 89
= 5 0
imp 1263 1264
= 128 431
imp 1266 89
all 1267
imp 1268 89
+ 582 112
= 1270 750
= 169 1013
imp 1272 89
all 1273
imp 1274 89
imp 1275 282
all 1276
all 1277
s 881
* 1279 5
s 1280
= 889 1281
imp 1282 89
all 1283
imp 1284 89
* 1 1281
+ 1286 431
= 17 1287
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
imp 1285 1292
imp 1293 89
imp 1294 89
imp 1278 1295
imp 1296 89
imp 1297 89
imp 243 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
= 169 1050
imp 1307 89
all 1308
imp 1309 89
imp 1310 282
all 1311
all 1312
s 918
* 1314 5
s 1315
= 622 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 127
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
imp 1329 89
imp 1313 1330
imp 1331 89
imp 1332 89
imp 243 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
* 59 431
= 1342 17
imp 1343 89
imp 987 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 1306 1350
imp 1351 89
imp 1352 89
imp 1271 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1269 1367
imp 1368 89
imp 1265 1369
imp 1370 89
= 889 621
imp 1372 89
all 1373
imp 1374 89
imp 1375 191
= 622 431
imp 1377 89
all 1378
imp 1379 89
+ 990 112
= 1381 750
= 169 1051
imp 1383 89
all 1384
imp 1385 89
imp 1386 282
all 1387
all 1388
s 1314
* 1390 5
s 1391
= 622 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1389 1406
imp 1407 89
imp 1408 89
imp 243 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 989 89
imp 987 1418
imp 1419 89
imp 1420 89
imp 1417 1421
imp 1422 89
imp 1423 89
imp 1306 1424
imp 1425 89
imp 1426 89
imp 1382 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1380 1441
imp 1442 89
imp 1376 1443
imp 1444 89
s 623
+ 1446 1
= 1447 621
imp 1448 89
all 1449
imp 1450 89
= 8 0
imp 1451 1452
= 1381 926
= 169 1014
imp 1455 89
all 1456
imp 1457 89
imp 1458 282
all 1459
all 1460
s 1279
* 1462 5
s 1463
= 889 1464
imp 1465 89
all 1466
imp 1467 89
* 1 1464
+ 1469 431
= 17 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1468 1475
imp 1476 89
imp 1477 89
imp 1461 1478
imp 1479 89
imp 1480 89
imp 243 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
+ 431 127
* 59 1490
= 1491 17
imp 1492 89
imp 987 1493
imp 1494 89
imp 1495 89
imp 1417 1496
imp 1497 89
imp 1498 89
imp 1489 1499
imp 1500 89
imp 1501 89
imp 1454 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 627 1516
imp 1517 89
imp 1453 1518
imp 1519 89
imp 1445 1520
imp 1371 1521
imp 1259 1522
all 1523
all 1524
all 1525
all 1526
all 1527
= 622 112
imp 1529 89
all 1530
imp 1531 89
imp 1532 1264
= 113 127
imp 1534 89
all 1535
imp 1536 89
+ 575 112
= 1538 582
= 889 1316
imp 1540 89
all 1541
imp 1542 89
+ 1321 431
= 17 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 1551 89
imp 1313 1552
imp 1553 89
imp 1554 89
imp 243 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
= 622 892
imp 1564 89
all 1565
imp 1566 89
+ 897 127
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1567 1573
imp 1574 89
imp 1575 89
imp 888 1576
imp 1577 89
imp 1578 89
imp 243 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 1347
imp 1588 89
imp 1589 89
imp 1563 1590
imp 1591 89
imp 1592 89
imp 1539 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1537 1607
imp 1608 89
imp 1533 1609
imp 1610 89
imp 1532 191
imp 1587 1421
imp 1613 89
imp 1614 89
imp 1563 1615
imp 1616 89
imp 1617 89
imp 1539 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1537 1632
imp 1633 89
imp 1612 1634
imp 1635 89
imp 1636 104
imp 1611 1637
all 1638
all 1639
all 1640
all 1641
imp 1642 1638
all 1643
all 1644
all 1645
all 1646
= 51 0
imp 180 1648
+ 127 112
= 1650 127
= 169 783
imp 1652 89
all 1653
imp 1654 89
imp 1655 282
all 1656
all 1657
* 990 5
s 1659
= 889 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 431
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1658 1674
imp 1675 89
imp 1676 89
imp 243 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
= 622 1660
imp 1686 89
all 1687
imp 1688 89
+ 1665 127
= 17 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1689 1695
imp 1696 89
imp 1697 89
imp 1658 1698
imp 1699 89
imp 1700 89
imp 243 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
* 59 51
= 1710 17
imp 1711 89
imp 987 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1717 89
imp 1685 1718
imp 1719 89
imp 1720 89
imp 1651 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 92 1735
imp 1736 89
imp 1649 1737
imp 1738 89
all 1739
= 725 17
imp 1741 89
all 1742
imp 1743 89
imp 1744 191
imp 953 1421
imp 1746 89
imp 1747 89
imp 917 1748
imp 1749 89
imp 1750 89
imp 880 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 442 1765
imp 1766 89
imp 1745 1767
imp 1768 89
imp 1769 191
imp 1744 1770
all 1771
all 1772
all 1773
= 0 0
imp 186 1775
= 1650 431
= 889 928
imp 1778 89
all 1779
imp 1780 89
+ 933 431
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 925 1790
imp 1791 89
imp 1792 89
imp 243 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
* 59 0
= 1802 17
imp 1803 89
imp 987 1804
imp 1805 89
imp 1806 89
imp 1709 1807
imp 1808 89
imp 1809 89
imp 1801 1810
imp 1811 89
imp 1812 89
imp 1777 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 204 1827
imp 1828 89
imp 1776 1829
imp 1830 89
imp 186 1831
all 1832
all 1833
= 622 365
imp 1835 89
all 1836
imp 1837 89
imp 1838 191
= 725 127
imp 1840 89
all 1841
imp 1842 89
+ 833 112
= 1844 582
= 169 1279
imp 1846 89
all 1847
imp 1848 89
imp 1849 282
all 1850
all 1851
s 890
* 1853 5
s 1854
= 622 1855
imp 1856 89
all 1857
imp 1858 89
* 1 1855
+ 1860 127
= 17 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
imp 1868 89
imp 1852 1869
imp 1870 89
imp 1871 89
imp 243 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 1421
imp 1881 89
imp 1882 89
imp 1563 1883
imp 1884 89
imp 1885 89
imp 1845 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1843 1900
imp 1901 89
imp 1839 1902
imp 1903 89
+ 844 1
= 1905 365
imp 1906 89
all 1907
imp 1908 89
imp 1909 1452
= 725 621
imp 1911 89
all 1912
imp 1913 89
= 1844 990
= 889 1392
imp 1916 89
all 1917
imp 1918 89
+ 1397 431
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1389 1928
imp 1929 89
imp 1930 89
imp 243 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1880 1496
imp 1940 89
imp 1941 89
imp 1939 1942
imp 1943 89
imp 1944 89
imp 1915 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1914 1959
imp 1960 89
imp 1910 1961
imp 1962 89
imp 1904 1963
imp 1611 1964
imp 1642 1965
all 1966
all 1967
all 1968
all 1969
= 17 0
imp 1263 1971
* 59 575
= 1973 17
imp 1974 89
imp 987 1975
imp 1976 89
imp 1977 89
imp 1341 1978
imp 1979 89
imp 1980 89
imp 1306 1981
imp 1982 89
imp 1983 89
imp 1271 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1269 1998
imp 1999 89
imp 1972 2000
imp 2001 89
= 25 0
imp 1451 2003
+ 575 127
* 59 2005
= 2006 17
imp 2007 89
imp 987 2008
imp 2009 89
imp 2010 89
imp 1417 2011
imp 2012 89
imp 2013 89
imp 1489 2014
imp 2015 89
imp 2016 89
imp 1454 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 627 2031
imp 2032 89
imp 2004 2033
imp 2034 89
imp 1445 2035
imp 2002 2036
imp 1642 2037
+ 833 1
= 2039 431
imp 2040 89
all 2041
imp 2042 89
imp 2043 1264
+ 431 1
= 2045 575
imp 2046 89
all 2047
imp 2048 89
+ 750 112
= 2050 783
= 889 1053
imp 2052 89
all 2053
imp 2054 89
+ 1058 431
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 89
imp 1049 2064
imp 2065 89
imp 2066 89
imp 243 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 622 1281
imp 2076 89
all 2077
imp 2078 89
+ 1286 127
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2079 2085
imp 2086 89
imp 2087 89
imp 1278 2088
imp 2089 89
imp 2090 89
imp 243 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 1347
imp 2100 89
imp 2101 89
imp 2075 2102
imp 2103 89
imp 2104 89
imp 2051 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2049 2119
imp 2120 89
imp 2044 2121
imp 2122 89
= 2039 623
imp 2124 89
all 2125
imp 2126 89
imp 2127 191
= 889 575
imp 2129 89
all 2130
imp 2131 89
+ 926 112
= 2133 783
= 622 1464
imp 2135 89
all 2136
imp 2137 89
+ 1469 127
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1461 2147
imp 2148 89
imp 2149 89
imp 243 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 1421
imp 2159 89
imp 2160 89
imp 2075 2161
imp 2162 89
imp 2163 89
imp 2134 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2132 2178
imp 2179 89
imp 2128 2180
imp 2181 89
s 833
+ 2183 1
= 2184 623
imp 2185 89
all 2186
imp 2187 89
imp 2188 1452
= 889 833
imp 2190 89
all 2191
imp 2192 89
= 2133 890
s 1042
= 169 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 282
all 2200
all 2201
s 1051
* 2203 5
s 2204
= 889 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 431
= 17 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2218 89
imp 2202 2219
imp 2220 89
imp 2221 89
imp 243 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2158 1496
imp 2231 89
imp 2232 89
imp 2230 2233
imp 2234 89
imp 2235 89
imp 2194 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2193 2250
imp 2251 89
imp 2189 2252
imp 2253 89
imp 2182 2254
imp 2123 2255
imp 1642 2256
all 2257
= 991 112
imp 2259 89
all 2260
imp 2261 89
imp 2262 1264
= 113 582
imp 2264 89
all 2265
imp 2266 89
= 1538 918
imp 1041 1590
imp 2269 89
imp 2270 89
imp 2268 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2267 2285
imp 2286 89
imp 2263 2287
imp 2288 89
= 991 365
imp 2290 89
all 2291
imp 2292 89
imp 2293 191
= 725 582
imp 2295 89
all 2296
imp 2297 89
= 1844 918
imp 1041 1883
imp 2300 89
imp 2301 89
imp 2299 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2298 2316
imp 2317 89
imp 2294 2318
imp 2319 89
s 990
+ 2321 1
= 2322 365
imp 2323 89
all 2324
imp 2325 89
imp 2326 1452
= 725 990
imp 2328 89
all 2329
imp 2330 89
= 1844 1314
s 1005
= 169 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 282
all 2338
all 2339
s 1014
* 2341 5
s 2342
= 889 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 431
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2340 2357
imp 2358 89
imp 2359 89
imp 243 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 1942
imp 2369 89
imp 2370 89
imp 2332 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2331 2385
imp 2386 89
imp 2327 2387
imp 2388 89
imp 2320 2389
imp 2289 2390
imp 1642 2391
all 2392
all 2393
hyp
spec 1969 112 2395
spec 2394 17 2396
spec 2258 5 2397
spec 2038 1 2398
mp 1642 2399 2395
gen 2400
gen 2401
gen 2402
gen 2403
intro 2404
intro 2405
imp 1532 89
= 112 17
imp 2408 89
= 17 112
imp 2410 89
= 112 1
imp 2412 89
= 622 5
imp 2414 89
all 2415
imp 2416 89
imp 2413 2417
imp 695 2418
spec 210 17 2395
spec 2419 112 2420
= 889 5
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
= 8 431
imp 2427 89
all 2428
imp 2429 89
imp 2426 2430
spec 225 112 2395
spec 2431 17 2432
mp 2407 2433 2395
mp 1537 2421 2434
= 1 112
refl 17
law 2437
subst 2436 17 112 2395 2438
mp 2408 2395 2439
intro 2440
mp 2411 2435 2441
= 18 0
imp 1451 2443
+ 575 431
* 59 2445
= 2446 17
imp 2447 89
imp 987 2448
imp 2449 89
imp 2450 89
imp 1417 2451
imp 2452 89
imp 2453 89
imp 1489 2454
imp 2455 89
imp 2456 89
imp 1454 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 627 2471
imp 2472 89
imp 2444 2473
imp 2474 89
imp 1375 1264
imp 1417 1347
imp 2477 89
imp 2478 89
imp 1306 2479
imp 2480 89
imp 2481 89
imp 1382 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 1380 2496
imp 2497 89
imp 2476 2498
imp 2499 89
+ 621 5
= 2501 431
= 112 0
imp 2043 2503
* 59 582
= 2505 17
imp 2506 89
imp 987 2507
imp 2508 89
imp 2509 89
imp 2099 2510
imp 2511 89
imp 2512 89
imp 2075 2513
imp 2514 89
imp 2515 89
imp 2051 2516
imp 2517 89
imp 2518 89
all 2519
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
imp 2049 2530
imp 2531 89
imp 2504 2532
imp 2533 89
= 113 0
imp 2188 2535
+ 582 127
* 59 2537
= 2538 17
imp 2539 89
imp 987 2540
imp 2541 89
imp 2542 89
imp 2158 2543
imp 2544 89
imp 2545 89
imp 2230 2546
imp 2547 89
imp 2548 89
imp 2194 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2193 2563
imp 2564 89
imp 2536 2565
imp 2566 89
imp 2182 2567
imp 2534 2568
imp 2502 2569
+ 623 17
= 2571 575
imp 995 1264
imp 1078 1347
imp 2574 89
imp 2575 89
imp 1041 2576
imp 2577 89
imp 2578 89
imp 1004 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 1002 2593
imp 2594 89
imp 2573 2595
imp 2596 89
= 991 833
imp 2598 89
all 2599
imp 2600 89
imp 2601 191
= 2039 582
imp 2603 89
all 2604
imp 2605 89
+ 890 112
= 2607 918
= 622 2205
imp 2609 89
all 2610
imp 2611 89
+ 2210 127
= 17 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2612 2618
imp 2619 89
imp 2620 89
imp 2202 2621
imp 2622 89
imp 2623 89
imp 243 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1421
imp 2633 89
imp 2634 89
imp 1041 2635
imp 2636 89
imp 2637 89
imp 2608 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2606 2652
imp 2653 89
imp 2602 2654
imp 2655 89
= 2322 833
imp 2657 89
all 2658
imp 2659 89
imp 2660 1452
= 2039 990
imp 2662 89
all 2663
imp 2664 89
= 2607 1314
imp 2632 1496
imp 2667 89
imp 2668 89
imp 2368 2669
imp 2670 89
imp 2671 89
imp 2666 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2665 2686
imp 2687 89
imp 2661 2688
imp 2689 89
imp 2656 2690
imp 2597 2691
imp 2572 2692
all 2693
+ 833 17
= 2695 582
+ 926 1
= 2697 582
imp 2698 89
all 2699
imp 2700 89
imp 2701 1264
+ 582 1
= 2703 750
imp 2704 89
all 2705
imp 2706 89
+ 918 112
= 2708 881
v n16
= 169 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 282
all 2715
all 2716
* 2195 5
s 2718
= 889 2719
imp 2720 89
all 2721
imp 2722 89
* 1 2719
+ 2724 431
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2723 2730
imp 2731 89
imp 2732 89
imp 2717 2733
imp 2734 89
imp 2735 89
imp 243 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
= 622 1016
imp 2745 89
all 2746
imp 2747 89
+ 1021 127
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
imp 2756 89
imp 1012 2757
imp 2758 89
imp 2759 89
imp 243 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 1347
imp 2769 89
imp 2770 89
imp 2744 2771
imp 2772 89
imp 2773 89
imp 2709 2774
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
imp 2785 89
all 2786
imp 2787 89
imp 2707 2788
imp 2789 89
imp 2702 2790
imp 2791 89
= 2697 990
imp 2793 89
all 2794
imp 2795 89
imp 2796 191
= 991 750
imp 2798 89
all 2799
imp 2800 89
+ 1314 112
= 2802 881
= 622 2343
imp 2804 89
all 2805
imp 2806 89
+ 2348 127
= 17 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2807 2813
imp 2814 89
imp 2815 89
imp 2340 2816
imp 2817 89
imp 2818 89
imp 243 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 1421
imp 2828 89
imp 2829 89
imp 2744 2830
imp 2831 89
imp 2832 89
imp 2803 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2801 2847
imp 2848 89
imp 2797 2849
imp 2850 89
s 926
+ 2852 1
= 2853 990
imp 2854 89
all 2855
imp 2856 89
imp 2857 1452
= 991 926
imp 2859 89
all 2860
imp 2861 89
= 2802 1279
s 2710
= 169 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 282
all 2869
all 2870
s 2195
* 2872 5
s 2873
= 889 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 431
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2871 2888
imp 2889 89
imp 2890 89
imp 243 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2827 1496
imp 2900 89
imp 2901 89
imp 2899 2902
imp 2903 89
imp 2904 89
imp 2863 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2862 2919
imp 2920 89
imp 2858 2921
imp 2922 89
imp 2851 2923
imp 2792 2924
imp 2696 2925
all 2926
all 2927
= 1258 750
+ 890 1
= 2930 127
imp 2931 89
all 2932
imp 2933 89
imp 2934 1264
= 128 783
imp 2936 89
all 2937
imp 2938 89
= 1270 1050
v n17
= 169 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 282
all 2946
all 2947
* 2333 5
s 2949
= 889 2950
imp 2951 89
all 2952
imp 2953 89
* 1 2950
+ 2955 431
= 17 2956
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 2954 2961
imp 2962 89
imp 2963 89
imp 2948 2964
imp 2965 89
imp 2966 89
imp 243 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 1350
imp 2976 89
imp 2977 89
imp 2940 2978
imp 2979 89
imp 2980 89
all 2981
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
imp 2939 2992
imp 2993 89
imp 2935 2994
imp 2995 89
= 2930 621
imp 2997 89
all 2998
imp 2999 89
imp 3000 191
= 622 783
imp 3002 89
all 3003
imp 3004 89
= 1381 1050
imp 2975 1424
imp 3007 89
imp 3008 89
imp 3006 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3005 3023
imp 3024 89
imp 3001 3025
imp 3026 89
+ 1853 1
= 3028 621
imp 3029 89
all 3030
imp 3031 89
imp 3032 1452
= 622 890
imp 3034 89
all 3035
imp 3036 89
= 1381 1051
s 2941
= 169 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 282
all 3044
all 3045
s 2333
* 3047 5
s 3048
= 889 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 431
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3046 3063
imp 3064 89
imp 3065 89
imp 243 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 1499
imp 3075 89
imp 3076 89
imp 3038 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3037 3091
imp 3092 89
imp 3033 3093
imp 3094 89
imp 3027 3095
imp 2996 3096
imp 2929 3097
all 3098
all 3099
all 3100
spec 1527 127 2395
spec 3101 112 3102
spec 2928 1 3103
spec 2694 17 3104
spec 2570 5 3105
mp 1840 3106 2395
mp 2002 3107 2395
mp 2500 3108 2395
mp 2475 2395 3109
intro 3110
gen 3111
mp 1842 2442 3112
intro 3113
dne 3114
mp 1963 2395 3115
intro 3116
imp 1451 191
imp 1489 1424
imp 3119 89
imp 3120 89
imp 1454 3121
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
imp 3132 89
all 3133
imp 3134 89
imp 627 3135
imp 3136 89
imp 3118 3137
imp 3138 89
= 1 18
= 13 51
= 1 17
= 725 112
imp 3143 89
all 3144
imp 3145 89
imp 3146 1648
= 113 112
imp 3148 89
all 3149
imp 3150 89
= 1538 575
imp 1587 1715
imp 3153 89
imp 3154 89
imp 917 3155
imp 3156 89
imp 3157 89
imp 3152 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3151 3172
imp 3173 89
imp 3147 3174
imp 3175 89
imp 3146 1264
imp 917 1590
imp 3178 89
imp 3179 89
imp 3152 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3151 3194
imp 3195 89
imp 3177 3196
imp 3197 89
= 622 127
imp 3199 89
all 3200
imp 3201 89
imp 3202 1971
= 128 127
imp 3204 89
all 3205
imp 3206 89
= 1270 582
imp 1563 1981
imp 3209 89
imp 3210 89
imp 3208 3211
imp 3212 89
imp 3213 89
all 3214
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
imp 3207 3225
imp 3226 89
imp 3203 3227
imp 3228 89
imp 3202 191
imp 1341 1421
imp 3231 89
imp 3232 89
imp 1563 3233
imp 3234 89
imp 3235 89
imp 3208 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3207 3250
imp 3251 89
imp 3230 3252
imp 3253 89
= 17 1
imp 3254 3255
imp 3229 3256
imp 1642 3257
= 889 431
imp 3259 89
all 3260
imp 3261 89
imp 3262 1264
= 2045 431
imp 3264 89
all 3265
imp 3266 89
= 2050 750
imp 1306 2102
imp 3269 89
imp 3270 89
imp 3268 3271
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
imp 3267 3285
imp 3286 89
imp 3263 3287
imp 3288 89
imp 3262 191
imp 2099 1421
imp 3291 89
imp 3292 89
imp 1306 3293
imp 3294 89
imp 3295 89
imp 3268 3296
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
imp 3267 3310
imp 3311 89
imp 3290 3312
imp 3313 89
imp 3314 104
imp 3289 3315
imp 1642 3316
all 3317
= 2039 112
imp 3319 89
all 3320
imp 3321 89
imp 3322 1264
= 113 575
imp 3324 89
all 3325
imp 3326 89
= 1538 783
imp 2075 1590
imp 3329 89
imp 3330 89
imp 3328 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3327 3345
imp 3346 89
imp 3323 3347
imp 3348 89
imp 3322 191
imp 2075 1615
imp 3351 89
imp 3352 89
imp 3328 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3327 3367
imp 3368 89
imp 3350 3369
imp 3370 89
imp 3371 104
imp 3349 3372
imp 1642 3373
all 3374
all 3375
spec 1646 17 2395
spec 3376 17 3377
spec 3318 5 3378
spec 3258 51 3379
mp 1642 3380 2395
= 7 127
imp 3382 89
all 3383
imp 3384 89
imp 3385 1971
= 1270 127
imp 1685 1981
imp 3388 89
imp 3389 89
imp 3387 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 695 3404
imp 3405 89
imp 3386 3406
imp 3407 89
subst 3408 112 17 2395 2395
mp 3198 3381 3409
spec 1739 17 2395
mp 3176 3410 3411
refl 5
law 3413
subst 3142 5 51 3412 3414
= 298 51
= 1 5
imp 1445 191
imp 1375 3418
= 2039 17
imp 3420 89
all 3421
imp 3422 89
imp 3423 191
= 25 575
imp 3425 89
all 3426
imp 3427 89
= 879 783
imp 2075 1748
imp 3430 89
imp 3431 89
imp 3429 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3428 3446
imp 3447 89
imp 3424 3448
imp 3449 89
imp 3450 191
imp 3423 3451
all 3452
spec 1773 112 2395
spec 3453 168 3454
spec 3419 1 3455
= 7 621
imp 3457 89
all 3458
imp 3459 89
= 1 127
refl 112
law 3462
subst 3461 112 17 2395 3463
spec 92 168 2395
subst 3460 17 112 3464 3465
mp 1838 3456 3466
mp 1904 3467 2395
refl 1
law 3469
subst 3417 1 0 3468 3470
add0 51
law 3472
subst 3416 0 1 3471 3473
subst 3141 51 5 3415 3474
refl 8
law 3476
subst 3140 8 51 3475 3477
imp 3460 1648
= 1381 127
imp 1417 1715
imp 3481 89
imp 3482 89
imp 1685 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 2417 3500
imp 3501 89
imp 3479 3502
imp 3503 89
= 365 193
refl 168
law 3506
subst 3505 17 112 3464 3507
spec 1739 168 2395
subst 3504 168 365 3508 3509
subst 3139 51 8 3478 3510
mp 1963 2395 3511
intro 3512
mp 2409 3117 3513
intro 3514
dne 3515
mp 1963 2395 3516
intro 3517
= 13 0
imp 1263 191
imp 1306 3233
imp 3521 89
imp 3522 89
imp 1271 3523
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
imp 3534 89
all 3535
imp 3536 89
imp 1269 3537
imp 3538 89
imp 3520 3539
imp 3540 89
imp 3541 191
imp 1263 3542
spec 3453 17 3454
spec 3543 5 3544
mp 1532 3545 2395
mp 1611 3546 2395
subst 3142 5 0 3547 3414
= 2 0
= 113 365
imp 3550 89
all 3551
imp 3552 89
imp 695 2425
imp 1263 3554
= 2039 5
imp 3556 89
all 3557
imp 3558 89
imp 108 3559
imp 3423 3560
all 3561
spec 125 365 2395
spec 3562 17 3563
spec 3555 168 3564
mp 1532 3565 2395
spec 102 17 2395
mp 3553 3566 3567
mp 1838 3456 3568
mp 1904 3569 2395
subst 3417 1 0 3570 3470
add0 0
law 3572
subst 3549 0 1 3571 3573
subst 3519 0 5 3548 3574
subst 3140 8 0 3575 3477
= 1447 5
imp 3577 89
all 3578
imp 3579 89
imp 3580 1775
= 8 623
imp 3582 89
all 3583
imp 3584 89
= 1650 926
imp 1489 1810
imp 3587 89
imp 3588 89
imp 3586 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3585 3603
imp 3604 89
imp 3581 3605
imp 3606 89
imp 3580 3607
spec 1833 365 2395
spec 3608 168 3609
= 1447 6
imp 3611 89
all 3612
imp 3613 89
imp 2425 3614
spec 175 365 2395
spec 3615 17 3616
mp 1532 3617 2395
mp 1909 3610 3618
subst 3139 0 8 3576 3619
mp 1963 2395 3620
intro 3621
mp 2407 3518 3622
intro 3623
dne 3624
intro 3625
intro 3626
intro 3627
gen 3628
gen 3629
gen 3630
gen 3631
mp 1970 2406 3632
intro 3633
refl 0
law 3635
intro 3636
mp 1776 2395 3637
= 169 17
imp 3639 89
all 3640
imp 3641 89
spec 181 5 2395
= 725 5
imp 3644 89
all 3645
imp 3646 89
imp 108 3647
imp 1744 3648
= 622 17
imp 3650 89
all 3651
imp 3652 89
imp 108 2417
imp 3653 3654
all 3655
spec 125 6 2395
spec 3656 1 3657
spec 3649 5 3658
mp 186 3659 2395
mp 204 3660 2395
mp 3642 3643 3661
intro 3662
dne 3663
intro 3664
mp 1828 3638 3665
intro 3666
intro 3667
gen 3668
gen 3669
mp 1834 3634 3670
intro 3671
mp 1745 2395 2395
intro 3673
intro 3674
mp 1768 2395 3675
intro 3676
dne 3677
mp 1744 3678 2395
intro 3679
intro 3680
gen 3681
gen 3682
gen 3683
mp 1774 3672 3684
intro 3685
spec 877 1 2395
imp 3642 1648
= 25 17
imp 3689 89
all 3690
imp 3691 89
= 879 431
imp 953 1715
imp 3694 89
imp 3695 89
imp 1801 3696
imp 3697 89
imp 3698 89
imp 3693 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3692 3713
imp 3714 89
imp 3688 3715
imp 3716 89
* 52 51
= 3718 1
+ 5 0
= 3720 5
+ 17 0
= 3722 17
= 1710 5
imp 3724 3176
imp 1144 3725
imp 1240 3726
imp 1240 3727
imp 3723 3728
+ 112 0
= 3730 112
= 889 962
imp 3732 89
all 3733
imp 3734 89
+ 967 431
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 3743 89
imp 960 3744
imp 3745 89
imp 3746 89
imp 243 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
= 622 962
imp 3756 89
all 3757
imp 3758 89
+ 967 127
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
imp 3767 89
imp 960 3768
imp 3769 89
imp 3770 89
imp 243 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3202 1648
imp 1341 1715
imp 3781 89
imp 3782 89
imp 1563 3783
imp 3784 89
imp 3785 89
imp 3208 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3207 3800
imp 3801 89
imp 3780 3802
imp 3803 89
imp 1711 3804
imp 1144 3805
imp 3779 3806
imp 3755 3807
imp 3731 3808
all 3809
+ 127 0
= 3811 127
imp 3262 1648
imp 2099 1715
imp 3814 89
imp 3815 89
imp 1306 3816
imp 3817 89
imp 3818 89
imp 3268 3819
imp 3820 89
imp 3821 89
all 3822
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
imp 3267 3833
imp 3834 89
imp 3813 3835
imp 3836 89
imp 1711 3837
imp 1144 3838
imp 1709 3839
imp 1685 3840
imp 3812 3841
all 3842
all 3843
= 2039 575
imp 3845 89
all 3846
imp 3847 89
imp 3848 1648
= 998 575
imp 3850 89
all 3851
imp 3852 89
= 1003 783
imp 1078 1715
imp 3855 89
imp 3856 89
imp 2075 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3853 3874
imp 3875 89
imp 3849 3876
imp 3877 89
imp 1711 3878
imp 987 3879
imp 953 3880
imp 1801 3881
imp 3693 3882
all 3883
all 3884
all 3885
= 991 582
imp 3887 89
all 3888
imp 3889 89
imp 3890 996
= 2703 582
imp 3892 89
all 3893
imp 3894 89
= 2708 918
imp 2768 1084
imp 3897 89
imp 3898 89
imp 1041 3899
imp 3900 89
imp 3901 89
imp 3896 3902
imp 3903 89
imp 3904 89
all 3905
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
imp 3895 3916
imp 3917 89
imp 3891 3918
imp 3919 89
imp 989 3920
imp 987 3921
imp 1587 3922
imp 917 3923
imp 3152 3924
all 3925
all 3926
all 3927
all 3928
= 879 582
= 2697 575
imp 3931 89
all 3932
imp 3933 89
imp 3934 996
= 998 750
imp 3936 89
all 3937
imp 3938 89
= 1003 881
imp 2744 1087
imp 3941 89
imp 3942 89
imp 3940 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3939 3957
imp 3958 89
imp 3935 3959
imp 3960 89
imp 989 3961
imp 987 3962
imp 953 3963
imp 1563 3964
imp 3930 3965
all 3966
all 3967
all 3968
all 3969
all 3970
spec 1119 5 2395
spec 3971 5 3972
spec 3929 51 3973
spec 3886 0 3974
spec 3844 1 3975
spec 3810 1 3976
spec 3729 51 3977
add0 5
law 3979
mp 3721 3978 3980
mp 832 3981 2395
mp 832 3982 2395
mp 297 3983 2395
* 5 51
* 3985 51
= 3986 1
spec 53 1 2395
= 3986 52
refl 3718
law 3990
subst 3989 52 1 3988 3991
subst 3987 52 1 3988 3992
mp 3719 3984 3993
mp 3717 2395 3994
intro 3995
gen 3996
mp 876 3687 3997
intro 3998
dne 3999
gen 4000
mp 1740 3686 4001
intro 4002
imp 3541 3255
imp 2002 4004
imp 2043 191
imp 2075 3293
imp 4007 89
imp 4008 89
imp 2051 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 2049 4023
imp 4024 89
imp 4006 4025
imp 4026 89
imp 4027 104
imp 2123 4028
all 4029
imp 2262 191
imp 1041 1615
imp 4032 89
imp 4033 89
imp 2268 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 2267 4048
imp 4049 89
imp 4031 4050
imp 4051 89
imp 4052 104
imp 2289 4053
all 4054
all 4055
spec 1641 112 2395
spec 4056 17 4057
spec 4030 5 4058
spec 4005 1 4059
intro 4060
gen 4061
gen 4062
gen 4063
gen 4064
mp 1647 4003 4065
intro 4066
= 725 928
imp 4068 89
all 4069
imp 4070 89
+ 933 112
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 925 4080
imp 4081 89
imp 4082 89
imp 243 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
spec 877 127 2395
imp 2188 2443
imp 2158 2451
imp 4096 89
imp 4097 89
imp 2230 4098
imp 4099 89
imp 4100 89
imp 2194 4101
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
imp 4114 89
imp 2193 4115
imp 4116 89
imp 4095 4117
imp 4118 89
+ 112 17
= 4120 0
imp 2660 4121
+ 582 575
* 59 4123
= 4124 17
imp 4125 89
imp 987 4126
imp 4127 89
imp 4128 89
imp 2632 4129
imp 4130 89
imp 4131 89
imp 2368 4132
imp 4133 89
imp 4134 89
imp 2666 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 2665 4149
imp 4150 89
imp 4122 4151
imp 4152 89
= 1650 0
imp 2857 4154
+ 750 582
* 59 4156
= 4157 17
imp 4158 89
imp 987 4159
imp 4160 89
imp 4161 89
imp 2827 4162
imp 4163 89
imp 4164 89
imp 2899 4165
imp 4166 89
imp 4167 89
imp 2863 4168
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
imp 2862 4182
imp 4183 89
imp 4155 4184
imp 4185 89
* 623 1
* 961 4187
* 4188 1650
* 990 17
= 4189 4190
= 169 1314
imp 4192 89
all 4193
imp 4194 89
imp 4195 282
all 4196
all 4197
* 926 112
s 4199
+ 4200 1
* 2852 5
s 4202
= 4201 4203
imp 4204 89
all 4205
imp 4206 89
* 1 4203
+ 4208 4199
= 17 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4207 4214
imp 4215 89
imp 4216 89
imp 4198 4217
imp 4218 89
imp 4219 89
imp 243 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
* 890 127
s 4229
+ 4230 1
= 4231 1855
imp 4232 89
all 4233
imp 4234 89
+ 1860 4229
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 1852 4244
imp 4245 89
imp 4246 89
imp 243 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
* 1314 431
s 4256
+ 4257 1
= 4258 1392
imp 4259 89
all 4260
imp 4261 89
+ 1397 4256
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4262 4268
imp 4269 89
imp 4270 89
imp 1389 4271
imp 4272 89
imp 4273 89
imp 243 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
+ 833 623
= 4283 990
+ 990 833
= 4285 926
* 1279 575
s 4287
+ 4288 1
= 4289 1464
imp 4290 89
all 4291
imp 4292 89
+ 1469 4287
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 4301 89
imp 1461 4302
imp 4303 89
imp 4304 89
imp 243 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
= 725 1855
imp 4314 89
all 4315
imp 4316 89
+ 1860 112
= 17 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 4325 89
imp 1852 4326
imp 4327 89
imp 4328 89
imp 243 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
* 4190 1
* 4338 1490
= 4339 4199
= 3028 926
imp 4341 89
all 4342
imp 4343 89
= 1490 0
imp 4344 4345
= 2697 890
imp 4347 89
all 4348
imp 4349 89
+ 1279 112
= 4351 1051
= 622 2874
imp 4353 89
all 4354
imp 4355 89
+ 2879 127
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4356 4362
imp 4363 89
imp 4364 89
imp 2871 4365
imp 4366 89
imp 4367 89
imp 243 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 783 750
* 59 4377
= 4378 17
imp 4379 89
imp 987 4380
imp 4381 89
imp 4382 89
imp 4376 4383
imp 4384 89
imp 4385 89
imp 3074 4386
imp 4387 89
imp 4388 89
imp 4352 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4350 4403
imp 4404 89
imp 4346 4405
imp 4406 89
imp 4340 4407
imp 4337 4408
imp 4282 4409
imp 4313 4410
imp 4286 4411
+ 926 990
= 4413 890
* 1051 582
s 4415
+ 4416 1
= 4417 2205
imp 4418 89
all 4419
imp 4420 89
+ 2210 4415
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
imp 2202 4430
imp 4431 89
imp 4432 89
imp 243 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
= 725 1392
imp 4442 89
all 4443
imp 4444 89
+ 1397 112
= 17 4446
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 1389 4454
imp 4455 89
imp 4456 89
imp 243 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
= 2446 4229
+ 1390 1
= 4467 890
imp 4468 89
all 4469
imp 4470 89
= 2445 0
imp 4471 4472
= 2930 1314
imp 4474 89
all 4475
imp 4476 89
+ 1051 112
= 4478 1014
v n18
s 4480
= 169 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 282
all 4486
all 4487
s 2864
* 4489 5
s 4490
= 889 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 431
= 17 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
imp 4504 89
imp 4488 4505
imp 4506 89
imp 4507 89
imp 243 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
= 622 3049
imp 4517 89
all 4518
imp 4519 89
+ 3054 127
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 89
imp 3046 4529
imp 4530 89
imp 4531 89
imp 243 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
+ 918 783
* 59 4541
= 4542 17
imp 4543 89
imp 987 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4516 4550
imp 4551 89
imp 4552 89
imp 4479 4553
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
imp 4566 89
imp 4477 4567
imp 4568 89
imp 4473 4569
imp 4570 89
imp 4466 4571
imp 4465 4572
imp 2158 4573
imp 4441 4574
imp 4414 4575
all 4576
+ 890 926
= 4578 1314
= 725 1464
imp 4580 89
all 4581
imp 4582 89
+ 1469 112
= 17 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 4583 4589
imp 4590 89
imp 4591 89
imp 1461 4592
imp 4593 89
imp 4594 89
imp 243 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
+ 1462 1
= 4604 1314
imp 4605 89
all 4606
imp 4607 89
= 4123 0
imp 4608 4609
+ 1314 1
= 4611 1279
imp 4612 89
all 4613
imp 4614 89
+ 1014 112
= 4616 2195
v n19
s 4618
= 169 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 282
all 4624
all 4625
s 3039
* 4627 5
s 4628
= 889 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 431
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
imp 4642 89
imp 4626 4643
imp 4644 89
imp 4645 89
imp 243 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
= 622 4491
imp 4655 89
all 4656
imp 4657 89
+ 4496 127
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 89
imp 4488 4667
imp 4668 89
imp 4669 89
imp 243 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
+ 881 918
* 59 4679
= 4680 17
imp 4681 89
imp 987 4682
imp 4683 89
imp 4684 89
imp 4678 4685
imp 4686 89
imp 4687 89
imp 4654 4688
imp 4689 89
imp 4690 89
imp 4617 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4615 4705
imp 4706 89
imp 4610 4707
imp 4708 89
imp 4125 4709
imp 4603 4710
imp 2632 4711
imp 2368 4712
imp 4579 4713
all 4714
all 4715
+ 2203 1
= 4717 1279
imp 4718 89
all 4719
imp 4720 89
= 4156 0
imp 4721 4722
+ 1279 1
= 4724 1051
imp 4725 89
all 4726
imp 4727 89
+ 2195 112
= 4729 2333
v n20
s 4731
= 169 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 282
all 4737
all 4738
s 4481
* 4740 5
s 4741
= 889 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 431
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
imp 4755 89
imp 4739 4756
imp 4757 89
imp 4758 89
imp 243 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
= 622 4629
imp 4768 89
all 4769
imp 4770 89
+ 4634 127
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 4626 4780
imp 4781 89
imp 4782 89
imp 243 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
+ 1050 881
* 59 4792
= 4793 17
imp 4794 89
imp 987 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
imp 4800 89
imp 4767 4801
imp 4802 89
imp 4803 89
imp 4730 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4728 4818
imp 4819 89
imp 4723 4820
imp 4821 89
imp 4158 4822
imp 987 4823
imp 2827 4824
imp 2899 4825
imp 2863 4826
all 4827
all 4828
all 4829
+ 2341 1
= 4831 1051
imp 4832 89
all 4833
imp 4834 89
imp 4835 996
+ 1051 1
= 4837 1014
imp 4838 89
all 4839
imp 4840 89
+ 2333 112
= 4842 2864
v n21
s 4844
= 169 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 282
all 4850
all 4851
s 4619
* 4853 5
s 4854
= 889 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 431
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
imp 4868 89
imp 4852 4869
imp 4870 89
imp 4871 89
imp 243 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
= 622 4742
imp 4881 89
all 4882
imp 4883 89
+ 4747 127
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4884 4890
imp 4891 89
imp 4892 89
imp 4739 4893
imp 4894 89
imp 4895 89
imp 243 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 1084
imp 4905 89
imp 4906 89
imp 4880 4907
imp 4908 89
imp 4909 89
imp 4843 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4841 4924
imp 4925 89
imp 4836 4926
imp 4927 89
imp 989 4928
imp 987 4929
imp 4376 4930
imp 3074 4931
imp 4352 4932
all 4933
all 4934
all 4935
all 4936
= 879 1014
+ 2872 1
= 4939 575
imp 4940 89
all 4941
imp 4942 89
imp 4943 996
= 998 2195
imp 4945 89
all 4946
imp 4947 89
= 1003 3039
v n22
s 4950
= 169 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 282
all 4956
all 4957
s 4732
* 4959 5
s 4960
= 889 4961
imp 4962 89
all 4963
imp 4964 89
* 1 4961
+ 4966 431
= 17 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4965 4972
imp 4973 89
imp 4974 89
imp 4958 4975
imp 4976 89
imp 4977 89
imp 243 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 1087
imp 4987 89
imp 4988 89
imp 4949 4989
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
imp 5000 89
all 5001
imp 5002 89
imp 4948 5003
imp 5004 89
imp 4944 5005
imp 5006 89
imp 989 5007
imp 987 5008
imp 953 5009
imp 4516 5010
imp 4938 5011
all 5012
all 5013
all 5014
all 5015
all 5016
spec 1119 990 2395
spec 5017 833 5018
spec 4937 1650 5019
spec 4830 623 5020
spec 4716 4190 5021
spec 4577 961 5022
spec 4412 4187 5023
= 4285 1
+ 833 431
s 5026
+ 990 575
s 5028
= 5029 193
refl 5027
law 5031
subst 5030 5026 582 2395 5032
+ 431 575
+ 51 5034
+ 51 5035
= 1 5029
= 5029 1
+ 5035 51
+ 575 582
+ 51 5040
+ 5041 51
= 5042 1
+ 5034 51
+ 51 5044
+ 5040 51
+ 51 5046
= 5047 298
= 5046 1
+ 51 575
+ 431 5050
+ 575 298
+ 51 998
= 5052 5053
+ 582 8
+ 5 2703
= 5055 5056
all 5057
spec 34 431 2395
spec 5058 51 5059
spec 5054 575 5060
+ 575 51
+ 431 5062
+ 582 51
+ 575 5064
= 5065 998
+ 1 582
= 2703 5067
spec 15 575 2395
spec 5068 51 5069
refl 5063
law 5071
subst 5066 5062 5050 5070 5072
+ 5040 1
+ 575 2703
= 5074 5075
+ 582 5
+ 5077 1
= 5078 5055
all 5079
spec 23 431 2395
spec 5080 575 5081
spec 5076 51 5082
subst 5049 5063 5051 5073 5083
subst 5049 5051 5035 5061 5084
refl 5045
law 5086
subst 5048 5044 5035 5085 5087
+ 5041 1
+ 51 5074
= 5089 5090
+ 51 5
+ 5092 1
+ 51 8
= 5093 5094
all 5095
spec 23 51 2395
spec 5096 5034 5097
spec 5091 51 5098
subst 5043 5045 5036 5088 5099
s 5035
= 1 5042
+ 5035 0
s 5103
+ 5041 0
s 5105
= 5106 193
add0 5035
law 5108
refl 5104
law 5110
subst 5107 5103 5035 5109 5111
addS 5035 0
law 5113
subst 5043 5104 5101 5112 5114
refl 5039
law 5116
subst 5102 5039 5101 5115 5117
= 5028 1
+ 5050 431
+ 51 582
+ 5121 575
= 5122 1
+ 51 2445
+ 51 4123
= 5125 298
spec 5068 431 5069
refl 5124
law 5128
subst 5126 2445 5034 5127 5129
+ 5121 1
+ 51 2703
= 5131 5132
spec 5096 575 5097
spec 5133 431 5134
subst 5123 5124 5035 5130 5135
+ 1 575
= 5028 5137
= 990 1
= 1 5064
= 5064 1
+ 575 0
s 5142
+ 582 0
s 5144
= 5145 193
add0 575
law 5147
refl 5143
law 5149
subst 5146 5142 575 5148 5150
addS 575 0
law 5152
subst 5141 5143 833 5151 5153
refl 5062
law 5155
subst 5140 5062 833 5154 5156
subst 5139 5062 5050 5070 5157
refl 5026
law 5159
subst 5138 833 5050 5158 5160
subst 5119 5120 5035 5136 5161
subst 5030 5026 5035 5162 5032
subst 5038 5101 5039 5118 5163
subst 5038 5039 5036 5100 5164
subst 5037 5027 5036 5165 5032
+ 51 431
+ 5050 5167
+ 5121 5050
= 5169 1
+ 575 5167
+ 51 5171
+ 582 5050
+ 51 5173
= 5174 298
= 5173 1
+ 582 298
= 5177 5132
+ 750 8
+ 750 1
+ 5 5180
= 5179 5181
all 5182
spec 34 575 2395
spec 5183 51 5184
spec 5178 431 5185
subst 5176 5124 5035 5130 5186
refl 5172
law 5188
subst 5175 5171 5035 5187 5189
spec 5133 5167 5134
subst 5170 5172 5036 5190 5191
+ 5050 623
+ 5121 833
= 5194 5131
= 833 1
+ 431 51
= 998 5137
spec 15 431 2395
spec 5198 51 5199
= 1 5062
= 5062 1
+ 431 0
s 5203
= 5143 193
add0 431
law 5206
refl 5204
law 5208
subst 5205 5203 431 5207 5209
addS 431 0
law 5211
subst 5202 5204 623 5210 5212
refl 5197
law 5214
subst 5201 5197 623 5213 5215
subst 5196 5197 5167 5200 5216
refl 5193
law 5218
subst 5195 623 5167 5217 5219
+ 1 833
= 4285 5221
refl 4283
law 5223
subst 5222 833 5050 5158 5224
subst 5025 5193 5168 5220 5225
subst 5025 5168 5036 5192 5226
subst 5025 5036 5027 5166 5227
subst 5025 5027 990 5033 5228
mp 4284 5024 5229
= 725 1281
imp 5231 89
all 5232
imp 5233 89
+ 1286 112
= 17 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
imp 1278 5243
imp 5244 89
imp 5245 89
imp 243 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
* 1279 112
s 5255
+ 5256 1
= 5257 1464
imp 5258 89
all 5259
imp 5260 89
+ 1469 5255
= 17 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5261 5267
imp 5268 89
imp 5269 89
imp 1461 5270
imp 5271 89
imp 5272 89
imp 243 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5254 5281
spec 873 582 2395
spec 5282 17 5283
mp 1563 5284 2395
mp 4282 5230 5285
= 725 1316
imp 5287 89
all 5288
imp 5289 89
+ 1321 112
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5298 89
imp 1313 5299
imp 5300 89
imp 5301 89
imp 243 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
* 1314 112
s 5311
+ 5312 1
= 5313 1392
imp 5314 89
all 5315
imp 5316 89
+ 1397 5311
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 89
imp 1389 5326
imp 5327 89
imp 5328 89
imp 243 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5310 5337
spec 873 575 2395
spec 5338 5 5339
mp 1587 5340 2395
mp 4255 5286 5341
= 725 892
imp 5343 89
all 5344
imp 5345 89
+ 897 112
= 17 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 5346 5352
imp 5353 89
imp 5354 89
imp 888 5355
imp 5356 89
imp 5357 89
imp 243 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
* 890 112
s 5367
+ 5368 1
= 5369 1855
imp 5370 89
all 5371
imp 5372 89
+ 1860 5367
= 17 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5373 5379
imp 5380 89
imp 5381 89
imp 1852 5382
imp 5383 89
imp 5384 89
imp 243 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5366 5393
spec 873 431 2395
spec 5394 1 5395
mp 4091 5396 2395
mp 4228 5342 5397
* 4190 961
* 5399 1490
= 5400 1
* 5 4187
* 5402 127
* 833 5403
* 961 1
* 5405 112
* 623 5406
+ 5404 5407
* 17 961
* 5409 431
* 990 5410
* 4190 5
* 5412 127
* 833 5413
+ 5411 5414
= 5415 1
* 833 17
* 623 17
+ 5417 5418
* 990 112
* 833 112
+ 5420 5421
* 193 112
= 5422 5423
= 1 750
= 1 5028
subst 5426 5026 582 2395 5160
refl 582
law 5428
subst 5425 582 5026 5427 5429
= 5422 1
* 17 431
* 17 575
+ 5432 5433
+ 17 5434
+ 17 5435
* 5027 17
* 5029 112
= 1 5438
= 5438 1
* 5036 17
+ 51 5041
* 5442 112
= 5443 1
* 51 17
* 5035 17
+ 5445 5446
* 51 112
* 5041 112
+ 5448 5449
= 5450 1
+ 17 5446
+ 112 5449
= 5453 113
= 5449 1
* 5034 17
+ 5445 5456
* 5040 112
+ 5448 5458
= 5459 1
+ 17 5456
+ 112 5458
= 5462 113
= 5458 1
* 431 17
* 575 17
+ 5465 5466
* 575 112
* 582 112
+ 5468 5469
= 5470 1
+ 5432 5466
* 112 575
+ 5473 5469
+ 5473 1
= 5474 5475
* 582 1
* 1 582
= 5477 5478
spec 66 575 2395
spec 5479 17 5480
refl 5472
law 5482
subst 5476 5466 5433 5481 5483
+ 1 5469
= 5470 5485
* 575 1
* 1 575
= 5487 5488
spec 66 431 2395
spec 5489 17 5490
refl 5467
law 5492
subst 5486 5465 5432 5491 5493
subst 5471 5472 5434 5484 5494
* 5040 1
+ 5487 5477
= 5496 5497
* 5077 1
+ 5477 59
= 5499 5500
all 5501
spec 80 431 2395
spec 5502 575 5503
spec 5498 17 5504
subst 5464 5467 5434 5495 5505
refl 5461
law 5507
subst 5463 5456 5434 5506 5508
+ 1 5458
= 5459 5510
spec 56 17 2395
refl 5457
law 5513
subst 5511 5445 17 5512 5514
subst 5460 5461 5435 5509 5515
* 5041 1
+ 55 5496
= 5517 5518
* 5092 1
+ 55 59
= 5520 5521
all 5522
spec 80 51 2395
spec 5523 5034 5524
spec 5519 17 5525
subst 5455 5457 5435 5516 5526
refl 5452
law 5528
subst 5454 5446 5435 5527 5529
+ 1 5449
= 5450 5531
refl 5447
law 5533
subst 5532 5445 17 5512 5534
subst 5451 5452 5436 5530 5535
* 5442 1
+ 55 5517
= 5537 5538
spec 5523 5035 5524
spec 5539 17 5540
subst 5444 5447 5436 5536 5541
* 1 112
= 5438 5543
refl 5437
law 5545
subst 5544 5027 5036 5165 5546
subst 5440 5441 5436 5542 5547
subst 5439 5437 5436 5548 5546
+ 17 5433
+ 17 5432
+ 5550 5551
* 112 582
+ 112 5553
+ 112 5473
+ 5554 5555
= 5556 1
+ 5433 5551
+ 17 5558
+ 5553 5555
+ 112 5560
= 5561 113
= 5560 1
+ 5433 5432
+ 17 5564
+ 5553 5473
+ 112 5566
= 5567 113
+ 5553 1
+ 1 5553
= 5569 5570
spec 15 5433 2395
spec 5571 5432 5572
refl 5565
law 5574
subst 5568 5564 5434 5573 5575
+ 5553 113
+ 112 5569
= 5577 5578
* 127 750
+ 5580 8
+ 5580 1
+ 5 5582
= 5581 5583
all 5584
spec 34 5433 2395
spec 5585 17 5586
spec 5579 5432 5587
subst 5563 5565 5435 5576 5588
refl 5559
law 5590
subst 5562 5558 5435 5589 5591
+ 5554 1
= 5593 5578
+ 127 5
+ 5595 1
+ 127 8
= 5596 5597
all 5598
spec 23 17 2395
spec 5599 5433 5600
spec 5594 5551 5601
subst 5557 5559 5436 5592 5602
+ 5550 5418
+ 5554 5421
= 5605 5593
= 5421 1
* 5167 17
* 5050 112
= 5609 1
+ 5445 5465
+ 5448 5468
= 5612 1
+ 17 5465
+ 112 5468
= 5615 113
refl 5614
law 5617
subst 5616 5465 5432 5491 5618
+ 1 5468
= 5612 5620
refl 5611
law 5622
subst 5621 5445 17 5512 5623
subst 5613 5614 5551 5619 5624
* 5050 1
+ 55 5487
= 5626 5627
spec 5523 431 5524
spec 5628 17 5629
subst 5610 5611 5551 5625 5630
= 5421 5543
refl 5418
law 5633
subst 5632 623 5167 5217 5634
subst 5607 5608 5551 5631 5635
refl 5604
law 5637
subst 5606 5418 5551 5636 5638
+ 1 5421
= 5422 5640
= 5420 1
* 5050 17
* 5121 112
= 5644 1
+ 5445 5466
+ 5448 5469
= 5647 1
+ 17 5466
+ 112 5469
= 5650 113
refl 5649
law 5652
subst 5651 5466 5433 5481 5653
= 5647 5485
refl 5646
law 5656
subst 5655 5445 17 5512 5657
subst 5648 5649 5550 5654 5658
* 5121 1
+ 55 5477
= 5660 5661
spec 5523 575 5524
spec 5662 17 5663
subst 5645 5646 5550 5659 5664
= 5420 5543
refl 5417
law 5667
subst 5666 833 5050 5158 5668
subst 5642 5643 5550 5665 5669
refl 5419
law 5671
subst 5641 5417 5550 5670 5672
subst 5431 5604 5552 5639 5673
subst 5431 5552 5436 5603 5674
subst 5431 5436 5437 5549 5675
subst 5424 5026 582 5430 5676
* 990 1
+ 5678 5414
= 5679 5422
= 1 5410
+ 575 623
= 5682 582
imp 2701 996
imp 2744 3899
imp 5685 89
imp 5686 89
imp 2709 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 2707 5701
imp 5702 89
imp 5684 5703
imp 5704 89
= 2930 750
imp 5706 89
all 5707
imp 5708 89
= 431 0
imp 5709 5710
= 5180 783
imp 5712 89
all 5713
imp 5714 89
+ 881 112
= 5716 1050
= 622 2719
imp 5718 89
all 5719
imp 5720 89
+ 2724 127
= 17 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
imp 5729 89
imp 2717 5730
imp 5731 89
imp 5732 89
imp 243 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
* 59 783
= 5742 17
imp 5743 89
imp 987 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 89
imp 2975 5750
imp 5751 89
imp 5752 89
imp 5717 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5715 5767
imp 5768 89
imp 5711 5769
imp 5770 89
+ 582 833
= 5772 750
= 2039 1281
imp 5774 89
all 5775
imp 5776 89
+ 1286 575
= 17 5778
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
imp 5777 5783
imp 5784 89
imp 5785 89
imp 1278 5786
imp 5787 89
imp 5788 89
imp 243 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
* 70 431
= 5798 112
imp 4337 5799
imp 1563 5800
imp 5797 5801
imp 5773 5802
imp 5771 5803
= 4611 783
imp 5805 89
all 5806
imp 5807 89
= 575 0
imp 5808 5809
+ 783 1
= 5811 918
imp 5812 89
all 5813
imp 5814 89
+ 1050 112
= 5816 1013
= 169 4480
imp 5818 89
all 5819
imp 5820 89
imp 5821 282
all 5822
all 5823
* 2864 5
s 5825
= 889 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 431
= 17 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5839 89
imp 5824 5840
imp 5841 89
imp 5842 89
imp 243 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
= 622 2950
imp 5852 89
all 5853
imp 5854 89
+ 2955 127
= 17 5856
imp 5857 89
all 5858
imp 5859 89
imp 5860 89
imp 5855 5861
imp 5862 89
imp 5863 89
imp 2948 5864
imp 5865 89
imp 5866 89
imp 243 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
* 59 918
= 5876 17
imp 5877 89
imp 987 5878
imp 5879 89
imp 5880 89
imp 5875 5881
imp 5882 89
imp 5883 89
imp 5851 5884
imp 5885 89
imp 5886 89
imp 5817 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5815 5901
imp 5902 89
imp 5810 5903
imp 5904 89
+ 750 990
= 5906 783
= 991 1053
imp 5908 89
all 5909
imp 5910 89
+ 1058 582
= 17 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5911 5917
imp 5918 89
imp 5919 89
imp 1049 5920
imp 5921 89
imp 5922 89
imp 243 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
= 1973 127
imp 4465 5932
imp 2099 5933
imp 5931 5934
imp 5907 5935
imp 5905 5936
all 5937
= 4724 918
imp 5939 89
all 5940
imp 5941 89
= 582 0
imp 5942 5943
+ 918 1
= 5945 881
imp 5946 89
all 5947
imp 5948 89
+ 1013 112
= 5950 1042
= 169 4618
imp 5952 89
all 5953
imp 5954 89
imp 5955 282
all 5956
all 5957
* 3039 5
s 5959
= 889 5960
imp 5961 89
all 5962
imp 5963 89
* 1 5960
+ 5965 431
= 17 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5964 5971
imp 5972 89
imp 5973 89
imp 5958 5974
imp 5975 89
imp 5976 89
imp 243 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
= 622 5826
imp 5986 89
all 5987
imp 5988 89
+ 5831 127
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5989 5995
imp 5996 89
imp 5997 89
imp 5824 5998
imp 5999 89
imp 6000 89
imp 243 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
* 59 881
= 6010 17
imp 6011 89
imp 987 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 5985 6018
imp 6019 89
imp 6020 89
imp 5951 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 5949 6035
imp 6036 89
imp 5944 6037
imp 6038 89
+ 783 926
= 6040 918
imp 4603 2506
imp 1078 6042
imp 1041 6043
imp 6041 6044
imp 6039 6045
all 6046
all 6047
= 4837 881
imp 6049 89
all 6050
imp 6051 89
= 750 0
imp 6052 6053
+ 881 1
= 6055 1050
imp 6056 89
all 6057
imp 6058 89
+ 1042 112
= 6060 1005
= 169 4731
imp 6062 89
all 6063
imp 6064 89
imp 6065 282
all 6066
all 6067
* 4481 5
s 6069
= 889 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 431
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 89
imp 6068 6084
imp 6085 89
imp 6086 89
imp 243 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
= 622 5960
imp 6096 89
all 6097
imp 6098 89
+ 5965 127
= 17 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 89
imp 5958 6108
imp 6109 89
imp 6110 89
imp 243 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
* 59 1050
= 6120 17
imp 6121 89
imp 987 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
imp 6095 6128
imp 6129 89
imp 6130 89
imp 6061 6131
imp 6132 89
imp 6133 89
all 6134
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
imp 6059 6145
imp 6146 89
imp 6054 6147
imp 6148 89
imp 987 1080
imp 2768 6150
imp 2744 6151
imp 2709 6152
imp 6149 6153
all 6154
all 6155
all 6156
+ 1014 1
= 6158 1050
imp 6159 89
all 6160
imp 6161 89
imp 6162 996
+ 1050 1
= 6164 1013
imp 6165 89
all 6166
imp 6167 89
+ 1005 112
= 6169 2710
= 169 4844
imp 6171 89
all 6172
imp 6173 89
imp 6174 282
all 6175
all 6176
* 4619 5
s 6178
= 889 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 431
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
imp 243 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
= 622 6070
imp 6205 89
all 6206
imp 6207 89
+ 6075 127
= 17 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 6216 89
imp 6068 6217
imp 6218 89
imp 6219 89
imp 243 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 1084
imp 6229 89
imp 6230 89
imp 6204 6231
imp 6232 89
imp 6233 89
imp 6170 6234
imp 6235 89
imp 6236 89
all 6237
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
imp 6168 6248
imp 6249 89
imp 6163 6250
imp 6251 89
imp 5741 1246
imp 2975 6253
imp 5717 6254
imp 6252 6255
all 6256
all 6257
all 6258
all 6259
+ 2195 1
= 6261 575
imp 6262 89
all 6263
imp 6264 89
imp 6265 996
= 998 1042
imp 6267 89
all 6268
imp 6269 89
= 1003 2941
= 169 4950
imp 6272 89
all 6273
imp 6274 89
imp 6275 282
all 6276
all 6277
* 4732 5
s 6279
= 889 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 431
= 17 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
imp 6293 89
imp 6278 6294
imp 6295 89
imp 6296 89
imp 243 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 1087
imp 6306 89
imp 6307 89
imp 6271 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6270 6322
imp 6323 89
imp 6266 6324
imp 6325 89
= 879 1013
imp 5851 1247
imp 6327 6328
imp 6326 6329
all 6330
all 6331
all 6332
all 6333
all 6334
spec 1256 582 2395
spec 6335 575 6336
spec 6260 127 6337
spec 6157 623 6338
spec 6048 17 6339
spec 5938 5 6340
spec 5804 4187 6341
mp 5705 6342 2395
= 5772 1
subst 5426 5026 5035 5162 5160
= 5772 2703
refl 5682
law 6347
subst 6346 623 5167 5217 6348
subst 6344 5171 5035 5187 6349
subst 6344 5035 5026 6345 6350
subst 6344 5026 582 2395 6351
mp 5683 6343 6352
mp 1563 6353 2395
mp 1587 6354 2395
mp 4228 6355 5397
refl 5403
law 6357
subst 5681 5403 17 6356 6358
* 833 1
+ 5420 6360
= 6361 5422
= 1 5413
= 5026 582
imp 2796 2503
imp 2827 2510
imp 6366 89
imp 6367 89
imp 2744 6368
imp 6369 89
imp 6370 89
imp 2803 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 2801 6385
imp 6386 89
imp 6365 6387
imp 6388 89
= 2930 926
imp 6390 89
all 6391
imp 6392 89
imp 6393 996
= 2697 783
imp 6395 89
all 6396
imp 6397 89
= 4351 1050
imp 4376 1084
imp 6400 89
imp 6401 89
imp 2975 6402
imp 6403 89
imp 6404 89
imp 6399 6405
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
imp 6416 89
all 6417
imp 6418 89
imp 6398 6419
imp 6420 89
imp 6394 6421
imp 6422 89
= 5028 750
* 4338 127
= 6425 112
imp 5366 6426
imp 4282 6427
imp 5797 6428
imp 6424 6429
imp 6423 6430
= 4611 890
imp 6432 89
all 6433
imp 6434 89
imp 6435 5710
= 2930 918
imp 6437 89
all 6438
imp 6439 89
= 4478 1013
imp 4540 5747
imp 6442 89
imp 6443 89
imp 5851 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6440 6461
imp 6462 89
imp 6436 6463
imp 6464 89
+ 926 582
= 6466 783
= 1342 127
imp 5310 6468
imp 2158 6469
imp 5931 6470
imp 6467 6471
imp 6465 6472
all 6473
= 4724 1314
imp 6475 89
all 6476
imp 6477 89
imp 6478 5809
= 4611 881
imp 6480 89
all 6481
imp 6482 89
= 4616 1042
imp 4678 5881
imp 6485 89
imp 6486 89
imp 5985 6487
imp 6488 89
imp 6489 89
imp 6484 6490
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
imp 6483 6504
imp 6505 89
imp 6479 6506
imp 6507 89
+ 890 750
= 6509 918
imp 5254 1974
imp 2632 6511
imp 1041 6512
imp 6510 6513
imp 6508 6514
all 6515
all 6516
= 4837 1279
imp 6518 89
all 6519
imp 6520 89
imp 6521 5943
= 4724 1050
imp 6523 89
all 6524
imp 6525 89
= 4729 1005
imp 4791 6015
imp 6528 89
imp 6529 89
imp 6095 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6526 6547
imp 6548 89
imp 6522 6549
imp 6550 89
imp 987 2506
imp 2827 6552
imp 2744 6553
imp 2803 6554
imp 6551 6555
all 6556
all 6557
all 6558
= 6158 1051
imp 6560 89
all 6561
imp 6562 89
imp 6563 996
= 4837 1013
imp 6565 89
all 6566
imp 6567 89
= 4842 2710
imp 6204 4907
imp 6570 89
imp 6571 89
imp 6569 6572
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
imp 6568 6586
imp 6587 89
imp 6564 6588
imp 6589 89
imp 4376 1246
imp 2975 6591
imp 6399 6592
imp 6590 6593
all 6594
all 6595
all 6596
all 6597
spec 6335 833 6336
spec 6598 112 6599
spec 6559 431 6600
spec 6517 17 6601
spec 6474 961 6602
spec 6431 1 6603
mp 6389 6604 2395
mp 6364 6605 2395
mp 1563 6606 2395
mp 4255 6607 5341
mp 4091 6608 2395
refl 5406
law 6610
subst 6363 5406 17 6609 6611
subst 6362 17 5406 6612 5672
subst 5680 17 5403 6359 6613
subst 5416 5419 4190 5677 6614
* 5 112
* 1 6616
* 112 431
* 5 6618
* 1 6619
* 431 575
* 112 6621
* 5 6622
* 1 6623
* 5 5473
* 1 6625
* 5 127
* 1 6627
* 127 431
* 5 6629
* 1 6630
* 127 6621
* 5 6632
* 1 6633
* 127 575
* 5 6635
* 1 6636
+ 6634 6637
+ 6631 6638
+ 6628 6639
+ 6626 6640
+ 6624 6641
+ 6620 6642
+ 6617 6643
= 1 5415
+ 6624 6626
+ 6620 6646
+ 6617 6647
+ 6640 6648
* 5 5432
* 17 6621
* 5 6651
* 575 582
* 431 6653
* 17 6654
* 5 6655
* 431 582
* 17 6657
* 5 6658
+ 6656 6659
+ 6652 6660
+ 6650 6661
* 17 127
* 5 6663
* 17 6635
* 5 6665
* 127 6653
* 17 6667
* 5 6668
* 127 582
* 17 6670
* 5 6671
+ 6669 6672
+ 6666 6673
+ 6664 6674
+ 6662 6675
= 6676 1
+ 6626 6639
+ 6624 6678
+ 6620 6679
+ 6617 6680
+ 6628 6681
+ 6672 6661
+ 6669 6683
+ 6666 6684
+ 6664 6685
+ 6650 6686
= 6687 1
+ 6628 6680
+ 6617 6689
+ 6650 6685
+ 6664 6691
+ 6664 1
= 6692 6693
= 6691 1
+ 6628 6679
+ 6620 6696
+ 6650 6684
+ 6666 6698
+ 6666 1
= 6699 6700
= 6698 1
+ 6628 6678
+ 6624 6703
+ 6650 6683
+ 6669 6705
+ 6669 1
= 6706 6707
+ 6672 1
+ 6650 6709
+ 6650 1
+ 6672 6711
= 6710 6712
* 17 5473
+ 6714 8
+ 6714 1
+ 5 6716
= 6715 6717
all 6718
spec 34 6628 2395
spec 6719 6626 6720
spec 6713 6639 6721
refl 6704
law 6723
subst 6708 6703 6641 6722 6724
+ 6650 6707
+ 6669 6711
= 6726 6727
spec 6719 6624 6720
spec 6728 6678 6729
subst 6702 6704 6642 6725 6730
refl 6697
law 6732
subst 6701 6696 6642 6731 6733
+ 6650 6700
+ 6666 6711
= 6735 6736
spec 6719 6620 6720
spec 6737 6679 6738
subst 6695 6697 6643 6734 6739
refl 6690
law 6741
subst 6694 6689 6643 6740 6742
+ 6650 6693
+ 6664 6711
= 6744 6745
spec 6719 6617 6720
spec 6746 6680 6747
subst 6688 6690 6644 6743 6748
+ 6639 6648
+ 6628 6750
+ 6661 6675
+ 6650 6752
= 6753 6711
= 6752 1
+ 6626 6638
+ 6624 6756
+ 6620 6757
+ 6617 6758
+ 6631 6759
+ 6672 6660
+ 6669 6761
+ 6666 6762
+ 6664 6763
+ 6652 6764
= 6765 1
+ 6631 6758
+ 6617 6767
+ 6652 6763
+ 6664 6769
= 6770 6693
= 6769 1
+ 6631 6757
+ 6620 6773
+ 6652 6762
+ 6666 6775
= 6776 6700
= 6775 1
+ 6631 6756
+ 6624 6779
+ 6652 6761
+ 6669 6781
= 6782 6707
+ 6652 6709
+ 6652 1
+ 6672 6785
= 6784 6786
* 112 6653
* 17 6788
+ 6789 8
+ 6789 1
+ 5 6791
= 6790 6792
all 6793
spec 34 6631 2395
spec 6794 6626 6795
spec 6787 6638 6796
refl 6780
law 6798
subst 6783 6779 6678 6797 6799
+ 6652 6707
+ 6669 6785
= 6801 6802
spec 6794 6624 6795
spec 6803 6756 6804
subst 6778 6780 6679 6800 6805
refl 6774
law 6807
subst 6777 6773 6679 6806 6808
+ 6652 6700
+ 6666 6785
= 6810 6811
spec 6794 6620 6795
spec 6812 6757 6813
subst 6772 6774 6680 6809 6814
refl 6768
law 6816
subst 6771 6767 6680 6815 6817
+ 6652 6693
+ 6664 6785
= 6819 6820
spec 6794 6617 6795
spec 6821 6758 6822
subst 6766 6768 6681 6818 6823
+ 6638 6648
+ 6631 6825
+ 6660 6675
+ 6652 6827
= 6828 6785
= 6827 1
+ 6626 6637
+ 6624 6831
+ 6620 6832
+ 6617 6833
+ 6634 6834
+ 6672 6659
+ 6669 6836
+ 6666 6837
+ 6664 6838
+ 6656 6839
= 6840 1
+ 6634 6833
+ 6617 6842
+ 6656 6838
+ 6664 6844
= 6845 6693
= 6844 1
+ 6634 6832
+ 6620 6848
+ 6656 6837
+ 6666 6850
= 6851 6700
= 6850 1
+ 6634 6831
+ 6624 6854
+ 6656 6836
+ 6669 6856
= 6857 6707
+ 6656 6709
+ 6656 1
+ 6672 6860
= 6859 6861
* 582 750
* 575 6863
* 112 6864
* 17 6865
+ 6866 8
+ 6866 1
+ 5 6868
= 6867 6869
all 6870
spec 34 6634 2395
spec 6871 6626 6872
spec 6862 6637 6873
refl 6855
law 6875
subst 6858 6854 6756 6874 6876
+ 6656 6707
+ 6669 6860
= 6878 6879
spec 6871 6624 6872
spec 6880 6831 6881
subst 6853 6855 6757 6877 6882
refl 6849
law 6884
subst 6852 6848 6757 6883 6885
+ 6656 6700
+ 6666 6860
= 6887 6888
spec 6871 6620 6872
spec 6889 6832 6890
subst 6847 6849 6758 6886 6891
refl 6843
law 6893
subst 6846 6842 6758 6892 6894
+ 6656 6693
+ 6664 6860
= 6896 6897
spec 6871 6617 6872
spec 6898 6833 6899
subst 6841 6843 6759 6895 6900
+ 6637 6648
+ 6634 6902
+ 6659 6675
+ 6656 6904
= 6905 6860
= 6904 1
+ 6637 6647
+ 6617 6908
+ 6659 6674
+ 6664 6910
= 6911 6693
= 6910 1
+ 6637 6646
+ 6620 6914
+ 6659 6673
+ 6666 6916
= 6917 6700
= 6916 1
+ 6637 6626
+ 6624 6920
+ 6659 6672
+ 6669 6922
= 6923 6707
+ 6659 1
+ 1 6659
= 6925 6926
spec 15 6637 2395
spec 6927 6626 6928
refl 6921
law 6930
subst 6924 6920 6831 6929 6931
+ 6659 6707
+ 6669 6925
= 6933 6934
* 575 750
* 112 6936
* 17 6937
+ 6938 8
+ 6938 1
+ 5 6940
= 6939 6941
all 6942
spec 34 6637 2395
spec 6943 6624 6944
spec 6935 6626 6945
subst 6919 6921 6832 6932 6946
refl 6915
law 6948
subst 6918 6914 6832 6947 6949
+ 6659 6700
+ 6666 6925
= 6951 6952
spec 6943 6620 6944
spec 6953 6646 6954
subst 6913 6915 6833 6950 6955
refl 6909
law 6957
subst 6912 6908 6833 6956 6958
+ 6659 6693
+ 6664 6925
= 6960 6961
spec 6943 6617 6944
spec 6962 6647 6963
subst 6907 6909 6834 6959 6964
refl 6903
law 6966
subst 6906 6902 6834 6965 6967
+ 6660 1
+ 6656 6925
= 6969 6970
+ 6866 5
+ 6972 1
= 6973 6867
all 6974
spec 23 6634 2395
spec 6975 6637 6976
spec 6971 6648 6977
subst 6830 6903 6835 6968 6978
subst 6830 6835 6759 6901 6979
refl 6826
law 6981
subst 6829 6825 6759 6980 6982
+ 6661 1
+ 6652 6969
= 6984 6985
+ 6789 5
+ 6987 1
= 6988 6790
all 6989
spec 23 6631 2395
spec 6990 6638 6991
spec 6986 6648 6992
subst 6755 6826 6760 6983 6993
subst 6755 6760 6681 6824 6994
refl 6751
law 6996
subst 6754 6750 6681 6995 6997
+ 6662 1
+ 6650 6984
= 6999 7000
+ 6714 5
+ 7002 1
= 7003 6715
all 7004
spec 23 6628 2395
spec 7005 6639 7006
spec 7001 6648 7007
subst 6677 6751 6682 6998 7008
subst 6677 6682 6644 6749 7009
+ 6640 5407
+ 6662 5414
= 7012 6999
= 5414 1
+ 6617 6626
* 5167 7015
+ 6664 6672
* 5050 7017
= 7018 1
+ 6620 6624
+ 7015 7020
+ 6666 6669
+ 7017 7022
= 7023 1
+ 6626 7020
+ 6617 7025
+ 6672 7022
+ 6664 7027
= 7028 6693
= 7027 1
+ 6626 6624
+ 6620 7031
+ 6672 6669
+ 6666 7033
= 7034 6700
+ 1 6672
= 6709 7036
spec 15 6626 2395
spec 7037 6624 7038
refl 7032
law 7040
subst 7035 7031 6646 7039 7041
+ 6672 6700
+ 6666 6709
= 7043 7044
* 431 750
* 112 7046
* 17 7047
+ 7048 8
+ 7048 1
+ 5 7050
= 7049 7051
all 7052
spec 34 6626 2395
spec 7053 6620 7054
spec 7045 6624 7055
subst 7030 7032 6647 7042 7056
refl 7026
law 7058
subst 7029 7025 6647 7057 7059
+ 7017 1
+ 6664 6709
= 7061 7062
* 17 6618
+ 7064 5
+ 7065 1
+ 7064 8
= 7066 7067
all 7068
spec 23 6617 2395
spec 7069 6626 7070
spec 7063 7020 7071
subst 7024 7026 6648 7060 7072
* 51 7015
* 431 7015
+ 7074 7075
* 51 7017
* 575 7017
+ 7077 7078
= 7079 1
+ 7015 7075
+ 7017 7078
= 7082 7061
= 7078 1
* 431 6617
* 431 6626
+ 7085 7086
* 575 6664
* 575 6672
+ 7088 7089
= 7090 1
+ 6620 7086
+ 6666 7089
= 7093 6700
= 7089 1
* 431 6625
* 1 7096
* 575 6671
* 5 7098
= 7099 59
= 7098 1
* 431 5473
* 5 7102
* 575 6670
* 17 7104
= 7105 70
= 7104 1
* 6618 575
* 6635 1
* 127 5487
= 7109 7110
* 431 5
* 7112 1
* 431 59
= 7113 7114
all 7115
spec 86 112 2395
spec 7116 431 7117
spec 7111 575 7118
* 431 112
* 7120 575
* 575 127
* 7122 582
= 7123 5478
spec 5489 112 5490
refl 7121
law 7126
subst 7124 7120 6618 7125 7127
= 1 7123
* 7122 1
* 127 1
* 575 7131
= 7130 7132
* 582 5
* 7134 1
* 582 59
= 7135 7136
all 7137
spec 86 431 2395
spec 7138 112 7139
spec 7133 575 7140
subst 7129 7121 7102 7141 7127
subst 7107 7121 7108 7128 7142
subst 7107 7108 6622 7119 7143
refl 7103
law 7145
subst 7106 7102 6622 7144 7146
* 5 431
* 7148 5473
* 5433 1
* 17 5487
= 7150 7151
* 148 1
* 112 59
= 7153 7154
all 7155
spec 86 5 2395
spec 7156 431 7157
spec 7152 5473 7158
* 7112 5473
* 5466 6670
* 1 6670
= 7161 7162
spec 5489 5 5490
refl 7160
law 7165
subst 7163 7112 7148 7164 7166
= 1 7161
* 5466 1
* 575 70
= 7169 7170
spec 7138 5 7139
spec 7171 5473 7172
subst 7168 7160 7096 7173 7166
subst 7101 7160 7149 7167 7174
subst 7101 7149 7103 7159 7175
subst 7101 7103 6623 7147 7176
refl 7097
law 7178
subst 7100 7096 6623 7177 7179
* 1 431
* 7181 6625
* 5 575
* 7183 1
* 5 5487
= 7184 7185
spec 86 1 2395
spec 85 431 7187
spec 7186 6625 7188
* 431 1
* 7190 6625
* 575 5
* 7192 6671
* 1 6671
= 7193 7194
spec 5489 1 5490
refl 7191
law 7197
subst 7195 7190 7181 7196 7198
= 1 7193
* 7192 1
* 575 59
= 7201 7202
spec 7138 1 7139
spec 7203 6625 7204
subst 7200 7191 7086 7205 7198
subst 7095 7191 7182 7199 7206
subst 7095 7182 7097 7189 7207
subst 7095 7097 6624 7180 7208
refl 7092
law 7210
subst 7094 7086 6624 7209 7211
+ 1 7089
= 7090 7213
= 7088 1
* 431 6616
* 1 7216
* 575 6663
* 5 7218
= 7219 59
= 7218 1
* 5 7120
* 17 7122
= 7223 70
refl 7222
law 7225
subst 7224 7120 6618 7125 7226
* 7148 112
spec 7152 112 7158
* 7112 112
* 5466 127
* 1 127
= 7231 7232
refl 7230
law 7234
subst 7233 7112 7148 7164 7235
= 1 7231
spec 7171 112 7172
subst 7237 7230 7216 7238 7235
subst 7221 7230 7228 7236 7239
subst 7221 7228 7222 7229 7240
subst 7221 7222 6619 7227 7241
refl 7217
law 7243
subst 7220 7216 6619 7242 7244
* 7181 6616
spec 7186 6616 7188
* 7190 6616
* 7192 6663
* 1 6663
= 7249 7250
refl 7248
law 7252
subst 7251 7190 7181 7196 7253
= 1 7249
spec 7203 6616 7204
subst 7255 7248 7085 7256 7253
subst 7215 7248 7246 7254 7257
subst 7215 7246 7217 7247 7258
subst 7215 7217 6620 7245 7259
refl 7087
law 7261
subst 7214 7085 6620 7260 7262
subst 7091 7092 7020 7212 7263
* 575 6693
+ 7088 5487
= 7265 7266
* 582 8
+ 7134 5477
= 7268 7269
all 7270
spec 74 431 2395
spec 7271 6617 7272
spec 7267 6626 7273
subst 7084 7087 7020 7264 7274
refl 7081
law 7276
subst 7083 7075 7020 7275 7277
+ 1 7078
= 7079 7279
= 7077 1
* 51 6617
* 51 6626
+ 7282 7283
* 51 6664
* 51 6672
+ 7285 7286
= 7287 1
+ 6617 7283
+ 6664 7286
= 7290 6693
spec 56 6626 2395
refl 7289
law 7293
subst 7291 7283 6626 7292 7294
+ 1 7286
= 7287 7296
spec 56 6617 2395
refl 7284
law 7299
subst 7297 7282 6617 7298 7300
subst 7288 7289 7015 7295 7301
* 51 6693
+ 7285 55
= 7303 7304
* 51 8
+ 229 55
= 7306 7307
all 7308
spec 74 51 2395
spec 7309 6617 7310
spec 7305 6626 7311
subst 7281 7284 7015 7302 7312
refl 7076
law 7314
subst 7280 7074 7015 7313 7315
subst 7080 7081 7021 7278 7316
spec 5628 7015 5629
subst 7019 7076 7021 7317 7318
subst 7019 7021 6648 7073 7319
* 5167 5406
* 5050 5413
= 7322 5626
= 5413 1
* 1 7183
+ 64 7325
* 7326 112
* 5 17
* 17 582
* 5 7329
+ 7328 7330
* 7331 127
= 7332 1
* 64 112
* 7325 112
+ 7334 7335
* 7328 127
* 7330 127
+ 7337 7338
= 7339 1
+ 6617 7335
+ 6664 7338
= 7342 6693
= 7338 1
* 7183 112
* 1 7345
* 7329 127
* 5 7347
= 7348 59
= 7347 1
* 5 5468
* 582 127
* 17 7352
= 7353 70
spec 5479 112 5480
refl 7351
law 7356
subst 7354 5468 5473 7355 7357
* 7329 1
* 17 5477
= 7359 7360
spec 7156 575 7157
spec 7361 112 7362
subst 7350 7351 6625 7358 7363
refl 7346
law 7365
subst 7349 7345 6625 7364 7366
* 7330 1
* 5 7359
= 7368 7369
spec 85 7183 7187
spec 7370 112 7371
subst 7344 7346 6626 7367 7372
refl 7341
law 7374
subst 7343 7335 6626 7373 7375
+ 1 7338
= 7339 7377
* 7328 1
* 5 70
= 7379 7380
spec 85 5 7187
spec 7381 112 7382
refl 7336
law 7384
subst 7378 7334 6617 7383 7385
subst 7340 7341 7015 7376 7386
* 7331 1
+ 7379 7368
= 7388 7389
* 17 112
+ 7391 5
* 7392 1
* 7391 1
+ 7394 59
= 7393 7395
all 7396
spec 80 64 2395
spec 7397 7325 7398
spec 7390 112 7399
subst 7333 7336 7015 7387 7400
= 5413 7232
= 5412 1
+ 5 7183
* 7404 1
+ 17 7329
* 7406 5
= 7407 1
+ 59 7184
* 7329 5
+ 69 7410
= 7411 1
+ 64 7184
+ 7328 7410
+ 7328 1
= 7414 7415
= 7410 1
* 5 5488
* 5 582
* 17 7419
= 7420 1
* 64 575
spec 7381 575 7382
* 69 582
= 7424 5478
* 1 17
= 70 7426
spec 66 5 2395
spec 7427 1 7428
refl 1973
law 7430
subst 7425 59 64 7429 7431
= 1 7424
spec 7156 1 7157
spec 84 575 7434
subst 7433 1973 7418 7435 7431
subst 7421 1973 7422 7432 7436
subst 7421 7422 7325 7423 7437
* 17 7134
= 7439 70
spec 5479 1 5480
refl 7185
law 7442
subst 7440 5487 5488 7441 7443
spec 7361 1 7362
subst 7417 7185 7418 7444 7445
subst 7417 7418 7325 7438 7446
refl 7413
law 7448
subst 7416 7184 7325 7447 7449
+ 1 7410
= 7411 7451
refl 7409
law 7453
subst 7452 59 64 7429 7454
subst 7412 7413 7326 7450 7455
* 7406 1
+ 70 7359
= 7457 7458
* 135 1
+ 320 59
= 7460 7461
all 7462
spec 80 5 2395
spec 7463 7183 7464
spec 7459 1 7465
subst 7408 7409 7326 7456 7466
= 5412 64
= 4190 1
* 5050 5
* 5121 17
= 7471 1
+ 229 7192
* 582 17
+ 5445 7474
= 7475 1
+ 5 7192
+ 17 7474
= 7478 25
spec 5479 5 5480
refl 7477
law 7481
subst 7479 7192 7183 7480 7482
+ 1 7474
= 7475 7484
spec 56 5 2395
refl 7473
law 7487
subst 7485 229 5 7486 7488
subst 7476 7477 7404 7483 7489
spec 5662 5 5663
subst 7472 7473 7404 7490 7491
= 4190 7426
refl 961
law 7494
subst 7493 833 5050 5158 7495
subst 7469 7470 7404 7492 7496
refl 5405
law 7498
subst 7468 961 7404 7497 7499
subst 7403 7405 7326 7467 7500
subst 7402 5405 7326 7501 6611
subst 7324 7327 7015 7401 7502
refl 7321
law 7504
subst 7323 5406 7015 7503 7505
* 1 5413
= 5414 7507
refl 5407
law 7509
subst 7508 623 5167 5217 7510
subst 7014 7321 7016 7506 7511
subst 7014 7016 6648 7320 7512
refl 7011
law 7514
subst 7013 5407 6648 7513 7515
+ 1 5414
= 5415 7517
= 5411 1
+ 6628 6631
* 5050 7520
+ 6650 6652
* 5121 7522
= 7523 1
+ 7520 6638
+ 7522 1
+ 6650 6785
= 7526 7527
spec 7005 6631 7006
spec 7528 6638 7529
* 51 7520
* 575 7520
+ 7531 7532
* 51 7522
* 582 7522
+ 7534 7535
= 7536 1
+ 7520 7532
+ 7522 7535
= 7539 7526
= 7535 1
+ 6637 6634
spec 6927 6634 6928
* 575 6628
* 575 6631
+ 7544 7545
* 582 6650
* 582 6652
+ 7547 7548
= 7549 1
+ 6637 7545
+ 6659 7548
= 7552 6925
= 7548 1
* 575 6630
* 1 7555
* 582 6651
* 5 7557
= 7558 59
= 7557 1
* 575 6629
* 5 7561
* 582 6621
* 17 7563
= 7564 70
= 7563 1
* 575 431
* 127 7567
* 582 575
* 431 7569
= 7570 7190
spec 5479 431 5480
refl 7568
law 7573
subst 7571 7567 6621 7572 7574
* 6635 431
* 6657 1
* 431 5477
= 7577 7578
all 7203
spec 86 127 2395
spec 7580 575 7581
spec 7579 431 7582
* 7122 431
* 582 431
* 7585 575
= 7586 5488
spec 5479 127 5480
refl 7584
law 7589
subst 7587 7122 6635 7588 7590
= 1 7586
* 7585 1
* 582 7190
= 7593 7594
* 750 5
* 7596 1
* 750 59
= 7597 7598
all 7599
spec 86 575 2395
spec 7600 127 7601
spec 7595 431 7602
subst 7592 7584 7561 7603 7590
subst 7566 7584 7576 7591 7604
subst 7566 7576 7568 7583 7605
subst 7566 7568 6632 7575 7606
refl 7562
law 7608
subst 7565 7561 6632 7607 7609
* 7183 6629
spec 7361 6629 7362
* 7192 6629
* 7474 6621
* 1 6621
= 7614 7615
refl 7613
law 7617
subst 7616 7192 7183 7480 7618
= 1 7614
* 7474 1
* 582 70
= 7621 7622
spec 7600 5 7601
spec 7623 6629 7624
subst 7620 7613 7555 7625 7618
subst 7560 7613 7611 7619 7626
subst 7560 7611 7562 7612 7627
subst 7560 7562 6633 7610 7628
refl 7556
law 7630
subst 7559 7555 6633 7629 7631
* 5488 6630
* 7419 1
* 5 5477
= 7634 7635
spec 85 575 7187
spec 7636 6630 7637
* 5487 6630
* 7134 6651
* 1 6651
= 7640 7641
refl 7639
law 7643
subst 7642 5487 5488 7441 7644
= 1 7640
spec 7600 1 7601
spec 7137 6630 7647
subst 7646 7639 7545 7648 7644
subst 7554 7639 7633 7645 7649
subst 7554 7633 7556 7638 7650
subst 7554 7556 6634 7632 7651
refl 7551
law 7653
subst 7553 7545 6634 7652 7654
+ 1 7548
= 7549 7656
= 7547 1
* 575 6627
* 1 7659
* 582 5432
* 5 7661
= 7662 59
= 7661 1
* 5 7122
* 17 7585
= 7666 70
refl 7665
law 7668
subst 7667 7122 6635 7588 7669
* 7183 127
spec 7361 127 7362
* 7192 127
* 7474 431
= 7674 7181
refl 7673
law 7676
subst 7675 7192 7183 7480 7677
= 1 7674
spec 7623 127 7624
subst 7679 7673 7659 7680 7677
subst 7664 7673 7671 7678 7681
subst 7664 7671 7665 7672 7682
subst 7664 7665 6636 7670 7683
refl 7660
law 7685
subst 7663 7659 6636 7684 7686
* 5488 6627
spec 7636 6627 7637
* 5487 6627
* 7134 5432
* 1 5432
= 7691 7692
refl 7690
law 7694
subst 7693 5487 5488 7441 7695
= 1 7691
spec 7137 6627 7647
subst 7697 7690 7544 7698 7695
subst 7658 7690 7688 7696 7699
subst 7658 7688 7660 7689 7700
subst 7658 7660 6637 7687 7701
refl 7546
law 7703
subst 7657 7544 6637 7702 7704
subst 7550 7551 7542 7655 7705
* 582 6711
+ 7547 5477
= 7707 7708
* 750 8
* 750 1
+ 7596 7711
= 7710 7712
all 7713
spec 74 575 2395
spec 7714 6628 7715
spec 7709 6631 7716
subst 7541 7546 7542 7706 7717
subst 7541 7542 6638 7543 7718
refl 7538
law 7720
subst 7540 7532 6638 7719 7721
+ 1 7535
= 7536 7723
= 7534 1
* 51 6628
* 51 6631
+ 7726 7727
* 51 6650
* 51 6652
+ 7729 7730
= 7731 1
+ 6628 7727
+ 6650 7730
= 7734 6711
spec 56 6631 2395
refl 7733
law 7737
subst 7735 7727 6631 7736 7738
+ 1 7730
= 7731 7740
spec 56 6628 2395
refl 7728
law 7743
subst 7741 7726 6628 7742 7744
subst 7732 7733 7520 7739 7745
* 51 6711
+ 7729 55
= 7747 7748
spec 7309 6628 7310
spec 7749 6631 7750
subst 7725 7728 7520 7746 7751
refl 7533
law 7753
subst 7724 7531 7520 7752 7754
subst 7537 7538 7525 7722 7755
spec 5662 7520 5663
subst 7524 7533 7525 7756 7757
subst 7524 7525 6640 7530 7758
* 5050 5403
* 5121 5410
= 7761 5660
= 5410 1
* 1 7148
+ 64 7764
* 7765 127
* 5 5433
+ 7328 7767
* 7768 431
= 7769 1
* 64 127
* 7764 127
+ 7771 7772
* 7328 431
* 7767 431
+ 7774 7775
= 7776 1
+ 6628 7772
+ 6650 7775
= 7779 6711
= 7775 1
* 7148 127
* 1 7782
* 5433 431
* 5 7784
= 7785 59
= 7784 1
* 431 127
* 5 7788
* 17 7567
= 7790 70
spec 5489 127 5490
refl 7789
law 7793
subst 7791 7788 6629 7792 7794
spec 7152 127 7158
subst 7787 7789 6630 7795 7796
refl 7783
law 7798
subst 7786 7782 6630 7797 7799
* 7767 1
* 5 7150
= 7801 7802
spec 85 7148 7187
spec 7803 127 7804
subst 7781 7783 6631 7800 7805
refl 7778
law 7807
subst 7780 7772 6631 7806 7808
+ 1 7775
= 7776 7810
spec 7381 127 7382
refl 7773
law 7813
subst 7811 7771 6628 7812 7814
subst 7777 7778 7520 7809 7815
* 7768 1
+ 7379 7801
= 7817 7818
spec 7397 7764 7398
spec 7819 127 7820
subst 7770 7773 7520 7816 7821
= 5410 7181
= 5409 1
+ 1 7181
* 5 7825
* 17 7404
= 7827 1
* 5 7181
+ 59 7829
* 17 7183
+ 69 7831
= 7832 1
+ 64 7829
+ 7328 7831
= 7835 7415
= 7831 1
* 64 431
spec 7381 431 7382
* 69 575
= 7840 5488
refl 1342
law 7842
subst 7841 59 64 7429 7843
= 1 7840
spec 84 431 7434
subst 7845 1342 7829 7846 7843
subst 7837 1342 7838 7844 7847
subst 7837 7838 7764 7839 7848
refl 7834
law 7850
subst 7836 7829 7764 7849 7851
+ 1 7831
= 7832 7853
refl 7830
law 7855
subst 7854 59 64 7429 7856
subst 7833 7834 7765 7852 7857
* 112 8
+ 148 320
= 7859 7860
all 7861
spec 74 5 2395
spec 7862 1 7863
spec 72 7181 7864
subst 7828 7830 7765 7858 7865
= 5409 70
= 961 1
* 5167 1
= 7470 1
+ 55 7190
= 7473 1
+ 1 7190
= 7477 8
refl 7873
law 7875
subst 7874 7190 7181 7196 7876
+ 1 7192
= 7473 7878
spec 56 1 2395
refl 7871
law 7881
subst 7879 55 1 7880 7882
subst 7872 7873 7825 7877 7883
spec 5628 1 5629
subst 7870 7871 7825 7884 7885
= 961 64
refl 4187
law 7888
subst 7887 623 5167 5217 7889
subst 7868 7869 7825 7886 7890
refl 5402
law 7892
subst 7867 4187 7825 7891 7893
subst 7824 7826 7765 7866 7894
subst 7823 5402 7765 7895 6358
subst 7763 7766 7520 7822 7896
refl 7760
law 7898
subst 7762 5403 7520 7897 7899
* 1 5410
= 5411 7901
refl 5404
law 7903
subst 7902 833 5050 5158 7904
subst 7519 7760 7521 7900 7905
subst 7519 7521 6640 7759 7906
refl 5408
law 7908
subst 7518 5404 6640 7907 7909
subst 5416 7011 6649 7516 7910
subst 5416 6649 6644 7010 7911
subst 6645 5408 6644 7912 7909
* 5 6621
* 1 7914
+ 7915 7325
+ 7764 7916
+ 64 7917
+ 112 127
* 7918 7919
* 17 6653
* 5 7921
+ 7922 7330
+ 7767 7923
+ 7328 7924
+ 127 431
* 7925 7926
= 7927 1
+ 6617 6628
+ 7929 6680
+ 6664 6650
+ 7931 6685
= 7932 1
+ 7931 1
= 7934 6745
spec 7069 6628 7070
spec 7935 6680 7936
subst 7933 6690 6644 6743 7937
* 64 7919
* 7917 7919
+ 7939 7940
* 7328 7926
* 7924 7926
+ 7942 7943
= 7944 1
+ 7929 7940
+ 7931 7943
= 7947 7934
= 7943 1
+ 6620 6631
+ 7950 6757
+ 6666 6652
+ 7952 6762
= 7953 1
+ 7952 1
= 7955 6811
* 112 6657
* 17 7957
+ 7958 5
+ 7959 1
+ 7958 8
= 7960 7961
all 7962
spec 23 6620 2395
spec 7963 6631 7964
spec 7956 6757 7965
subst 7954 6774 6680 6809 7966
* 7764 7919
* 7916 7919
+ 7968 7969
* 7767 7926
* 7923 7926
+ 7971 7972
= 7973 1
+ 7950 7969
+ 7952 7972
= 7976 7955
= 7972 1
+ 6624 6634
+ 7979 6831
+ 6669 6656
+ 7981 6836
= 7982 1
+ 7981 1
= 7984 6879
* 431 6863
* 112 7986
* 17 7987
+ 7988 5
+ 7989 1
+ 7988 8
= 7990 7991
all 7992
spec 23 6624 2395
spec 7993 6634 7994
spec 7985 6831 7995
subst 7983 6855 6757 6877 7996
* 7915 7919
* 7325 7919
+ 7998 7999
* 7922 7926
* 7330 7926
+ 8001 8002
= 8003 1
+ 7979 7999
+ 7981 8002
= 8006 7984
= 8002 1
* 7325 127
+ 7335 8009
* 7330 431
+ 7338 8011
= 8012 1
+ 6626 8009
+ 6672 8011
= 8015 6709
= 8011 1
* 1 7671
* 7329 431
* 5 8019
= 8020 59
= 8019 1
subst 8022 7665 6636 7670 7672
refl 8018
law 8024
subst 8021 7671 6636 8023 8025
spec 7370 127 7371
subst 8017 8018 6637 8026 8027
refl 8014
law 8029
subst 8016 8009 6637 8028 8030
+ 1 8011
= 8012 8032
refl 8010
law 8034
subst 8033 7335 6626 7373 8035
subst 8013 8014 6831 8031 8036
* 7330 128
+ 7338 7368
= 8038 8039
* 112 750
* 17 8041
* 8042 8
* 8042 5
* 8042 1
+ 8044 8045
= 8043 8046
all 8047
spec 74 7325 2395
spec 8048 112 8049
spec 8040 127 8050
subst 8008 8010 6831 8037 8051
refl 8005
law 8053
subst 8007 7999 6831 8052 8054
+ 1 8002
= 8003 8056
= 8001 1
* 7915 112
* 7915 127
+ 8059 8060
* 7922 127
* 7922 431
+ 8062 8063
= 8064 1
+ 6624 8060
+ 6669 8063
= 8067 6707
= 8063 1
* 7914 127
* 1 8070
* 7921 431
* 5 8072
= 8073 59
= 8072 1
* 6621 127
* 5 8076
* 6653 431
* 17 8078
= 8079 70
= 8078 1
* 431 6635
* 575 6657
= 8083 1
* 6629 575
* 6621 1
* 431 5487
= 8086 8087
spec 7580 431 7581
spec 8088 575 8089
* 7788 575
* 7567 582
= 8092 5478
refl 8091
law 8094
subst 8093 7788 6629 7792 8095
= 1 8092
* 7567 1
* 575 7190
= 8098 8099
spec 7138 127 7139
spec 8100 575 8101
subst 8097 8091 8082 8102 8095
subst 8084 8091 8085 8096 8103
subst 8084 8085 6632 8090 8104
* 431 7122
* 575 7585
= 8107 5487
refl 8106
law 8109
subst 8108 7122 6635 7588 8110
* 6653 1
* 575 5477
= 8112 8113
spec 7138 575 7139
spec 8114 127 8115
subst 8081 8106 8082 8111 8116
subst 8081 8082 6632 8105 8117
refl 8077
law 8119
subst 8080 8076 6632 8118 8120
* 7921 1
* 17 8112
= 8122 8123
spec 7156 6621 7157
spec 8124 127 8125
subst 8075 8077 6633 8121 8126
refl 8071
law 8128
subst 8074 8070 6633 8127 8129
* 7922 1
* 5 8122
= 8131 8132
spec 85 7914 7187
spec 8133 127 8134
subst 8069 8071 6634 8130 8135
refl 8066
law 8137
subst 8068 8060 6634 8136 8138
+ 1 8063
= 8064 8140
= 8062 1
* 7914 112
* 1 8143
* 7921 127
* 5 8145
= 8146 59
= 8145 1
* 6621 112
* 5 8149
* 6653 127
* 17 8151
= 8152 70
= 8151 1
* 431 5468
* 575 7352
= 8156 5487
refl 8155
law 8158
subst 8157 5468 5473 7355 8159
spec 8114 112 8115
subst 8154 8155 7102 8160 8161
subst 8154 7102 6622 7144 8162
refl 8150
law 8164
subst 8153 8149 6622 8163 8165
spec 8124 112 8125
subst 8148 8150 6623 8166 8167
refl 8144
law 8169
subst 8147 8143 6623 8168 8170
spec 8133 112 8134
subst 8142 8144 6624 8171 8172
refl 8061
law 8174
subst 8141 8059 6624 8173 8175
subst 8065 8066 7979 8139 8176
* 7922 128
+ 8062 8131
= 8178 8179
* 112 6863
* 17 8181
* 8182 8
* 8182 5
* 8182 1
+ 8184 8185
= 8183 8186
all 8187
spec 74 7915 2395
spec 8188 112 8189
spec 8180 127 8190
subst 8058 8061 7979 8177 8191
refl 8000
law 8193
subst 8057 7998 7979 8192 8194
subst 8004 8005 7980 8055 8195
* 7923 1
+ 8131 7368
= 8197 8198
+ 8182 5
* 8200 1
+ 8185 59
= 8201 8202
all 8203
spec 80 7915 2395
spec 8204 7325 8205
spec 8199 7919 8206
subst 7978 8000 7980 8196 8207
subst 7978 7980 6757 7997 8208
refl 7975
law 8210
subst 7977 7969 6757 8209 8211
+ 1 7972
= 7973 8213
= 7971 1
* 7764 112
+ 8216 7772
* 7767 127
+ 8218 7775
= 8219 1
+ 6620 7772
+ 6666 7775
= 8222 6700
refl 8221
law 8224
subst 8223 7772 6631 7806 8225
= 8219 7810
= 8218 1
* 1 7228
* 5433 127
* 5 8230
= 8231 59
= 8230 1
subst 8233 7222 6619 7227 7229
refl 8229
law 8235
subst 8232 7228 6619 8234 8236
spec 7803 112 7804
subst 8228 8229 6620 8237 8238
refl 8217
law 8240
subst 8227 8216 6620 8239 8241
subst 8220 8221 7950 8226 8242
* 7767 128
+ 8218 7801
= 8244 8245
* 17 5553
* 8247 8
* 8247 5
* 8247 1
+ 8249 8250
= 8248 8251
all 8252
spec 74 7764 2395
spec 8253 112 8254
spec 8246 127 8255
subst 8215 8217 7950 8243 8256
refl 7970
law 8258
subst 8214 7968 7950 8257 8259
subst 7974 7975 7951 8212 8260
* 7924 1
+ 7801 8197
= 8262 8263
+ 8247 5
* 8265 1
+ 8250 59
= 8266 8267
all 8268
spec 80 7764 2395
spec 8269 7916 8270
spec 8264 7919 8271
subst 7949 7970 7951 8261 8272
subst 7949 7951 6680 7967 8273
refl 7946
law 8275
subst 7948 7940 6680 8274 8276
+ 1 7943
= 7944 8278
= 7942 1
+ 7334 7771
+ 7337 7774
= 8282 1
+ 6617 7771
+ 6664 7774
= 8285 6693
refl 8284
law 8287
subst 8286 7771 6628 7812 8288
+ 1 7774
= 8282 8290
refl 8281
law 8292
subst 8291 7334 6617 7383 8293
subst 8283 8284 7929 8289 8294
* 7328 128
+ 7337 7379
= 8296 8297
* 7391 8
* 7391 5
+ 8300 7394
= 8299 8301
all 8302
spec 74 64 2395
spec 8303 112 8304
spec 8298 127 8305
subst 8280 8281 7929 8295 8306
refl 7941
law 8308
subst 8279 7939 7929 8307 8309
subst 7945 7946 7930 8277 8310
* 7925 1
+ 7379 8262
= 8312 8313
spec 7397 7917 7398
spec 8314 7919 8315
subst 7928 7941 7930 8311 8316
subst 7928 7930 6644 7938 8317
* 7918 1650
* 7925 1490
= 8320 8312
+ 1 431
= 2045 8322
spec 15 127 2395
spec 8323 112 8324
refl 8319
law 8326
subst 8321 1650 7919 8325 8327
* 1 1490
= 5400 8329
= 5399 1
* 7404 7825
* 7406 7404
= 8333 1
+ 7765 7916
+ 7768 1
+ 7767 1
+ 7328 8337
= 8336 8338
+ 7392 1
+ 7391 8
= 8340 8341
all 8342
spec 23 64 2395
spec 8343 7764 8344
spec 8339 7916 8345
* 7183 7825
+ 7826 8347
* 7329 7404
+ 7827 8349
= 8350 1
+ 7765 8347
+ 7768 8349
= 8353 8336
= 8349 1
+ 7325 7915
+ 7330 1
+ 1 7330
= 8357 8358
spec 15 7325 2395
spec 8359 7915 8360
* 7183 7181
+ 7184 8362
* 7329 7183
+ 7410 8364
= 8365 1
+ 7325 8362
+ 7330 8364
= 8368 8357
= 8364 1
* 5 7615
* 5 6653
* 17 8372
= 8373 1
* 64 6621
spec 7381 6621 7382
* 59 6621
* 69 6653
* 1 6653
= 8378 8379
refl 8377
law 8381
subst 8380 59 64 7429 8382
= 1 8378
spec 84 6621 7434
subst 8384 8377 8371 8385 8382
subst 8374 8377 8375 8383 8386
subst 8374 8375 7915 8376 8387
* 575 7181
* 5 8389
* 582 7183
* 17 8391
= 8392 70
= 8391 1
* 1 7567
* 5 7569
= 8396 59
refl 8395
law 8398
subst 8397 7567 6621 7572 8399
* 5488 431
spec 7636 431 7637
* 5487 431
* 7134 575
= 8404 5488
refl 8403
law 8406
subst 8405 5487 5488 7441 8407
= 1 8404
spec 7137 431 7647
subst 8409 8403 8389 8410 8407
subst 8394 8403 8401 8408 8411
subst 8394 8401 8395 8402 8412
subst 8394 8395 7615 8400 8413
refl 8390
law 8415
subst 8393 8389 7615 8414 8416
spec 7361 7181 7362
subst 8370 8390 8371 8417 8418
subst 8370 8371 7915 8388 8419
refl 8367
law 8421
subst 8369 8362 7915 8420 8422
+ 1 8364
= 8365 8424
refl 8363
law 8426
subst 8425 7184 7325 7447 8427
subst 8366 8367 8356 8423 8428
* 7329 8
+ 7410 7359
= 8430 8431
* 8041 8
* 8041 5
* 8041 1
+ 8434 8435
= 8433 8436
all 8437
spec 74 7183 2395
spec 8438 1 8439
spec 8432 7181 8440
subst 8355 8363 8356 8429 8441
subst 8355 8356 7916 8361 8442
refl 8352
law 8444
subst 8354 8347 7916 8443 8445
+ 1 8349
= 8350 8447
refl 8348
law 8449
subst 8448 7826 7765 7866 8450
subst 8351 8352 8335 8446 8451
spec 7459 7825 7465
subst 8334 8348 8335 8452 8453
subst 8334 8335 7918 8346 8454
* 7404 4187
* 7406 961
= 8457 7457
refl 8456
law 8459
subst 8458 4187 7825 7891 8460
* 1 961
= 5399 8462
refl 4188
law 8464
subst 8463 961 7404 7497 8465
subst 8331 8456 8332 8461 8466
subst 8331 8332 7918 8455 8467
refl 4189
law 8469
subst 8330 4188 7918 8468 8470
subst 5401 8319 7920 8328 8471
subst 5401 7920 6644 8318 8472
subst 5401 6644 5408 7913 8473
subst 5401 5408 4190 6615 8474
mp 4191 5398 8475
mp 4186 2395 8476
intro 8477
gen 8478
mp 4093 4094 8479
intro 8480
dne 8481
mp 4153 2395 8482
intro 8483
gen 8484
mp 4093 4094 8485
intro 8486
dne 8487
mp 4119 2395 8488
intro 8489
gen 8490
mp 4093 4094 8491
intro 8492
dne 8493
intro 8494
intro 8495
intro 8496
gen 8497
gen 8498
gen 8499
gen 8500
gen 8501
mp 1528 4067 8502
intro 8503
mp 1105 2395 2395
intro 8505
intro 8506
mp 1107 2395 8507
intro 8508
dne 8509
spec 1000 112 2395
mp 880 8511 2395
intro 8512
mp 1002 8510 8513
* 69 431
= 8515 112
* 415 575
= 8517 127
* 127 112
* 8519 582
= 8520 431
* 7788 750
= 8522 575
* 7567 783
= 8524 1
= 1 582
= 2930 1016
imp 8527 89
all 8528
imp 8529 89
+ 1021 783
= 17 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8530 8536
imp 8537 89
imp 8538 89
imp 1012 8539
imp 8540 89
imp 8541 89
imp 243 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
= 4611 2719
imp 8551 89
all 8552
imp 8553 89
+ 2724 918
= 17 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8554 8560
imp 8561 89
imp 8562 89
imp 2717 8563
imp 8564 89
imp 8565 89
imp 243 8566
imp 8567 89
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
= 725 2719
imp 8575 89
all 8576
imp 8577 89
+ 2724 112
= 17 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 8578 8584
imp 8585 89
imp 8586 89
imp 2717 8587
imp 8588 89
imp 8589 89
imp 243 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
= 582 1
imp 8598 8599
imp 8574 8600
= 725 2950
imp 8602 89
all 8603
imp 8604 89
+ 2955 112
= 17 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
imp 8613 89
imp 2948 8614
imp 8615 89
imp 8616 89
imp 243 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 104
imp 5875 8626
all 8627
spec 1244 918 2395
spec 8628 575 8629
spec 8601 17 8630
mp 8550 8631 2395
mp 1041 8632 2395
refl 575
law 8634
subst 8526 575 17 8633 8635
* 7181 783
= 8637 112
= 1 575
= 2697 1053
imp 8640 89
all 8641
imp 8642 89
+ 1058 750
= 17 8644
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 8651 89
imp 1049 8652
imp 8653 89
imp 8654 89
imp 243 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
= 725 1016
imp 8664 89
all 8665
imp 8666 89
+ 1021 112
= 17 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8667 8673
imp 8674 89
imp 8675 89
imp 1012 8676
imp 8677 89
imp 8678 89
imp 243 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
= 575 1
imp 8687 8688
imp 8550 8689
imp 8598 104
imp 5741 8691
all 8692
spec 1244 783 2395
spec 8693 431 8694
spec 8690 5 8695
mp 8663 8696 2395
mp 1078 8697 2395
refl 431
law 8699
subst 8639 431 5 8698 8700
* 70 783
= 8702 112
= 1 431
= 991 1316
imp 8705 89
all 8706
imp 8707 89
+ 1321 582
= 17 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8708 8714
imp 8715 89
imp 8716 89
imp 1313 8717
imp 8718 89
imp 8719 89
imp 243 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
= 2697 1281
imp 8729 89
all 8730
imp 8731 89
+ 1286 750
= 17 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8732 8738
imp 8739 89
imp 8740 89
imp 1278 8741
imp 8742 89
imp 8743 89
imp 243 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
= 431 1
imp 5254 8753
imp 8752 8754
= 725 1053
imp 8756 89
all 8757
imp 8758 89
+ 1058 112
= 17 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 8767 89
imp 1049 8768
imp 8769 89
imp 8770 89
imp 243 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 104
imp 1078 8780
all 8781
spec 1244 582 2395
spec 8782 127 8783
spec 8755 1 8784
mp 8728 8785 2395
imp 574 282
all 8787
all 8788
* 365 5
s 8790
= 622 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 127
= 17 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
imp 8804 89
imp 8789 8805
imp 8806 89
imp 8807 89
imp 243 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
+ 783 582
= 1003 8817
+ 1 127
+ 1 750
= 8819 8820
= 127 750
imp 8821 8822
= 8322 13
= 431 5
imp 8824 8825
all 8826
spec 46 112 2395
spec 8827 582 8828
spec 8823 783 8829
+ 918 127
= 8831 1
+ 918 750
= 1 8833
refl 8817
law 8835
subst 8834 8817 918 2395 8836
subst 8832 918 8817 8837 2395
mp 8818 8830 8838
subst 8816 112 582 8839 2395
mp 5310 8786 8840
refl 127
law 8842
subst 8704 127 1 8841 8843
subst 8703 1 127 8844 2395
subst 8638 5 431 8701 8845
subst 8525 17 575 8636 8846
intro 8847
mp 1080 2395 2395
intro 8849
intro 8850
mp 1082 2395 8851
intro 8852
dne 8853
mp 1080 8848 8854
intro 8855
mp 987 2395 2395
intro 8857
intro 8858
mp 1082 2395 8859
intro 8860
dne 8861
mp 987 8856 8862
intro 8863
mp 1083 2395 2395
intro 8865
intro 8866
mp 1085 2395 8867
intro 8868
dne 8869
mp 1083 8864 8870
intro 8871
mp 1078 2395 2395
intro 8873
intro 8874
mp 1085 2395 8875
intro 8876
dne 8877
mp 1078 8872 8878
intro 8879
mp 1086 2395 2395
intro 8881
intro 8882
mp 1088 2395 8883
intro 8884
dne 8885
mp 1086 8880 8886
intro 8887
mp 1041 2395 2395
intro 8889
intro 8890
mp 1088 2395 8891
intro 8892
dne 8893
mp 1041 8888 8894
intro 8895
mp 1089 2395 2395
intro 8897
intro 8898
mp 1091 2395 8899
intro 8900
dne 8901
mp 1089 8896 8902
intro 8903
mp 1004 2395 2395
intro 8905
intro 8906
mp 1091 2395 8907
intro 8908
dne 8909
mp 1004 8904 8910
intro 8911
mp 1092 8912 2395
mp 8523 2395 8913
intro 8914
gen 8915
mp 1094 2395 8916
intro 8917
dne 8918
mp 8521 2395 8919
intro 8920
gen 8921
mp 1097 2395 8922
intro 8923
dne 8924
mp 8518 2395 8925
intro 8926
gen 8927
mp 1100 2395 8928
intro 8929
dne 8930
mp 8516 2395 8931
intro 8932
gen 8933
mp 1103 8514 8934
intro 8935
dne 8936
intro 8937
intro 8938
intro 8939
intro 8940
intro 8941
gen 8942
gen 8943
gen 8944
gen 8945
gen 8946
gen 8947
gen 8948
mp 1257 8504 8949
intro 8950
= 169 990
imp 8952 89
all 8953
imp 8954 89
imp 8955 282
all 8956
all 8957
* 1446 5
s 8959
= 622 8960
imp 8961 89
all 8962
imp 8963 89
* 1 8960
+ 8965 127
= 17 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8964 8971
imp 8972 89
imp 8973 89
imp 8958 8974
imp 8975 89
imp 8976 89
imp 243 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
= 725 8960
imp 8986 89
all 8987
imp 8988 89
+ 8965 112
= 17 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8989 8995
imp 8996 89
imp 8997 89
imp 8958 8998
imp 8999 89
imp 9000 89
imp 243 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 104
imp 8985 9010
all 9011
all 9012
imp 1244 9013
all 9014
= 622 230
imp 9016 89
all 9017
imp 9018 89
+ 235 127
= 17 9020
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 9019 9025
imp 9026 89
imp 9027 89
imp 285 9028
imp 9029 89
imp 9030 89
imp 243 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 1144 104
imp 9039 9040
all 9041
all 9042
ind 1244
spec 1146 1 2395
mp 1144 9045 2395
subst 3417 1 51 9046 3470
spec 1146 5 2395
mp 9039 9048 2395
subst 3255 51 1 9047 9049
intro 9050
intro 9051
gen 9052
gen 9053
mp 9043 9044 9054
= 17 370
imp 9056 89
imp 987 9057
imp 9058 89
imp 9059 89
all 9060
= 169 926
imp 9062 89
all 9063
imp 9064 89
imp 9065 282
all 9066
all 9067
* 2183 5
s 9069
= 725 9070
imp 9071 89
all 9072
imp 9073 89
* 1 9070
+ 9075 112
= 17 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9074 9081
imp 9082 89
imp 9083 89
imp 9068 9084
imp 9085 89
imp 9086 89
imp 243 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
= 725 1660
imp 9096 89
all 9097
imp 9098 89
+ 1665 112
= 17 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
imp 9107 89
imp 1658 9108
imp 9109 89
imp 9110 89
imp 243 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
= 5 631
imp 9120 89
imp 9119 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9095 9126
spec 1215 17 2395
spec 9127 5 9128
mp 8985 9129 2395
= 17 631
imp 9131 89
imp 9119 9132
imp 9133 89
imp 9134 89
all 9135
= 622 9070
imp 9137 89
all 9138
imp 9139 89
+ 9075 127
= 17 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
imp 9148 89
imp 9068 9149
imp 9150 89
imp 9151 89
imp 243 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
= 169 890
imp 9161 89
all 9162
imp 9163 89
imp 9164 282
all 9165
all 9166
* 2321 5
s 9168
= 725 9169
imp 9170 89
all 9171
imp 9172 89
* 1 9169
+ 9174 112
= 17 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9173 9180
imp 9181 89
imp 9182 89
imp 9167 9183
imp 9184 89
imp 9185 89
imp 243 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
= 5 4187
imp 9195 89
imp 4091 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9194 9201
spec 1215 112 2395
spec 9202 5 9203
mp 9160 9204 2395
= 127 1
= 5418 1
mp 9131 2395 2395
intro 9208
intro 9209
mp 9133 2395 9210
intro 9211
dne 9212
subst 2436 17 631 9213 2438
= 5418 4187
imp 4091 3255
imp 1801 9216
imp 5366 104
imp 1587 9218
all 9219
spec 9220 5 2395
spec 9217 1 9221
= 112 628
imp 9223 89
imp 1709 9224
mp 1709 2395 2395
intro 9226
intro 9227
mp 9225 2395 9228
intro 9229
dne 9230
mp 1709 9222 9231
mp 9119 2395 2395
intro 9233
intro 9234
mp 9133 2395 9235
intro 9236
dne 9237
mp 9119 9232 9238
refl 628
law 9240
subst 9215 5 1 9239 9241
subst 9207 631 17 9214 9242
mp 9223 2395 2395
intro 9244
intro 9245
mp 9225 2395 9246
intro 9247
dne 9248
subst 9206 628 17 9243 9249
mp 2408 2395 9250
intro 9251
gen 9252
mp 9136 9205 9253
intro 9254
dne 9255
mp 37 2395 9256
intro 9257
gen 9258
mp 9061 9130 9259
intro 9260
dne 9261
intro 9262
intro 9263
gen 9264
gen 9265
intro 9266
gen 9267
mp 9015 9055 9268
mp 1245 8951 9269
intro 9270
imp 9061 89
= 112 631
imp 9273 89
imp 9119 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
s 5418
= 7 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 5
= 112 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
imp 9293 89
all 9294
= 431 255
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 253 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
all 9305
spec 402 5 2395
spec 9306 1 9307
spec 400 112 9308
= 127 4187
imp 9310 89
imp 4091 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
spec 9314 1 2395
= 127 236
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 234 9322
imp 9323 89
= 575 255
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 253 9329
imp 9330 89
= 575 274
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 272 9336
imp 9337 89
imp 9331 9338
imp 957 9339
all 9340
all 9341
= 169 962
imp 9343 89
all 9344
imp 9345 89
+ 967 17
= 127 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9346 9352
imp 9353 89
imp 9354 89
imp 9342 9355
imp 9356 89
imp 9357 89
imp 9324 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
spec 9117 17 2395
s 5445
= 228 9365
imp 9366 89
all 9367
imp 9368 89
* 1 9365
+ 9370 51
= 112 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
* 266 127
s 9379
= 265 9380
imp 9381 89
all 9382
imp 9383 89
* 1 9380
+ 9385 263
= 431 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9384 9391
imp 9392 89
imp 807 9393
imp 1175 9394
all 9395
all 9396
imp 9397 9294
imp 9398 89
imp 9399 89
imp 9378 9400
imp 9401 89
spec 9361 5 2395
mp 9378 2395 2395
= 725 926
imp 9405 89
all 9406
imp 9407 89
= 7 447
imp 9409 89
all 9410
imp 9411 89
* 1 447
+ 9413 5
= 575 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9412 9419
imp 9420 89
+ 8791 1
s 365
* 9423 431
s 9424
= 9422 9425
imp 9426 89
all 9427
imp 9428 89
* 1 9425
+ 9430 8790
= 575 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9429 9436
imp 9437 89
imp 9421 9438
imp 9408 9439
* 266 575
s 9441
= 265 9442
imp 9443 89
all 9444
imp 9445 89
* 1 9442
+ 9447 263
= 582 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9446 9453
imp 9454 89
imp 591 9455
imp 9164 9456
all 9457
spec 9458 5 2395
spec 9440 1 9459
= 2703 990
imp 9461 89
all 9462
imp 9463 89
= 725 750
imp 9465 89
all 9466
imp 9467 89
= 5180 5
imp 9469 89
all 9470
imp 9471 89
imp 9472 3647
imp 9468 9473
spec 3656 575 3657
spec 9474 833 9475
mp 1175 9476 2395
spec 102 575 2395
mp 9464 9477 9478
mp 8955 9460 9479
mp 807 9480 2395
intro 9481
intro 9482
gen 9483
gen 9484
mp 9397 2395 9485
mp 9293 9486 2395
intro 9487
mp 9399 9404 9488
intro 9489
mp 9402 9403 9490
intro 9491
mp 9363 9364 9492
intro 9493
mp 9119 2395 9494
+ 1180 1
* 1446 17
s 9497
= 9496 9498
imp 9499 89
all 9500
imp 9501 89
* 1 9498
+ 9503 1179
= 112 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9502 9509
imp 9510 89
= 622 9498
imp 9512 89
all 9513
imp 9514 89
+ 9503 127
= 112 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9515 9521
imp 9522 89
* 2183 112
s 9524
= 889 9525
imp 9526 89
all 9527
imp 9528 89
* 1 9525
+ 9530 431
= 127 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
= 7 9525
imp 9539 89
all 9540
imp 9541 89
+ 9530 5
= 127 9543
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9542 9548
imp 9549 89
imp 9550 9206
imp 9538 9551
* 2321 127
s 9553
= 169 9554
imp 9555 89
all 9556
imp 9557 89
* 1 9554
+ 9559 17
= 431 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9558 9565
imp 9566 89
= 7 9554
imp 9568 89
all 9569
imp 9570 89
+ 9559 5
= 431 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 104
imp 9567 9580
all 9581
= 169 447
imp 9583 89
all 9584
imp 9585 89
+ 9413 17
= 575 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9421 104
imp 9594 9595
all 9596
all 9597
= 582 525
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 523 9603
imp 9604 89
= 582 677
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 676 9610
imp 9611 89
imp 9612 104
imp 9605 9613
all 9614
all 9615
all 9616
spec 690 17 2395
spec 9617 5 9618
spec 9598 621 9619
spec 9582 112 9620
spec 9552 631 9621
mp 9523 9622 2395
= 889 623
imp 9624 89
all 9625
imp 9626 89
= 2039 833
imp 9628 89
all 9629
imp 9630 89
s 5421
= 7 9632
imp 9633 89
all 9634
imp 9635 89
* 1 9632
+ 9637 5
= 127 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9636 9643
imp 9644 89
+ 962 1
= 9646 9525
imp 9647 89
all 9648
imp 9649 89
+ 9530 961
= 127 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
imp 9650 9656
imp 9657 89
imp 9645 9658
imp 9631 9659
imp 8955 9394
all 9661
spec 9662 127 2395
spec 9660 1 9663
spec 92 621 2395
mp 9627 9664 9665
mp 9293 9666 2395
mp 9511 9623 9667
mp 9273 9495 9668
intro 9669
mp 9276 9317 9670
intro 9671
mp 9316 2395 9672
intro 9673
gen 9674
mp 9295 9309 9675
intro 9676
dne 9677
intro 9678
mp 1159 2395 2395
intro 9680
intro 9681
mp 1161 2395 9682
intro 9683
dne 9684
mp 1159 9679 9685
intro 9686
mp 840 2395 2395
intro 9688
intro 9689
mp 1161 2395 9690
intro 9691
dne 9692
mp 840 9687 9693
intro 9694
mp 1162 2395 2395
intro 9696
intro 9697
mp 1164 2395 9698
intro 9699
dne 9700
mp 1162 9695 9701
intro 9702
mp 243 2395 2395
intro 9704
intro 9705
mp 1164 2395 9706
intro 9707
dne 9708
mp 243 9703 9709
intro 9710
mp 1165 9711 2395
mp 9279 2395 9712
intro 9713
gen 9714
mp 1167 2395 9715
intro 9716
dne 9717
mp 9272 2395 9718
intro 9719
gen 9720
mp 1170 2395 9721
intro 9722
dne 9723
intro 9724
gen 9725
gen 9726
mp 1216 9271 9727
intro 9728
= 5 51
= 17 51
= 622 9365
imp 9732 89
all 9733
imp 9734 89
+ 9370 127
= 112 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9735 9741
imp 9742 89
= 7 9365
imp 9744 89
all 9745
imp 9746 89
+ 9370 5
= 112 9748
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 9747 9753
imp 9754 89
imp 9755 2412
imp 9743 9756
s 5448
= 169 9758
imp 9759 89
all 9760
imp 9761 89
* 1 9758
+ 9763 17
= 127 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9762 9769
imp 9770 89
= 7 9758
imp 9772 89
all 9773
imp 9774 89
+ 9763 5
= 127 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
imp 9783 104
imp 9771 9784
all 9785
= 575 525
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 523 9791
imp 9792 89
= 575 677
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 676 9798
imp 9799 89
imp 9800 104
imp 9793 9801
all 9802
all 9803
all 9804
spec 690 5 2395
spec 9805 1 9806
spec 688 0 9807
spec 9786 17 9808
spec 9757 51 9809
mp 1132 9810 2395
mp 243 9811 2395
intro 9812
mp 1132 2395 2395
intro 9814
intro 9815
mp 1134 2395 9816
intro 9817
dne 9818
mp 1132 9813 9819
intro 9820
mp 285 2395 2395
intro 9822
intro 9823
mp 1134 2395 9824
intro 9825
dne 9826
mp 285 9821 9827
intro 9828
mp 1135 2395 2395
intro 9830
intro 9831
mp 1137 2395 9832
intro 9833
dne 9834
mp 1135 9829 9835
intro 9836
mp 1137 2395 9706
intro 9838
dne 9839
mp 243 9837 9840
intro 9841
mp 1138 9842 2395
mp 9731 2395 9843
intro 9844
gen 9845
mp 1140 2395 9846
intro 9847
dne 9848
mp 9730 2395 9849
intro 9850
gen 9851
mp 1143 2395 9852
intro 9853
dne 9854
intro 9855
gen 9856
mp 1147 9729 9857
intro 9858
spec 181 575 2395
= 2703 5
imp 9861 89
all 9862
imp 9863 89
= 2697 5
imp 9865 89
all 9866
imp 9867 89
imp 9864 9868
imp 2701 9869
= 2930 17
imp 9871 89
all 9872
imp 9873 89
= 2930 5
imp 9875 89
all 9876
imp 9877 89
imp 108 9878
imp 9874 9879
all 9880
spec 125 833 2395
spec 9881 431 9882
spec 9870 575 9883
mp 995 9884 2395
mp 1002 9885 8513
mp 3890 9860 9886
intro 9887
dne 9888
intro 9889
mp 997 2395 9890
+ 750 575
= 9892 783
imp 5366 2507
imp 9894 89
imp 9895 89
imp 2099 9896
imp 9897 89
imp 9898 89
imp 2075 9899
imp 9900 89
imp 9901 89
imp 9893 9902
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
spec 1102 112 2395
+ 582 431
= 9915 750
= 991 1281
imp 9917 89
all 9918
imp 9919 89
+ 1286 582
= 17 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9920 9926
imp 9927 89
imp 9928 89
imp 1278 9929
imp 9930 89
imp 9931 89
imp 243 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 5932 89
imp 4091 9941
imp 9942 89
imp 9943 89
imp 1341 9944
imp 9945 89
imp 9946 89
imp 9940 9947
imp 9948 89
imp 9949 89
imp 9916 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
spec 9911 17 2395
= 2005 582
= 2039 1316
imp 9961 89
all 9962
imp 9963 89
+ 1321 575
= 17 9965
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
imp 9964 9970
imp 9971 89
imp 9972 89
imp 1313 9973
imp 9974 89
imp 9975 89
imp 243 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 5799 89
imp 9119 9985
imp 9986 89
imp 9987 89
imp 917 9988
imp 9989 89
imp 9990 89
imp 9984 9991
imp 9992 89
imp 9993 89
imp 9960 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
spec 9956 5 2395
spec 9997 1 2395
mp 880 2395 2395
mp 917 2395 2395
mp 953 2395 2395
mp 989 8857 2395
intro 10005
mp 1420 10004 10006
intro 10007
mp 1747 10003 10008
intro 10009
mp 1750 10002 10010
intro 10011
mp 1753 10001 10012
intro 10013
mp 9999 10000 10014
intro 10015
mp 9958 9959 10016
intro 10017
mp 9913 9914 10018
intro 10019
intro 10020
mp 1105 9891 10021
intro 10022
intro 10023
intro 10024
intro 10025
intro 10026
intro 10027
gen 10028
gen 10029
gen 10030
gen 10031
gen 10032
gen 10033
gen 10034
mp 1120 9859 10035
intro 10036
imp 1171 89
all 10038
imp 10039 89
imp 877 10040
all 10041
imp 1144 89
all 10043
imp 10044 89
ind 877
spec 10043 51 2395
mp 297 10047 2395
intro 10048
mp 10045 10046 10049
imp 9009 89
all 10051
imp 10052 89
spec 10051 58 2395
* 623 112
s 10055
+ 10056 1
= 10057 8960
imp 10058 89
all 10059
imp 10060 89
+ 8965 10055
= 17 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10061 10067
imp 10068 89
imp 10069 89
imp 8958 10070
imp 10071 89
imp 10072 89
imp 243 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 1205 10081
spec 873 5 2395
spec 10082 1 10083
mp 832 10084 2395
mp 871 10054 10085
intro 10086
mp 10053 2395 10087
intro 10088
gen 10089
mp 876 2395 10090
intro 10091
dne 10092
intro 10093
gen 10094
mp 10042 10050 10095
mp 878 10037 10096
intro 10097
* 623 127
s 10099
+ 10100 1
= 10101 8960
imp 10102 89
all 10103
imp 10104 89
+ 8965 10099
= 17 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
imp 10113 89
imp 8958 10114
imp 10115 89
imp 10116 89
imp 243 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
* 833 431
s 10126
+ 10127 1
= 10128 9070
imp 10129 89
all 10130
imp 10131 89
+ 9075 10126
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
imp 10140 89
imp 9068 10141
imp 10142 89
imp 10143 89
imp 243 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
= 7 444
imp 10153 89
all 10154
imp 10155 89
* 1 444
+ 10157 5
= 575 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10156 10163
imp 10164 89
imp 10165 262
imp 9065 10166
all 10167
all 10168
imp 10169 89
imp 10140 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 591 262
imp 9164 10178
all 10179
all 10180
imp 10181 89
imp 9182 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
* 365 17
= 783 752
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 749 10196
imp 10197 89
imp 10198 262
imp 743 10199
all 10200
all 10201
imp 10202 89
imp 739 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
all 10211
all 10212
spec 775 5 2395
spec 10213 1 10214
spec 773 365 10215
spec 10190 10191 10216
* 990 575
s 10218
+ 10219 1
= 10220 9169
imp 10221 89
all 10222
imp 10223 89
+ 9174 10218
= 17 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10224 10230
imp 10231 89
imp 10232 89
imp 9167 10233
imp 10234 89
imp 10235 89
imp 243 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
* 926 582
s 10245
+ 10246 1
= 10247 4203
imp 10248 89
all 10249
imp 10250 89
+ 4208 10245
= 17 10252
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 10251 10257
imp 10258 89
imp 10259 89
imp 4198 10260
imp 10261 89
imp 10262 89
imp 243 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
= 112 236
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 234 10276
imp 10277 89
= 431 274
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 272 10283
imp 10284 89
imp 9302 10285
imp 9164 10286
all 10287
all 10288
= 112 10225
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 10224 10294
imp 10295 89
imp 10296 89
imp 10289 10297
imp 10298 89
imp 10299 89
imp 10278 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
spec 10269 5 2395
spec 10303 1 2395
= 228 9758
imp 10308 89
all 10309
imp 10310 89
+ 9763 51
= 127 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10311 10317
imp 10318 89
= 298 833
imp 10320 89
all 10321
imp 10322 89
= 298 990
imp 10324 89
all 10325
imp 10326 89
* 51 127
s 10328
= 7 10329
imp 10330 89
all 10331
imp 10332 89
* 1 10329
+ 10334 5
= 431 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10333 10340
imp 10341 89
imp 10342 9755
imp 10327 10343
spec 10168 0 2395
spec 10344 51 10345
spec 302 431 2395
mp 10323 10346 10347
mp 10319 10348 2395
mp 243 2395 10349
= 5 582
imp 10351 89
* 266 431
s 10353
= 265 10354
imp 10355 89
all 10356
imp 10357 89
* 1 10354
+ 10359 263
= 575 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10358 10365
imp 10366 89
+ 266 1
= 10368 926
imp 10369 89
all 10370
imp 10371 89
+ 9423 1
= 10373 890
imp 10374 89
all 10375
imp 10376 89
* 9423 575
s 10378
= 7 10379
imp 10380 89
all 10381
imp 10382 89
* 1 10379
+ 10384 5
= 582 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10383 10390
imp 10391 89
* 9423 127
s 10393
= 7 10394
imp 10395 89
all 10396
imp 10397 89
* 1 10394
+ 10399 5
= 431 10400
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 10398 10405
imp 10406 89
imp 10392 10407
imp 10377 10408
imp 759 10165
imp 4195 10410
all 10411
spec 10412 6 2395
spec 10409 58 10413
= 10373 6
imp 10415 89
all 10416
imp 10417 89
imp 3647 10418
spec 175 6 2395
spec 10419 582 10420
mp 957 10421 2395
mp 10372 10414 10422
= 725 783
imp 10424 89
all 10425
imp 10426 89
* 365 575
s 10428
= 7 10429
imp 10430 89
all 10431
imp 10432 89
* 1 10429
+ 10434 5
= 582 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 10433 10440
imp 10441 89
= 9422 10379
imp 10443 89
all 10444
imp 10445 89
+ 10384 8790
= 582 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10446 10452
imp 10453 89
imp 10442 10454
imp 10427 10455
* 266 582
s 10457
= 265 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 263
= 750 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
imp 759 10471
imp 922 10472
all 10473
spec 10474 5 2395
spec 10456 1 10475
mp 957 10476 2395
all 10412
imp 1849 793
all 10479
all 10480
= 725 890
imp 10482 89
all 10483
imp 10484 89
imp 684 10442
imp 10485 10486
imp 10481 10487
* 168 783
s 10489
= 7 10490
imp 10491 89
all 10492
imp 10493 89
* 1 10490
+ 10495 5
= 918 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10494 10501
imp 10502 89
imp 10503 759
imp 1386 10504
all 10505
all 10506
imp 10165 759
imp 4195 10508
imp 10507 10509
all 10510
* 168 918
s 10512
= 7 10513
imp 10514 89
all 10515
imp 10516 89
* 1 10513
+ 10518 5
= 881 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10517 10524
imp 10525 89
imp 10526 792
imp 574 10527
all 10528
all 10529
imp 591 792
imp 800 10531
imp 10530 10532
all 10533
all 10534
* 168 881
s 10536
= 7 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 5
= 1050 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
= 918 584
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 581 10555
imp 10556 89
imp 10550 10557
imp 574 10558
all 10559
all 10560
= 750 703
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 701 10566
imp 10567 89
imp 10568 10503
imp 800 10569
imp 10561 10570
all 10571
all 10572
all 10573
* 168 1050
s 10575
= 7 10576
imp 10577 89
all 10578
imp 10579 89
* 1 10576
+ 10581 5
= 1013 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10580 10587
imp 10588 89
imp 10589 591
imp 574 10590
all 10591
all 10592
imp 807 10526
imp 800 10594
imp 10593 10595
all 10596
all 10597
all 10598
all 10599
= 1042 785
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 782 10605
imp 10606 89
imp 10607 591
imp 574 10608
all 10609
all 10610
= 1050 584
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 581 10616
imp 10617 89
imp 807 10618
imp 800 10619
imp 10611 10620
all 10621
all 10622
all 10623
all 10624
all 10625
spec 816 431 2395
spec 10626 127 10627
spec 10600 112 10628
spec 10574 17 10629
spec 10535 990 10630
spec 10511 5 10631
spec 10488 1 10632
mp 10478 10633 2395
mp 9065 10634 2395
mp 262 10635 2395
mp 10165 10477 10636
mp 10367 10423 10637
intro 10638
= 25 750
imp 10640 89
all 10641
imp 10642 89
imp 3255 89
imp 10644 3647
imp 121 10645
spec 210 5 2395
spec 10646 582 10647
= 725 6
imp 10649 89
all 10650
imp 10651 89
imp 10652 121
spec 334 5 2395
spec 10653 582 10654
mp 9065 10655 2395
mp 10643 10648 10656
mp 10352 10657 2395
mp 957 10639 10658
mp 281 2395 10659
intro 10660
* 6 17
s 10662
+ 10663 1
s 6
* 10665 127
s 10666
= 10664 10667
imp 10668 89
all 10669
imp 10670 89
* 1 10667
+ 10672 10662
= 431 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10671 10678
imp 10679 89
subst 3142 5 582 2395 3414
+ 892 1
* 1853 127
s 10683
= 10682 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 891
= 431 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
= 7 4200
imp 10698 89
all 10699
imp 10700 89
* 1 4200
+ 10702 5
= 127 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10701 10708
imp 10709 89
= 991 4200
imp 10711 89
all 10712
imp 10713 89
+ 10702 582
= 127 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10714 10720
imp 10721 89
= 2697 4230
imp 10723 89
all 10724
imp 10725 89
* 1 4230
+ 10727 750
= 431 10728
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 10726 10733
imp 10734 89
= 7 4230
imp 10736 89
all 10737
imp 10738 89
+ 10727 5
= 431 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10739 10745
imp 10746 89
imp 10747 8599
imp 10735 10748
= 169 4257
imp 10750 89
all 10751
imp 10752 89
* 1 4257
+ 10754 17
= 575 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10753 10760
imp 10761 89
= 7 4257
imp 10763 89
all 10764
imp 10765 89
+ 10754 5
= 575 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 10766 10772
imp 10773 89
imp 10774 104
imp 10762 10775
all 10776
= 169 10429
imp 10778 89
all 10779
imp 10780 89
+ 10434 17
= 582 10782
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 10781 10787
imp 10788 89
imp 10442 104
imp 10789 10790
all 10791
all 10792
= 750 525
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 523 10798
imp 10799 89
= 750 677
imp 10801 89
all 10802
imp 10803 89
imp 10804 89
imp 676 10805
imp 10806 89
imp 10807 104
imp 10800 10808
all 10809
all 10810
all 10811
spec 690 112 2395
spec 10812 17 10813
spec 10793 582 10814
spec 10777 575 10815
spec 10749 1 10816
* 926 431
s 10818
= 991 10819
imp 10820 89
all 10821
imp 10822 89
* 1 10819
+ 10824 582
= 575 10825
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10823 10830
imp 10831 89
= 2697 926
imp 10833 89
all 10834
imp 10835 89
= 2930 890
imp 10837 89
all 10838
imp 10839 89
* 890 575
s 10841
= 7 10842
imp 10843 89
all 10844
imp 10845 89
* 1 10842
+ 10847 5
= 582 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10846 10853
imp 10854 89
imp 10855 10747
imp 10840 10856
spec 10412 582 2395
spec 10857 575 10858
spec 92 990 2395
mp 10836 10859 10860
mp 10832 10861 2395
mp 10722 10817 10862
= 169 488
imp 10864 89
all 10865
imp 10866 89
* 1 488
+ 10868 17
= 431 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10867 10874
imp 10875 89
subst 10876 5 582 2395 2395
mp 10710 10863 10877
subst 10697 575 1 10878 2395
subst 10680 582 5 10681 10879
mp 281 2395 10880
intro 10881
mp 10352 10661 10882
intro 10883
dne 10884
intro 10885
intro 10886
gen 10887
gen 10888
mp 9068 2395 10889
mp 10140 10890 2395
intro 10891
mp 10143 10350 10892
intro 10893
mp 10146 10307 10894
intro 10895
mp 10305 10306 10896
intro 10897
intro 10898
mp 10169 2395 2395
intro 10900
intro 10901
mp 10171 2395 10902
intro 10903
dne 10904
mp 10169 10899 10905
intro 10906
mp 10140 2395 2395
intro 10908
intro 10909
mp 10171 2395 10910
intro 10911
dne 10912
mp 10140 10907 10913
intro 10914
mp 10172 10915 2395
mp 10271 2395 10916
intro 10917
gen 10918
mp 10174 2395 10919
intro 10920
dne 10921
mp 10244 2395 10922
intro 10923
gen 10924
mp 10177 10217 10925
intro 10926
dne 10927
intro 10928
mp 739 2395 2395
intro 10930
intro 10931
mp 822 2395 10932
intro 10933
dne 10934
mp 739 10929 10935
intro 10936
mp 820 2395 2395
intro 10938
intro 10939
mp 822 2395 10940
intro 10941
dne 10942
mp 820 10937 10943
intro 10944
mp 823 2395 2395
intro 10946
intro 10947
mp 825 2395 10948
intro 10949
dne 10950
mp 823 10945 10951
intro 10952
mp 825 2395 9706
intro 10954
dne 10955
mp 243 10953 10956
intro 10957
mp 826 10958 2395
mp 10152 2395 10959
intro 10960
gen 10961
mp 828 2395 10962
intro 10963
dne 10964
mp 10125 2395 10965
intro 10966
gen 10967
mp 831 2395 10968
intro 10969
dne 10970
intro 10971
gen 10972
gen 10973
mp 874 10098 10974
intro 10975
* 365 582
s 10977
= 7 10978
imp 10979 89
all 10980
imp 10981 89
* 1 10978
+ 10983 5
= 750 10984
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 10982 10989
imp 10990 89
imp 10991 89
all 10992
imp 792 89
all 10994
imp 10995 89
= 918 255
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 253 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
all 11006
spec 402 575 2395
spec 11007 431 11008
spec 10996 5 11009
= 169 10978
imp 11011 89
all 11012
imp 11013 89
+ 10983 17
= 750 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11014 11020
imp 11021 89
* 621 750
s 11023
= 7 11024
imp 11025 89
all 11026
imp 11027 89
* 1 11024
+ 11029 5
= 783 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
imp 11028 11035
imp 11036 89
* 621 575
s 11038
= 169 11039
imp 11040 89
all 11041
imp 11042 89
* 1 11039
+ 11044 17
= 582 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 11043 11050
imp 11051 89
= 7 11039
imp 11053 89
all 11054
imp 11055 89
+ 11044 5
= 582 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 11056 11062
imp 11063 89
imp 11064 104
imp 11052 11065
* 623 582
s 11067
= 169 11068
imp 11069 89
all 11070
imp 11071 89
* 1 11068
+ 11073 17
= 750 11074
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11072 11079
imp 11080 89
= 7 11068
imp 11082 89
all 11083
imp 11084 89
+ 11073 5
= 750 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11085 11091
imp 11092 89
imp 11093 104
imp 11081 11094
all 11095
* 365 750
s 11097
= 169 11098
imp 11099 89
all 11100
imp 11101 89
* 1 11098
+ 11103 17
= 783 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 11102 11109
imp 11110 89
= 7 11098
imp 11112 89
all 11113
imp 11114 89
+ 11103 5
= 783 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 11123 104
imp 11111 11124
all 11125
all 11126
= 918 525
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 523 11132
imp 11133 89
= 918 677
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 676 11139
imp 11140 89
imp 11141 104
imp 11134 11142
all 11143
all 11144
all 11145
spec 690 431 2395
spec 11146 127 11147
spec 11127 17 11148
spec 11096 1 11149
spec 11066 5 11150
imp 11037 11064
imp 1380 11152
imp 743 10504
all 11154
spec 11155 17 2395
spec 11153 1 11156
mp 1843 11157 2395
mp 10991 11158 2395
mp 9421 11151 11159
mp 9594 11160 2395
subst 11037 1 5 11161 2395
mp 11022 2395 11162
intro 11163
gen 11164
mp 10993 11010 11165
intro 11166
dne 11167
intro 11168
intro 11169
intro 11170
gen 11171
gen 11172
gen 11173
gen 11174
gen 11175
gen 11176
gen 11177
mp 817 10976 11178
intro 11179
imp 430 350
imp 311 11181
all 11182
+ 431 17
+ 11184 1
= 11185 5
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11183 11190
imp 11191 89
imp 11192 89
imp 311 11193
imp 11194 89
imp 11195 89
all 11196
+ 1538 1
= 11198 5
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 353 11203
imp 11204 89
imp 11205 89
imp 311 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
spec 363 113 2395
spec 11211 5 11212
imp 792 262
imp 1175 11214
all 11215
all 11216
imp 11217 89
imp 1228 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 759 710
imp 743 11227
all 11228
all 11229
imp 11230 89
all 11231
= 2045 5
imp 11233 89
all 11234
imp 11235 89
imp 2430 350
imp 311 11237
all 11238
= 998 5
imp 11240 89
all 11241
imp 11242 89
imp 792 710
imp 1175 11244
all 11245
all 11246
imp 11247 89
all 11248
imp 11249 89
imp 11243 11250
imp 11239 11251
imp 311 11252
imp 10503 710
imp 574 11254
all 11255
all 11256
imp 11257 89
all 11258
imp 11259 89
imp 9864 11260
imp 353 11261
imp 311 11262
all 11263
= 881 584
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 581 11269
imp 11270 89
imp 11271 710
imp 574 11272
all 11273
all 11274
imp 11275 89
all 11276
imp 11277 89
imp 9472 11278
imp 353 11279
imp 311 11280
all 11281
all 11282
spec 723 127 2395
spec 11283 112 11284
spec 11264 17 11285
spec 11253 1 11286
mp 311 11287 2395
mp 11183 11288 2395
= 2045 11184
imp 11290 89
all 11291
imp 11292 89
= 998 1538
imp 11294 89
all 11295
imp 11296 89
imp 11202 11243
imp 11297 11298
= 2703 17
imp 11300 89
all 11301
imp 11302 89
imp 108 9864
imp 11303 11304
all 11305
spec 125 127 2395
spec 11306 5595 11307
spec 11299 1 11308
= 5595 5595
spec 11291 5 2395
refl 5595
law 11312
mp 11310 11311 11313
intro 11314
mp 11293 11309 11315
mp 11189 11316 2395
mp 11236 11289 11317
imp 10503 262
imp 957 11319
all 11320
all 11321
imp 11322 89
imp 3743 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
= 622 10056
imp 11332 89
all 11333
imp 11334 89
* 1 10056
+ 11336 127
= 5 11337
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 11335 11342
imp 11343 89
= 127 10158
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 10156 11349
imp 11350 89
= 112 10158
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 10156 11356
imp 11357 89
imp 11351 11358
imp 1175 11359
all 11360
all 11361
imp 11362 89
imp 11344 11363
imp 11364 89
imp 11365 89
all 11366
imp 2430 479
imp 311 11368
all 11369
= 8 575
imp 11371 89
all 11372
imp 11373 89
imp 11374 560
imp 311 11375
all 11376
* 833 127
s 11378
= 169 11379
imp 11380 89
all 11381
imp 11382 89
* 1 11379
+ 11384 17
= 5 11385
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11383 11390
imp 11391 89
= 431 584
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 581 11397
imp 11398 89
imp 11399 598
imp 957 11400
all 11401
all 11402
imp 11403 89
imp 11392 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 346 11409
imp 11377 11410
imp 556 11411
imp 346 435
imp 311 11413
all 11414
= 5 9587
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 9586 11420
imp 11421 89
= 575 752
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 749 11427
imp 11428 89
= 112 752
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 749 11434
imp 11435 89
imp 11429 11436
imp 574 11437
all 11438
all 11439
imp 11440 89
imp 11422 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 430 11446
imp 11415 11447
imp 426 11448
all 11449
spec 614 1 2395
spec 613 5 11451
spec 11450 112 11452
spec 11412 17 11453
mp 307 11454 2395
mp 11370 11455 2395
= 11198 17
imp 11457 89
all 11458
imp 11459 89
= 113 1538
imp 11461 89
all 11462
imp 11463 89
= 128 2537
imp 11465 89
all 11466
imp 11467 89
+ 2537 1
= 11469 5
imp 11470 89
all 11471
imp 11472 89
imp 11473 695
imp 11468 11474
= 2045 17
imp 11476 89
all 11477
imp 11478 89
imp 108 11236
imp 11479 11480
all 11481
spec 125 17 2395
spec 11482 11184 11483
spec 11475 5 11484
+ 17 431
= 11486 11184
spec 11462 431 2395
+ 1 112
= 113 11489
spec 15 17 2395
spec 11490 431 11491
mp 11487 11488 11492
intro 11493
mp 11464 11485 11494
mp 11460 11495 2395
mp 117 11456 11496
= 2039 1660
imp 11498 89
all 11499
imp 11500 89
+ 1665 575
= 17 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
imp 10526 262
imp 1655 11510
all 11511
all 11512
imp 11513 89
imp 11509 11514
imp 11515 89
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
spec 11520 1 2395
imp 792 11358
imp 1175 11524
all 11525
all 11526
imp 11527 89
imp 11344 11528
imp 11529 89
spec 11326 17 2395
mp 11344 2395 2395
= 431 10435
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 10433 11537
imp 11538 89
= 127 10435
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 10433 11544
imp 11545 89
imp 11539 11546
imp 9468 11547
= 431 752
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 749 11553
imp 11554 89
imp 11429 11555
imp 1655 11556
all 11557
spec 11558 5 2395
spec 11548 1 11559
mp 1175 11560 2395
* 365 783
s 11562
= 7 11563
imp 11564 89
all 11565
imp 11566 89
* 1 11563
+ 11568 5
= 918 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11567 11574
imp 11575 89
imp 11576 11539
imp 9468 11577
imp 10526 11429
imp 1655 11579
all 11580
spec 11581 5 2395
spec 11578 1 11582
mp 1175 11583 2395
mp 792 11584 2395
mp 11351 11561 11585
intro 11586
intro 11587
gen 11588
gen 11589
mp 11527 11532 11590
intro 11591
mp 11530 11531 11592
intro 11593
mp 11328 11523 11594
intro 11595
intro 11596
mp 11362 2395 2395
intro 11598
intro 11599
mp 11364 2395 11600
intro 11601
dne 11602
mp 11362 11597 11603
intro 11604
intro 11532
intro 11606
mp 11364 2395 11607
intro 11608
dne 11609
mp 11344 11605 11610
intro 11611
mp 11365 11612 2395
mp 11522 2395 11613
intro 11614
gen 11615
mp 11367 11497 11616
intro 11617
dne 11618
mp 11331 2395 11619
intro 11620
gen 11621
mp 11232 11318 11622
intro 11623
dne 11624
intro 11625
mp 11189 2395 2395
intro 11627
intro 11628
mp 11191 2395 11629
intro 11630
dne 11631
mp 11189 11626 11632
intro 11633
mp 11183 2395 2395
intro 11635
intro 11636
mp 11191 2395 11637
intro 11638
dne 11639
mp 11183 11634 11640
intro 11641
mp 11192 2395 2395
intro 11643
intro 11644
mp 11194 2395 11645
intro 11646
dne 11647
mp 11192 11642 11648
intro 11649
mp 311 2395 2395
intro 11651
intro 11652
mp 11194 2395 11653
intro 11654
dne 11655
mp 311 11650 11656
intro 11657
mp 11195 11658 2395
mp 11226 2395 11659
intro 11660
gen 11661
mp 11197 11213 11662
intro 11663
dne 11664
gen 11665
gen 11666
gen 11667
gen 11668
mp 776 11180 11669
intro 11670
= 169 127
imp 11672 89
all 11673
imp 11674 89
imp 759 11358
imp 11675 11676
all 11677
all 11678
imp 11679 89
all 11680
imp 11681 89
imp 346 11682
all 11683
spec 11683 5 2395
spec 92 5 2395
mp 3692 11685 11686
intro 11687
= 169 621
imp 11689 89
all 11690
imp 11691 89
imp 11692 11676
all 11693
all 11694
imp 11695 89
all 11696
imp 11697 89
imp 486 11698
imp 11683 11699
all 11700
= 2 17
imp 11702 89
all 11703
imp 11704 89
imp 247 711
all 11706
all 11707
imp 11708 89
all 11709
imp 11710 89
imp 11705 11711
ind 11683
= 0 255
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 253 11718
imp 11719 89
imp 10165 11720
imp 247 11721
all 11722
all 11723
spec 11709 0 2395
= 725 0
imp 11726 89
all 11727
imp 11728 89
imp 97 3647
imp 11729 11730
spec 3656 0 3657
spec 11731 5 11732
mp 247 11733 2395
spec 97 5 2395
mp 11705 11734 11735
mp 3642 3643 11736
intro 11737
dne 11738
intro 11739
intro 11740
gen 11741
gen 11742
mp 11724 11725 11743
intro 11744
intro 11745
mp 11712 11713 11746
mp 346 2395 2395
= 169 623
imp 11749 89
all 11750
imp 11751 89
imp 792 598
imp 11752 11753
all 11754
all 11755
imp 11756 89
all 11757
imp 11758 89
imp 10442 89
all 11760
imp 759 89
all 11762
imp 11763 89
= 783 255
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 253 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
all 11774
spec 402 431 2395
spec 11775 127 11776
spec 11764 5 11777
imp 10503 11436
imp 837 11779
all 11780
all 11781
imp 11782 89
all 11783
imp 11784 89
* 621 431
s 11786
= 169 11787
imp 11788 89
all 11789
imp 11790 89
* 1 11787
+ 11792 17
= 5 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11791 11798
imp 11799 89
imp 11555 11436
imp 743 11801
all 11802
all 11803
imp 11804 89
imp 11800 11805
imp 11806 89
imp 11807 89
all 11808
= 298 431
imp 11810 89
all 11811
imp 11812 89
= 59 575
imp 11814 89
all 11815
imp 11816 89
imp 2430 11817
imp 311 11818
all 11819
* 623 575
s 11821
= 169 11822
imp 11823 89
all 11824
imp 11825 89
* 1 11822
+ 11827 17
= 5 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 11826 11833
imp 11834 89
= 575 785
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 782 11840
imp 11841 89
= 112 785
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 782 11847
imp 11848 89
imp 11842 11849
imp 1175 11850
all 11851
all 11852
imp 11853 89
imp 11835 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 2430 11859
imp 11820 11860
imp 11813 11861
= 298 575
imp 11863 89
all 11864
imp 11865 89
= 59 582
imp 11867 89
all 11868
imp 11869 89
imp 346 11870
imp 311 11871
all 11872
= 5 11015
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11014 11878
imp 11879 89
= 582 10496
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 10494 11885
imp 11886 89
= 112 10496
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 10494 11892
imp 11893 89
imp 11887 11894
imp 574 11895
all 11896
all 11897
imp 11898 89
imp 11880 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
imp 11374 11904
imp 11873 11905
imp 11866 11906
all 11907
= 750 584
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 581 11913
imp 11914 89
imp 11915 598
imp 574 11916
all 11917
all 11918
imp 11919 89
imp 570 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 346 11925
imp 563 11926
imp 556 11927
all 11928
all 11929
spec 614 5 2395
spec 11930 112 11931
spec 11908 17 11932
spec 11862 1 11933
mp 426 11934 2395
= 8 582
imp 11936 89
all 11937
imp 11938 89
imp 11939 11817
imp 311 11940
spec 11941 1 2395
mp 311 11942 2395
= 128 575
imp 11944 89
all 11945
imp 11946 89
= 25 431
imp 11948 89
all 11949
imp 11950 89
imp 11236 108
imp 11951 11952
spec 125 1 2395
spec 124 112 11954
spec 11953 431 11955
mp 430 11956 2395
mp 11947 11957 2395
mp 11374 11943 11958
intro 11959
intro 11960
gen 11961
mp 438 11935 11962
= 2703 127
imp 11964 89
all 11965
imp 11966 89
imp 9472 108
imp 10643 11968
spec 124 575 11954
spec 11969 112 11970
* 621 582
s 11972
= 7 11973
imp 11974 89
all 11975
imp 11976 89
* 1 11973
+ 11978 5
= 750 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11977 11984
imp 11985 89
= 8 750
imp 11987 89
all 11988
imp 11989 89
imp 11986 11990
= 8 783
imp 11992 89
all 11993
imp 11994 89
imp 792 11995
all 11996
= 8 918
imp 11998 89
all 11999
imp 12000 89
imp 11003 12001
all 12002
all 12003
spec 619 575 2395
spec 12004 431 12005
spec 11997 17 12006
spec 11991 1 12007
mp 10442 12008 2395
mp 11939 11971 12009
mp 11967 12010 2395
mp 430 11963 12011
imp 10526 11849
imp 8955 12013
all 12014
all 12015
imp 12016 89
all 12017
imp 12018 89
spec 12017 1 2395
= 5 431
imp 12021 89
= 575 11116
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 11115 12027
imp 12028 89
= 127 11116
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 11115 12034
imp 12035 89
imp 12029 12036
imp 2298 12037
= 431 10496
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 10494 12043
imp 12044 89
imp 11887 12045
imp 957 12046
all 12047
spec 12048 5 2395
spec 12038 1 12049
mp 743 12050 2395
* 365 918
s 12052
= 7 12053
imp 12054 89
all 12055
imp 12056 89
* 1 12053
+ 12058 5
= 881 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12057 12064
imp 12065 89
imp 12066 12029
imp 2298 12067
imp 10550 11887
imp 957 12069
all 12070
spec 12071 5 2395
spec 12068 1 12072
mp 743 12073 2395
mp 10503 12074 2395
mp 11555 12051 12075
intro 12076
spec 10646 431 10647
spec 10653 431 10654
mp 837 12079 2395
mp 3428 12078 12080
mp 12022 12081 2395
mp 743 12077 12082
mp 11436 2395 12083
intro 12084
* 6 750
s 12086
= 169 12087
imp 12088 89
all 12089
imp 12090 89
* 1 12087
+ 12092 17
= 127 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12091 12098
imp 12099 89
subst 3142 5 431 2395 3414
* 833 783
s 12102
= 7 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 5
= 918 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
* 990 750
s 12117
= 7 12118
imp 12119 89
all 12120
imp 12121 89
* 1 12118
+ 12123 5
= 127 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12122 12129
imp 12130 89
= 622 12103
imp 12132 89
all 12133
imp 12134 89
+ 12108 127
= 918 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12135 12141
imp 12142 89
* 990 918
s 12144
= 889 12145
imp 12146 89
all 12147
imp 12148 89
* 1 12145
+ 12150 431
= 881 12151
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 12149 12156
imp 12157 89
= 7 12145
imp 12159 89
all 12160
imp 12161 89
+ 12150 5
= 881 12163
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 12162 12168
imp 12169 89
imp 12170 9206
imp 12158 12171
* 926 881
s 12173
= 169 12174
imp 12175 89
all 12176
imp 12177 89
* 1 12174
+ 12179 17
= 1050 12180
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 12178 12185
imp 12186 89
= 7 12174
imp 12188 89
all 12189
imp 12190 89
+ 12179 5
= 1050 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 104
imp 12187 12200
all 12201
* 365 1050
s 12203
= 169 12204
imp 12205 89
all 12206
imp 12207 89
* 1 12204
+ 12209 17
= 1013 12210
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 12208 12215
imp 12216 89
= 7 12204
imp 12218 89
all 12219
imp 12220 89
+ 12209 5
= 1013 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 12221 12227
imp 12228 89
imp 12229 104
imp 12217 12230
all 12231
all 12232
= 1042 525
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 523 12238
imp 12239 89
= 1042 677
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 676 12245
imp 12246 89
imp 12247 104
imp 12240 12248
all 12249
all 12250
all 12251
spec 690 783 2395
spec 12252 750 12253
spec 12233 431 12254
spec 12202 112 12255
spec 12172 1 12256
mp 12143 12257 2395
mp 12116 12258 2395
subst 12131 112 1 12259 2395
intro 12260
* 6 918
s 12262
= 169 12263
imp 12264 89
all 12265
imp 12266 89
* 1 12263
+ 12268 17
= 881 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
subst 8639 431 5 12101 8700
subst 12276 5 431 12277 2395
mp 12116 12261 12278
subst 12100 431 5 12101 12279
mp 11436 2395 12280
intro 12281
mp 12022 12085 12282
intro 12283
dne 12284
intro 12285
intro 12286
gen 12287
gen 12288
mp 11782 12020 12289
intro 12290
intro 12291
mp 11804 2395 2395
intro 12293
intro 12294
mp 11806 2395 12295
intro 12296
dne 12297
mp 11804 12292 12298
intro 12299
mp 11800 2395 2395
intro 12301
intro 12302
mp 11806 2395 12303
intro 12304
dne 12305
mp 11800 12300 12306
intro 12307
mp 11807 12308 2395
mp 12019 2395 12309
intro 12310
gen 12311
mp 11809 12012 12312
intro 12313
dne 12314
mp 11785 2395 12315
intro 12316
gen 12317
mp 11761 11778 12318
intro 12319
dne 12320
mp 11759 2395 12321
intro 12322
gen 12323
mp 11681 11748 12324
intro 12325
dne 12326
intro 12327
= 25 168
imp 12329 89
all 12330
imp 12331 89
imp 186 108
imp 12332 12333
spec 124 193 11954
spec 12334 17 12335
spec 102 1 2395
mp 102 12336 12337
mp 486 12338 2395
mp 346 12328 12339
intro 12340
intro 12341
gen 12342
mp 11701 11747 12343
mp 11684 11688 12344
intro 12345
intro 12346
intro 12347
gen 12348
gen 12349
gen 12350
gen 12351
mp 724 11671 12352
intro 12353
+ 533 5
= 12355 431
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 676 12360
imp 12361 89
+ 533 17
= 12363 431
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 523 12368
imp 12369 89
= 725 11787
imp 12371 89
all 12372
imp 12373 89
* 11787 1
+ 12375 112
= 12376 575
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12374 12381
imp 12382 89
= 7 11787
imp 12384 89
all 12385
imp 12386 89
+ 12375 5
= 12388 575
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
imp 12395 3255
imp 12383 12396
* 11822 1
+ 12398 17
= 12399 582
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 11826 12404
imp 12405 89
= 7 11822
imp 12407 89
all 12408
imp 12409 89
+ 12398 5
= 12411 582
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 12410 12416
imp 12417 89
imp 12418 104
imp 12406 12419
all 12420
= 647 750
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 646 12426
imp 12427 89
= 371 750
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 369 12433
imp 12434 89
imp 12435 104
imp 12428 12436
all 12437
all 12438
spec 666 127 2395
spec 12439 248 12440
spec 12421 5 12441
spec 12397 1 12442
+ 11792 5
= 575 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12387 12449
imp 12450 89
imp 12451 12395
* 577 1
+ 12453 5
= 12454 582
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 581 12459
imp 12460 89
imp 591 12461
all 12462
= 750 255
imp 12464 89
all 12465
imp 12466 89
imp 12467 89
imp 253 12468
imp 12469 89
= 385 750
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 253 12475
imp 12476 89
imp 12470 12477
all 12478
all 12479
spec 671 127 2395
spec 12480 112 12481
spec 12463 17 12482
spec 12452 5 12483
mp 532 12484 2395
mp 12370 12443 12485
spec 12452 1 12483
mp 684 12487 2395
mp 12362 12486 12488
intro 12489
intro 12490
gen 12491
gen 12492
gen 12493
gen 12494
gen 12495
mp 691 12354 12496
intro 12497
mp 253 2395 2395
intro 12499
intro 12500
mp 261 2395 12501
intro 12502
dne 12503
mp 253 2395 12504
mp 259 2395 2395
intro 12506
intro 12507
mp 261 2395 12508
intro 12509
dne 12510
spec 12365 1 2395
* 491 5
+ 12513 17
= 12514 1
subst 8704 127 255 2395 8843
= 12514 42
= 533 524
spec 66 249 2395
spec 12518 1 12519
refl 385
law 12521
subst 12517 384 254 12520 12522
subst 12515 255 127 12516 12523
mp 386 12512 12524
intro 12525
mp 12367 2395 12526
intro 12527
gen 12528
mp 258 12511 12529
intro 12530
dne 12531
mp 389 12505 12532
intro 12533
intro 12534
gen 12535
gen 12536
gen 12537
gen 12538
mp 672 12498 12539
intro 12540
imp 633 89
all 12542
+ 628 17
= 629 12544
= 8819 11489
= 127 112
imp 12546 12547
spec 8827 17 8828
spec 12548 628 12549
+ 5418 127
= 12551 1
+ 4187 112
+ 5418 112
= 12553 12554
imp 346 3255
imp 121 12556
spec 214 5 2395
spec 12557 1 12558
= 725 623
imp 12560 89
all 12561
imp 12562 89
= 622 833
imp 12564 89
all 12565
imp 12566 89
+ 1179 112
= 12568 575
+ 4187 127
= 12570 575
imp 12571 204
imp 12569 12572
imp 12567 12573
= 889 990
imp 12575 89
all 12576
imp 12577 89
+ 961 127
= 12579 582
+ 6360 431
= 12581 582
imp 12582 204
imp 12580 12583
imp 12578 12584
all 12585
= 2039 926
imp 12587 89
all 12588
imp 12589 89
+ 1659 431
= 12591 750
+ 5678 17
= 12593 750
imp 12594 204
imp 12592 12595
imp 12590 12596
all 12597
all 12598
+ 927 112
= 12600 783
* 926 1
+ 12602 17
= 12603 783
imp 12604 204
imp 12601 12605
imp 3037 12606
all 12607
all 12608
all 12609
= 629 918
= 632 918
imp 12612 204
imp 12611 12613
imp 627 12614
all 12615
all 12616
all 12617
all 12618
spec 641 431 2395
spec 12619 127 12620
spec 12610 17 12621
spec 12599 112 12622
spec 12586 1 12623
spec 12574 5 12624
mp 12563 12625 2395
mp 633 12626 2395
mp 630 12627 2395
mp 108 12559 12628
= 12551 575
= 12553 575
imp 12631 346
imp 12630 12632
imp 2193 12633
+ 961 431
= 12635 582
+ 6360 127
= 12637 582
imp 12638 204
imp 12636 12639
imp 2665 12640
all 12641
+ 1659 575
= 12643 750
imp 12644 12595
imp 2862 12645
all 12646
all 12647
spec 12610 112 12621
spec 12648 17 12649
spec 12642 5 12650
spec 12634 1 12651
mp 627 12652 2395
mp 630 12653 2395
mp 633 12654 2395
mp 204 12629 12655
subst 3142 5 1 12656 3414
subst 3417 1 5 12657 3470
refl 12544
law 12659
subst 12555 5 1 12658 12660
= 1 12568
refl 632
law 12663
subst 12662 632 431 2395 12664
subst 8688 632 12544 12661 12665
subst 12552 431 12544 12666 2395
mp 12545 12550 12667
mp 2408 2395 12668
intro 12669
gen 12670
mp 12543 2395 12671
intro 12672
dne 12673
mp 37 2395 12674
intro 12675
gen 12676
mp 650 2395 12677
intro 12678
dne 12679
intro 12680
mp 658 2395 2395
intro 12682
intro 12683
mp 660 2395 12684
intro 12685
dne 12686
mp 658 12681 12687
intro 12688
mp 369 2395 2395
intro 12690
intro 12691
mp 660 2395 12692
intro 12693
dne 12694
mp 369 12689 12695
intro 12696
mp 661 12697 2395
intro 12698
mp 651 2395 2395
intro 12700
intro 12701
mp 653 2395 12702
intro 12703
dne 12704
mp 651 12699 12705
intro 12706
mp 646 2395 2395
intro 12708
intro 12709
mp 653 2395 12710
intro 12711
dne 12712
mp 646 12707 12713
intro 12714
mp 654 12715 2395
intro 12716
intro 12717
gen 12718
gen 12719
gen 12720
gen 12721
mp 667 12541 12722
intro 12723
s 12551
+ 12725 1
= 12726 12551
imp 12727 89
all 12728
imp 12729 89
spec 181 629 2395
+ 12568 1
= 12732 12551
imp 12733 89
all 12734
imp 12735 89
= 12726 12568
imp 12737 89
all 12738
imp 12739 89
+ 5421 431
s 12741
+ 12742 1
+ 5417 127
= 12743 12744
imp 12745 89
all 12746
imp 12747 89
+ 12744 1
= 12749 5
imp 12750 89
all 12751
imp 12752 89
= 12743 5
imp 12754 89
all 12755
imp 12756 89
imp 12753 12757
imp 12748 12758
* 990 127
+ 12760 575
s 12761
+ 12762 1
= 12763 17
imp 12764 89
all 12765
imp 12766 89
= 12763 5
imp 12768 89
all 12769
imp 12770 89
imp 108 12771
imp 12767 12772
all 12773
s 629
spec 125 12775 2395
spec 12774 632 12776
spec 12759 629 12777
+ 5418 623
+ 12779 1
= 12780 12568
imp 12781 89
all 12782
imp 12783 89
= 12726 12779
imp 12785 89
all 12786
imp 12787 89
+ 5421 833
= 12743 12789
imp 12790 89
all 12791
imp 12792 89
+ 12789 1
= 12794 5
imp 12795 89
all 12796
imp 12797 89
imp 12798 12757
imp 12793 12799
+ 628 621
spec 12774 12801 12776
spec 12800 632 12802
+ 5418 621
+ 12804 1
= 12805 12779
imp 12806 89
all 12807
imp 12808 89
= 12726 12804
imp 12810 89
all 12811
imp 12812 89
+ 5421 623
= 12743 12814
imp 12815 89
all 12816
imp 12817 89
+ 12814 1
= 12819 5
imp 12820 89
all 12821
imp 12822 89
imp 12823 12757
imp 12818 12824
+ 628 365
spec 12774 12826 12776
spec 12825 12801 12827
= 12775 12826
= 12725 1
imp 12830 12757
spec 110 12775 2395
spec 12831 12826 12832
= 1 12804
addS 628 112
law 12835
refl 12826
law 12837
subst 12834 12826 12775 12836 12838
mp 12829 12833 12839
mp 12813 12828 12840
+ 5418 1
= 12842 5418
imp 12843 89
all 12844
imp 12845 89
+ 5421 1
= 12847 5421
imp 12848 89
all 12849
imp 12850 89
+ 5421 5
= 12819 12852
imp 12853 89
all 12854
imp 12855 89
imp 2425 12856
imp 12851 12857
+ 12760 1
= 12859 12760
imp 12860 89
all 12861
imp 12862 89
+ 12760 17
+ 12864 1
+ 12760 5
= 12865 12866
imp 12867 89
all 12868
imp 12869 89
imp 108 12870
imp 12863 12871
all 12872
+ 10818 1
= 12874 112
imp 12875 89
all 12876
imp 12877 89
+ 10818 17
+ 12879 1
= 12880 135
imp 12881 89
all 12882
imp 12883 89
imp 108 12884
imp 12878 12885
all 12886
all 12887
spec 144 628 2395
spec 12888 628 12889
spec 12873 365 12890
spec 12858 621 12891
spec 92 628 2395
mp 12846 12892 12893
mp 627 12894 2395
mp 12809 12841 12895
mp 12788 12803 12896
+ 1179 1
= 12898 12568
imp 12899 89
all 12900
imp 12901 89
= 12780 1179
imp 12903 89
all 12904
imp 12905 89
= 12794 5417
imp 12907 89
all 12908
imp 12909 89
+ 5417 1
= 12911 5
imp 12912 89
all 12913
imp 12914 89
imp 12915 12798
imp 12910 12916
+ 12760 990
+ 12918 1
= 12919 17
imp 12920 89
all 12921
imp 12922 89
= 12919 5
imp 12924 89
all 12925
imp 12926 89
imp 108 12927
imp 12923 12928
all 12929
spec 125 12801 2395
spec 12930 631 12931
spec 12917 632 12932
* 623 168
+ 12934 1
= 12935 1179
imp 12936 89
all 12937
imp 12938 89
= 12780 12934
imp 12940 89
all 12941
imp 12942 89
* 833 365
= 12794 12944
imp 12945 89
all 12946
imp 12947 89
+ 12944 1
= 12949 5
imp 12950 89
all 12951
imp 12952 89
imp 12953 12798
imp 12948 12954
* 621 6
spec 12930 12956 12931
spec 12955 631 12957
= 12801 12956
= 12779 1
imp 12960 12798
spec 110 12801 2395
spec 12961 12956 12962
= 1 12934
mulS 621 5
law 12965
refl 12956
law 12967
subst 12964 12956 12801 12966 12968
mp 12959 12963 12969
mp 12943 12958 12970
= 12949 961
imp 12972 89
all 12973
imp 12974 89
imp 3647 12975
imp 9631 12976
= 991 990
imp 12978 89
all 12979
imp 12980 89
+ 4190 1
= 12982 1659
imp 12983 89
all 12984
imp 12985 89
imp 108 12986
imp 12981 12987
all 12988
= 2697 112
imp 12990 89
all 12991
imp 12992 89
* 926 17
+ 12994 1
= 12995 148
imp 12996 89
all 12997
imp 12998 89
imp 108 12999
imp 12993 13000
all 13001
all 13002
spec 157 621 2395
spec 13003 621 13004
spec 12989 6 13005
spec 12977 1 13006
mp 9627 13007 9665
mp 186 13008 2395
mp 12939 12971 13009
mp 12906 12933 13010
= 632 632
spec 12900 17 2395
mp 13012 13013 12664
intro 13014
mp 12902 13011 13015
mp 12784 12897 13016
mp 12740 12778 13017
= 632 629
= 12568 1
imp 13020 12753
spec 110 632 2395
spec 13021 629 13022
= 1 12551
refl 629
law 13025
subst 13024 629 431 2395 13026
subst 13020 431 629 13027 2395
mp 13019 13023 13028
mp 12736 13018 13029
mp 12730 12731 13030
intro 13031
imp 204 89
spec 221 1 2395
spec 220 5 13034
mp 13033 13035 2395
mp 186 13032 13036
intro 13037
dne 13038
intro 13039
intro 13040
intro 13041
gen 13042
gen 13043
gen 13044
gen 13045
gen 13046
gen 13047
mp 642 12724 13048
intro 13049
+ 5 254
= 13051 127
spec 11949 254 2395
* 5 491
+ 17 13054
= 13055 1
= 25 42
spec 15 5 2395
spec 13057 254 13058
subst 13056 255 127 12516 13059
mp 13052 13053 13060
intro 13061
mp 11951 2395 13062
intro 13063
gen 13064
mp 258 12511 13065
intro 13066
dne 13067
intro 13068
gen 13069
gen 13070
gen 13071
gen 13072
mp 620 13050 13073
intro 13074
* 6 431
s 13076
* 13077 1
* 11787 17
s 13079
= 13078 13080
imp 13081 89
all 13082
imp 13083 89
imp 3385 13084
all 13085
imp 13086 89
all 13087
imp 204 435
imp 311 13089
all 13090
* 6 575
s 13092
* 13093 1
* 10429 17
s 13095
= 13094 13096
imp 13097 89
all 13098
imp 13099 89
imp 486 13100
all 13101
imp 13102 89
all 13103
imp 13104 89
imp 13091 13105
imp 426 13106
spec 505 17 2395
spec 13107 5 13108
mp 556 13109 2395
mp 563 13110 2395
+ 11792 112
= 5 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 12374 13117
imp 13118 89
imp 759 11436
imp 743 13120
all 13121
all 13122
imp 13123 89
imp 13119 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
s 12513
* 490 431
+ 13131 17
* 13130 13132
+ 431 13133
= 13134 525
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 523 13139
imp 13140 89
* 11822 112
s 13142
* 11821 582
+ 13144 127
* 13143 13145
+ 582 13146
= 13147 584
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 581 13152
imp 13153 89
imp 591 13154
imp 574 13155
all 13156
all 13157
imp 13158 89
imp 13141 13159
imp 13160 89
s 384
* 248 127
+ 13163 5
* 13162 13164
+ 127 13165
spec 13127 13166 2395
= 25 490
imp 13168 89
all 13169
imp 13170 89
imp 121 10652
spec 175 5 2395
spec 13172 248 13173
= 128 490
imp 13175 89
all 13176
imp 13177 89
= 25 127
imp 13179 89
all 13180
imp 13181 89
= 113 431
imp 13183 89
all 13184
imp 13185 89
imp 11236 121
imp 13186 13187
= 128 17
imp 13189 89
all 13190
imp 13191 89
imp 108 695
imp 13192 13193
all 13194
spec 125 5 2395
spec 13195 112 13196
spec 13188 248 13197
mp 13182 13198 2395
+ 10328 1
= 13200 490
imp 13201 89
all 13202
imp 13203 89
= 128 10328
imp 13205 89
all 13206
imp 13207 89
* 51 431
= 2045 13209
imp 13210 89
all 13211
imp 13212 89
+ 13209 1
= 13214 5
imp 13215 89
all 13216
imp 13217 89
imp 13218 11236
imp 13213 13219
= 998 17
imp 13221 89
all 13222
imp 13223 89
imp 108 11243
imp 13224 13225
all 13226
spec 125 112 2395
spec 13227 5448 13228
spec 13220 248 13229
= 112 5448
imp 9206 11236
spec 110 112 2395
spec 13232 5448 13233
= 1 10328
spec 56 112 2395
refl 5448
law 13237
subst 13235 5448 112 13236 13238
mp 13231 13234 13239
mp 13208 13230 13240
= 298 365
imp 13242 89
all 13243
imp 13244 89
= 298 621
imp 13246 89
all 13247
imp 13248 89
= 13214 628
imp 13250 89
all 13251
imp 13252 89
imp 11236 13253
imp 13249 13254
= 298 623
imp 13256 89
all 13257
imp 13258 89
+ 5445 1
= 13260 1179
imp 13261 89
all 13262
imp 13263 89
imp 108 13264
imp 13259 13265
all 13266
= 13260 148
imp 13268 89
all 13269
imp 13270 89
imp 108 13271
imp 556 13272
all 13273
all 13274
spec 157 51 2395
spec 13275 168 13276
spec 13267 112 13277
spec 13255 112 13278
spec 302 17 2395
mp 13245 13279 13280
spec 92 112 2395
mp 3207 13281 13282
mp 13204 13241 13283
mp 13178 13199 13284
mp 13171 13174 13285
mp 523 2395 13286
* 1 13164
+ 13288 127
* 13289 249
+ 13290 5
= 13166 13291
spec 13136 13289 2395
s 533
* 13294 13132
+ 431 13295
* 1 13132
+ 13297 431
* 13298 491
+ 13299 17
= 13296 13300
s 12375
* 11786 575
+ 13303 5
* 13302 13304
+ 575 13305
* 1 13304
+ 13307 575
* 13308 11787
+ 13309 5
= 13306 13310
all 13311
s 12398
* 11821 17
+ 13314 5
* 13313 13315
+ 17 13316
* 1 13315
+ 13318 17
* 13319 11822
+ 13320 5
= 13317 13321
all 13322
all 13323
spec 518 248 2395
spec 13324 127 13325
spec 13312 5 13326
spec 13301 1 13327
mp 13292 13293 13328
intro 13329
mp 13138 13287 13330
intro 13331
mp 13141 2395 13332
= 12453 13146
imp 13334 89
all 13335
imp 13336 89
* 10978 1
= 13338 5
imp 13339 89
all 13340
imp 13341 89
+ 750 5
= 13343 11015
imp 13344 89
all 13345
imp 13346 89
imp 13347 89
imp 11014 13348
imp 13349 89
imp 13342 13350
imp 11022 13351
+ 13303 112
* 13080 13353
= 169 11024
imp 13355 89
all 13356
imp 13357 89
+ 11029 17
= 783 13359
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 13358 13364
imp 13365 89
* 11024 1
= 13367 5
imp 13368 89
all 13369
imp 13370 89
+ 783 5
= 13372 13359
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13358 13377
imp 13378 89
imp 13371 13379
imp 13366 13380
all 13381
= 169 11563
imp 13383 89
all 13384
imp 13385 89
+ 11568 17
= 918 13387
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 13386 13392
imp 13393 89
* 11563 1
= 13395 5
imp 13396 89
all 13397
imp 13398 89
+ 918 5
= 13400 13387
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13386 13405
imp 13406 89
imp 13399 13407
imp 13394 13408
all 13409
all 13410
= 881 525
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 523 13416
imp 13417 89
+ 881 5
= 13419 525
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 523 13424
imp 13425 89
imp 537 13426
imp 13418 13427
all 13428
all 13429
all 13430
spec 551 575 2395
spec 13431 431 13432
spec 13411 5 13433
spec 13382 1 13434
spec 13352 13354 13435
mp 591 13436 2395
= 12453 13143
imp 13438 89
all 13439
imp 13440 89
* 833 582
s 13442
* 13443 127
s 13444
= 13338 13445
imp 13446 89
all 13447
imp 13448 89
* 13445 5
= 13338 13450
imp 13451 89
all 13452
imp 13453 89
imp 13449 13454
= 13367 17
imp 13456 89
all 13457
imp 13458 89
= 13367 69
imp 13460 89
all 13461
imp 13462 89
imp 13459 13463
all 13464
spec 331 13077 2395
spec 13465 13080 13466
spec 13455 13353 13467
= 7 575
imp 13469 89
all 13470
imp 13471 89
* 6 582
s 13473
* 13474 1
= 13475 13445
imp 13476 89
all 13477
imp 13478 89
imp 13472 13479
spec 13480 5 2395
mp 574 13481 2395
mp 13441 13468 13482
mp 13337 13437 13483
intro 13484
intro 13485
gen 13486
gen 13487
mp 13158 13333 13488
intro 13489
mp 13161 13167 13490
intro 13491
mp 13129 2395 13492
intro 13493
gen 13494
mp 13088 13111 13495
intro 13496
dne 13497
intro 13498
intro 13499
intro 13500
gen 13501
gen 13502
gen 13503
gen 13504
mp 615 13075 13505
intro 13506
mp 523 2395 2395
intro 13508
intro 13509
mp 531 2395 13510
intro 13511
dne 13512
mp 523 2395 13513
mp 529 2395 2395
intro 13515
intro 13516
mp 531 2395 13517
intro 13518
dne 13519
+ 575 17
= 13521 13112
imp 13522 89
all 13523
imp 13524 89
= 12375 17
imp 13526 89
all 13527
+ 11827 127
= 1270 13529
imp 13530 89
all 13531
imp 13532 89
* 8 11787
+ 13534 112
= 13521 13535
spec 13531 8 2395
* 18 11822
+ 13538 127
= 11489 13539
* 5 11787
+ 13541 112
subst 8526 575 13542 2395 8635
* 17 11822
+ 13544 127
+ 13545 1
= 13546 13539
* 11822 5
= 1 13548
refl 12375
law 13550
subst 13549 12375 17 2395 13551
subst 2436 17 12375 13552 2438
+ 13545 13548
= 13554 1
* 1 6629
+ 7148 112
+ 6630 13557
+ 5 13558
+ 7181 13559
+ 13556 13560
+ 1 13561
= 1 13539
= 13539 1
+ 6630 7148
+ 5 13565
+ 7181 13566
+ 13556 13567
+ 1 13568
+ 13569 112
+ 6651 5433
+ 17 13571
+ 7183 13572
+ 7914 13573
+ 5 13574
+ 13575 127
= 13576 1
+ 13568 112
+ 1 13578
+ 13574 127
+ 5 13580
= 13581 8
= 13580 1
+ 13567 112
+ 13556 13584
+ 13573 127
+ 7914 13586
+ 7914 1
= 13587 13588
= 13586 1
+ 13566 112
+ 7181 13591
+ 13572 127
+ 7183 13593
+ 7183 1
= 13594 13595
= 13593 1
+ 13565 112
+ 5 13598
+ 13571 127
+ 17 13600
= 13601 25
+ 13571 1
+ 5433 1
+ 6651 13604
= 13603 13605
+ 6788 5
+ 13607 1
+ 6788 8
= 13608 13609
all 13610
spec 23 6630 2395
spec 13611 7148 13612
spec 13606 112 13613
refl 13599
law 13615
subst 13602 13598 13558 13614 13616
+ 13572 1
+ 17 13603
= 13618 13619
+ 112 8
= 159 13621
all 13622
spec 23 5 2395
spec 13623 13565 13624
spec 13620 112 13625
subst 13597 13599 13559 13617 13626
refl 13592
law 13628
subst 13596 13591 13559 13627 13629
+ 13573 1
+ 7183 13618
= 13631 13632
+ 7329 5
+ 13634 1
+ 7329 8
= 13635 13636
all 13637
spec 23 7181 2395
spec 13638 13566 13639
spec 13633 112 13640
subst 13590 13592 13560 13630 13641
refl 13585
law 13643
subst 13589 13584 13560 13642 13644
+ 13574 1
+ 7914 13631
= 13646 13647
+ 7921 5
+ 13649 1
+ 7921 8
= 13650 13651
all 13652
spec 23 13556 2395
spec 13653 13567 13654
spec 13648 112 13655
subst 13583 13585 13561 13645 13656
refl 13579
law 13658
subst 13582 13578 13561 13657 13659
+ 13575 1
+ 5 13646
= 13661 13662
spec 23 1 2395
spec 22 13568 13664
spec 13663 112 13665
subst 13577 13579 13562 13660 13666
= 13539 8819
= 13538 1
+ 6629 431
+ 51 13670
* 13 13671
+ 5 17
+ 6621 575
+ 51 13674
* 13673 13675
= 13676 1
+ 13556 7181
+ 1 13678
+ 13679 13566
+ 7914 7183
+ 5 13681
+ 13682 13572
= 13683 1
+ 13678 13566
+ 1 13685
+ 13681 13572
+ 5 13687
= 13688 8
+ 13681 1
+ 7914 13595
= 13690 13691
spec 13653 7181 13654
spec 13692 13566 13693
refl 13686
law 13695
subst 13689 13685 13568 13694 13696
+ 13682 1
+ 5 13690
= 13698 13699
spec 22 13678 13664
spec 13700 13566 13701
subst 13684 13686 13569 13697 13702
* 1 13671
* 5 13671
+ 13704 13705
* 5 13675
* 17 13675
+ 13707 13708
= 13709 1
+ 13679 13705
+ 13682 13708
= 13712 13698
= 13708 1
* 5 13670
+ 3985 13715
* 17 51
* 17 13674
+ 13717 13718
= 13719 1
+ 5 13715
+ 17 13718
= 13722 25
+ 6621 1
* 17 13724
+ 6651 70
= 13725 13726
spec 7862 6629 7863
spec 13727 431 13728
refl 13721
law 13730
subst 13723 13715 13565 13729 13731
+ 1 13718
= 13719 13733
spec 53 5 2395
refl 13716
law 13736
subst 13734 3985 5 13735 13737
subst 13720 13721 13566 13732 13738
* 17 298
+ 13717 70
= 13740 13741
spec 7862 51 7863
spec 13742 13670 13743
subst 13714 13716 13566 13739 13744
refl 13711
law 13746
subst 13713 13705 13566 13745 13747
+ 1 13708
= 13709 13749
= 13707 1
* 1 13670
+ 52 13752
* 5 13674
+ 3985 13754
= 13755 1
+ 1 13752
+ 5 13754
= 13758 8
* 5 13724
+ 7914 59
= 13760 13761
spec 74 1 2395
spec 73 6629 13763
spec 13762 431 13764
refl 13757
law 13766
subst 13759 13752 13678 13765 13767
+ 1 13754
= 13755 13769
refl 13753
law 13771
subst 13770 52 1 3988 13772
subst 13756 13757 13679 13768 13773
* 5 298
+ 3985 59
= 13775 13776
spec 73 51 13763
spec 13777 13670 13778
subst 13751 13753 13679 13774 13779
refl 13706
law 13781
subst 13750 13704 13679 13780 13782
subst 13710 13711 13680 13748 13783
* 13673 1
+ 59 70
= 13785 13786
spec 80 1 2395
spec 79 5 13788
spec 13787 13671 13789
subst 13677 13706 13680 13784 13790
subst 13677 13680 13569 13703 13791
* 13 11787
* 13673 11822
= 13794 13785
= 11822 1
+ 13670 51
+ 13674 51
= 13798 1
+ 6629 5167
+ 6621 298
+ 51 13724
= 13801 13802
+ 6653 8
+ 6653 1
+ 5 13805
= 13804 13806
all 13807
spec 34 6629 2395
spec 13808 51 13809
spec 13803 431 13810
+ 6629 5197
+ 6621 5062
= 13813 13724
refl 13812
law 13815
subst 13814 5197 5167 5200 13816
+ 13674 1
+ 6621 998
= 13818 13819
+ 6653 5
+ 13821 1
= 13822 13804
all 13823
spec 23 6629 2395
spec 13824 431 13825
spec 13820 51 13826
subst 13799 13812 13800 13817 13827
subst 13799 13800 13671 13811 13828
s 13670
= 1 13798
+ 13670 0
s 13832
+ 13674 0
s 13834
= 13835 193
add0 13670
law 13837
refl 13833
law 13839
subst 13836 13832 13670 13838 13840
addS 13670 0
law 13842
subst 13799 13833 13830 13841 13843
refl 13797
law 13845
subst 13831 13797 13830 13844 13846
= 11822 193
= 11821 1
+ 51 127
* 13850 431
* 5167 575
= 13852 1
+ 431 6629
spec 5198 6629 5199
+ 13209 6629
* 51 575
+ 13857 6621
+ 1 6621
= 13858 13859
spec 56 431 2395
refl 13856
law 13862
subst 13860 13209 431 13861 13863
= 7869 7871
spec 5523 127 5524
spec 13865 431 13866
subst 13853 13856 13854 13864 13867
subst 13853 13854 13670 13855 13868
= 11821 5488
= 623 1
+ 127 51
spec 8323 51 8324
= 1 5197
= 5197 1
s 3811
= 5204 193
add0 127
law 13878
refl 13876
law 13880
subst 13877 3811 127 13879 13881
addS 127 0
law 13883
subst 13875 13876 621 13882 13884
refl 13872
law 13886
subst 13874 13872 621 13885 13887
subst 13871 13872 13850 13873 13888
refl 11786
law 13890
subst 13870 621 13850 13889 13891
subst 13849 13851 13670 13869 13892
refl 11787
law 13894
subst 13848 11786 13670 13893 13895
subst 13796 13830 13797 13847 13896
subst 13796 13797 13671 13829 13897
refl 13793
law 13899
subst 13795 11787 13671 13898 13900
= 13538 11827
spec 13057 1 13058
refl 13534
law 13904
subst 13902 8 13 13903 13905
subst 13669 13793 13672 13901 13906
subst 13669 13672 13569 13792 13907
refl 13535
law 13909
subst 13668 13534 13569 13908 13910
subst 13564 13570 13562 13667 13911
subst 13563 13535 13562 13912 13910
+ 13559 13679
+ 5433 127
+ 6651 13915
+ 17 13916
+ 13917 13682
= 13918 1
+ 7181 13558
+ 13556 13920
+ 1 13921
+ 5 13922
+ 7183 13916
+ 7914 13924
+ 5 13925
+ 17 13926
= 13927 1
+ 5 13921
+ 1 13929
+ 17 13925
+ 5 13931
= 13932 8
= 13931 1
+ 5 13920
+ 13556 13935
+ 17 13924
+ 7914 13937
= 13938 13588
+ 17 13595
+ 7183 25
= 13940 13941
+ 5 113
= 13621 13943
all 13944
spec 34 5 2395
spec 13945 7181 13946
spec 13942 13558 13947
refl 13936
law 13949
subst 13939 13935 13560 13948 13950
+ 17 13588
+ 7914 25
= 13952 13953
spec 13945 13556 13946
spec 13954 13920 13955
subst 13934 13936 13561 13951 13956
refl 13930
law 13958
subst 13933 13929 13561 13957 13959
spec 13945 1 13946
spec 32 13921 13961
subst 13928 13930 13562 13960 13962
+ 13558 13679
+ 5 13964
+ 13916 13682
+ 17 13966
= 13967 25
= 13966 1
+ 7181 13557
+ 13556 13970
+ 1 13971
+ 6630 13972
+ 7183 13915
+ 7914 13974
+ 5 13975
+ 6651 13976
= 13977 1
+ 6630 13971
+ 1 13979
+ 6651 13975
+ 5 13981
= 13982 8
= 13981 1
+ 6630 13970
+ 13556 13985
+ 6651 13974
+ 7914 13987
= 13988 13588
+ 6651 13595
+ 6651 1
+ 7183 13991
= 13990 13992
+ 6788 1
+ 5 13994
= 13609 13995
all 13996
spec 34 6630 2395
spec 13997 7181 13998
spec 13993 13557 13999
refl 13986
law 14001
subst 13989 13985 13920 14000 14002
+ 6651 13588
+ 7914 13991
= 14004 14005
spec 13997 13556 13998
spec 14006 13970 14007
subst 13984 13986 13921 14003 14008
refl 13980
law 14010
subst 13983 13979 13921 14009 14011
+ 6651 8
+ 5 13991
= 14013 14014
spec 13997 1 13998
spec 14015 13971 14016
subst 13978 13980 13922 14012 14017
+ 13557 13679
+ 6630 14019
+ 13915 13682
+ 6651 14021
= 14022 13991
= 14021 1
+ 7181 112
+ 13556 14025
+ 1 14026
+ 7148 14027
+ 7183 127
+ 7914 14029
+ 5 14030
+ 5433 14031
= 14032 1
+ 7148 14026
+ 1 14034
+ 5433 14030
+ 5 14036
= 14037 8
= 14036 1
+ 7148 14025
+ 13556 14040
+ 5433 14029
+ 7914 14042
= 14043 13588
+ 5433 13595
+ 7183 13604
= 14045 14046
+ 5553 8
+ 5 5569
= 14048 14049
all 14050
spec 34 7148 2395
spec 14051 7181 14052
spec 14047 112 14053
refl 14041
law 14055
subst 14044 14040 13970 14054 14056
+ 5433 13588
+ 7914 13604
= 14058 14059
spec 14051 13556 14052
spec 14060 14025 14061
subst 14039 14041 13971 14057 14062
refl 14035
law 14064
subst 14038 14034 13971 14063 14065
+ 5433 8
+ 5 13604
= 14067 14068
spec 14051 1 14052
spec 14069 14026 14070
subst 14033 14035 13972 14066 14071
+ 112 13679
+ 7148 14073
+ 127 13682
+ 5433 14075
= 14076 13604
= 14075 1
+ 112 13678
+ 1 14079
+ 127 13681
+ 5 14081
= 14082 8
= 14081 1
+ 112 7181
+ 13556 14085
+ 127 7183
+ 7914 14087
= 14088 13588
= 128 8819
spec 15 112 2395
spec 14090 7181 14091
refl 14086
law 14093
subst 14089 14085 14025 14092 14094
+ 127 13588
+ 7914 128
= 14096 14097
+ 431 8
+ 5 2045
= 14099 14100
all 14101
spec 34 112 2395
spec 14102 13556 14103
spec 14098 7181 14104
subst 14084 14086 14026 14095 14105
refl 14080
law 14107
subst 14083 14079 14026 14106 14108
+ 5 128
= 5597 14110
spec 14102 1 14103
spec 14111 13678 14112
subst 14078 14080 14027 14109 14113
refl 14074
law 14115
subst 14077 14073 14027 14114 14116
+ 13915 1
+ 5433 128
= 14118 14119
+ 5553 5
+ 14121 1
= 14122 14048
all 14123
spec 23 7148 2395
spec 14124 112 14125
spec 14120 13679 14126
subst 14024 14074 14028 14117 14127
subst 14024 14028 13972 14072 14128
refl 14020
law 14130
subst 14023 14019 13972 14129 14131
+ 13916 1
+ 6651 14118
= 14133 14134
spec 13611 13557 13612
spec 14135 13679 14136
subst 13969 14020 13973 14132 14137
subst 13969 13973 13922 14018 14138
refl 13965
law 14140
subst 13968 13964 13922 14139 14141
+ 13917 1
+ 17 14133
= 14143 14144
spec 13623 13558 13624
spec 14145 13679 14146
subst 13919 13965 13923 14142 14147
subst 13919 13923 13562 13963 14148
+ 13559 12375
+ 13917 13548
= 14151 14143
= 13548 1
* 13671 1
* 13675 5
= 14155 1
* 13670 1
+ 55 14157
* 13674 5
+ 229 14159
= 14160 1
+ 1 14157
+ 5 14159
= 14163 8
= 14159 1
* 6629 1
+ 14166 7190
* 6621 5
+ 14168 7192
= 14169 1
+ 13556 7190
+ 7914 7192
= 14172 13588
refl 14171
law 14174
subst 14173 7190 7181 7196 14175
= 14169 7878
= 14168 1
* 127 7181
* 431 7183
= 14180 1
* 7232 431
* 7148 1
* 5 7190
= 14183 14184
spec 85 127 7187
spec 14185 431 14186
* 7131 431
* 7112 575
= 14189 5488
= 7190 7181
spec 66 127 2395
spec 14191 1 14192
refl 14188
law 14194
subst 14190 7131 7232 14193 14195
= 1 14189
spec 7580 1 7581
spec 7115 431 14198
subst 14197 14188 14179 14199 14195
subst 14181 14188 14182 14196 14200
subst 14181 14182 13556 14187 14201
* 127 7190
* 431 7192
= 14204 7190
refl 14203
law 14206
subst 14205 7190 7181 7196 14207
spec 8088 1 8089
subst 14178 14203 14179 14208 14209
subst 14178 14179 13556 14202 14210
refl 14167
law 14212
subst 14177 14166 13556 14211 14213
subst 14170 14171 13678 14176 14214
* 13674 1
+ 8086 5487
= 14216 14217
* 13821 1
+ 8112 59
= 14219 14220
all 14221
spec 80 6629 2395
spec 14222 431 14223
spec 14218 1 14224
subst 14165 14167 13678 14215 14225
refl 14162
law 14227
subst 14164 14157 13678 14226 14228
+ 1 14159
= 14160 14230
refl 14158
law 14232
subst 14231 55 1 7880 14233
subst 14161 14162 13679 14229 14234
* 13675 1
+ 55 14216
= 14236 14237
spec 5523 13670 5524
spec 14238 1 14239
subst 14156 14158 13679 14235 14240
= 13548 64
subst 14242 11787 13671 13898 13551
subst 14153 14154 13679 14241 14243
refl 14150
law 14245
subst 14152 12375 13679 14244 14246
+ 1 13548
= 13554 14248
= 13545 1
= 13545 8819
= 13544 1
= 13544 70
refl 13541
law 14254
subst 14253 11787 13671 13898 14255
subst 14252 13705 13566 13745 14256
refl 13542
law 14258
subst 14251 13541 13566 14257 14259
subst 14250 13591 13559 13627 14260
+ 13542 12375
refl 14262
law 14263
subst 14249 13542 13559 14261 14264
subst 13555 14150 13914 14247 14265
subst 13555 13914 13562 14149 14266
subst 13555 13562 13535 13913 14267
subst 13547 12375 17 13553 14268
subst 13540 13542 575 13543 14269
mp 13536 13537 14270
intro 14271
mp 13533 2395 14272
intro 14273
gen 14274
mp 13528 2395 14275
intro 14276
dne 14277
mp 13525 2395 14278
intro 14279
gen 14280
mp 528 13520 14281
intro 14282
dne 14283
mp 542 13514 14284
intro 14285
intro 14286
intro 14287
gen 14288
gen 14289
gen 14290
gen 14291
gen 14292
mp 552 13507 14293
intro 14294
+ 8519 17
* 726 14296
+ 112 14297
= 14298 1
* 1 7391
* 112 112
* 17 14301
* 1 14302
+ 17 7391
+ 5 14304
+ 14303 14305
+ 14300 14306
+ 6617 14307
+ 64 14308
* 5 14296
+ 14310 112
* 14311 621
+ 14312 17
= 1 14313
= 14313 1
+ 14303 14304
+ 14300 14316
+ 6617 14317
+ 64 14318
+ 14319 5
* 112 127
* 5 14321
* 127 127
* 112 14323
* 5 14324
+ 112 14321
+ 14325 14326
+ 14322 14327
+ 6664 14328
+ 7328 14329
+ 14330 17
= 14331 1
+ 14318 5
+ 64 14333
+ 14329 17
+ 7328 14335
= 14336 7415
= 14335 1
+ 14317 5
+ 6617 14339
+ 14328 17
+ 6664 14341
= 14342 6693
= 14341 1
+ 14316 5
+ 14300 14345
+ 14327 17
+ 14322 14347
+ 14322 1
= 14348 14349
= 14347 1
+ 14304 5
+ 14303 14352
+ 14326 17
+ 14325 14354
+ 14325 1
= 14355 14356
= 14354 1
+ 5 7391
+ 17 14359
+ 112 25
+ 17 113
= 14361 14362
all 14111
spec 34 17 2395
spec 14364 5 14365
spec 14363 7391 14366
+ 17 7392
+ 14321 17
+ 112 14369
= 14370 113
+ 14321 1
+ 1 14321
= 14372 14373
spec 15 7391 2395
spec 14374 5 14375
refl 14368
law 14377
subst 14371 7392 14359 14376 14378
+ 14326 1
+ 112 14372
= 14380 14381
spec 5599 7391 5600
spec 14382 5 14383
subst 14358 14368 14360 14379 14384
subst 14358 14360 14305 14367 14385
refl 14353
law 14387
subst 14357 14352 14305 14386 14388
+ 14327 1
+ 14325 14380
= 14390 14391
* 431 431
* 127 14393
* 17 14394
+ 14395 5
+ 14396 1
+ 14395 8
= 14397 14398
all 14399
spec 23 14303 2395
spec 14400 14304 14401
spec 14392 5 14402
subst 14351 14353 14306 14389 14403
refl 14346
law 14405
subst 14350 14345 14306 14404 14406
+ 14328 1
+ 14322 14390
= 14408 14409
* 17 6629
+ 14411 5
+ 14412 1
+ 14411 8
= 14413 14414
all 14415
spec 23 14300 2395
spec 14416 14316 14417
spec 14410 5 14418
subst 14344 14346 14307 14407 14419
refl 14340
law 14421
subst 14343 14339 14307 14420 14422
+ 14329 1
+ 6664 14408
= 14424 14425
spec 7069 14317 7070
spec 14426 5 14427
subst 14338 14340 14308 14423 14428
refl 14334
law 14430
subst 14337 14333 14308 14429 14431
+ 14330 1
+ 7328 14424
= 14433 14434
spec 8343 14318 8344
spec 14435 5 14436
subst 14332 14334 14309 14432 14437
= 14313 42
= 14312 1
+ 14300 17
+ 64 14441
+ 51 112
* 14442 14443
+ 14322 112
+ 7328 14445
* 14446 13850
= 14447 1
+ 64 6617
+ 14449 14317
+ 7328 6664
+ 14451 1
+ 7328 6693
= 14452 14453
spec 8343 6617 8344
spec 14454 14317 14455
* 64 14443
* 14441 14443
+ 14457 14458
* 7328 13850
* 14445 13850
+ 14460 14461
= 14462 1
+ 14449 14458
+ 14451 14461
= 14465 14452
= 14461 1
+ 14300 14303
+ 14468 14304
+ 14322 14325
+ 14470 1
+ 14322 14356
= 14471 14472
spec 14416 14303 14417
spec 14473 14304 14474
* 14300 14443
* 17 14443
+ 14476 14477
* 14322 13850
* 112 13850
+ 14479 14480
= 14481 1
+ 14468 14477
+ 14470 14480
= 14484 14471
= 14480 1
+ 13717 7391
* 112 51
+ 14488 14321
= 14489 14373
spec 53 17 2395
refl 14487
law 14492
subst 14490 13717 17 14491 14493
* 112 298
+ 14488 320
= 14495 14496
* 127 8
* 127 5
+ 14499 7131
= 14498 14500
all 14501
spec 74 17 2395
spec 14502 51 14503
spec 14497 112 14504
subst 14486 14487 14304 14494 14505
refl 14483
law 14507
subst 14485 14477 14304 14506 14508
+ 1 14480
= 14481 14510
= 14479 1
* 14300 51
* 14300 112
+ 14513 14514
* 14322 51
* 14322 127
+ 14516 14517
= 14518 1
+ 14300 14514
+ 14322 14517
= 14521 14349
= 14517 1
* 7391 112
* 1 14524
* 14321 127
* 5 14526
= 14527 59
* 14321 1
* 112 7131
= 14529 14530
* 14499 1
* 127 59
= 14532 14533
all 14534
spec 86 17 2395
spec 14535 112 14536
spec 14531 112 14537
refl 14525
law 14539
subst 14528 14524 14302 14538 14540
* 14322 1
* 5 14529
= 14542 14543
spec 85 7391 7187
spec 14544 112 14545
subst 14523 14525 14303 14541 14546
refl 14520
law 14548
subst 14522 14514 14303 14547 14549
+ 1 14517
= 14518 14551
spec 53 14300 2395
refl 14515
law 14554
subst 14552 14513 14300 14553 14555
subst 14519 14520 14468 14550 14556
* 14322 298
+ 14516 14542
= 14558 14559
* 14411 8
* 14411 5
* 14411 1
+ 14562 14563
= 14561 14564
all 14565
spec 74 14300 2395
spec 14566 51 14567
spec 14560 112 14568
subst 14512 14515 14468 14557 14569
refl 14478
law 14571
subst 14511 14476 14468 14570 14572
subst 14482 14483 14469 14509 14573
* 14445 1
+ 14542 320
= 14575 14576
* 14412 1
+ 14563 59
= 14578 14579
all 14580
spec 80 14300 2395
spec 14581 17 14582
spec 14577 14443 14583
subst 14467 14478 14469 14574 14584
subst 14467 14469 14317 14475 14585
refl 14464
law 14587
subst 14466 14458 14317 14586 14588
+ 1 14461
= 14462 14590
= 14460 1
* 64 51
+ 14593 7334
* 7328 51
+ 14595 7337
= 14596 1
+ 64 7334
+ 7328 7337
= 14599 7415
refl 14598
law 14601
subst 14600 7334 6617 7383 14602
+ 1 7337
= 14596 14604
spec 53 64 2395
refl 14594
law 14607
subst 14605 14593 64 14606 14608
subst 14597 14598 14449 14603 14609
* 7328 298
+ 14595 7379
= 14611 14612
spec 8303 51 8304
spec 14613 112 14614
subst 14592 14594 14449 14610 14615
refl 14459
law 14617
subst 14591 14457 14449 14616 14618
subst 14463 14464 14450 14589 14619
* 14446 1
+ 7379 14575
= 14621 14622
spec 7397 14441 7398
spec 14623 14443 14624
subst 14448 14459 14450 14620 14625
subst 14448 14450 14319 14456 14626
* 14442 365
* 14446 621
= 14629 14621
= 621 1
+ 112 51
spec 14090 51 14091
= 1 13872
= 13872 1
s 3730
= 13876 193
add0 112
law 14638
refl 14636
law 14640
subst 14637 3730 112 14639 14641
addS 112 0
law 14643
subst 14635 14636 365 14642 14644
refl 14632
law 14646
subst 14634 14632 365 14645 14647
subst 14631 14632 14443 14633 14648
refl 14628
law 14650
subst 14630 365 14443 14649 14651
* 1 621
= 14312 14653
= 14311 1
+ 64 14300
+ 14656 17
+ 7328 14322
+ 14658 1
+ 7328 14349
= 14659 14660
spec 8343 14300 8344
spec 14661 17 14662
= 14311 11489
= 14310 1
* 1 14359
* 5 25
+ 7328 59
= 14667 14668
spec 73 5 13763
spec 14669 7391 14670
= 14310 59
= 14296 1
= 14296 42
= 7131 7232
spec 66 112 2395
spec 14675 17 14676
refl 508
law 14678
subst 14674 415 7391 14677 14679
subst 14673 7392 14359 14376 14680
refl 511
law 14682
subst 14672 508 14359 14681 14683
subst 14665 14666 14656 14671 14684
refl 512
law 14686
subst 14664 511 14656 14685 14687
subst 14655 14657 14442 14663 14688
refl 513
law 14690
subst 14654 512 14442 14689 14691
subst 14440 14628 14444 14652 14692
subst 14440 14444 14319 14627 14693
refl 514
law 14695
subst 14439 513 14319 14694 14696
subst 14315 14320 14309 14438 14697
subst 14314 514 14309 14698 14696
+ 14303 14359
+ 14300 14700
+ 6617 14701
+ 64 14702
+ 17 14703
+ 17 14321
+ 14325 14705
+ 14322 14706
+ 6664 14707
+ 7328 14708
+ 112 14709
= 14710 1
+ 17 14702
+ 64 14712
+ 112 14708
+ 7328 14714
= 14715 7415
= 14714 1
+ 17 14701
+ 6617 14718
+ 112 14707
+ 6664 14720
= 14721 6693
= 14720 1
+ 17 14700
+ 14300 14724
+ 112 14706
+ 14322 14726
= 14727 14349
= 14726 1
+ 14303 14360
+ 112 14705
+ 14325 14731
= 14732 14356
refl 14730
law 14734
subst 14733 14360 14305 14367 14735
+ 112 14356
+ 14325 113
= 14737 14738
spec 14364 14303 14365
spec 14739 14359 14740
subst 14729 14730 14306 14736 14741
refl 14725
law 14743
subst 14728 14724 14306 14742 14744
+ 112 14349
+ 14322 113
= 14746 14747
spec 14364 14300 14365
spec 14748 14700 14749
subst 14723 14725 14307 14745 14750
refl 14719
law 14752
subst 14722 14718 14307 14751 14753
+ 112 6693
+ 6664 113
= 14755 14756
spec 14364 6617 14365
spec 14757 14701 14758
subst 14717 14719 14308 14754 14759
refl 14713
law 14761
subst 14716 14712 14308 14760 14762
+ 112 7415
+ 7328 113
= 14764 14765
spec 14364 64 14365
spec 14766 14702 14767
subst 14711 14713 14309 14763 14768
= 14298 113
= 14297 1
+ 1 5543
+ 51 14772
* 14773 14359
+ 5 6627
+ 51 14775
* 14776 14705
= 14777 1
+ 6617 14468
+ 64 14779
+ 14359 14780
+ 6664 14470
+ 7328 14782
+ 14705 14783
= 14784 1
+ 14303 7391
+ 14300 14786
+ 6617 14787
+ 64 14788
+ 5 14789
+ 14325 14321
+ 14322 14791
+ 6664 14792
+ 7328 14793
+ 17 14794
= 14795 1
+ 5 14788
+ 64 14797
+ 17 14793
+ 7328 14799
= 14800 7415
= 14799 1
+ 5 14787
+ 6617 14803
+ 17 14792
+ 6664 14805
= 14806 6693
= 14805 1
+ 5 14786
+ 14300 14809
+ 17 14791
+ 14322 14811
= 14812 14349
+ 17 14356
+ 14325 25
= 14814 14815
spec 13945 14303 13946
spec 14816 7391 14817
refl 14810
law 14819
subst 14813 14809 14700 14818 14820
+ 17 14349
+ 14322 25
= 14822 14823
spec 13945 14300 13946
spec 14824 14786 14825
subst 14808 14810 14701 14821 14826
refl 14804
law 14828
subst 14807 14803 14701 14827 14829
+ 17 6693
+ 6664 25
= 14831 14832
spec 13945 6617 13946
spec 14833 14787 14834
subst 14802 14804 14702 14830 14835
refl 14798
law 14837
subst 14801 14797 14702 14836 14838
+ 17 7415
+ 7328 25
= 14840 14841
spec 13945 64 13946
spec 14842 14788 14843
subst 14796 14798 14703 14839 14844
+ 7391 14780
+ 5 14846
+ 14321 14783
+ 17 14848
= 14849 25
= 14848 1
+ 7391 14779
+ 64 14852
+ 14321 14782
+ 7328 14854
= 14855 7415
= 14854 1
+ 7391 14468
+ 6617 14858
+ 14321 14470
+ 6664 14860
= 14861 6693
= 14860 1
+ 7391 14303
+ 14300 14864
+ 14321 14325
+ 14322 14866
= 14867 14349
spec 14374 14303 14375
refl 14865
law 14870
subst 14868 14864 14786 14869 14871
+ 14321 14349
+ 14322 14372
= 14873 14874
+ 6629 8
+ 6629 1
+ 5 14877
= 14876 14878
all 14879
spec 34 7391 2395
spec 14880 14300 14881
spec 14875 14303 14882
subst 14863 14865 14787 14872 14883
refl 14859
law 14885
subst 14862 14858 14787 14884 14886
+ 14321 6693
+ 6664 14372
= 14888 14889
spec 14880 6617 14881
spec 14890 14468 14891
subst 14857 14859 14788 14887 14892
refl 14853
law 14894
subst 14856 14852 14788 14893 14895
+ 14321 7415
+ 7328 14372
= 14897 14898
spec 14880 64 14881
spec 14899 14779 14900
subst 14851 14853 14789 14896 14901
refl 14847
law 14903
subst 14850 14846 14789 14902 14904
+ 14705 1
+ 17 14372
= 14906 14907
spec 13623 7391 13624
spec 14908 14780 14909
subst 14785 14847 14790 14905 14910
subst 14785 14790 14703 14845 14911
* 51 14359
* 14772 14359
+ 14913 14914
* 51 14705
* 14775 14705
+ 14916 14917
= 14918 1
+ 14359 14914
+ 14705 14917
= 14921 14906
= 14917 1
+ 6617 14303
+ 14656 14924
+ 6664 14325
+ 14658 14926
= 14927 1
+ 14300 14924
+ 64 14929
+ 14322 14926
+ 7328 14931
= 14932 7415
+ 14322 6693
+ 6664 14349
= 14934 14935
+ 14411 1
+ 5 14937
= 14414 14938
all 14939
spec 34 14300 2395
spec 14940 6617 14941
spec 14936 14303 14942
refl 14930
law 14944
subst 14933 14929 14779 14943 14945
spec 14661 14924 14662
subst 14928 14930 14780 14946 14947
* 5543 14359
+ 14666 14949
* 5 14705
* 6627 14705
+ 14951 14952
= 14953 1
+ 14656 14949
+ 14658 14952
= 14956 14659
= 14952 1
* 5543 5
* 5543 7391
+ 14959 14960
* 6627 17
* 6627 14321
+ 14962 14963
= 14964 1
+ 6617 14960
+ 6664 14963
= 14967 6693
= 14963 1
* 112 7391
* 1 14970
* 127 14321
* 5 14972
= 14973 59
= 14972 1
* 415 112
* 8519 127
= 14977 7232
refl 14976
law 14979
subst 14978 415 7391 14677 14980
= 1 14977
* 8519 1
* 127 320
= 14983 14984
spec 7116 17 7117
spec 14985 112 14986
subst 14982 14976 14970 14987 14980
subst 14975 14976 14524 14981 14988
subst 14975 14524 14302 14538 14989
refl 14971
law 14991
subst 14974 14970 14302 14990 14992
* 6627 1
* 5 7131
= 14994 14995
spec 85 112 7187
spec 14996 7391 14997
subst 14969 14971 14303 14993 14998
refl 14966
law 15000
subst 14968 14960 14303 14999 15001
+ 1 14963
= 14964 15003
= 14962 1
* 1 148
* 5 146
= 15007 59
spec 14675 5 14676
refl 15006
law 15010
subst 15008 148 6616 15009 15011
spec 14996 5 14997
subst 15005 15006 6617 15012 15013
refl 14961
law 15015
subst 15004 14959 6617 15014 15016
subst 14965 14966 14924 15002 15017
* 6627 25
+ 14962 14994
= 15019 15020
* 5432 8
* 5432 5
* 5432 1
+ 15023 15024
= 15022 15025
all 15026
spec 74 5543 2395
spec 15027 5 15028
spec 15021 7391 15029
subst 14958 14961 14924 15018 15030
refl 14955
law 15032
subst 14957 14949 14924 15031 15033
+ 1 14952
= 14953 15035
refl 14950
law 15037
subst 15036 14666 14656 14671 15038
subst 14954 14955 14925 15034 15039
* 14775 1
+ 59 14994
= 15041 15042
spec 79 5543 13788
spec 15043 14359 15044
subst 14923 14950 14925 15040 15045
subst 14923 14925 14780 14948 15046
refl 14920
law 15048
subst 14922 14914 14780 15047 15049
+ 1 14917
= 14918 15051
= 14916 1
* 51 7391
+ 229 15054
* 51 14321
+ 5445 15056
= 15057 1
+ 5 15054
+ 17 15056
= 15060 25
spec 56 7391 2395
refl 15059
law 15063
subst 15061 15054 7391 15062 15064
+ 1 15056
= 15057 15066
refl 15055
law 15068
subst 15067 229 5 7486 15069
subst 15058 15059 14359 15065 15070
* 51 25
+ 5445 55
= 15072 15073
spec 7309 5 7310
spec 15074 7391 15075
subst 15053 15055 14359 15071 15076
refl 14915
law 15078
subst 15052 14913 14359 15077 15079
subst 14919 14920 14781 15050 15080
* 14776 1
+ 55 15041
= 15082 15083
spec 5523 14772 5524
spec 15084 14359 15085
subst 14778 14915 14781 15081 15086
subst 14778 14781 14703 14912 15087
* 14773 508
* 14776 14296
= 15090 15082
refl 15089
law 15092
subst 15091 508 14359 14681 15093
* 1 14296
= 14297 15095
= 726 1
+ 14772 51
+ 14775 51
= 15099 1
+ 51 5543
+ 1 15101
+ 5 298
= 15103 5094
spec 34 1 2395
spec 33 51 15105
spec 15104 5543 15106
+ 5543 51
+ 1 15108
+ 6627 51
+ 5 15110
= 15111 8
+ 6627 1
+ 1 6627
= 15113 15114
spec 15 5543 2395
spec 15115 51 15116
refl 15109
law 15118
subst 15112 15108 15101 15117 15119
+ 14775 1
+ 5 15113
= 15121 15122
spec 22 5543 13664
spec 15123 51 15124
subst 15100 15109 15102 15120 15125
subst 15100 15102 14773 15107 15126
s 14772
= 1 15099
+ 14772 0
s 15130
+ 14775 0
s 15132
= 15133 193
add0 14772
law 15135
refl 15131
law 15137
subst 15134 15130 14772 15136 15138
addS 14772 0
law 15140
subst 15100 15131 15128 15139 15141
refl 15098
law 15143
subst 15129 15098 15128 15142 15144
= 726 193
= 628 1
* 14443 1
* 13850 5
= 15149 1
+ 55 320
+ 229 14499
= 15152 1
+ 1 320
+ 5 14499
= 15155 8
spec 14675 1 14676
refl 15154
law 15158
subst 15156 320 5543 15157 15159
+ 1 14499
= 15152 15161
refl 15151
law 15163
subst 15162 55 1 7880 15164
subst 15153 15154 14772 15160 15165
* 13850 1
+ 55 7131
= 15167 15168
spec 5523 112 5524
spec 15169 1 15170
subst 15150 15151 14772 15166 15171
= 628 64
refl 370
law 15174
subst 15173 365 14443 14649 15175
subst 15147 15148 14772 15172 15176
refl 507
law 15178
subst 15146 370 14772 15177 15179
subst 15097 15128 15098 15145 15180
subst 15097 15098 14773 15127 15181
refl 509
law 15183
subst 15096 507 14773 15182 15184
subst 14771 15089 14774 15094 15185
subst 14771 14774 14703 15088 15186
refl 510
law 15188
subst 14770 509 14703 15187 15189
subst 14299 14704 14309 14769 15190
subst 14299 14309 514 14699 15191
gen 15192
gen 15193
gen 15194
gen 15195
mp 519 14295 15196
intro 15197
imp 486 13084
all 15199
imp 15200 89
all 15201
imp 15202 89
imp 204 15203
all 15204
spec 15204 1 2395
spec 92 1 2395
mp 92 15206 15207
intro 15208
imp 369 13084
all 15210
imp 15211 89
all 15212
imp 15213 89
imp 219 15214
imp 15204 15215
all 15216
= 7 0
imp 15218 89
all 15219
imp 15220 89
imp 15221 497
all 15222
imp 15223 89
all 15224
imp 15225 89
imp 97 15226
ind 15204
* 6 112
s 15229
* 15230 1
* 249 0
s 15232
= 15231 15233
imp 15234 89
all 15235
imp 15236 89
imp 15221 15237
all 15238
spec 15224 0 2395
spec 181 1 2395
imp 97 186
imp 247 15242
all 3649
spec 125 193 2395
spec 15244 0 15245
spec 15243 1 15246
mp 15221 15247 2395
spec 97 1 2395
mp 97 15248 15249
mp 180 15241 15250
intro 15251
dne 15252
intro 15253
gen 15254
mp 15239 15240 15255
intro 15256
intro 15257
mp 15227 15228 15258
spec 12334 5 12335
mp 102 15260 12337
mp 219 15261 2395
mp 204 2395 15262
* 11822 17
s 15264
= 13094 15265
imp 15266 89
all 15267
imp 15268 89
imp 3460 15269
all 15270
imp 15271 89
all 15272
imp 15273 89
* 447 5
= 15275 13302
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
all 15280
* 577 5
= 15282 13313
imp 15283 89
all 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 3385 15289
imp 3207 15290
imp 11820 15291
imp 11813 15292
imp 11374 11870
imp 311 15294
all 15295
* 745 5
s 13338
= 15297 15298
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 219 15305
imp 11951 15306
imp 15296 15307
imp 11866 15308
all 15309
= 298 582
imp 15311 89
all 15312
imp 15313 89
= 59 750
imp 15315 89
all 15316
imp 15317 89
imp 430 15318
imp 311 15319
all 15320
* 778 5
* 11098 1
s 15323
= 15322 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 219 15331
imp 442 15332
imp 15321 15333
imp 15314 15334
all 15335
all 15336
spec 463 112 2395
spec 15337 17 15338
spec 15310 17 15339
spec 15293 5 15340
mp 426 15341 2395
mp 438 15342 2395
spec 92 17 2395
mp 3151 15343 15344
mp 800 15345 2395
= 7 623
imp 15347 89
all 15348
imp 15349 89
* 13443 17
s 15351
= 13475 15352
imp 15353 89
all 15354
imp 15355 89
imp 15350 15356
all 15357
imp 15358 89
all 15359
imp 15360 89
= 7 833
imp 15362 89
all 15363
imp 15364 89
* 12087 1
* 12118 17
s 15367
= 15366 15368
imp 15369 89
all 15370
imp 15371 89
imp 15365 15372
all 15373
imp 15374 89
all 15375
imp 15376 89
* 127 15352
+ 15378 17
* 13443 15379
s 15380
= 13475 15381
imp 15382 89
all 15383
imp 15384 89
imp 15350 15385
all 15386
* 17 13302
+ 15388 1
spec 15375 15389 2395
* 778 1
= 15391 5
imp 15392 89
all 15393
imp 15394 89
s 13548
* 13143 15396
* 112 15396
+ 15398 5
* 11822 15399
s 15400
= 1 15381
* 13443 1
s 15403
* 127 15404
+ 15405 1
* 13443 15406
s 15407
* 13445 15404
= 15408 15409
* 12118 1
s 15411
* 5 15412
+ 15413 1
* 12118 15414
s 15415
* 12118 5
s 15417
* 15418 15412
= 15416 15419
all 15420
spec 474 11822 2395
spec 15421 112 15422
spec 15410 5 15423
refl 15401
law 15425
subst 15402 15401 15397 15424 15426
imp 3461 89
* 13445 15352
= 13475 15429
imp 15430 89
all 15431
imp 15432 89
* 12118 431
s 15434
= 15391 15435
imp 15436 89
all 15437
imp 15438 89
* 15435 5
= 15391 15440
imp 15441 89
all 15442
imp 15443 89
imp 15439 15444
= 13395 17
imp 15446 89
all 15447
imp 15448 89
= 13395 69
imp 15450 89
all 15451
imp 15452 89
imp 15449 15453
all 15454
* 193 575
s 15456
spec 331 15457 2395
spec 15455 13143 15458
spec 15445 15396 15459
= 7 431
imp 15461 89
all 15462
imp 15463 89
= 15366 15435
imp 15465 89
all 15466
imp 15467 89
imp 13472 15468
spec 15469 1 2395
spec 210 1 2395
spec 209 127 15471
spec 334 1 2395
spec 333 127 15473
mp 15350 15474 2395
mp 2430 15472 15475
mp 15428 15476 2395
mp 15464 15470 15477
mp 13479 15460 15478
mp 15433 2395 15479
intro 15480
* 12118 112
s 15482
* 15435 15483
= 15366 15484
imp 15485 89
all 15486
imp 15487 89
subst 3417 1 127 2395 3470
* 833 750
s 15490
* 15491 1
= 15492 5
imp 15493 89
all 15494
imp 15495 89
* 15396 13143
= 1 15429
* 13445 1
* 1 13445
= 15499 15500
spec 66 13143 2395
spec 15501 15396 15502
refl 15397
law 15504
subst 15498 15397 15497 15503 15505
* 11068 1
= 15507 15352
imp 15508 89
all 15509
imp 15510 89
= 15492 15483
imp 15512 89
all 15513
imp 15514 89
* 15483 5
= 15492 15516
imp 15517 89
all 15518
imp 15519 89
imp 15515 15520
* 990 783
s 15522
* 15523 1
= 15524 17
imp 15525 89
all 15526
imp 15527 89
= 15524 69
imp 15529 89
all 15530
imp 15531 89
imp 15528 15532
all 15533
spec 331 11039 2395
spec 15534 15396 15535
spec 15521 13143 15536
* 11039 17
= 15538 15396
spec 15509 17 2395
mp 15539 15540 2395
intro 15541
mp 15511 15537 15542
subst 15496 15497 15397 15506 15543
subst 15488 127 1 15489 15544
mp 15433 2395 15545
intro 15546
mp 15428 15481 15547
intro 15548
dne 15549
subst 15395 15397 15401 15427 15550
intro 15551
gen 15552
mp 15387 15390 15553
intro 15554
mp 15377 2395 15555
intro 15556
gen 15557
mp 15278 2395 15558
intro 15559
dne 15560
mp 15361 2395 15561
intro 15562
gen 15563
mp 15281 15346 15564
intro 15565
dne 15566
mp 15274 2395 15567
intro 15568
gen 15569
mp 15202 15263 15570
intro 15571
dne 15572
intro 15573
intro 15574
gen 15575
mp 15217 15259 15576
mp 15205 15209 15577
intro 15578
intro 15579
gen 15580
gen 15581
mp 506 15198 15582
intro 15583
s 148
* 17 15585
+ 15586 5
* 112 15587
s 15588
= 15589 1
* 17 17
* 5 15591
* 1 15592
+ 7426 7328
+ 15593 15594
+ 51 15595
s 415
* 15597 15585
= 1 15598
= 15598 1
+ 51 7328
+ 51 7426
* 15601 15602
+ 51 7391
+ 51 6616
* 15604 15605
= 15606 1
+ 15593 7328
+ 15602 15608
* 5 14302
+ 15610 7391
+ 15605 15611
= 15612 1
+ 7426 15608
+ 51 15614
+ 6616 15611
+ 51 15616
= 15617 298
+ 15610 1
+ 6616 15619
+ 6616 1
+ 15610 15621
= 15620 15622
+ 6663 8
+ 6663 1
+ 5 15625
= 15624 15626
all 15627
spec 34 7426 2395
spec 15628 15593 15629
spec 15623 7328 15630
refl 15615
law 15632
subst 15618 15614 15595 15631 15633
+ 15605 1
+ 51 15621
= 15635 15636
spec 5096 7426 5097
spec 15637 15608 15638
subst 15613 15615 15596 15634 15639
* 51 15602
* 7328 15602
+ 15641 15642
* 51 15605
* 7391 15605
+ 15644 15645
= 15646 1
+ 15602 15642
+ 15605 15645
= 15649 15635
= 15645 1
+ 7328 15593
+ 7391 1
+ 1 7391
= 15653 15654
spec 15 7328 2395
spec 15655 15593 15656
* 7328 7426
+ 14595 15658
* 7391 51
* 7391 6616
+ 15660 15661
= 15662 1
+ 7328 15658
+ 7391 15661
= 15665 15653
= 15661 1
* 1 15591
* 5 15668
* 5 14301
* 17 15670
= 15671 1
* 64 15591
spec 7381 15591 7382
* 59 15591
* 69 14301
* 1 14301
= 15676 15677
refl 15675
law 15679
subst 15678 59 64 7429 15680
= 1 15676
spec 84 15591 7434
subst 15682 15675 15669 15683 15680
subst 15672 15675 15673 15681 15684
subst 15672 15673 15593 15674 15685
* 17 7426
* 5 15687
* 112 6616
* 17 15689
= 15690 70
= 15689 1
* 7426 17
* 6616 1
* 5 320
= 15694 15695
spec 85 17 7187
spec 15696 17 15697
* 70 17
* 148 112
= 15700 5543
= 320 5543
spec 66 17 2395
spec 15702 1 15703
refl 15699
law 15705
subst 15701 70 7426 15704 15706
= 1 15700
spec 14535 1 14536
spec 7155 17 15709
subst 15708 15699 15687 15710 15706
subst 15692 15699 15693 15707 15711
subst 15692 15693 15668 15698 15712
refl 15688
law 15714
subst 15691 15687 15668 15713 15715
* 17 320
= 7394 15717
spec 7156 17 7157
spec 15718 7426 15719
subst 15667 15688 15669 15716 15720
subst 15667 15669 15593 15686 15721
refl 15664
law 15723
subst 15666 15658 15593 15722 15724
+ 1 15661
= 15662 15726
spec 53 7328 2395
refl 15659
law 15729
subst 15727 14595 7328 15728 15730
subst 15663 15664 15652 15725 15731
* 7391 298
+ 15660 7394
= 15733 15734
* 14321 8
* 14321 5
+ 15737 14529
= 15736 15738
all 15739
spec 74 7328 2395
spec 15740 51 15741
spec 15735 7426 15742
subst 15651 15659 15652 15732 15743
subst 15651 15652 15608 15657 15744
refl 15648
law 15746
subst 15650 15642 15608 15745 15747
+ 1 15645
= 15646 15749
= 15644 1
* 51 51
* 51 7426
+ 15752 15753
* 51 6616
+ 15752 15755
= 15756 1
+ 51 15753
+ 51 15755
= 15759 298
spec 56 7426 2395
refl 15758
law 15762
subst 15760 15753 7426 15761 15763
+ 1 15755
= 15756 15765
spec 56 51 2395
refl 15754
law 15768
subst 15766 15752 51 15767 15769
subst 15757 15758 15602 15764 15770
* 51 298
+ 15752 55
= 15772 15773
spec 7309 51 7310
spec 15774 7426 15775
subst 15751 15754 15602 15771 15776
refl 15643
law 15778
subst 15750 15641 15602 15777 15779
subst 15647 15648 15609 15748 15780
* 15604 1
+ 55 7394
= 15782 15783
spec 5523 7328 5524
spec 15784 15602 15785
subst 15607 15643 15609 15781 15786
subst 15607 15609 15596 15640 15787
* 15601 465
* 15604 15585
= 15790 15782
= 15585 1
+ 7426 51
+ 1 6616
= 15621 15794
spec 15 7426 2395
spec 15795 51 15796
s 7426
+ 6616 51
= 1 15799
= 15799 1
+ 7426 0
s 15802
+ 6616 0
s 15804
= 15805 193
add0 7426
law 15807
refl 15803
law 15809
subst 15806 15802 7426 15808 15810
addS 7426 0
law 15812
subst 15801 15803 15798 15811 15813
refl 15793
law 15815
subst 15800 15793 15798 15814 15816
= 15585 193
refl 465
law 15819
subst 15818 70 7426 15704 15820
subst 15792 15798 15793 15817 15821
subst 15792 15793 15602 15797 15822
refl 15789
law 15824
subst 15791 465 15602 15823 15825
* 1 15585
= 15598 15827
= 15597 1
+ 7328 51
spec 15655 51 15656
s 7328
+ 7391 51
= 1 15833
= 15833 1
+ 7328 0
s 15836
+ 7391 0
s 15838
= 15839 193
add0 7328
law 15841
refl 15837
law 15843
subst 15840 15836 7328 15842 15844
addS 7328 0
law 15846
subst 15835 15837 15832 15845 15847
refl 15830
law 15849
subst 15834 15830 15832 15848 15850
= 15597 193
spec 15702 5 15703
refl 470
law 15854
subst 15852 69 7328 15853 15855
subst 15829 15832 15830 15851 15856
subst 15829 15830 15601 15831 15857
refl 471
law 15859
subst 15828 470 15601 15858 15860
subst 15600 15789 15603 15826 15861
subst 15600 15603 15596 15788 15862
subst 15599 471 15596 15863 15860
+ 15595 51
+ 6616 7391
+ 15610 15866
+ 15867 51
= 15868 1
+ 51 15594
+ 15593 15870
+ 15610 298
+ 51 15619
= 15872 15873
* 17 14324
+ 15875 8
+ 15875 1
+ 5 15877
= 15876 15878
all 15879
spec 34 15593 2395
spec 15880 51 15881
spec 15874 15594 15882
+ 15594 51
+ 15593 15884
+ 15866 51
+ 15610 15886
= 15887 15619
= 15886 1
+ 7426 15601
+ 6616 298
= 15891 15636
spec 15628 51 15629
spec 15892 7328 15893
+ 7426 15830
+ 6616 15833
= 15896 15621
refl 15895
law 15898
subst 15897 15830 15601 15831 15899
+ 15866 1
+ 6616 15653
= 15901 15902
+ 6663 5
+ 15904 1
= 15905 15624
all 15906
spec 23 7426 2395
spec 15907 7328 15908
spec 15903 51 15909
subst 15889 15895 15890 15900 15910
subst 15889 15890 15870 15894 15911
refl 15885
law 15913
subst 15888 15884 15870 15912 15914
+ 15867 1
+ 15610 15901
= 15916 15917
+ 15875 5
+ 15919 1
= 15920 15876
all 15921
spec 23 15593 2395
spec 15922 15594 15923
spec 15918 51 15924
subst 15869 15885 15871 15915 15925
subst 15869 15871 15596 15883 15926
s 15595
= 1 15868
+ 15595 0
s 15930
+ 15867 0
s 15932
= 15933 193
add0 15595
law 15935
refl 15931
law 15937
subst 15934 15930 15595 15936 15938
addS 15595 0
law 15940
subst 15869 15931 15928 15939 15941
refl 15865
law 15943
subst 15929 15865 15928 15942 15944
= 15589 193
= 15588 1
* 1 7328
+ 15948 5
+ 1 15949
* 17 15950
* 5 7391
+ 15952 17
+ 5 15953
* 112 15954
= 15955 1
* 17 15949
+ 70 15957
* 112 15953
+ 148 15959
= 15960 1
+ 7426 15957
+ 6616 15959
= 15963 15621
= 15959 1
* 17 15948
+ 15966 69
* 112 15952
+ 15968 415
= 15969 1
+ 15593 69
+ 15610 415
= 15972 15619
refl 15971
law 15974
subst 15973 69 7328 15853 15975
+ 1 415
= 15969 15977
= 15968 1
* 17 7328
* 1 15980
* 5 14970
= 15982 59
= 14970 1
* 7328 17
spec 15718 17 15719
* 69 17
= 14976 5543
refl 15987
law 15989
subst 15988 69 7328 15853 15990
= 1 14976
* 415 1
* 112 70
= 15993 15994
spec 14535 5 14536
spec 15995 17 15996
subst 15992 15987 15980 15997 15990
subst 15984 15987 15985 15991 15998
subst 15984 15985 15592 15986 15999
refl 15981
law 16001
subst 15983 15980 15592 16000 16002
* 7426 7328
spec 15696 7328 15697
* 70 7328
* 148 7391
= 16007 14300
refl 16006
law 16009
subst 16008 70 7426 15704 16010
= 1 16007
spec 7155 7328 15709
subst 16012 16006 15966 16013 16010
subst 15979 16006 16004 16011 16014
subst 15979 16004 15981 16005 16015
subst 15979 15981 15593 16003 16016
refl 15967
law 16018
subst 15978 15966 15593 16017 16019
subst 15970 15971 15608 15976 16020
+ 15952 1
* 112 16022
+ 15968 320
= 16023 16024
spec 14502 15948 14503
spec 16025 5 16026
subst 15965 15967 15608 16021 16027
refl 15962
law 16029
subst 15964 15957 15608 16028 16030
+ 1 15959
= 15960 16032
refl 15958
law 16034
subst 16033 70 7426 15704 16035
subst 15961 15962 15614 16031 16036
spec 14502 1 14503
spec 7861 15949 16038
subst 15956 15958 15614 16037 16039
subst 15956 15614 15595 15631 16040
= 15588 320
= 15587 1
+ 15949 1
+ 15953 5
= 16045 1
+ 15948 13
+ 15952 8
+ 5 16022
= 16048 16049
* 17 14321
+ 16051 8
+ 16051 1
+ 5 16053
= 16052 16054
all 16055
spec 34 15948 2395
spec 16056 1 16057
spec 16050 5 16058
+ 15948 8
+ 15952 18
= 16061 16022
refl 16060
law 16063
subst 16062 8 13 13903 16064
+ 15953 1
+ 15952 25
= 16066 16067
+ 16051 5
+ 16069 1
= 16070 16052
all 16071
spec 23 15948 2395
spec 16072 5 16073
spec 16068 1 16074
subst 16046 16060 16047 16065 16075
subst 16046 16047 15950 16059 16076
= 15587 13
= 15586 1
* 5 15602
* 17 15605
= 16081 1
+ 5 15948
spec 13057 15948 13058
* 5 7426
+ 3985 16085
* 17 6616
+ 13717 16087
= 16088 1
+ 5 16085
+ 17 16087
= 16091 25
= 16087 1
* 64 17
spec 7381 17 7382
* 59 17
* 69 112
= 16097 5543
refl 16096
law 16099
subst 16098 59 64 7429 16100
= 1 16097
spec 84 17 7434
subst 16102 16096 16085 16103 16100
subst 16093 16096 16094 16101 16104
subst 16093 16094 15948 16095 16105
refl 16090
law 16107
subst 16092 16085 15948 16106 16108
+ 1 16087
= 16088 16110
refl 16086
law 16112
subst 16111 3985 5 13735 16113
subst 16089 16090 16083 16109 16114
spec 13742 7426 13743
subst 16082 16086 16083 16115 16116
subst 16082 16083 15949 16084 16117
= 15586 70
refl 466
law 16120
subst 16119 465 15602 15823 16121
subst 16079 16080 15949 16118 16122
refl 467
law 16124
subst 16078 466 15949 16123 16125
subst 16043 16044 15950 16077 16126
refl 468
law 16128
subst 16042 467 15950 16127 16129
subst 15947 15951 15595 16041 16130
refl 469
law 16132
subst 15946 468 15595 16131 16133
subst 15590 15928 15865 15945 16134
subst 15590 15865 15596 15927 16135
subst 15590 15596 471 15864 16136
gen 16137
gen 16138
gen 16139
mp 475 15584 16140
intro 16141
* 10429 5
* 11039 1
s 16144
= 16143 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
= 58 431
imp 16153 89
all 16154
spec 11819 193 2395
spec 302 1 2395
mp 302 16156 16157
imp 695 186
imp 11675 16159
spec 15244 17 15245
spec 16160 112 16161
+ 193 5
= 16163 17
spec 484 5 2395
+ 6 17
= 16166 1
+ 51 13
+ 168 5
= 1 16169
= 16169 1
+ 51 17
+ 16172 5
= 16173 1
+ 51 18
= 16175 298
refl 5094
law 16177
subst 16176 8 13 13903 16178
+ 16172 1
+ 51 25
= 16180 16181
spec 5096 5 5097
spec 16182 1 16183
subst 16174 5094 16168 16179 16184
= 16169 13
= 168 1
+ 5 51
spec 13057 51 13058
+ 17 51
= 1 16190
= 16190 1
s 3720
s 3722
= 16194 193
refl 16193
law 16196
subst 16195 3720 5 3980 16197
addS 5 0
law 16199
subst 16192 16193 6 16198 16200
refl 16188
law 16202
subst 16191 16188 6 16201 16203
subst 16187 16188 5092 16189 16204
refl 7
law 16206
subst 16186 6 5092 16205 16207
subst 16171 5093 16168 16185 16208
subst 16170 7 16168 16209 16207
+ 298 5
spec 5096 1 5097
spec 5095 5 16212
= 16166 42
= 6 1
+ 1 51
spec 15 1 2395
spec 14 51 16217
= 1 16188
= 16188 1
+ 1 0
s 16221
= 16193 193
add0 1
law 16224
refl 16222
law 16226
subst 16223 16221 1 16225 16227
addS 1 0
law 16229
subst 16220 16222 193 16228 16230
refl 16216
law 16232
subst 16219 16216 193 16231 16233
subst 16215 16216 298 16218 16234
refl 16163
law 16236
subst 16214 193 298 16235 16237
subst 16167 16211 16168 16213 16238
subst 16167 16168 7 16210 16239
subst 16167 7 17 2395 16240
mp 16164 16165 16241
intro 16242
mp 486 16162 16243
mp 1537 16244 2395
mp 3385 16158 16245
* 11973 5
s 15507
= 16247 16248
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
* 10429 1
* 10428 10428
* 10428 16257
s 16258
= 16256 16259
imp 16260 89
all 16261
= 298 10428
imp 16263 89
all 16264
imp 16265 89
spec 413 443 2395
= 298 628
imp 16268 89
all 16269
imp 16270 89
imp 311 16271
imp 13249 16272
spec 318 168 2395
spec 16273 431 16274
mp 13245 16275 13280
mp 11866 16276 2395
mp 16266 16267 16277
* 623 750
s 16279
* 16280 5
s 15492
= 16281 16282
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
* 621 17
* 621 11972
* 16290 16291
+ 16292 5
* 11973 16293
= 16294 16248
imp 16295 89
all 16296
imp 16297 89
* 365 10428
* 8790 16299
+ 16300 1
spec 16287 16301 2395
* 10429 16301
* 11039 16300
s 16304
= 16303 16305
spec 16296 16300 2395
= 16294 1
* 10429 16300
+ 16309 16256
* 11973 16292
+ 16311 16247
= 16312 1
+ 16309 16259
* 11972 11972
* 11972 16315
s 16316
+ 16311 16317
= 16318 1
* 576 16300
s 16320
+ 16309 16321
* 10977 16292
s 16323
+ 16311 16324
= 16325 1
+ 10429 576
* 16327 16300
s 16328
+ 11973 10977
* 16330 16292
s 16331
* 1 16292
s 16333
= 16332 16334
= 1 11068
= 11068 1
+ 365 168
* 16338 575
s 16339
+ 621 365
* 16341 582
s 16342
= 16343 1
+ 10428 576
s 16345
= 1 16330
+ 11973 1
+ 11972 1
s 16349
= 16348 16350
spec 11 10428 2395
spec 16351 576 16352
refl 16327
law 16354
subst 16347 16327 16346 16353 16355
= 16343 193
* 16341 1
+ 631 370
= 16358 16359
+ 623 5
* 16361 1
+ 4187 59
= 16362 16363
all 16364
spec 80 365 2395
spec 16365 168 16366
spec 16360 575 16367
refl 16340
law 16369
subst 16357 16339 16345 16368 16370
subst 16344 16346 16327 16356 16371
s 5478
= 11068 16373
s 1258
= 1 16341
addS 365 17
law 16377
refl 16338
law 16379
subst 16376 16338 16375 16378 16380
= 623 193
+ 621 112
= 1 16383
refl 1258
law 16385
subst 16384 1258 127 2395 16386
refl 621
law 16388
subst 16382 127 1258 16387 16389
subst 13871 16375 16338 16381 16390
refl 11039
law 16392
subst 16374 621 16338 16391 16393
subst 16337 16340 16327 16372 16394
subst 16336 11039 16327 16395 16393
refl 16329
law 16397
subst 16335 16327 11039 16396 16398
+ 16309 16320
s 16400
+ 16311 16323
s 16402
= 16403 193
= 1 16331
* 16330 1
* 11973 1
* 10977 1
+ 16407 16408
= 16406 16409
+ 16280 5
* 16411 1
* 16280 1
+ 16413 59
= 16412 16414
all 16415
spec 80 10429 2395
spec 16416 576 16417
spec 16410 16300 16418
refl 16328
law 16420
subst 16405 16328 16400 16419 16421
refl 16401
law 16423
subst 16404 16400 16328 16422 16424
addS 16309 16320
law 16426
subst 16326 16401 16329 16425 16427
subst 16326 16329 16305 16399 16428
+ 16311 193
= 16318 16430
= 1 16323
= 16323 1
* 168 8790
* 575 16299
* 16434 16435
* 582 16291
* 1 16437
= 16438 16316
* 365 16290
= 1 16440
= 16440 1
* 365 263
* 621 10191
= 16444 631
refl 16443
law 16446
subst 16445 263 575 2395 16447
+ 15952 6616
+ 7328 16449
+ 5 16450
= 1 16444
= 16444 1
+ 5 7328
* 14443 16454
* 13850 14304
= 16456 1
+ 16454 16449
+ 14304 1
+ 17 15653
= 16459 16460
spec 13623 7328 13624
spec 16461 16449 16462
* 51 16454
* 112 16454
+ 16464 16465
* 51 14304
* 127 14304
+ 16467 16468
= 16469 1
+ 16454 16465
+ 14304 16468
= 16472 16459
= 16468 1
+ 6616 15952
+ 1 6663
= 15625 16476
spec 15 6616 2395
spec 16477 15952 16478
* 112 7328
+ 148 16480
* 127 7391
+ 146 16482
= 16483 1
+ 6616 16480
+ 6663 16482
= 16486 15625
= 16482 1
* 5 415
* 17 8519
= 16490 70
refl 16489
law 16492
subst 16491 415 7391 14677 16493
* 6616 17
* 6663 1
* 17 7131
= 16496 16497
spec 7156 112 7157
spec 16498 17 16499
* 148 17
* 146 112
= 16502 5543
refl 16501
law 16504
subst 16503 148 6616 15009 16505
= 1 16502
* 146 1
* 127 70
= 16508 16509
spec 7116 5 7117
spec 16510 17 16511
subst 16507 16501 16480 16512 16505
subst 16488 16501 16495 16506 16513
subst 16488 16495 16489 16500 16514
subst 16488 16489 15952 16494 16515
refl 16485
law 16517
subst 16487 16480 15952 16516 16518
+ 1 16482
= 16483 16520
refl 16481
law 16522
subst 16521 148 6616 15009 16523
subst 16484 16485 16475 16519 16524
* 127 25
+ 146 7131
= 16526 16527
* 431 8
+ 7112 7190
= 16529 16530
all 16531
spec 74 112 2395
spec 16532 5 16533
spec 16528 7328 16534
subst 16474 16481 16475 16525 16535
subst 16474 16475 16449 16479 16536
refl 16471
law 16538
subst 16473 16465 16449 16537 16539
+ 1 16468
= 16469 16541
= 16467 1
* 51 7328
+ 229 16544
+ 5445 15054
= 16546 1
+ 5 16544
+ 17 15054
= 16549 25
spec 56 7328 2395
refl 16548
law 16552
subst 16550 16544 7328 16551 16553
+ 1 15054
= 16546 16555
refl 16545
law 16557
subst 16556 229 5 7486 16558
subst 16547 16548 16454 16554 16559
spec 15074 7328 15075
subst 16543 16545 16454 16560 16561
refl 16466
law 16563
subst 16542 16464 16454 16562 16564
subst 16470 16471 16458 16540 16565
spec 15169 16454 15170
subst 16457 16466 16458 16566 16567
subst 16457 16458 16451 16463 16568
* 14443 263
* 13850 10191
= 16571 15167
= 10191 1
* 16172 5
* 14443 17
= 16575 1
+ 229 69
+ 5445 415
= 16578 1
+ 5 69
+ 17 415
= 16581 25
refl 16580
law 16583
subst 16582 69 7328 15853 16584
= 16578 15977
refl 16577
law 16587
subst 16586 229 5 7486 16588
subst 16579 16580 16454 16585 16589
= 15148 15151
spec 5523 17 5524
spec 16591 5 16592
subst 16576 16577 16454 16590 16593
= 10191 7426
= 365 1
spec 11490 51 11491
= 1 14632
= 14632 1
= 14636 193
add0 17
law 16601
refl 16194
law 16603
subst 16600 3722 17 16602 16604
addS 17 0
law 16606
subst 16599 16194 168 16605 16607
refl 16190
law 16609
subst 16598 16190 168 16608 16610
subst 16596 16190 16172 16597 16611
refl 263
law 16613
subst 16595 168 16172 16612 16614
subst 16573 16574 16454 16594 16615
refl 16570
law 16617
subst 16572 263 16454 16616 16618
* 1 10191
= 16444 16620
subst 16621 365 14443 14649 16447
subst 16453 16570 16455 16619 16622
subst 16453 16455 16451 16569 16623
subst 16452 16443 16451 16624 16447
+ 5 6616
* 16172 16626
+ 17 6663
* 14443 16628
= 16629 1
+ 7328 15952
+ 16626 16631
+ 7391 16051
+ 16628 16633
= 16634 1
+ 6616 16631
+ 5 16636
+ 6663 16633
+ 17 16638
= 16639 25
= 16638 1
+ 7328 16475
+ 6663 16051
+ 7391 16643
= 16644 15653
refl 16642
law 16646
subst 16645 16475 16449 16479 16647
+ 6663 15653
+ 7391 15625
= 16649 16650
+ 6618 8
+ 6618 1
+ 5 16653
= 16652 16654
all 16655
spec 34 6616 2395
spec 16656 7328 16657
spec 16651 15952 16658
subst 16641 16642 16450 16648 16659
refl 16637
law 16661
subst 16640 16636 16450 16660 16662
+ 16628 1
+ 17 15625
= 16664 16665
spec 13623 6616 13624
spec 16666 16631 16667
subst 16635 16637 16451 16663 16668
* 51 16626
* 17 16626
+ 16670 16671
* 51 16628
* 112 16628
+ 16673 16674
= 16675 1
+ 16626 16671
+ 16628 16674
= 16678 16664
= 16674 1
+ 69 16087
* 112 6663
+ 415 16682
= 16683 1
+ 7328 16087
+ 7391 16682
= 16686 15653
= 16682 1
* 7328 112
spec 15718 112 15719
* 415 127
= 16691 7232
refl 16097
law 16693
subst 16692 69 7328 15853 16694
= 1 16691
spec 15995 112 15996
subst 16696 16097 16087 16697 16694
subst 16688 16097 16689 16695 16698
subst 16688 16689 15952 16690 16699
refl 16685
law 16701
subst 16687 16087 15952 16700 16702
+ 1 16682
= 16683 16704
refl 16681
law 16706
subst 16705 69 7328 15853 16707
subst 16684 16685 16631 16703 16708
* 112 25
+ 415 320
= 16710 16711
spec 14502 5 14503
spec 16712 6616 16713
subst 16680 16681 16631 16709 16714
refl 16677
law 16716
subst 16679 16671 16631 16715 16717
+ 1 16674
= 16675 16719
= 16673 1
+ 229 15755
* 51 6663
+ 5445 16723
= 16724 1
+ 5 15755
+ 17 16723
= 16727 25
spec 56 6616 2395
refl 16726
law 16730
subst 16728 15755 6616 16729 16731
+ 1 16723
= 16724 16733
refl 16722
law 16735
subst 16734 229 5 7486 16736
subst 16725 16726 16626 16732 16737
spec 15074 6616 15075
subst 16721 16722 16626 16738 16739
refl 16672
law 16741
subst 16720 16670 16626 16740 16742
subst 16676 16677 16632 16718 16743
spec 16591 16626 16592
subst 16630 16672 16632 16744 16745
subst 16630 16632 16451 16669 16746
* 16172 8790
* 14443 16290
= 16749 15148
= 16290 1
* 14443 5
* 13850 17
= 16753 1
+ 229 148
+ 5445 146
= 16756 1
+ 5 148
+ 17 146
= 16759 25
refl 16758
law 16761
subst 16760 148 6616 15009 16762
+ 1 146
= 16756 16764
refl 16755
law 16766
subst 16765 229 5 7486 16767
subst 16757 16758 16626 16763 16768
spec 15169 5 15170
subst 16754 16755 16626 16769 16770
= 16290 7426
refl 8790
law 16773
subst 16772 365 14443 14649 16774
subst 16751 16752 16626 16771 16775
refl 16748
law 16777
subst 16750 8790 16626 16776 16778
* 1 16290
= 16440 16780
refl 16434
law 16782
subst 16781 168 16172 16612 16783
subst 16442 16748 16627 16779 16784
subst 16442 16627 16451 16747 16785
subst 16442 16451 16443 16625 16786
subst 16442 16443 10428 16448 16787
subst 16441 16434 10428 16788 16783
* 11972 1
= 16790 16316
= 1 16437
= 16437 1
* 575 365
* 16794 10428
* 582 621
* 16796 11972
* 1 11972
= 16797 16798
spec 5479 365 5480
refl 16795
law 16801
subst 16799 16794 10428 16800 16802
= 1 16797
* 16796 1
* 582 631
= 16805 16806
spec 7600 365 7601
spec 16807 10428 16808
subst 16804 16795 16435 16809 16802
subst 16793 16795 16257 16803 16810
refl 16435
law 16812
subst 16792 16435 16257 16811 16813
refl 16258
law 16815
subst 16791 16257 16435 16814 16816
subst 16439 10428 16434 16789 16817
* 16290 1
* 10977 16819
* 16440 5477
= 16820 16821
* 11023 59
* 628 7711
= 16823 16824
all 16825
* 5418 59
* 1179 70
= 16827 16828
all 16829
all 16830
spec 421 168 2395
spec 16831 575 16832
spec 16826 8790 16833
spec 16822 16299 16834
subst 16433 16436 16258 16818 16835
refl 16320
law 16837
subst 16432 16320 16258 16836 16838
refl 16314
law 16840
subst 16431 16258 16320 16839 16841
subst 16319 16322 16305 16429 16842
+ 16311 1
= 16312 16844
refl 16310
law 16846
subst 16845 16256 16259 2395 16847
subst 16313 16314 16305 16843 16848
+ 16292 1
* 11973 16850
+ 16311 16407
= 16851 16852
* 16280 8
+ 16281 16413
= 16854 16855
all 16856
spec 74 10429 2395
spec 16857 16300 16858
spec 16853 1 16859
subst 16308 16310 16305 16849 16860
mp 16306 16307 16861
intro 16862
mp 16298 16302 16863
intro 16864
mp 16289 2395 16865
intro 16866
gen 16867
mp 16262 16278 16868
intro 16869
dne 16870
mp 16255 2395 16871
intro 16872
gen 16873
mp 16155 16246 16874
intro 16875
dne 16876
mp 16152 2395 16877
intro 16878
gen 16879
mp 218 2395 16880
intro 16881
dne 16882
intro 16883
intro 16884
intro 16885
intro 16886
gen 16887
gen 16888
gen 16889
gen 16890
mp 464 16142 16891
intro 16892
* 8519 69
= 16894 1
* 112 83
* 112 69
* 127 16897
= 16898 1
* 112 7380
* 146 148
= 1 16901
spec 16510 70 16511
refl 417
law 16904
subst 16902 417 16900 16903 16905
= 16898 7131
= 16897 1
* 17 148
= 1 16909
= 16909 1
= 16909 70
refl 7380
law 16913
subst 16912 70 7426 15704 16914
subst 16911 16085 15948 16106 16915
subst 16910 7380 15948 16916 16914
* 17 64
= 16480 1
* 1 69
= 16489 59
refl 16920
law 16922
subst 16921 69 7328 15853 16923
* 7426 5
spec 15696 5 15697
* 70 5
= 16501 7426
refl 16927
law 16929
subst 16928 70 7426 15704 16930
= 1 16501
spec 7155 5 15709
subst 16932 16927 16918 16933 16930
subst 16919 16927 16925 16931 16934
subst 16919 16925 16920 16926 16935
subst 16919 16920 15948 16924 16936
= 16897 320
refl 83
law 16939
subst 16938 59 64 7429 16940
subst 16908 16918 15948 16937 16941
subst 16908 15948 7380 16917 16942
refl 16896
law 16944
subst 16907 83 7380 16943 16945
subst 16899 16900 417 16906 16946
spec 14985 59 14986
subst 16895 16896 417 16947 16948
gen 16949
gen 16950
gen 16951
gen 16952
mp 422 16893 16953
intro 16954
spec 404 1 2395
mp 311 16956 2395
* 17 15591
s 16958
= 1206 16959
imp 16960 89
all 16961
imp 16962 89
s 59
* 6 16964
= 16965 408
spec 16961 16964 2395
s 64
* 193 16968
* 1 1
* 1 16970
s 16971
= 16969 16972
subst 3142 5 193 2395 3414
* 6 5
s 16975
* 10665 16976
= 16977 1
+ 16970 16971
+ 16970 16979
+ 16970 16980
+ 1 16981
+ 1 16982
+ 1 16983
+ 51 16984
+ 51 16985
* 193 193
* 193 16987
s 16988
* 6 6
* 6 16990
s 16991
= 1 16992
= 16992 1
+ 16985 51
+ 406 407
+ 406 16996
+ 406 16997
+ 5 16998
+ 5 16999
+ 5 17000
+ 51 17001
+ 17002 51
= 17003 1
+ 16984 51
+ 51 17005
+ 17001 51
+ 51 17007
= 17008 298
= 17007 1
+ 51 16983
+ 1 17011
spec 15104 16983 15106
+ 16983 51
+ 1 17014
+ 17000 51
+ 5 17016
= 17017 8
= 17016 1
+ 51 16982
+ 1 17020
spec 15104 16982 15106
+ 16982 51
+ 1 17023
+ 16999 51
+ 5 17025
= 17026 8
= 17025 1
+ 51 16981
+ 1 17029
spec 15104 16981 15106
+ 16981 51
+ 1 17032
+ 16998 51
+ 5 17034
= 17035 8
= 17034 1
+ 51 16980
+ 16970 17038
+ 406 298
+ 406 1
+ 51 17041
= 17040 17042
+ 15591 8
+ 15591 1
+ 5 17045
= 17044 17046
all 17047
spec 34 16970 2395
spec 17048 51 17049
spec 17043 16980 17050
+ 16980 51
+ 16970 17052
+ 16997 51
+ 406 17054
= 17055 17041
= 17054 1
+ 51 16979
+ 16970 17058
spec 17043 16979 17050
+ 16979 51
+ 16970 17061
+ 16996 51
+ 406 17063
= 17064 17041
= 17063 1
+ 51 16971
+ 16970 17067
spec 17043 16971 17050
+ 16971 51
+ 16970 17070
+ 407 51
+ 406 17072
= 17073 17041
+ 407 1
+ 1 407
= 17075 17076
spec 15 16971 2395
spec 17077 51 17078
refl 17071
law 17080
subst 17074 17070 17067 17079 17081
+ 16996 1
+ 406 17075
= 17083 17084
+ 15591 5
+ 17086 1
= 17087 17044
all 17088
spec 23 16970 2395
spec 17089 16971 17090
spec 17085 51 17091
subst 17066 17071 17068 17082 17092
subst 17066 17068 17058 17069 17093
refl 17062
law 17095
subst 17065 17061 17058 17094 17096
+ 16997 1
+ 406 17083
= 17098 17099
spec 17089 16979 17090
spec 17100 51 17101
subst 17057 17062 17059 17097 17102
subst 17057 17059 17038 17060 17103
refl 17053
law 17105
subst 17056 17052 17038 17104 17106
+ 16998 1
+ 406 17098
= 17108 17109
spec 17089 16980 17090
spec 17110 51 17111
subst 17037 17053 17039 17107 17112
subst 17037 17039 17029 17051 17113
refl 17033
law 17115
subst 17036 17032 17029 17114 17116
+ 16999 1
+ 5 17108
= 17118 17119
spec 22 16981 13664
spec 17120 51 17121
subst 17028 17033 17030 17117 17122
subst 17028 17030 17020 17031 17123
refl 17024
law 17125
subst 17027 17023 17020 17124 17126
+ 17000 1
+ 5 17118
= 17128 17129
spec 22 16982 13664
spec 17130 51 17131
subst 17019 17024 17021 17127 17132
subst 17019 17021 17011 17022 17133
refl 17015
law 17135
subst 17018 17014 17011 17134 17136
+ 17001 1
+ 5 17128
= 17138 17139
spec 22 16983 13664
spec 17140 51 17141
subst 17010 17015 17012 17137 17142
subst 17010 17012 16985 17013 17143
refl 17006
law 17145
subst 17009 17005 16985 17144 17146
+ 17002 1
+ 51 17138
= 17148 17149
spec 5096 16984 5097
spec 17150 51 17151
subst 17004 17006 16986 17147 17152
s 16985
= 1 17003
+ 16985 0
s 17156
+ 17002 0
s 17158
= 17159 193
add0 16985
law 17161
refl 17157
law 17163
subst 17160 17156 16985 17162 17164
addS 16985 0
law 17166
subst 17004 17157 17154 17165 17167
refl 16995
law 17169
subst 17155 16995 17154 17168 17170
= 16992 193
= 16991 1
+ 1 16970
+ 1 17174
+ 51 17175
* 298 17176
+ 5 406
+ 5 17178
+ 51 17179
* 5092 17180
= 17181 1
+ 1 16980
+ 17176 17183
+ 5 16997
+ 17180 17185
= 17186 1
+ 17175 17183
+ 51 17188
+ 17179 17185
+ 51 17190
= 17191 298
= 17190 1
+ 17174 17183
+ 1 17194
+ 17178 17185
+ 5 17196
= 17197 8
= 17196 1
+ 16970 17183
+ 1 17200
+ 406 17185
+ 5 17202
= 17203 8
+ 406 8
+ 5 17041
= 17205 17206
spec 17048 1 17049
spec 17207 16980 17208
refl 17201
law 17210
subst 17204 17200 16982 17209 17211
+ 17178 1
= 17213 17206
spec 22 16970 13664
spec 17214 17183 17215
subst 17199 17201 16983 17212 17216
refl 17195
law 17218
subst 17198 17194 16983 17217 17219
+ 17179 1
+ 5 17213
= 17221 17222
spec 22 17174 13664
spec 17223 17183 17224
subst 17193 17195 16984 17220 17225
refl 17189
law 17227
subst 17192 17188 16984 17226 17228
+ 17180 1
+ 51 17221
= 17230 17231
spec 5096 17175 5097
spec 17232 17183 17233
subst 17187 17189 16985 17229 17234
* 51 17176
* 1 17176
+ 17236 17237
* 51 17180
* 5 17180
+ 17239 17240
= 17241 1
+ 17176 17237
+ 17180 17240
= 17244 17230
= 17240 1
* 1 17175
+ 52 17247
* 5 17179
+ 3985 17249
= 17250 1
+ 1 17247
+ 5 17249
= 17253 8
= 17249 1
* 1 17174
+ 16970 17256
* 5 17178
+ 406 17258
= 17259 17041
* 5 8
+ 406 59
= 17261 17262
spec 73 1 13763
spec 17263 16970 17264
refl 17257
law 17266
subst 17260 17256 16979 17265 17267
spec 17263 17174 17264
subst 17255 17257 16980 17268 17269
refl 17252
law 17271
subst 17254 17247 16980 17270 17272
+ 1 17249
= 17250 17274
refl 17248
law 17276
subst 17275 52 1 3988 17277
subst 17251 17252 17183 17273 17278
spec 13777 17175 13778
subst 17246 17248 17183 17279 17280
refl 17243
law 17282
subst 17245 17237 17183 17281 17283
+ 1 17240
= 17241 17285
= 17239 1
* 51 17175
+ 15752 17288
* 51 17179
+ 15752 17290
= 17291 1
+ 51 17288
+ 51 17290
= 17294 298
= 17290 1
* 51 17174
+ 55 17297
* 51 17178
+ 229 17299
= 17300 1
+ 1 17297
+ 5 17299
= 17303 8
= 17299 1
* 51 16970
+ 55 17306
* 51 406
+ 229 17308
= 17309 1
+ 1 17306
+ 5 17308
= 17312 8
spec 56 16970 2395
refl 17311
law 17315
subst 17313 17306 16970 17314 17316
+ 1 17308
= 17309 17318
refl 17307
law 17320
subst 17319 55 1 7880 17321
subst 17310 17311 17174 17317 17322
spec 7309 1 7310
spec 7308 16970 17324
subst 17305 17307 17174 17323 17325
refl 17302
law 17327
subst 17304 17297 17174 17326 17328
+ 1 17299
= 17300 17330
refl 17298
law 17332
subst 17331 55 1 7880 17333
subst 17301 17302 17175 17329 17334
spec 7308 17174 17324
subst 17296 17298 17175 17335 17336
refl 17293
law 17338
subst 17295 17288 17175 17337 17339
+ 1 17290
= 17291 17341
refl 17289
law 17343
subst 17342 15752 51 15767 17344
subst 17292 17293 17176 17340 17345
spec 15774 17175 15775
subst 17287 17289 17176 17346 17347
refl 17238
law 17349
subst 17286 17236 17176 17348 17350
subst 17242 17243 17184 17284 17351
spec 5523 1 5524
spec 5522 17176 17353
subst 17182 17238 17184 17352 17354
subst 17182 17184 16985 17235 17355
* 298 16987
* 5092 16990
= 17358 5520
= 16990 1
* 298 298
* 5092 5092
= 17362 1
+ 298 17174
spec 5095 17174 16212
* 1 298
+ 15772 17366
* 51 5092
* 5 5092
+ 17368 17369
= 17370 1
+ 298 17366
+ 5092 17369
= 17373 5093
= 17369 1
+ 52 16970
+ 3985 406
+ 1 406
= 17377 17378
refl 17376
law 17380
subst 17379 52 1 3988 17381
spec 13777 1 13778
subst 17375 17376 17174 17382 17383
refl 17372
law 17385
subst 17374 17366 17174 17384 17386
+ 1 17369
= 17370 17388
= 17368 1
+ 15752 229
= 17391 1
+ 51 55
+ 51 229
= 17394 298
refl 17393
law 17396
subst 17395 55 1 7880 17397
+ 1 229
= 17391 17399
refl 15773
law 17401
subst 17400 15752 51 15767 17402
subst 17392 17393 298 17398 17403
spec 15774 1 15775
subst 17390 15773 298 17404 17405
refl 17367
law 17407
subst 17389 15772 298 17406 17408
subst 17371 17372 17364 17387 17409
spec 5522 298 17353
subst 17363 17367 17364 17410 17411
subst 17363 17364 17176 17365 17412
* 298 193
* 5092 6
= 17415 5520
refl 17414
law 17417
subst 17416 193 298 16235 17418
* 1 6
= 16990 17420
refl 16987
law 17422
subst 17421 193 298 16235 17423
subst 17360 17414 17361 17419 17424
subst 17360 17361 17176 17413 17425
refl 17357
law 17427
subst 17359 16987 17176 17426 17428
* 1 16990
= 16991 17430
refl 16988
law 17432
subst 17431 193 298 16235 17433
subst 17173 17357 17177 17429 17434
subst 17173 17177 16985 17356 17435
refl 16989
law 17437
subst 17172 16988 16985 17436 17438
subst 16994 17154 16995 17171 17439
subst 16994 16995 16986 17153 17440
subst 16993 16989 16986 17441 17438
+ 51 298
+ 51 17174
* 17443 17444
+ 51 5092
+ 51 17178
* 17446 17447
= 17448 1
+ 1 17183
+ 51 17450
+ 17444 17451
+ 5 17185
+ 51 17453
+ 17447 17454
= 17455 1
+ 17174 17451
+ 51 17457
+ 17178 17454
+ 51 17459
= 17460 298
= 17459 1
+ 16970 17451
+ 1 17463
+ 406 17454
+ 5 17465
= 17466 8
= 17465 1
+ 16970 17450
+ 51 17469
+ 406 17453
+ 51 17471
= 17472 298
= 17471 1
spec 17207 17183 17208
subst 17474 17201 16983 17212 17475
refl 17470
law 17477
subst 17473 17469 16983 17476 17478
spec 17043 17450 17050
subst 17468 17470 17011 17479 17480
refl 17464
law 17482
subst 17467 17463 17011 17481 17483
spec 17214 17451 17215
subst 17462 17464 17012 17484 17485
subst 17462 17012 16985 17013 17486
refl 17458
law 17488
subst 17461 17457 16985 17487 17489
+ 17447 1
+ 51 17213
= 17491 17492
spec 5096 17174 5097
spec 17493 17451 17494
subst 17456 17458 16986 17490 17495
* 51 17444
* 298 17444
+ 17497 17498
* 51 17447
* 5092 17447
+ 17500 17501
= 17502 1
+ 17444 17498
+ 17447 17501
= 17505 17491
= 17501 1
+ 1 16979
+ 17444 17508
+ 5 16996
+ 17447 17510
= 17511 1
+ 17174 17508
+ 51 17513
+ 17178 17510
+ 51 17515
= 17516 298
= 17515 1
+ 16970 17508
+ 1 17519
+ 406 17510
+ 5 17521
= 17522 8
spec 17207 16979 17208
refl 17520
law 17525
subst 17523 17519 17183 17524 17526
spec 17214 17508 17215
subst 17518 17520 17450 17527 17528
refl 17514
law 17530
subst 17517 17513 17450 17529 17531
spec 17493 17508 17494
subst 17512 17514 17451 17532 17533
* 1 17444
+ 17497 17535
* 5 17447
+ 17500 17537
= 17538 1
+ 17444 17535
+ 17447 17537
= 17541 17491
= 17537 1
+ 52 17256
+ 3985 17258
= 17545 1
+ 1 17256
+ 5 17258
= 17548 8
refl 17547
law 17550
subst 17549 17256 16979 17265 17551
+ 1 17258
= 17545 17553
refl 17544
law 17555
subst 17554 52 1 3988 17556
subst 17546 17547 17508 17552 17557
spec 13777 17174 13778
subst 17543 17544 17508 17558 17559
refl 17540
law 17561
subst 17542 17535 17508 17560 17562
+ 1 17537
= 17538 17564
= 17500 1
+ 15752 17297
+ 15752 17299
= 17568 1
+ 51 17297
+ 51 17299
= 17571 298
refl 17570
law 17573
subst 17572 17297 17174 17326 17574
= 17568 17330
refl 17567
law 17577
subst 17576 15752 51 15767 17578
subst 17569 17570 17444 17575 17579
spec 15774 17174 15775
subst 17566 17567 17444 17580 17581
refl 17536
law 17583
subst 17565 17497 17444 17582 17584
subst 17539 17540 17509 17563 17585
spec 5522 17444 17353
subst 17507 17536 17509 17586 17587
subst 17507 17509 17451 17534 17588
refl 17504
law 17590
subst 17506 17498 17451 17589 17591
+ 1 17501
= 17502 17593
refl 17499
law 17595
subst 17594 17497 17444 17582 17596
subst 17503 17504 17452 17592 17597
* 17446 1
+ 55 5520
= 17599 17600
spec 5523 298 5524
spec 17601 17444 17602
subst 17449 17499 17452 17598 17603
subst 17449 17452 16986 17496 17604
* 193 1
s 17606
* 17443 17607
* 17446 16976
= 17609 17599
= 16976 1
+ 17174 51
+ 17178 51
= 17613 1
+ 51 16970
+ 1 17615
spec 15104 16970 15106
+ 16970 51
+ 1 17618
+ 406 51
+ 5 17620
= 17621 8
= 17041 17378
spec 15 16970 2395
spec 17623 51 17624
refl 17619
law 17626
subst 17622 17618 17615 17625 17627
spec 17214 51 17215
subst 17614 17619 17616 17628 17629
subst 17614 17616 17444 17617 17630
s 17174
= 1 17613
+ 17174 0
s 17634
+ 17178 0
s 17636
= 17637 193
add0 17174
law 17639
refl 17635
law 17641
subst 17638 17634 17174 17640 17642
addS 17174 0
law 17644
subst 17614 17635 17632 17643 17645
refl 17612
law 17647
subst 17633 17612 17632 17646 17648
= 16976 193
= 16975 1
* 298 1
* 5092 5
= 17653 1
+ 55 16970
+ 229 406
= 17656 17378
refl 17655
law 17658
subst 17657 55 1 7880 17659
spec 5522 1 17353
subst 17654 17655 17174 17660 17661
= 16975 64
refl 17606
law 17664
subst 17663 193 298 16235 17665
subst 17651 17652 17174 17662 17666
refl 17607
law 17668
subst 17650 17606 17174 17667 17669
subst 17611 17632 17612 17649 17670
subst 17611 17612 17444 17631 17671
refl 17608
law 17673
subst 17610 17607 17444 17672 17674
* 1 16976
= 16977 17676
s 193
= 10665 1
+ 298 51
+ 5092 51
= 17681 1
+ 51 16216
+ 51 16188
= 17684 298
refl 17683
law 17686
subst 17685 16216 298 16218 17687
spec 5095 51 16212
subst 17682 17683 17443 17688 17689
s 298
= 1 17681
+ 298 0
s 17693
+ 5092 0
s 17695
= 17696 193
add0 298
law 17698
refl 17694
law 17700
subst 17697 17693 298 17699 17701
addS 298 0
law 17703
subst 17682 17694 17691 17702 17704
refl 17680
law 17706
subst 17692 17680 17691 17705 17707
= 10665 193
refl 17678
law 17710
subst 17709 193 298 16235 17711
subst 17679 17691 17680 17708 17712
subst 17679 17680 17443 17690 17713
* 17678 17607
refl 17715
law 17716
subst 17677 17678 17443 17714 17717
subst 16978 17608 17445 17675 17718
subst 16978 17445 16986 17605 17719
subst 16978 16986 16989 17442 17720
subst 16973 193 5 16974 17721
mp 16966 16967 17722
intro 17723
mp 16963 2395 17724
intro 17725
gen 17726
mp 196 16957 17727
intro 17728
dne 17729
intro 17730
gen 17731
mp 414 16955 17732
intro 17733
spec 198 1 2395
= 0 1
imp 17736 89
imp 311 17737
spec 189 0 2395
spec 17738 1 17739
mp 311 17740 2395
subst 3417 1 0 2395 3470
mp 17736 17741 17742
intro 17743
mp 192 17735 17744
intro 17745
gen 17746
mp 405 17734 17747
intro 17748
imp 392 89
all 17750
= 12355 17
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 676 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
* 193 5
spec 382 17762 2395
spec 17761 17 17763
imp 684 89
all 17765
imp 17766 89
spec 17765 1 2395
imp 12362 684
* 444 1
+ 17770 5
= 17771 575
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 10156 17776
imp 17777 89
imp 17778 10165
all 17779
= 385 582
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
imp 253 17785
imp 17786 89
= 582 255
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 253 17792
imp 17793 89
imp 17787 17794
all 17795
all 17796
spec 396 112 2395
spec 17797 17 17798
spec 17780 5 17799
spec 17769 1 17800
mp 392 17801 2395
mp 262 17768 17802
intro 17803
mp 17767 2395 17804
intro 17805
gen 17806
mp 17751 17764 17807
intro 17808
dne 17809
gen 17810
gen 17811
gen 17812
mp 403 17749 17813
intro 17814
mp 391 2395 12501
intro 17816
dne 17817
mp 253 2395 17818
mp 389 2395 2395
intro 17820
intro 17821
mp 391 2395 17822
intro 17823
dne 17824
spec 527 1 2395
= 1 12514
subst 17827 385 127 2395 12522
subst 8753 385 255 12523 17828
mp 256 17826 17829
intro 17830
mp 529 2395 17831
intro 17832
gen 17833
mp 388 17825 17834
intro 17835
dne 17836
mp 259 17819 17837
intro 17838
intro 17839
gen 17840
gen 17841
gen 17842
gen 17843
mp 397 17815 17844
intro 17845
= 371 168
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
imp 369 17851
imp 17852 89
imp 17853 89
all 17854
imp 17855 89
imp 381 17856
all 17857
= 7 168
imp 17859 89
all 17860
imp 17861 89
+ 1206 5
= 17863 0
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 17862 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
ind 381
+ 58 0
= 17875 0
imp 17876 89
all 17877
imp 17878 89
imp 17879 89
imp 302 17880
imp 17881 89
spec 17871 0 2395
mp 302 2395 16157
* 193 0
+ 17885 0
= 17886 0
spec 17877 0 2395
* 6 0
+ 17889 0
= 17890 1
mul0 193
law 17892
add0 17885
law 17894
subst 17891 17885 0 17893 17895
mp 17887 17888 17896
intro 17897
mp 17879 17884 17898
intro 17899
mp 17882 17883 17900
intro 17901
mp 17873 17874 17902
+ 631 5
= 17904 365
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
imp 3460 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
mp 375 2395 2395
intro 17915
intro 17916
mp 377 2395 17917
intro 17918
dne 17919
+ 4187 5
= 17921 621
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 15350 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
= 6 365
imp 17932 89
= 10368 621
imp 17934 89
all 17935
imp 17936 89
+ 631 168
= 17938 365
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
imp 17937 17943
imp 17944 89
spec 17929 6 2395
imp 16187 89
= 10373 5
imp 17948 89
all 17949
imp 17950 89
imp 17947 17951
imp 3647 17952
spec 210 6 2395
spec 17953 365 17954
mp 11692 17955 2395
mp 17933 17956 2395
mp 17937 2395 17957
+ 370 6
= 17959 168
spec 17940 1 2395
+ 628 168
= 17962 1
s 371
s 12544
= 17965 193
refl 17964
law 17967
subst 17966 371 17 2395 17968
addS 370 5
law 17970
subst 17963 17964 168 17969 17971
mp 17960 17961 17972
intro 17973
mp 17942 17958 17974
intro 17975
mp 17945 17946 17976
intro 17977
mp 17931 2395 17978
intro 17979
+ 631 0
= 17981 365
imp 17982 89
all 17983
imp 17984 89
imp 17985 89
imp 13249 17986
imp 17987 89
spec 17929 0 2395
spec 302 112 2395
mp 13249 2395 17990
* 365 193
+ 17992 0
= 17993 168
spec 17983 193 2395
+ 12956 0
= 17996 1
+ 370 365
= 12801 1
+ 64 1
+ 64 168
= 18000 18001
= 1 621
= 1 168
refl 6
law 18005
subst 18004 6 365 2395 18006
refl 365
law 18008
subst 18003 365 6 18007 18009
+ 58 6
refl 18011
law 18012
subst 18002 6 365 18010 18013
subst 17999 17959 168 17972 18014
mulS 365 1
law 18016
add0 17992
law 18018
subst 17997 17992 17998 18017 18019
subst 17997 17998 168 18015 18020
mp 17994 17995 18021
intro 18022
mp 17985 17991 18023
intro 18024
mp 17988 17989 18025
intro 18026
mp 17931 2395 18027
intro 18028
mp 17933 17980 18029
intro 18030
dne 18031
mp 17931 2395 18032
intro 18033
gen 18034
mp 374 17920 18035
intro 18036
dne 18037
intro 18038
mp 377 2395 12692
intro 18040
dne 18041
mp 369 18039 18042
mp 17914 2395 18043
intro 18044
gen 18045
mp 380 2395 18046
intro 18047
dne 18048
intro 18049
gen 18050
mp 17858 17903 18051
gen 18052
mp 383 17846 18053
intro 18054
= 8 365
imp 18056 89
all 18057
imp 18058 89
imp 18059 350
imp 311 18060
all 18061
imp 18062 354
imp 18063 89
imp 18064 89
imp 311 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 362 18070
all 18071
imp 1452 89
all 18073
imp 18074 89
imp 18075 350
imp 311 18076
all 18077
imp 18078 200
imp 18079 89
imp 18080 89
imp 311 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
ind 362
= 59 168
imp 18088 89
all 18089
imp 18090 89
imp 18075 18091
imp 311 18092
all 18093
imp 102 89
imp 18094 18095
imp 18096 89
imp 18097 89
imp 302 18098
imp 18099 89
spec 18084 193 2395
= 298 0
imp 18102 89
all 18103
imp 18104 89
spec 181 0 2395
imp 108 311
imp 307 18107
all 18108
spec 125 51 2395
spec 18109 1 18110
spec 18108 0 18111
mp 311 18112 2395
mp 18075 18113 2395
mp 18105 18106 18114
intro 18115
dne 18116
intro 18117
intro 18118
gen 18119
mp 18094 2395 18120
mp 102 18121 12337
intro 18122
mp 18097 17884 18123
intro 18124
mp 18100 18101 18125
intro 18126
mp 18086 18087 18127
= 8 621
imp 18129 89
all 18130
imp 18131 89
imp 18132 350
imp 311 18133
all 18134
imp 695 89
imp 18135 18136
imp 18137 89
imp 18138 89
imp 311 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
* 5 168
= 298 18145
imp 18146 89
all 18147
imp 18148 89
* 17 365
= 59 18150
imp 18151 89
all 18152
imp 18153 89
imp 18059 18154
imp 311 18155
all 18156
= 113 18145
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
imp 18157 18162
imp 18163 89
imp 18164 89
imp 18149 18165
imp 18166 89
spec 18142 17420 2395
= 298 168
imp 18169 89
all 18170
imp 18171 89
spec 318 1 2395
spec 317 6 18173
mp 311 18174 2395
spec 302 5 2395
mp 18172 18175 18176
mp 18149 2395 18177
imp 18004 89
= 70 112
imp 18180 89
all 18181
imp 18182 89
= 70 148
imp 18184 89
all 18185
imp 18186 89
imp 18183 18187
spec 331 1 2395
spec 330 5 18189
spec 18188 168 18190
imp 430 479
imp 311 18192
spec 18193 1 2395
mp 311 18194 2395
spec 333 17 15473
spec 209 168 15471
mp 18059 18197 2395
mp 18179 18198 2395
mp 369 18196 18199
mp 346 18195 18200
mp 350 18191 18201
mp 18154 2395 18202
intro 18203
= 64 18145
spec 18152 5 2395
= 7426 18150
subst 3417 1 168 2395 3470
* 1 365
= 370 18209
spec 66 168 2395
spec 18210 5 18211
subst 18207 168 1 18208 18212
mp 18205 18206 18213
intro 18214
mp 18154 2395 18215
intro 18216
mp 18179 18204 18217
intro 18218
dne 18219
intro 18220
intro 18221
gen 18222
mp 18157 2395 18223
= 8 18145
imp 18225 89
all 18226
imp 18227 89
spec 11482 1 11483
spec 13194 17420 18229
mp 121 18230 2395
spec 341 1 2395
spec 340 6 18232
mp 18172 18233 18176
mp 18228 18231 18234
mp 18161 18224 18235
intro 18236
mp 18164 18178 18237
intro 18238
mp 18167 18168 18239
intro 18240
intro 18241
mp 121 2395 2395
intro 18243
intro 18244
mp 355 2395 18245
intro 18246
dne 18247
mp 121 18242 18248
intro 18249
mp 353 2395 2395
intro 18251
intro 18252
mp 355 2395 18253
intro 18254
dne 18255
mp 353 18250 18256
intro 18257
mp 356 2395 2395
intro 18259
intro 18260
mp 358 2395 18261
intro 18262
dne 18263
mp 356 18258 18264
intro 18265
mp 358 2395 11653
intro 18267
dne 18268
mp 311 18266 18269
intro 18270
mp 359 18271 2395
mp 18144 2395 18272
intro 18273
gen 18274
mp 361 2395 18275
intro 18276
dne 18277
intro 18278
gen 18279
mp 18072 18128 18280
gen 18281
mp 364 18055 18282
intro 18283
+ 13717 1
= 18285 69
imp 18286 89
all 18287
imp 18288 89
= 25 13717
imp 18290 89
all 18291
imp 18292 89
= 113 14488
imp 18294 89
all 18295
imp 18296 89
+ 14488 1
= 18298 5
imp 18299 89
all 18300
imp 18301 89
imp 18302 121
imp 18297 18303
spec 13195 3985 13196
spec 18304 59 18305
= 5 3985
imp 3255 121
spec 110 5 2395
spec 18308 3985 18309
= 1 13717
refl 3985
law 18312
subst 18311 3985 5 13735 18313
mp 18307 18310 18314
mp 18293 18306 18315
= 18298 148
imp 18317 89
all 18318
imp 18319 89
imp 311 18320
imp 3151 18321
= 147 14499
imp 18323 89
all 18324
imp 18325 89
imp 108 18326
imp 3207 18327
all 18328
= 2045 112
imp 18330 89
all 18331
imp 18332 89
+ 5465 1
= 18334 148
imp 18335 89
all 18336
imp 18337 89
imp 108 18338
imp 18333 18339
all 18340
all 18341
spec 157 5 2395
spec 18342 5 18343
spec 18329 51 18344
spec 18322 1 18345
mp 3692 18346 11686
mp 311 18347 2395
mp 18289 18316 18348
intro 18349
gen 18350
gen 18351
mp 342 18284 18352
intro 18353
+ 16190 1
= 18355 16188
imp 18356 89
all 18357
imp 18358 89
= 5596 18
imp 18360 89
all 18361
imp 18362 89
imp 18363 13192
all 18364
spec 166 5 2395
spec 18365 1 18366
spec 164 51 18367
= 169 16188
imp 18369 89
all 18370
imp 18371 89
= 18355 168
imp 18373 89
all 18374
imp 18375 89
+ 14632 1
= 18377 365
imp 18378 89
all 18379
imp 18380 89
= 18377 5
imp 18382 89
all 18383
imp 18384 89
imp 3647 18385
imp 18381 18386
+ 13872 1
= 18388 17
imp 18389 89
all 18390
imp 18391 89
= 18388 5
imp 18393 89
all 18394
imp 18395 89
imp 108 18396
imp 18392 18397
all 18398
spec 125 16188 2395
spec 18399 6 18400
spec 18387 16216 18401
= 16188 6
imp 16192 18385
spec 110 16188 2395
spec 18404 6 18405
subst 18004 6 5092 16205 18006
subst 16192 5092 6 18407 16189
mp 18403 18406 18408
mp 18376 18402 18409
= 7 16188
imp 18411 89
all 18412
imp 18413 89
= 725 168
imp 18415 89
all 18416
imp 18417 89
imp 186 3647
imp 18418 18419
spec 3656 193 3657
spec 18420 16216 18421
mp 173 18422 2395
= 193 16216
imp 16215 186
spec 110 193 2395
spec 18425 16216 18426
subst 16219 16216 298 16218 16233
subst 16215 298 16216 18428 16235
mp 18424 18427 18429
mp 18414 18423 18430
mp 18372 18410 18431
mp 18359 18368 18432
intro 18433
gen 18434
gen 18435
mp 335 18354 18436
intro 18437
= 7131 415
imp 18439 89
all 18440
imp 18441 89
* 112 64
= 18443 69
spec 18440 64 2395
* 127 7328
= 18446 1
* 320 5
* 14499 17
= 18449 7426
refl 18448
law 18451
subst 18450 320 17 2395 18452
= 1 18449
spec 7116 1 7117
spec 14534 5 18455
subst 18454 18448 18443 18456 18452
subst 18447 18448 69 18453 18457
mp 18444 18445 18458
intro 18459
mp 18442 2395 18460
intro 18461
gen 18462
mp 323 2395 18463
intro 18464
dne 18465
intro 18466
gen 18467
gen 18468
gen 18469
mp 332 18438 18470
intro 18471
+ 15752 1
= 18473 69
imp 18474 89
all 18475
imp 18476 89
= 298 15752
imp 18478 89
all 18479
imp 18480 89
= 18473 5
imp 18482 89
all 18483
imp 18484 89
imp 18485 311
imp 18481 18486
spec 18109 15752 18110
spec 18487 59 18488
= 51 15752
= 51 1
imp 18491 311
spec 110 51 2395
spec 18492 15752 18493
= 1 15752
refl 15752
law 18496
subst 18495 15752 51 15767 18497
mp 18490 18494 18498
mp 18481 18489 18499
= 18473 148
imp 18501 89
all 18502
imp 18503 89
imp 311 18504
imp 556 18505
= 13260 14499
imp 18507 89
all 18508
imp 18509 89
imp 108 18510
imp 426 18511
all 18512
spec 13275 5 13276
spec 18513 51 18514
spec 18506 1 18515
mp 307 18516 2395
mp 311 18517 2395
mp 18477 18500 18518
intro 18519
intro 18520
gen 18521
gen 18522
mp 319 18472 18523
intro 18524
imp 97 302
spec 175 0 2395
spec 18526 1 18527
mp 97 18528 15249
gen 18529
mp 303 18525 18530
intro 18531
= 51 236
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
imp 234 18537
imp 18538 89
= 51 255
imp 18540 89
all 18541
imp 18542 89
imp 18543 89
imp 253 18544
imp 18545 89
= 51 274
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 272 18551
imp 18552 89
imp 18546 18553
imp 247 18554
all 18555
all 18556
imp 18539 89
imp 18557 18558
imp 18559 89
imp 18560 89
imp 18539 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
spec 295 51 2395
s 15752
= 228 18568
imp 18569 89
all 18570
imp 18571 89
* 1 18568
+ 18573 51
= 51 18574
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
imp 18572 18579
imp 18580 89
* 168 51
s 18582
= 7 18583
imp 18584 89
all 18585
imp 18586 89
* 1 18583
+ 18588 5
= 51 18589
imp 18590 89
all 18591
imp 18592 89
imp 18593 89
imp 18587 18594
imp 18595 89
* 266 51
s 18597
= 265 18598
imp 18599 89
all 18600
imp 18601 89
* 1 18598
+ 18603 263
= 51 18604
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
imp 18602 18609
imp 18610 89
imp 18596 18611
imp 247 18612
all 18613
all 18614
imp 18581 89
imp 18615 18616
imp 18617 89
imp 18618 89
imp 18581 18619
imp 18620 89
spec 18564 51 2395
+ 227 0
= 18623 18568
spec 18570 0 2395
= 18623 1
+ 51 51
= 1 18568
= 18568 1
= 1 18627
= 18627 1
+ 51 0
s 18632
= 18633 193
refl 18633
law 18635
subst 18634 18632 51 3473 18636
addS 51 0
law 18638
subst 18631 18633 227 18637 18639
refl 18627
law 18641
subst 18630 18627 227 18640 18642
= 18568 193
refl 18568
law 18645
subst 18644 15752 51 15767 18646
subst 18629 227 18627 18643 18647
subst 18628 18568 18627 18648 18646
+ 18627 0
add0 18627
law 18651
= 18623 16221
refl 18623
law 18654
subst 18653 227 18627 18643 18655
subst 18626 18650 18627 18652 18656
subst 18626 18627 18568 18649 18657
mp 18624 18625 18658
intro 18659
mp 18572 2395 18660
* 0 18568
+ 18662 51
= 51 18663
spec 18576 0 2395
= 1 18663
= 18663 1
+ 0 51
spec 3 51 2395
= 18663 16216
= 18662 1
* 0 18627
spec 49 18627 2395
= 18662 48
refl 18662
law 18675
subst 18674 18568 18627 18648 18676
subst 18671 18672 0 18673 18677
refl 18663
law 18679
subst 18670 18662 0 18678 18680
subst 18667 18668 51 18669 18681
subst 18666 18663 51 18682 18680
mp 18664 18665 18683
intro 18684
mp 18578 18661 18685
intro 18686
mp 18581 2395 18687
mp 18615 2395 11743
mp 18581 18689 18687
intro 18690
mp 18618 18688 18691
intro 18692
mp 18621 18622 18693
intro 18694
mp 18566 18567 18695
intro 18696
mp 297 18532 18697
intro 18698
mp 186 2395 13036
intro 18700
dne 18701
intro 18702
gen 18703
gen 18704
mp 226 18699 18705
intro 18706
imp 3417 89
spec 209 5 15471
imp 354 346
spec 206 5 2395
spec 18710 1 18711
mp 200 18712 2395
mp 204 18709 18713
spec 18308 1 18309
subst 3417 1 5 2395 3470
mp 104 18715 18716
mp 108 2395 18717
intro 18718
mp 18708 18714 18719
intro 18720
gen 18721
gen 18722
mp 222 18707 18723
intro 18724
spec 10646 1 10647
mp 108 18726 2395
mp 187 18727 2395
mp 186 3659 18728
mp 204 18729 2395
mp 3642 3643 18730
intro 18731
dne 18732
intro 18733
intro 18734
gen 18735
gen 18736
mp 215 18725 18737
intro 18738
mp 192 17735 2395
spec 1530 1 2395
= 2501 1
= 1 133
refl 135
law 18744
subst 18743 135 17 2395 18745
subst 2436 17 135 18746 2438
= 2501 128
+ 51 11489
+ 112 193
+ 127 6
= 1 18751
= 18751 1
+ 112 298
+ 127 5092
= 18755 1
+ 51 113
+ 51 5595
= 18758 298
spec 14090 1 14091
refl 18757
law 18761
subst 18759 113 11489 18760 18762
+ 127 298
+ 51 128
= 18764 18765
spec 14102 51 14103
spec 18766 1 18767
subst 18756 18757 18749 18763 18768
= 18751 128
refl 18750
law 18771
subst 18770 193 298 16235 18772
subst 18753 18754 18749 18769 18773
subst 18752 18750 18749 18774 18772
+ 14443 1
+ 13850 5
= 18777 1
+ 13850 1
= 18779 18765
spec 5096 112 5097
spec 18780 1 18781
subst 18778 18757 18749 18763 18782
= 2501 13
refl 725
law 18785
subst 18784 365 14443 14649 18786
subst 18742 18776 18749 18783 18787
subst 18742 18749 18750 18775 18788
subst 18748 193 5 16974 18789
subst 18742 135 17 18747 18790
mp 1741 18741 18791
intro 18792
mp 1532 2395 18793
intro 18794
gen 18795
mp 196 18740 18796
intro 18797
dne 18798
mp 1744 2395 18799
intro 18800
= 112 113
= 1 3730
refl 3722
law 18804
subst 18803 3722 17 16602 18805
subst 18802 0 1 17742 18806
subst 2412 25 5 2395 18807
mp 37 2395 18808
intro 18809
dne 18810
mp 1744 2395 18811
intro 18812
mp 192 18801 18813
intro 18814
dne 18815
mp 1744 2395 18816
intro 18817
gen 18818
mp 107 2395 18819
intro 18820
dne 18821
intro 18822
intro 18823
gen 18824
gen 18825
mp 211 18739 18826
intro 18827
= 8 168
imp 18829 89
all 18830
imp 18831 89
imp 223 18832
all 18833
imp 206 18834
all 18835
imp 97 89
imp 18837 18075
all 18838
ind 206
mp 97 2395 15249
intro 18841
dne 18842
intro 18843
gen 18844
mp 18839 18840 18845
= 25 365
imp 18847 89
all 18848
imp 18849 89
spec 175 1 2395
spec 174 17 18851
imp 18136 430
spec 18853 1 2395
= 622 6
imp 18855 89
all 18856
imp 18857 89
imp 695 18858
spec 175 17 2395
spec 18859 1 18860
mp 121 18861 2395
subst 2417 193 5 16974 18862
mp 1744 2395 18863
intro 18864
mp 354 18854 18865
mp 346 18852 18866
subst 18132 193 5 16974 18867
mp 18850 2395 18868
intro 18869
gen 18870
mp 196 18740 18871
intro 18872
dne 18873
mp 18832 2395 18874
intro 18875
spec 97 6 2395
subst 18059 0 1 17742 18877
mp 18832 2395 18878
intro 18879
mp 192 18876 18880
intro 18881
dne 18882
intro 18883
gen 18884
intro 18885
gen 18886
mp 18836 18846 18887
mp 207 18828 18888
intro 18889
= 193 0
imp 18891 89
= 6 193
imp 18893 89
all 18894
imp 18895 89
imp 18892 18896
imp 198 18897
all 18898
imp 1775 89
= 0 193
imp 18901 89
all 18902
imp 18903 89
imp 18900 18904
ind 198
mp 1775 2395 3636
intro 18907
dne 18908
intro 18909
mp 18905 18906 18910
= 193 193
spec 18894 1 2395
refl 193
law 18914
mp 18912 18913 18915
intro 18916
intro 18917
intro 18918
gen 18919
mp 18899 18911 18920
mp 199 18890 18921
intro 18922
spec 110 1 2395
spec 109 5 18924
subst 3142 5 1 2395 3414
mp 3417 18925 18926
mp 204 3660 18927
mp 3642 3643 18928
intro 18929
intro 18930
gen 18931
gen 18932
mp 190 18923 18933
intro 18934
nz 1
law 18936
+ 5 193
= 18938 3720
+ 1 6
= 18940 16221
= 6 0
imp 18941 18942
+ 1 168
= 18944 13
= 168 5
imp 18945 18946
all 18947
spec 46 193 2395
spec 18948 0 18949
spec 18943 5 18950
+ 17 6
= 18952 1
= 1 3722
refl 3720
law 18955
subst 18954 3720 5 3980 18956
subst 16171 5 3720 18957 2395
+ 17 5092
= 18959 1
+ 17 298
= 18961 16181
spec 13945 51 13946
spec 18962 1 18963
subst 18960 5094 16168 16179 18964
= 18952 25
refl 18938
law 18967
subst 18966 193 298 16235 18968
subst 18953 15103 16168 18965 18969
subst 18953 16168 7 16210 18970
subst 18953 7 3720 18958 18971
mp 18939 18951 18972
mp 18891 18937 18973
mp 89 2395 18974
intro 18975
gen 18976
mp 179 2395 18977
intro 18978
dne 18979
intro 18980
gen 18981
mp 182 18935 18982
intro 18983
spec 18416 1 2395
+ 365 5
= 18986 193
= 1 135
refl 25
law 18989
subst 18988 25 5 2395 18990
subst 3142 5 25 18991 3414
= 18986 1
+ 51 42
s 25
s 135
= 1 18996
= 18996 1
+ 42 51
+ 5 112
+ 19000 51
= 19001 1
+ 1 16172
spec 15104 17 15106
+ 1 16190
+ 5 14632
= 19006 8
refl 19005
law 19008
subst 19007 16190 16172 16597 19009
+ 19000 1
= 19011 13943
spec 22 17 13664
spec 19012 51 19013
subst 19002 19005 19003 19010 19014
subst 19002 19003 18994 19004 19015
s 42
= 1 19001
+ 42 0
s 19019
+ 19000 0
s 19021
= 19022 193
add0 42
law 19024
refl 19020
law 19026
subst 19023 19019 42 19025 19027
addS 42 0
law 19029
subst 19002 19020 19017 19028 19030
refl 18999
law 19032
subst 19018 18999 19017 19031 19033
= 18996 193
spec 11490 1 11491
refl 18995
law 19037
subst 19035 25 42 19036 19038
subst 18998 19017 18999 19034 19039
subst 18998 18999 18994 19016 19040
subst 18997 18995 18994 19041 19038
+ 14443 5
= 19043 1
+ 51 135
= 19045 298
refl 16181
law 19047
subst 19046 25 42 19036 19048
= 18776 18757
spec 5096 17 5097
spec 19050 1 19051
subst 19044 16181 18994 19049 19052
= 18986 13
refl 169
law 19055
subst 19054 168 16172 16612 19056
subst 18993 16180 18994 19053 19057
subst 18993 18994 18995 19042 19058
subst 18987 25 5 18992 19059
mp 170 18985 19060
intro 19061
mp 18418 2395 19062
intro 19063
gen 19064
mp 107 2395 19065
intro 19066
dne 19067
intro 19068
gen 19069
gen 19070
mp 176 18984 19071
intro 19072
spec 130 1 2395
+ 113 5
= 19075 18
= 5596 113
= 5595 112
imp 19077 19078
= 11185 8
= 11184 5
imp 19080 19081
all 19082
spec 40 113 2395
spec 19083 17 19084
spec 19079 5 19085
+ 5595 17
= 19087 1
+ 1 19000
+ 133 5
= 1 19090
= 19090 1
+ 17 127
+ 19093 5
= 19094 1
+ 5 11489
spec 32 112 13961
+ 17 5595
= 19098 25
refl 13943
law 19100
subst 19099 113 11489 18760 19101
+ 19093 1
+ 17 128
= 19103 19104
spec 13623 112 13624
spec 19105 1 19106
subst 19095 13943 19096 19102 19107
subst 19095 19096 19089 19097 19108
= 19090 13
spec 14090 5 14091
refl 159
law 19112
subst 19110 135 19000 19111 19113
subst 19092 19011 19089 19109 19114
subst 19091 159 19089 19115 19113
+ 11489 5
+ 5 127
+ 19118 17
= 19119 1
+ 1 135
+ 5 133
= 19122 8
refl 19121
law 19124
subst 19123 135 19000 19111 19125
+ 19118 1
= 19127 14110
spec 22 112 13664
spec 19128 5 19129
subst 19120 19121 19089 19126 19130
= 19087 42
refl 19075
law 19133
subst 19132 113 11489 18760 19134
subst 19088 19117 19089 19131 19135
subst 19088 19089 159 19116 19136
subst 19088 159 18 2395 19137
mp 19076 19086 19138
mp 114 19074 19139
intro 19140
mp 132 2395 19141
intro 19142
gen 19143
mp 162 2395 19144
intro 19145
dne 19146
intro 19147
gen 19148
gen 19149
gen 19150
mp 167 19073 19151
intro 19152
+ 7120 1
= 19154 146
imp 19155 89
all 19156
imp 19157 89
+ 7122 1
= 19159 7120
imp 19160 89
all 19161
imp 19162 89
+ 6616 7131
+ 7120 19164
= 19165 146
spec 19161 19164 2395
+ 6663 64
+ 7122 19168
= 19169 5543
= 1 13521
refl 538
law 19172
subst 19171 538 127 2395 19173
subst 8704 127 538 19174 8843
* 13521 5
+ 6663 19176
+ 7122 19177
* 13521 1
= 19178 19179
= 1 5595
refl 113
law 19182
subst 19181 113 17 2395 19183
subst 2436 17 113 19184 2438
= 19178 1
+ 6616 6618
+ 7181 19187
+ 64 19188
* 538 113
* 13521 5595
= 1 19191
= 19191 1
+ 5 431
* 19194 11489
+ 17 575
* 19196 19118
= 19197 1
+ 64 6616
+ 7181 6618
+ 19199 19200
+ 7328 6663
+ 7183 6635
+ 19202 19203
= 19204 1
+ 6616 19200
+ 64 19206
+ 6663 19203
+ 7328 19208
= 19209 7415
+ 6663 13595
+ 7183 15625
= 19211 19212
spec 16656 7181 16657
spec 19213 6618 19214
refl 19207
law 19216
subst 19210 19206 19188 19215 19217
+ 19202 1
+ 7328 15625
= 19219 19220
spec 8343 6616 8344
spec 19221 19200 19222
subst 19205 19207 19189 19218 19223
* 5 11489
* 431 11489
+ 19225 19226
* 17 19118
* 575 19118
+ 19228 19229
= 19230 1
+ 19199 19226
+ 19202 19229
= 19233 19219
= 19229 1
+ 7190 7120
+ 7192 7122
= 19237 1
+ 7181 7120
+ 7183 7122
= 19240 13595
refl 19239
law 19242
subst 19241 7120 6618 7125 19243
+ 1 7122
= 19237 19245
refl 19236
law 19247
subst 19246 7190 7181 7196 19248
subst 19238 19239 19200 19244 19249
* 575 8
+ 7192 5487
= 19251 19252
spec 7271 1 7272
spec 19253 112 19254
subst 19235 19236 19200 19250 19255
refl 19232
law 19257
subst 19234 19226 19200 19256 19258
+ 1 19229
= 19230 19260
= 19228 1
+ 59 6616
+ 69 6663
= 19264 16476
refl 19263
law 19266
subst 19265 59 64 7429 19267
spec 72 112 7864
subst 19262 19263 19199 19268 19269
refl 19227
law 19271
subst 19261 19225 19199 19270 19272
subst 19231 19232 19201 19259 19273
* 19196 1
+ 70 5487
= 19275 19276
spec 7463 431 7464
spec 19277 11489 19278
subst 19198 19227 19201 19274 19279
subst 19198 19201 19189 19224 19280
* 19194 113
* 19196 5595
= 19283 19275
refl 19282
law 19285
subst 19284 113 11489 18760 19286
* 1 5595
= 19191 19288
spec 5198 5 5199
refl 19190
law 19291
subst 19289 538 19194 19290 19292
subst 19193 19282 19195 19287 19293
subst 19193 19195 19189 19281 19294
subst 19192 19190 19189 19295 19292
+ 7181 6616
+ 64 19297
+ 6618 19298
+ 7183 6663
+ 7328 19300
+ 6635 19301
= 19302 1
+ 6618 19297
+ 64 19304
+ 6635 19300
+ 7328 19306
= 19307 7415
= 19306 1
+ 6618 6616
+ 7181 19310
+ 6635 6663
+ 7183 19312
= 19313 13595
+ 6635 1
+ 1 6635
= 19315 19316
spec 15 6618 2395
spec 19317 6616 19318
refl 19311
law 19320
subst 19314 19310 19187 19319 19321
+ 6635 13595
+ 7183 19315
= 19323 19324
+ 6657 8
+ 6657 1
+ 5 19327
= 19326 19328
all 19329
spec 34 6618 2395
spec 19330 7181 19331
spec 19325 6616 19332
subst 19309 19311 19188 19322 19333
refl 19305
law 19335
subst 19308 19304 19188 19334 19336
+ 6635 7415
+ 7328 19315
= 19338 19339
spec 19330 64 19331
spec 19340 19297 19341
subst 19303 19305 19189 19337 19342
* 538 1
+ 6616 19344
+ 6618 19345
+ 6635 19177
= 19347 19315
= 19177 1
+ 64 7181
+ 6616 19350
+ 7328 7183
+ 6663 19352
= 19353 1
+ 6616 7181
+ 64 19355
+ 6663 7183
+ 7328 19357
= 19358 7415
spec 16477 7181 16478
refl 19356
law 19361
subst 19359 19355 19297 19360 19362
+ 6663 7415
= 19364 19220
spec 16656 64 16657
spec 19365 7181 19366
subst 19354 19356 19298 19363 19367
= 19177 15625
= 19176 1
* 19194 1
* 19196 5
= 19372 1
+ 59 7190
+ 69 7192
= 19375 1
+ 64 7190
+ 7328 7192
= 19378 7415
refl 19377
law 19380
subst 19379 7190 7181 7196 19381
= 19375 7878
refl 19374
law 19384
subst 19383 59 64 7429 19385
subst 19376 19377 19350 19382 19386
spec 19277 1 19278
subst 19373 19374 19350 19387 19388
= 19176 64
refl 19344
law 19391
subst 19390 538 19194 19290 19392
subst 19370 19371 19350 19389 19393
refl 19345
law 19395
subst 19369 19344 19350 19394 19396
subst 19349 19351 19298 19368 19397
refl 19346
law 19399
subst 19348 19345 19298 19398 19400
+ 1 19177
= 19178 19402
+ 7120 19345
refl 19404
law 19405
subst 19403 7120 6618 7125 19406
subst 19186 19346 19299 19401 19407
subst 19186 19299 19189 19343 19408
subst 19186 19189 19190 19296 19409
subst 19180 113 17 19185 19410
subst 19170 538 127 19175 19411
mp 19166 19167 19412
intro 19413
mp 19163 2395 19414
intro 19415
gen 19416
mp 116 2395 19417
intro 19418
dne 19419
mp 19158 2395 19420
intro 19421
gen 19422
mp 131 2395 19423
intro 19424
dne 19425
intro 19426
intro 19427
gen 19428
gen 19429
gen 19430
gen 19431
mp 158 19153 19432
intro 19433
+ 879 1
= 19435 133
imp 19436 89
all 19437
imp 19438 89
+ 2005 1
= 19440 879
imp 19441 89
all 19442
imp 19443 89
+ 879 8
= 19445 133
spec 19442 8 2395
+ 2005 18
= 19448 11489
+ 13521 1
= 19448 19450
= 19448 1
+ 112 431
+ 5 19453
+ 1 19454
+ 538 113
+ 13521 5595
= 1 19457
= 19457 1
+ 19194 11489
+ 19196 19118
= 19461 1
+ 1 19453
+ 5 19463
spec 32 19453 13961
+ 431 11489
+ 5 19466
+ 575 19118
+ 17 19468
= 19469 25
= 19468 1
+ 1 879
+ 5 2005
= 19473 8
spec 5198 112 5199
refl 19472
law 19476
subst 19474 879 19453 19475 19477
+ 575 8
+ 5 998
= 19479 19480
spec 5058 1 5059
spec 19481 112 19482
subst 19471 19472 19463 19478 19483
refl 19467
law 19485
subst 19470 19466 19463 19484 19486
+ 19196 1
+ 17 998
= 19488 19489
spec 13623 431 13624
spec 19490 11489 19491
subst 19462 19467 19464 19487 19492
subst 19462 19464 19455 19465 19493
+ 19194 113
+ 19196 5595
= 19496 19488
refl 19495
law 19498
subst 19497 113 11489 18760 19499
+ 1 5595
= 19457 19501
refl 19456
law 19503
subst 19502 538 19194 19290 19504
subst 19459 19495 19460 19500 19505
subst 19459 19460 19455 19494 19506
subst 19458 19456 19455 19507 19504
+ 19453 13
+ 127 575
+ 19510 13673
= 19511 1
+ 1 19194
+ 112 19513
+ 5 19196
+ 127 19515
= 19516 1
+ 112 19194
+ 1 19518
+ 127 19196
+ 5 19520
= 19521 8
+ 127 25
= 19523 19104
spec 14102 5 14103
spec 19524 431 19525
refl 19519
law 19527
subst 19522 19518 19454 19526 19528
spec 14111 19194 14112
subst 19517 19519 19455 19529 19530
+ 431 13
+ 112 19532
+ 575 13673
+ 127 19534
= 19535 128
= 19534 1
+ 1 538
+ 5 13521
= 19539 8
refl 19538
law 19541
subst 19540 538 19194 19290 19542
spec 19481 5 19482
subst 19537 19538 19513 19543 19544
refl 19533
law 19546
subst 19536 19532 19513 19545 19547
+ 19510 1
+ 127 998
= 19549 19550
+ 538 1
= 19552 14099
all 19553
spec 23 112 2395
spec 19554 431 19555
spec 19551 13 19556
subst 19512 19533 19514 19548 19557
subst 19512 19514 19455 19531 19558
+ 19453 8
+ 19510 18
= 19561 19549
refl 19560
law 19563
subst 19562 8 13 13903 19564
+ 1 18
= 19448 19566
refl 19445
law 19568
subst 19567 879 19453 19475 19569
subst 19452 19560 19509 19565 19570
subst 19452 19509 19455 19559 19571
subst 19452 19455 19456 19508 19572
subst 19451 113 17 19185 19573
subst 19449 538 127 19175 19574
mp 19446 19447 19575
intro 19576
mp 19444 2395 19577
intro 19578
gen 19579
mp 116 2395 19580
intro 19581
dne 19582
mp 19439 2395 19583
intro 19584
gen 19585
mp 131 2395 19586
intro 19587
dne 19588
intro 19589
intro 19590
gen 19591
gen 19592
gen 19593
gen 19594
mp 145 19434 19595
intro 19596
= 5597 17
spec 18331 8 2395
+ 431 18
= 19600 1
= 19600 13
= 1 11184
subst 19603 5595 112 2395 11313
subst 3461 112 5595 19604 3463
+ 1 19118
+ 11184 5
= 1 19607
= 19607 1
+ 11486 5
= 19610 1
+ 5 8819
spec 32 127 13961
+ 17 538
= 19614 25
spec 8323 1 8324
refl 14110
law 19617
subst 19615 128 8819 19616 19618
+ 11486 1
+ 17 2045
= 19620 19621
spec 13623 127 13624
spec 19622 1 19623
subst 19611 14110 19612 19619 19624
subst 19611 19612 19606 19613 19625
= 19607 13
spec 8323 5 8324
refl 5596
law 19629
subst 19627 5595 19118 19628 19630
subst 19609 19127 19606 19626 19631
subst 19608 5596 19606 19632 19630
+ 127 13
+ 431 13673
= 19635 1
+ 5 11184
= 19637 8
refl 19501
law 19639
subst 19638 5595 19118 19628 19640
all 19481
spec 34 127 2395
spec 19642 1 19643
spec 14101 5 19644
subst 19636 19501 19606 19641 19645
= 19600 2045
refl 5597
law 19648
subst 19647 8 13 13903 19649
subst 19601 19634 19606 19646 19650
subst 19601 19606 5596 19633 19651
subst 19602 5595 112 19605 19652
subst 19601 113 17 19185 19653
mp 19598 19599 19654
intro 19655
mp 18333 2395 19656
intro 19657
gen 19658
mp 116 2395 19659
intro 19660
dne 19661
mp 13192 2395 19662
intro 19663
gen 19664
mp 116 2395 19665
intro 19666
dne 19667
intro 19668
intro 19669
gen 19670
gen 19671
gen 19672
mp 126 19597 19673
intro 19674
= 3720 1
spec 106 0 2395
= 3722 1
subst 19678 5 1 2395 3980
mp 19676 19677 19679
intro 19680
intro 19681
gen 19682
gen 19683
mp 111 19675 19684
intro 19685
= 16216 193
spec 100 51 2395
= 1 6
subst 19689 193 298 16235 18915
subst 16220 298 193 19690 16218
mp 19687 19688 19691
intro 19692
gen 19693
mp 103 19686 19694
intro 19695
spec 95 1 2395
spec 3 1 2395
mp 3 19697 19698
intro 19699
gen 19700
mp 98 19696 19701
intro 19702
= 16221 1
spec 90 0 2395
mp 19704 19705 16225
intro 19706
gen 19707
mp 93 19703 19708
intro 19709
* 69 193
* 5 193
* 17 19712
= 19711 19713
imp 84 19714
all 19715
* 1 0
* 5 19717
= 1802 19718
ind 84
* 69 0
= 19721 1
* 5 0
* 17 0
= 19724 70
= 1 19723
mul0 1
law 19727
refl 19717
law 19729
subst 19726 19717 0 19728 19730
refl 19723
law 19732
subst 19725 0 19717 19731 19733
= 1 19724
mul0 5
law 19736
subst 19735 19723 0 19737 19733
subst 17736 19723 19718 19734 19738
mul0 59
law 19740
subst 19722 0 19718 19739 19741
mp 19719 19720 19742
* 415 6
= 19744 1
+ 82 69
* 415 5
+ 19747 415
= 19748 1
+ 83 69
+ 16897 415
= 19751 1
+ 59 5
* 17 19753
+ 69 17
* 112 19755
= 19756 320
* 17 6
= 1 19758
mulS 5 1
law 19760
refl 19712
law 19762
subst 19759 19712 19753 19761 19763
refl 19754
law 19765
subst 19757 19753 19712 19764 19766
= 1 19756
+ 69 1
* 112 19769
+ 16897 320
= 19770 19771
spec 14502 59 14503
spec 19772 5 19773
subst 19768 19754 19750 19774 19766
subst 19752 19754 19713 19767 19775
= 19748 15977
refl 19746
law 19778
subst 19777 82 83 2395 19779
subst 19749 19750 19713 19776 19780
mulS 69 1
law 19782
subst 19745 19746 19713 19781 19783
intro 19784
gen 19785
mp 19716 19743 19786
gen 19787
gen 19788
mp 87 19710 19789
intro 19790
* 4120 5
= 19792 1
* 1 18
* 5 4120
= 19795 1
+ 7426 64
+ 6616 7328
= 19798 1
+ 70 64
+ 148 7328
+ 148 1
= 19801 19802
spec 66 1 2395
spec 65 5 19804
refl 19800
law 19806
subst 19803 64 59 19805 19807
+ 1 7328
= 19798 19809
spec 65 17 19804
refl 19797
law 19812
subst 19810 7426 70 19811 19813
subst 19799 19800 77 19808 19814
* 5 113
+ 6616 59
= 19816 19817
spec 73 17 13763
spec 19818 5 19819
subst 19796 19797 77 19815 19820
* 4120 1
* 1 4120
= 19822 19823
spec 66 18 2395
spec 19824 1 19825
subst 19793 19794 77 19821 19826
gen 19827
gen 19828
gen 19829
mp 81 19791 19830
intro 19831
* 17 18938
* 17 193
+ 69 19834
= 19833 19835
imp 72 19836
all 19837
* 5 16221
+ 59 19723
= 19839 19840
ind 72
* 17 3720
= 19843 1
= 69 1
+ 59 0
+ 69 0
= 19847 19769
refl 19846
law 19849
subst 19848 0 19723 19738 19850
= 1 19847
add0 59
law 19853
subst 19852 19846 59 19854 19850
subst 19845 19846 19840 19851 19855
= 19843 70
refl 19839
law 19858
subst 19857 16221 1 16225 19859
subst 19844 59 19840 19856 19860
mp 19841 19842 19861
* 112 18952
= 19863 1
* 17 9
s 18
* 112 19866
= 19867 1
+ 68 17
* 112 18
+ 19870 112
= 19871 1
+ 71 17
+ 415 148
+ 19874 112
= 19875 1
+ 70 17
+ 69 19877
+ 148 112
+ 415 19879
+ 415 1
= 19880 19881
* 112 6
= 1 19883
mulS 17 1
law 19885
refl 19834
law 19887
subst 19884 19834 19877 19886 19888
refl 19878
law 19890
subst 19882 19877 19834 19889 19891
+ 19874 1
+ 415 19802
= 19893 19894
+ 8519 5
+ 19896 1
+ 8519 8
= 19897 19898
all 19899
spec 23 69 2395
spec 19900 70 19901
spec 19895 17 19902
subst 19876 19878 19835 19892 19903
= 19871 11489
refl 19869
law 19906
subst 19905 68 71 2395 19907
subst 19872 19873 19835 19904 19908
mulS 17 8
law 19910
subst 19868 19869 19835 19909 19911
= 19863 320
addS 5 1
law 19914
refl 19833
law 19916
subst 19913 18938 9 19915 19917
subst 19864 19865 19835 19912 19918
intro 19919
gen 19920
mp 19838 19862 19921
gen 19922
gen 19923
mp 75 19832 19924
intro 19925
= 19712 17762
imp 65 19927
all 19928
= 19717 48
ind 65
= 19723 1
* 0 5
= 1 19933
spec 49 1 2395
refl 48
law 19936
subst 19934 48 0 19935 19937
subst 19932 0 48 19938 19728
mp 19930 19931 19939
= 19758 1
= 19755 1
+ 64 5
= 1 10662
spec 62 1 2395
spec 61 5 19945
refl 17762
law 19947
subst 19944 17762 19943 19946 19948
= 19755 42
refl 19753
law 19951
subst 19950 59 64 2395 19952
subst 19942 19943 17762 19949 19953
subst 19941 19753 17762 19954 19761
intro 19955
gen 19956
mp 19929 19940 19957
gen 19958
mp 67 19926 19959
intro 19960
* 6 193
+ 19712 193
= 19962 19963
imp 61 19964
all 19965
+ 19717 0
= 17885 19967
ind 61
= 17889 1
+ 19723 0
= 1 19971
add0 19717
law 19973
refl 19967
law 19975
subst 19972 19967 19717 19974 19976
subst 17736 19717 19967 19977 19731
subst 19970 0 19967 19978 17893
mp 19968 19969 19979
* 168 6
= 19981 1
+ 263 168
= 19983 1
+ 60 6
+ 69 5
+ 19986 168
= 19987 1
+ 60 5
s 19989
+ 19986 17
s 19991
= 19992 1
+ 19753 1
s 19994
+ 19755 5
s 19996
= 19997 1
+ 19753 193
+ 19755 6
= 20000 18940
refl 19999
law 20002
subst 20001 19753 19712 19764 20003
= 1 20000
addS 19753 1
law 20006
subst 20005 19999 19995 20007 20003
subst 19998 19999 19963 20004 20008
= 19992 193
+ 19986 1
+ 19769 5
= 20011 20012
+ 508 1
+ 19881 5
= 20014 20015
all 20016
spec 29 59 2395
spec 20017 1 20018
spec 20013 5 20019
refl 19990
law 20021
subst 20010 19989 19994 20020 20022
subst 19993 19995 19963 20009 20023
addS 60 5
law 20025
subst 19988 19990 19963 20024 20026
= 19983 18944
subst 20028 58 60 2395 18013
subst 19984 19985 19963 20027 20029
mulS 6 1
law 20031
subst 19982 18011 19963 20030 20032
intro 20033
gen 20034
mp 19966 19980 20035
gen 20036
mp 63 19961 20037
intro 20038
* 51 193
= 20040 193
imp 56 20041
all 20042
* 51 0
= 20044 0
ind 56
mul0 51
law 20047
mp 20045 20046 20048
* 51 6
= 20050 1
+ 55 51
+ 229 51
= 20053 1
+ 55 0
s 20055
+ 229 0
s 20057
= 20058 1
s 55
= 230 193
refl 20060
law 20062
subst 20061 55 1 2395 20063
= 20058 193
add0 55
law 20066
refl 20056
law 20068
subst 20065 20055 55 20067 20069
subst 20059 20060 193 20064 20070
addS 55 0
law 20072
subst 20054 20056 193 20071 20073
mulS 51 1
law 20075
subst 20051 20052 193 20074 20076
intro 20077
gen 20078
mp 20043 20049 20079
mp 57 20039 20080
intro 20081
= 3985 1
+ 19717 1
+ 19723 5
= 20085 1
= 20085 13
refl 20084
law 20088
subst 20087 19717 0 19728 20089
subst 20086 2 1 19698 20090
mulS 1 0
law 20092
subst 20083 20084 1 20091 20093
gen 20094
mp 54 20082 20095
intro 20096
* 0 193
= 20098 0
imp 49 20099
all 20100
* 0 0
= 20102 0
ind 49
mul0 0
law 20105
mp 20103 20104 20106
* 0 6
= 20108 1
+ 48 0
+ 19933 0
= 20111 1
add0 48
law 20113
subst 20112 48 0 2395 20114
mulS 0 1
law 20116
subst 20109 20110 0 20115 20117
intro 20118
gen 20119
mp 20101 20107 20120
mp 50 20097 20121
intro 20122
= 113 25
imp 20124 2408
= 128 8
= 127 5
imp 20126 20127
all 20128
spec 40 17 2395
spec 20129 5 20130
spec 20125 1 20131
= 135 1
= 19000 1
spec 14 5 16217
subst 20134 13 8 20135 2395
subst 20133 42 8 20136 19036
mp 36 20132 20137
intro 20138
gen 20139
gen 20140
gen 20141
mp 47 20123 20142
intro 20143
+ 17 193
= 20145 18938
imp 20146 37
imp 38 20147
all 20148
= 3720 16221
imp 20150 104
ind 38
subst 19678 16221 1 16225 2395
subst 3255 3720 1 20153 18957
intro 20154
mp 20151 20152 20155
= 18995 9
inj 25 8
law 20158
+ 112 6
= 20160 1
subst 20161 18938 9 19915 2395
= 1 20160
addS 17 1
law 20164
refl 20145
law 20166
subst 20163 20145 18995 20165 20167
subst 18998 20145 9 20162 20168
mp 20157 20159 20169
mp 36 2395 20170
intro 20171
intro 20172
gen 20173
mp 20149 20156 20174
gen 20175
gen 20176
mp 41 20144 20177
intro 20178
+ 112 18
= 20180 1
+ 4120 5
= 20182 1
+ 13673 1
+ 17 112
+ 20185 1
= 20186 14362
spec 13623 17 13624
spec 20187 1 20188
= 20182 13
spec 11490 5 11491
refl 19
law 20192
subst 20190 18 13673 20191 20193
subst 20183 20184 31 20189 20194
= 1 20182
+ 4120 1
= 20197 14361
spec 5599 5 5600
spec 20198 1 20199
subst 20196 19 20 20200 20193
subst 20181 19 31 20195 20201
gen 20202
gen 20203
gen 20204
mp 35 20179 20205
intro 20206
+ 17 13
+ 135 17
= 1 20209
spec 5599 1 5600
spec 13622 5 20211
refl 26
law 20213
subst 20210 26 20208 20212 20214
= 20180 113
refl 20
law 20217
subst 20216 8 13 13903 20218
subst 20181 20208 26 20215 20219
subst 20183 20 26 20220 20200
gen 20221
gen 20222
gen 20223
mp 30 20207 20224
intro 20225
+ 18 193
+ 17 18938
= 20227 20228
imp 21 20229
all 20230
+ 8 0
+ 5 16221
= 20232 20233
ind 21
+ 18 0
= 20236 1
= 18 25
= 1 3720
refl 16221
law 20240
subst 20239 16221 1 16225 20241
subst 20238 1 16221 20242 3477
add0 8
law 20244
subst 20237 8 20233 20243 20245
mp 20234 20235 20246
+ 4120 6
= 20248 1
s 19
s 20182
= 20251 1
s 20
s 20180
= 20254 1
+ 17 9
+ 112 19866
= 20257 113
= 1 18952
subst 20259 18938 9 19915 18968
refl 20256
law 20261
subst 20258 9 18938 20260 20262
= 1 20257
addS 17 8
law 20265
subst 20264 20256 20253 20266 20262
subst 20255 20256 20228 20263 20267
= 20251 193
refl 20250
law 20270
subst 20269 19 20 2395 20271
subst 20252 20253 20228 20268 20272
addS 18 1
law 20274
subst 20249 20250 20228 20273 20275
intro 20276
gen 20277
mp 20231 20247 20278
gen 20279
gen 20280
mp 24 20226 20281
intro 20282
= 18938 16163
imp 14 20284
all 20285
= 16221 2
ind 14
+ 0 5
= 1 20289
refl 2
law 20291
subst 20290 2 1 19698 20292
subst 19676 1 2 20293 16225
mp 20287 20288 20294
= 19866 1
s 13
= 1 16166
spec 11 1 2395
spec 10 5 20299
subst 20298 16163 20297 20300 16237
= 19866 193
refl 9
law 20303
subst 20302 8 13 2395 20304
subst 20296 20297 16163 20301 20305
subst 18953 9 16163 20306 19915
intro 20307
gen 20308
mp 20286 20295 20309
gen 20310
mp 16 20283 20311
intro 20312
+ 6 193
s 18938
= 20314 20315
imp 10 20316
all 20317
+ 193 0
= 20319 16222
ind 10
+ 6 0
= 20322 1
subst 18893 1 16221 20242 18915
add0 193
law 20325
subst 20323 193 16222 20324 20326
mp 20320 20321 20327
+ 168 6
= 20329 1
s 7
s 16169
= 20332 1
s 9
s 19866
= 20335 193
refl 20334
law 20337
subst 20336 9 18938 20260 20338
= 20332 193
refl 20331
law 20341
subst 20340 7 9 2395 20342
subst 20333 20334 20315 20339 20343
addS 6 1
law 20345
subst 20330 20331 20315 20344 20346
intro 20347
gen 20348
mp 20318 20328 20349
gen 20350
mp 12 20313 20351
intro 20352
+ 0 193
= 20354 193
imp 3 20355
all 20356
+ 0 0
= 20358 0
ind 3
mp 20359 20360 3573
+ 0 6
= 20362 1
s 2
s 20289
= 20365 193
refl 20364
law 20367
subst 20366 2 1 2395 20368
addS 0 1
law 20370
subst 20363 20364 193 20369 20371
intro 20372
gen 20373
mp 20357 20361 20374
mp 4 20353 20375"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5)))))))))))))))))) :=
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
