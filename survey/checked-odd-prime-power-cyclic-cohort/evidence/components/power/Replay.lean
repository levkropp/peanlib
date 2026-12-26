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
v n5
s 22
+ 23 2
v n6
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
v n7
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
* 2 57
+ 62 12
= 22 63
imp 64 8
all 65
imp 66 8
imp 67 8
imp 61 68
imp 69 8
v n13
s 71
s 72
+ 73 2
= 74 22
imp 75 8
all 76
imp 77 8
= 4 0
imp 78 79
+ 22 2
= 81 72
imp 82 8
all 83
imp 84 8
v n8
+ 86 53
v n16
s 88
= 87 89
s 1
+ 91 2
= 92 6
imp 93 8
all 94
imp 95 8
+ 13 1
= 12 97
imp 98 8
all 99
imp 100 8
imp 101 8
imp 96 102
imp 103 8
v n21
s 105
= 52 106
imp 107 8
all 108
imp 109 8
* 51 53
s 111
= 44 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 4
= 55 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
* 51 4
s 126
+ 127 2
s 51
* 129 53
s 130
= 128 131
imp 132 8
all 133
imp 134 8
* 2 131
+ 136 126
= 55 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 135 142
imp 143 8
imp 125 144
imp 110 145
all 146
all 147
v n19
s 149
s 150
* 151 4
s 152
= 24 153
imp 154 8
all 155
imp 156 8
* 2 153
+ 158 22
= 12 159
imp 160 8
all 161
imp 162 8
imp 163 8
imp 157 164
imp 165 8
imp 166 8
imp 148 167
imp 168 8
imp 169 8
imp 104 170
imp 171 8
imp 172 8
all 173
imp 174 8
imp 175 8
all 176
imp 177 8
= 52 71
imp 179 8
all 180
imp 181 8
imp 182 145
all 183
all 184
s 55
+ 186 2
v n11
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
imp 104 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
= 52 86
imp 217 8
all 218
imp 219 8
imp 220 145
all 221
all 222
+ 54 2
* 26 4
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
imp 104 243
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
imp 178 261
imp 262 8
imp 263 8
imp 90 264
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
v n9
= 52 283
imp 284 8
all 285
imp 286 8
* 4 88
s 288
+ 289 2
= 290 131
imp 291 8
all 292
imp 293 8
+ 136 288
= 55 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 294 300
imp 301 8
imp 125 302
imp 287 303
all 304
all 305
* 46 4
s 307
= 224 308
imp 309 8
all 310
imp 311 8
* 2 308
+ 313 53
= 12 314
imp 315 8
all 316
imp 317 8
imp 318 8
imp 312 319
imp 320 8
imp 321 8
imp 306 322
imp 323 8
imp 324 8
imp 104 325
imp 326 8
imp 327 8
all 328
imp 329 8
imp 330 8
all 331
imp 332 8
= 12 252
imp 334 8
imp 333 335
imp 336 8
imp 337 8
imp 282 338
imp 339 8
imp 340 8
all 341
imp 342 8
imp 343 8
all 344
imp 345 8
+ 12 4
s 347
+ 348 2
s 54
* 350 55
s 351
= 349 352
imp 353 8
all 354
imp 355 8
* 2 352
+ 357 347
= 22 358
imp 359 8
all 360
imp 361 8
imp 362 8
imp 356 363
imp 364 8
imp 365 8
imp 346 366
imp 367 8
imp 368 8
imp 70 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 50 377
all 378
imp 379 8
imp 42 380
imp 381 8
imp 382 8
imp 21 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
= 187 29
imp 392 8
all 393
imp 394 8
+ 34 55
= 12 396
imp 397 8
all 398
imp 399 8
imp 400 8
imp 395 401
imp 402 8
+ 72 2
= 404 22
imp 405 8
all 406
imp 407 8
imp 408 79
= 81 71
imp 410 8
all 411
imp 412 8
= 87 88
= 52 105
imp 415 8
all 416
imp 417 8
imp 418 145
all 419
all 420
* 150 4
s 422
= 24 423
imp 424 8
all 425
imp 426 8
* 2 423
+ 428 22
= 12 429
imp 430 8
all 431
imp 432 8
imp 433 8
imp 427 434
imp 435 8
imp 436 8
imp 421 437
imp 438 8
imp 439 8
imp 104 440
imp 441 8
imp 442 8
all 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 448 261
imp 449 8
imp 450 8
imp 414 451
imp 452 8
imp 453 8
all 454
imp 455 8
imp 456 8
all 457
imp 458 8
imp 459 8
all 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 413 465
imp 466 8
imp 409 467
imp 468 8
imp 469 338
imp 470 8
imp 471 8
all 472
imp 473 8
imp 474 8
all 475
imp 476 8
imp 477 366
imp 478 8
imp 479 8
imp 70 480
imp 481 8
imp 482 8
all 483
imp 484 8
imp 485 8
all 486
imp 487 8
imp 50 488
all 489
imp 490 8
imp 403 491
imp 492 8
imp 493 8
imp 21 494
imp 495 8
imp 496 8
all 497
imp 498 8
imp 499 8
all 500
imp 501 8
= 44 45
imp 503 8
all 504
imp 505 8
imp 506 488
all 507
imp 508 8
imp 239 509
imp 510 8
imp 511 8
imp 21 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 8
all 518
imp 519 8
* 55 2
+ 4 521
= 12 522
imp 520 523
imp 502 524
imp 391 525
all 526
all 527
all 528
all 529
all 530
all 531
s 186
* 533 4
s 534
= 224 535
imp 536 8
all 537
imp 538 8
* 2 535
+ 540 53
= 12 541
imp 542 8
all 543
imp 544 8
imp 545 8
imp 539 546
imp 547 8
= 44 23
imp 549 8
all 550
imp 551 8
s 283
+ 553 2
= 554 22
imp 555 8
all 556
imp 557 8
imp 558 79
= 81 283
imp 560 8
all 561
imp 562 8
v n12
= 87 564
v n17
= 52 566
imp 567 8
all 568
imp 569 8
imp 570 145
all 571
all 572
v n15
s 574
* 575 4
s 576
= 24 577
imp 578 8
all 579
imp 580 8
* 2 577
+ 582 22
= 12 583
imp 584 8
all 585
imp 586 8
imp 587 8
imp 581 588
imp 589 8
imp 590 8
imp 573 591
imp 592 8
imp 593 8
imp 104 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 261
imp 603 8
imp 604 8
imp 565 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 613 8
all 614
imp 615 8
imp 616 8
all 617
imp 618 8
imp 563 619
imp 620 8
imp 559 621
imp 622 8
v n14
* 4 624
s 625
+ 626 2
= 627 131
imp 628 8
all 629
imp 630 8
+ 136 625
= 55 632
imp 633 8
all 634
imp 635 8
imp 636 8
imp 631 637
imp 638 8
imp 125 639
imp 287 640
all 641
all 642
imp 643 322
imp 644 8
imp 645 8
imp 104 646
imp 647 8
imp 648 8
all 649
imp 650 8
imp 651 8
all 652
imp 653 8
imp 654 335
imp 655 8
imp 656 8
imp 623 657
imp 658 8
imp 659 8
all 660
imp 661 8
imp 662 8
all 663
imp 664 8
imp 665 366
imp 666 8
imp 667 8
imp 70 668
imp 669 8
imp 670 8
all 671
imp 672 8
imp 673 8
all 674
imp 675 8
imp 552 676
all 677
imp 678 8
imp 548 679
imp 680 8
imp 681 8
imp 21 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 8
all 688
imp 689 8
= 52 25
imp 691 8
all 692
imp 693 8
* 4 46
s 695
+ 696 2
= 697 131
imp 698 8
all 699
imp 700 8
+ 136 695
= 55 702
imp 703 8
all 704
imp 705 8
imp 706 8
imp 701 707
imp 708 8
imp 125 709
imp 694 710
all 711
all 712
* 186 4
s 714
= 224 715
imp 716 8
all 717
imp 718 8
* 2 715
+ 720 53
= 12 721
imp 722 8
all 723
imp 724 8
imp 725 8
imp 719 726
imp 727 8
imp 728 8
imp 713 729
imp 730 8
imp 731 8
imp 104 732
imp 733 8
imp 734 8
all 735
imp 736 8
imp 737 8
all 738
imp 739 8
imp 690 740
all 741
all 742
all 743
imp 532 744"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
s 238
* 373 5
s 374
= 372 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 112
= 17 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
= 7 241
imp 389 89
all 390
imp 391 89
v n11
s 393
+ 394 1
= 395 240
imp 396 89
all 397
imp 398 89
= 5 0
imp 399 400
+ 240 1
= 402 393
imp 403 89
all 404
imp 405 89
v n8
+ 407 112
v n14
= 408 409
s 51
+ 411 1
= 412 358
imp 413 89
all 414
imp 415 89
+ 363 51
= 17 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 416 422
imp 423 89
v n19
= 169 425
imp 426 89
all 427
imp 428 89
* 168 5
s 430
+ 431 1
s 168
* 433 112
s 434
= 432 435
imp 436 89
all 437
imp 438 89
* 1 435
+ 440 430
= 127 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 307 448
imp 429 449
all 450
all 451
+ 241 1
v n17
s 454
* 455 5
s 456
= 453 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 240
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
imp 452 471
imp 472 89
imp 473 89
imp 424 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
v n13
= 169 483
imp 484 89
all 485
imp 486 89
imp 487 449
all 488
all 489
* 394 5
s 491
= 239 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 127
= 17 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
imp 505 89
imp 490 506
imp 507 89
imp 508 89
imp 424 509
imp 510 89
imp 511 89
all 512
imp 513 89
imp 514 89
all 515
imp 516 89
= 169 407
imp 518 89
all 519
imp 520 89
imp 521 449
all 522
all 523
v n6
s 525
* 526 5
s 527
= 372 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 112
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
imp 541 89
imp 524 542
imp 543 89
imp 544 89
imp 424 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
* 59 240
= 554 17
imp 555 89
imp 553 556
imp 557 89
imp 558 89
imp 517 559
imp 560 89
imp 561 89
imp 482 562
imp 563 89
imp 564 89
imp 410 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 406 579
imp 580 89
imp 401 581
imp 582 89
v n9
= 169 584
imp 585 89
all 586
imp 587 89
* 5 409
s 589
+ 590 1
= 591 435
imp 592 89
all 593
imp 594 89
+ 440 589
= 127 596
imp 597 89
all 598
imp 599 89
imp 600 89
imp 595 601
imp 602 89
imp 307 603
imp 588 604
all 605
all 606
v n7
s 608
* 609 5
s 610
= 372 611
imp 612 89
all 613
imp 614 89
* 1 611
+ 616 112
= 17 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
imp 624 89
imp 607 625
imp 626 89
imp 627 89
imp 424 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
= 17 59
imp 637 89
imp 636 638
imp 639 89
imp 640 89
imp 583 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 89
all 647
imp 648 89
s 18
+ 650 1
s 261
* 652 127
s 653
= 651 654
imp 655 89
all 656
imp 657 89
* 1 654
+ 659 18
= 240 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 658 665
imp 666 89
imp 667 89
imp 649 668
imp 669 89
imp 670 89
imp 336 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 392 679
all 680
imp 681 89
imp 388 682
imp 683 89
imp 684 89
imp 371 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 239 528
imp 694 89
all 695
imp 696 89
+ 533 127
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
= 7 608
imp 706 89
all 707
imp 708 89
s 483
+ 710 1
= 711 240
imp 712 89
all 713
imp 714 89
imp 715 400
= 402 483
imp 717 89
all 718
imp 719 89
v n16
= 408 721
v n21
= 169 723
imp 724 89
all 725
imp 726 89
imp 727 449
all 728
all 729
s 425
* 731 5
s 732
= 453 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 240
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 746 89
imp 730 747
imp 748 89
imp 749 89
imp 424 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 562
imp 759 89
imp 760 89
imp 722 761
imp 762 89
imp 763 89
all 764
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
imp 720 775
imp 776 89
imp 716 777
imp 778 89
* 5 721
s 780
+ 781 1
= 782 435
imp 783 89
all 784
imp 785 89
+ 440 780
= 127 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 786 792
imp 793 89
imp 307 794
imp 588 795
all 796
all 797
imp 798 625
imp 799 89
imp 800 89
imp 424 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 638
imp 810 89
imp 811 89
imp 779 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 817 89
all 818
imp 819 89
imp 820 668
imp 821 89
imp 822 89
imp 336 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 709 831
all 832
imp 833 89
imp 705 834
imp 835 89
imp 836 89
imp 371 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 407
+ 846 1
= 847 525
imp 848 89
all 849
imp 850 89
imp 851 400
+ 525 1
= 853 407
imp 854 89
all 855
imp 856 89
+ 584 112
= 858 393
= 169 721
imp 860 89
all 861
imp 862 89
imp 863 449
all 864
all 865
s 409
* 867 5
s 868
= 453 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 240
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
imp 882 89
imp 866 883
imp 884 89
imp 885 89
imp 424 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
= 169 409
imp 895 89
all 896
imp 897 89
imp 898 449
all 899
all 900
v n12
s 902
* 903 5
s 904
= 239 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 127
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 424 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 559
imp 931 89
imp 932 89
imp 894 933
imp 934 89
imp 935 89
imp 859 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 857 950
imp 951 89
imp 852 952
imp 953 89
v n10
= 169 955
imp 956 89
all 957
imp 958 89
* 5 393
s 960
+ 961 1
= 962 435
imp 963 89
all 964
imp 965 89
+ 440 960
= 127 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 307 974
imp 959 975
all 976
all 977
* 846 5
s 979
= 372 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
imp 993 89
imp 978 994
imp 995 89
imp 996 89
imp 424 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 638
imp 1006 89
imp 1007 89
imp 954 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
= 17 8
imp 1017 89
imp 1016 1018
imp 1019 89
imp 1020 89
imp 845 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 693 1029
all 1030
all 1031
all 1032
all 1033
= 372 358
imp 1035 89
all 1036
imp 1037 89
+ 363 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
= 7 0
imp 1047 89
all 1048
imp 1049 89
s 955
+ 1051 1
= 1052 240
imp 1053 89
all 1054
imp 1055 89
imp 1056 400
= 402 955
imp 1058 89
all 1059
imp 1060 89
= 408 483
v n18
= 169 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 449
all 1068
all 1069
s 721
* 1071 5
s 1072
= 453 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 240
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1086 89
imp 1070 1087
imp 1088 89
imp 1089 89
imp 424 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 562
imp 1099 89
imp 1100 89
imp 1062 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1061 1115
imp 1116 89
imp 1057 1117
imp 1118 89
* 5 483
s 1120
+ 1121 1
= 1122 435
imp 1123 89
all 1124
imp 1125 89
+ 440 1120
= 127 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1126 1132
imp 1133 89
imp 307 1134
imp 588 1135
all 1136
all 1137
imp 1138 625
imp 1139 89
imp 1140 89
imp 424 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 638
imp 1150 89
imp 1151 89
imp 1119 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 668
imp 1161 89
imp 1162 89
imp 336 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1050 1171
all 1172
imp 1173 89
imp 1046 1174
imp 1175 89
imp 1176 89
imp 371 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 191
all 1186
all 1187
all 1188
imp 186 89
imp 1190 204
all 1191
all 1192
= 169 0
imp 1194 89
all 1195
imp 1196 89
imp 1197 449
all 1198
all 1199
imp 424 89
imp 1200 1201
imp 1202 89
imp 1203 89
imp 424 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
= 356 6
imp 1213 89
all 1214
imp 1215 89
all 1216
= 356 17
imp 1218 89
all 1219
imp 1220 89
= 356 5
imp 1222 89
all 1223
imp 1224 89
= 356 69
imp 1226 89
all 1227
imp 1228 89
imp 1225 1229
imp 1221 1230
all 1231
all 1232
* 112 1
= 1234 17
imp 1235 89
all 1236
imp 1237 89
= 1234 69
imp 1239 89
all 1240
imp 1241 89
imp 1238 1242
all 1243
all 1244
all 1245
imp 173 108
all 1247
all 1248
= 25 69
imp 1250 89
all 1251
imp 1252 89
imp 1225 1253
all 1254
all 1255
= 8 112
imp 1257 89
all 1258
imp 1259 89
= 59 17
imp 1261 89
all 1262
imp 1263 89
imp 1260 1264
imp 1225 1265
all 1266
imp 121 89
imp 1267 1268
imp 1269 89
imp 1270 89
imp 1225 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
all 1276
all 1277
= 279 17
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 278 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
all 1288
all 1289
imp 316 307
all 1291
all 1292
all 1293
all 1294
imp 307 89
all 1296
imp 1297 89
all 1298
all 1299
all 1300
imp 1225 197
all 1302
* 5 5
* 5 1304
s 1305
= 58 1306
imp 1307 89
all 1308
imp 1309 89
imp 1225 1310
all 1311
* 112 17
* 1313 59
* 148 70
= 1314 1315
all 1316
all 1317
all 1318
all 1319
= 356 127
imp 1321 89
all 1322
imp 1323 89
= 8 127
imp 1325 89
all 1326
imp 1327 89
= 59 240
imp 1329 89
all 1330
imp 1331 89
imp 1328 1332
imp 1225 1333
all 1334
= 25 112
imp 1336 89
all 1337
imp 1338 89
* 168 240
s 1340
* 1341 5
* 261 240
s 1343
* 1344 1
s 1345
= 1342 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 234 1353
imp 1339 1354
imp 1335 1355
imp 1324 1356
all 1357
all 1358
all 1359
all 1360
s 70
* 5 1362
+ 1363 1
* 17 1364
s 1365
s 69
* 1367 1362
= 1366 1368
all 1369
all 1370
all 1371
= 59 112
imp 1373 89
all 1374
imp 1375 89
imp 204 1376
imp 1225 1377
all 1378
= 7 112
imp 1380 89
all 1381
imp 1382 89
* 6 127
s 1384
* 1385 1
* 323 17
s 1387
= 1386 1388
imp 1389 89
all 1390
imp 1391 89
imp 1383 1392
all 1393
imp 1394 89
all 1395
imp 1396 89
imp 1379 1397
imp 1221 1398
all 1399
all 1400
s 266
+ 1313 5
* 1402 1403
+ 17 1404
* 1 1403
+ 1406 17
* 1407 261
+ 1408 5
= 1405 1409
all 1410
all 1411
all 1412
all 1413
* 323 1
= 1415 5
imp 1416 89
all 1417
imp 1418 89
+ 240 5
= 1420 329
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 327 1425
imp 1426 89
imp 1419 1427
imp 336 1428
all 1429
all 1430
all 1431
all 1432
all 1433
= 356 112
imp 1435 89
all 1436
imp 1437 89
= 59 127
imp 1439 89
all 1440
imp 1441 89
imp 1260 1442
imp 1225 1443
all 1444
= 5 329
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 327 1450
imp 1451 89
= 169 240
imp 1453 89
all 1454
imp 1455 89
* 168 525
s 1457
= 7 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 5
= 608 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
= 112 1464
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1462 1476
imp 1477 89
imp 1471 1478
imp 1456 1479
all 1480
all 1481
imp 1482 89
imp 1452 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1260 1488
imp 1445 1489
imp 1438 1490
all 1491
all 1492
all 1493
all 1494
imp 307 1328
all 1496
all 1497
all 1498
all 1499
= 128 5
imp 1501 89
all 1502
imp 1503 89
* 168 127
s 1505
= 7 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 5
= 112 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1471 1519
imp 1456 1520
all 1521
all 1522
imp 1523 89
all 1524
imp 1525 89
imp 1504 1526
imp 1267 1527
imp 1225 1528
all 1529
all 1530
all 1531
all 1532
s 246
= 372 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 112
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
= 169 525
imp 1548 89
all 1549
imp 1550 89
* 168 608
s 1552
= 7 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 5
= 407 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 307
imp 1551 1567
all 1568
all 1569
imp 1570 89
imp 1547 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
all 1579
all 1580
all 1581
all 1582
* 168 407
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1 1585
+ 1590 5
= 584 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 1471
imp 1456 1599
all 1600
all 1601
= 169 112
imp 1603 89
all 1604
imp 1605 89
= 240 1512
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1510 1611
imp 1612 89
imp 1613 1471
imp 1606 1614
imp 1602 1615
all 1616
all 1617
all 1618
all 1619
all 1620
all 1621
all 1622
imp 1551 449
all 1624
all 1625
imp 1547 89
imp 1626 1627
imp 1628 89
imp 1629 89
imp 424 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 169 526
imp 1639 89
all 1640
imp 1641 89
imp 1642 449
all 1643
all 1644
* 238 112
s 1646
+ 1647 1
= 1648 375
imp 1649 89
all 1650
imp 1651 89
+ 380 1646
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 424 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1638 1672
all 1673
all 1674
imp 1638 89
all 1676
imp 1677 89
all 1678
imp 1046 89
imp 1200 1680
imp 1681 89
imp 1682 89
imp 424 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
= 1 51
imp 1691 1692
all 1693
imp 388 89
imp 1645 1695
imp 1696 89
imp 1697 89
imp 424 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
= 169 608
imp 1707 89
all 1708
imp 1709 89
imp 1710 449
all 1711
all 1712
* 241 5
s 1714
= 372 1715
imp 1716 89
all 1717
imp 1718 89
* 1 1715
+ 1720 112
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1719 1726
imp 1727 89
imp 1728 89
imp 1713 1729
imp 1730 89
imp 1731 89
imp 424 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
* 168 1
= 5 1741
imp 1742 89
imp 1740 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1706 1748
all 1749
all 1750
imp 1638 1225
all 1752
all 1753
= 239 1715
imp 1755 89
all 1756
imp 1757 89
+ 1720 127
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1766 89
imp 1713 1767
imp 1768 89
imp 1769 89
imp 424 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1740 104
imp 1778 1779
all 1780
all 1781
all 1782
+ 609 1
= 1784 525
imp 1785 89
all 1786
imp 1787 89
= 127 0
imp 1788 1789
= 853 608
imp 1791 89
all 1792
imp 1793 89
= 858 955
v n15
= 169 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 449
all 1801
all 1802
* 710 5
s 1804
= 453 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 240
= 17 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1818 89
imp 1803 1819
imp 1820 89
imp 1821 89
imp 424 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 59 407
= 1831 17
imp 1832 89
imp 553 1833
imp 1834 89
imp 1835 89
imp 930 1836
imp 1837 89
imp 1838 89
imp 1830 1839
imp 1840 89
imp 1841 89
imp 1795 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1794 1856
imp 1857 89
imp 1790 1858
imp 1859 89
+ 240 112
= 1861 525
= 169 393
imp 1863 89
all 1864
imp 1865 89
imp 1866 449
all 1867
all 1868
s 584
* 1870 5
s 1871
= 453 1872
imp 1873 89
all 1874
imp 1875 89
* 1 1872
+ 1877 240
= 17 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1876 1883
imp 1884 89
imp 1885 89
imp 1869 1886
imp 1887 89
imp 1888 89
imp 424 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 959 449
all 1898
all 1899
= 239 980
imp 1901 89
all 1902
imp 1903 89
+ 985 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
imp 424 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 59 127
= 1925 17
imp 553 1926
imp 1924 1927
imp 1897 1928
imp 1862 1929
imp 1860 1930
all 1931
all 1932
all 1933
all 1934
all 1935
all 1936
all 1937
= 372 17
imp 1939 89
all 1940
imp 1941 89
imp 1942 191
imp 1926 89
imp 553 1944
imp 1945 89
imp 1946 89
imp 1924 1947
imp 1948 89
imp 1949 89
imp 1897 1950
imp 1951 89
imp 1952 89
imp 1862 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1339 1967
imp 1968 89
imp 1943 1969
imp 1970 89
imp 1971 191
imp 1942 1972
all 1973
all 1974
all 1975
= 239 112
imp 1977 89
all 1978
imp 1979 89
imp 1980 400
= 113 127
imp 1982 89
all 1983
imp 1984 89
+ 525 112
= 1986 608
= 169 902
imp 1988 89
all 1989
imp 1990 89
imp 1991 449
all 1992
all 1993
* 1051 5
s 1995
= 453 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 240
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
imp 2009 89
imp 1994 2010
imp 2011 89
imp 2012 89
imp 424 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
= 239 1872
imp 2022 89
all 2023
imp 2024 89
+ 1877 127
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 1869 2034
imp 2035 89
imp 2036 89
imp 424 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 559
imp 2046 89
imp 2047 89
imp 2021 2048
imp 2049 89
imp 2050 89
imp 1987 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1985 2065
imp 2066 89
imp 1981 2067
imp 2068 89
imp 1980 191
imp 2045 1947
imp 2071 89
imp 2072 89
imp 2021 2073
imp 2074 89
imp 2075 89
imp 1987 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 1985 2090
imp 2091 89
imp 2070 2092
imp 2093 89
imp 2094 104
imp 2069 2095
all 2096
all 2097
all 2098
all 2099
imp 1926 1860
imp 553 2101
imp 1924 2102
imp 1897 2103
imp 1862 2104
all 2105
all 2106
all 2107
all 2108
all 2109
all 2110
all 2111
= 51 0
imp 1050 2113
+ 0 112
= 2115 127
imp 588 449
all 2117
all 2118
= 453 611
imp 2120 89
all 2121
imp 2122 89
+ 616 240
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2123 2129
imp 2130 89
imp 2131 89
imp 2119 2132
imp 2133 89
imp 2134 89
imp 424 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 239 358
imp 2144 89
all 2145
imp 2146 89
+ 363 127
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 1200 2156
imp 2157 89
imp 2158 89
imp 424 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
* 59 51
= 2168 17
imp 2169 89
imp 553 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 2143 2176
imp 2177 89
imp 2178 89
imp 2116 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 97 2193
imp 2194 89
imp 2114 2195
imp 2196 89
all 2197
* 5 525
s 2199
+ 2200 1
= 2201 435
imp 2202 89
all 2203
imp 2204 89
+ 440 2199
= 127 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 307 2213
imp 1197 2214
all 2215
all 2216
imp 2217 1680
imp 2218 89
imp 2219 89
imp 424 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 1692
all 2229
all 2230
= 453 0
imp 2232 89
all 2233
imp 2234 89
imp 2235 400
= 2 240
imp 2237 89
all 2238
imp 2239 89
= 2115 407
= 453 492
imp 2242 89
all 2243
imp 2244 89
+ 497 240
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 490 2254
imp 2255 89
imp 2256 89
imp 424 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2167 559
imp 2266 89
imp 2267 89
imp 2265 2268
imp 2269 89
imp 2270 89
imp 2241 2271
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
imp 2240 2285
imp 2286 89
imp 2236 2287
imp 2288 89
* 5 407
s 2290
+ 2291 1
= 2292 435
imp 2293 89
all 2294
imp 2295 89
+ 440 2290
= 127 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 307 2304
imp 1197 2305
all 2306
all 2307
imp 2308 1680
imp 2309 89
imp 2310 89
imp 424 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 638
imp 2320 89
imp 2321 89
imp 2289 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1692
all 2331
all 2332
all 2333
* 411 5
s 2335
= 372 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 112
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 7 51
imp 2350 89
all 2351
imp 2352 89
imp 2353 1171
all 2354
imp 2355 89
imp 2349 2356
imp 2357 89
imp 2358 89
imp 371 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 1692
all 2368
all 2369
all 2370
* 5 240
s 2372
+ 2373 1
= 2374 435
imp 2375 89
all 2376
imp 2377 89
+ 440 2372
= 127 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 307 2386
imp 1197 2387
all 2388
all 2389
imp 2390 1201
imp 2391 89
imp 2392 89
imp 424 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
all 2401
+ 1870 1
= 2403 240
imp 2404 89
all 2405
imp 2406 89
imp 2407 400
= 402 584
imp 2409 89
all 2410
imp 2411 89
= 408 902
= 169 454
imp 2414 89
all 2415
imp 2416 89
imp 2417 449
all 2418
all 2419
s 1796
* 2421 5
s 2422
= 453 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 240
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
imp 2436 89
imp 2420 2437
imp 2438 89
imp 2439 89
imp 424 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 562
imp 2449 89
imp 2450 89
imp 2413 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2412 2465
imp 2466 89
imp 2408 2467
imp 2468 89
* 5 902
s 2470
+ 2471 1
= 2472 435
imp 2473 89
all 2474
imp 2475 89
+ 440 2470
= 127 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 307 2484
imp 588 2485
all 2486
all 2487
imp 2488 625
imp 2489 89
imp 2490 89
imp 424 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 638
imp 2500 89
imp 2501 89
imp 2469 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 668
imp 2511 89
imp 2512 89
imp 336 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 1050 2521
all 2522
imp 2523 89
imp 371 2524
imp 2525 89
imp 2526 89
imp 371 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
all 2535
all 2536
= 0 0
imp 186 2538
+ 127 112
= 2540 240
= 453 980
imp 2542 89
all 2543
imp 2544 89
+ 985 240
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 1900 2554
imp 2555 89
imp 2556 89
imp 424 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
= 239 611
imp 2566 89
all 2567
imp 2568 89
+ 616 127
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 2119 2578
imp 2579 89
imp 2580 89
imp 424 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
* 59 0
= 2590 17
imp 2591 89
imp 553 2592
imp 2593 89
imp 2594 89
imp 2589 2595
imp 2596 89
imp 2597 89
imp 2565 2598
imp 2599 89
imp 2600 89
imp 2541 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 204 2615
imp 2616 89
imp 2539 2617
imp 2618 89
imp 186 2619
all 2620
all 2621
+ 261 17
= 2623 127
= 453 127
imp 2625 89
all 2626
imp 2627 89
imp 2628 400
= 128 240
imp 2630 89
all 2631
imp 2632 89
+ 608 112
= 2634 407
= 239 1996
imp 2636 89
all 2637
imp 2638 89
+ 2001 127
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1994 2648
imp 2649 89
imp 2650 89
imp 424 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 559
imp 2660 89
imp 2661 89
imp 2265 2662
imp 2663 89
imp 2664 89
imp 2635 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2633 2679
imp 2680 89
imp 2629 2681
imp 2682 89
= 453 238
imp 2684 89
all 2685
imp 2686 89
imp 2687 191
= 239 240
imp 2689 89
all 2690
imp 2691 89
+ 609 112
= 2693 407
= 169 903
imp 2695 89
all 2696
imp 2697 89
imp 2698 449
all 2699
all 2700
s 1051
* 2702 5
s 2703
= 239 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 127
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2701 2718
imp 2719 89
imp 2720 89
imp 424 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 1947
imp 2730 89
imp 2731 89
imp 2265 2732
imp 2733 89
imp 2734 89
imp 2694 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2692 2749
imp 2750 89
imp 2688 2751
imp 2752 89
s 241
+ 2754 1
= 2755 238
imp 2756 89
all 2757
imp 2758 89
imp 2759 216
= 2693 846
= 169 710
imp 2762 89
all 2763
imp 2764 89
imp 2765 449
all 2766
all 2767
s 394
* 2769 5
s 2770
= 453 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 240
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 89
imp 2768 2785
imp 2786 89
imp 2787 89
imp 424 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
+ 240 127
* 59 2797
= 2798 17
imp 2799 89
imp 553 2800
imp 2801 89
imp 2802 89
imp 2729 2803
imp 2804 89
imp 2805 89
imp 2796 2806
imp 2807 89
imp 2808 89
imp 2761 2809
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
imp 2820 89
all 2821
imp 2822 89
imp 245 2823
imp 2824 89
imp 2760 2825
imp 2826 89
imp 2753 2827
imp 2683 2828
imp 2624 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 180 2113
= 2540 127
imp 2589 2173
imp 2838 89
imp 2839 89
imp 2143 2840
imp 2841 89
imp 2842 89
imp 2837 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 92 2857
imp 2858 89
imp 2836 2859
imp 2860 89
all 2861
= 239 261
imp 2863 89
all 2864
imp 2865 89
imp 2866 191
= 372 127
imp 2868 89
all 2869
imp 2870 89
+ 526 112
= 2872 608
= 169 394
imp 2874 89
all 2875
imp 2876 89
imp 2877 449
all 2878
all 2879
s 1870
* 2881 5
s 2882
= 239 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 127
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
imp 2896 89
imp 2880 2897
imp 2898 89
imp 2899 89
imp 424 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 1947
imp 2909 89
imp 2910 89
imp 2021 2911
imp 2912 89
imp 2913 89
imp 2873 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2871 2928
imp 2929 89
imp 2867 2930
imp 2931 89
+ 373 1
= 2933 261
imp 2934 89
all 2935
imp 2936 89
imp 2937 216
= 372 238
imp 2939 89
all 2940
imp 2941 89
= 2872 609
= 453 2704
imp 2944 89
all 2945
imp 2946 89
+ 2709 240
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 2701 2956
imp 2957 89
imp 2958 89
imp 424 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2908 2803
imp 2968 89
imp 2969 89
imp 2967 2970
imp 2971 89
imp 2972 89
imp 2943 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2942 2987
imp 2988 89
imp 2938 2989
imp 2990 89
imp 2932 2991
imp 2069 2992
all 2993
all 2994
all 2995
all 2996
imp 1971 89
all 2998
imp 2999 89
all 3000
all 3001
* 5 608
s 3003
+ 3004 1
= 3005 435
imp 3006 89
all 3007
imp 3008 89
+ 440 3003
= 127 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 307 3017
imp 1551 3018
all 3019
all 3020
imp 3021 1627
imp 3022 89
imp 3023 89
imp 424 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 1642 3018
all 3033
all 3034
* 112 240
s 3036
+ 3037 1
= 3038 375
imp 3039 89
all 3040
imp 3041 89
+ 380 3036
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 3035 3051
imp 3052 89
imp 3053 89
imp 424 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3032 3062
all 3063
all 3064
all 3065
imp 3032 89
all 3067
imp 3068 89
all 3069
all 3070
= 7 525
imp 3072 89
all 3073
imp 3074 89
+ 903 1
= 3076 240
imp 3077 89
all 3078
imp 3079 89
imp 3080 400
= 402 902
imp 3082 89
all 3083
imp 3084 89
= 408 1796
v n20
= 169 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 449
all 3092
all 3093
s 1063
* 3095 5
s 3096
= 453 3097
imp 3098 89
all 3099
imp 3100 89
* 1 3097
+ 3102 240
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3101 3108
imp 3109 89
imp 3110 89
imp 3094 3111
imp 3112 89
imp 3113 89
imp 424 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 562
imp 3123 89
imp 3124 89
imp 3086 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3085 3139
imp 3140 89
imp 3081 3141
imp 3142 89
* 5 1796
s 3144
+ 3145 1
= 3146 435
imp 3147 89
all 3148
imp 3149 89
+ 440 3144
= 127 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 307 3158
imp 588 3159
all 3160
all 3161
imp 3162 625
imp 3163 89
imp 3164 89
imp 424 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 638
imp 3174 89
imp 3175 89
imp 3143 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 668
imp 3185 89
imp 3186 89
imp 336 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3075 3195
all 3196
imp 3197 89
imp 1766 3198
imp 3199 89
imp 3200 89
imp 371 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
= 1784 240
imp 3210 89
all 3211
imp 3212 89
imp 3213 400
= 402 608
imp 3215 89
all 3216
imp 3217 89
= 408 955
imp 1830 562
imp 3220 89
imp 3221 89
imp 3219 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3218 3236
imp 3237 89
imp 3214 3238
imp 3239 89
* 5 955
s 3241
+ 3242 1
= 3243 435
imp 3244 89
all 3245
imp 3246 89
+ 440 3241
= 127 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 307 3255
imp 588 3256
all 3257
all 3258
imp 3259 625
imp 3260 89
imp 3261 89
imp 424 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 638
imp 3271 89
imp 3272 89
imp 3240 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
s 2540
+ 3282 1
* 2754 5
s 3284
= 3283 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 2540
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
= 7 526
imp 3299 89
all 3300
imp 3301 89
imp 3302 3195
all 3303
imp 3304 89
imp 3298 3305
imp 3306 89
imp 3307 89
imp 371 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3281 3316
imp 3209 3317
all 3318
all 3319
all 3320
all 3321
all 3322
= 7 240
imp 3324 89
all 3325
imp 3326 89
imp 3327 679
all 3328
imp 3329 89
imp 1547 3330
imp 3331 89
imp 3332 89
imp 371 3333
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
all 3344
all 3345
all 3346
s 526
* 3348 5
s 3349
= 453 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 240
= 17 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
= 7 609
imp 3364 89
all 3365
imp 3366 89
s 710
+ 3368 1
= 3369 240
imp 3370 89
all 3371
imp 3372 89
imp 3373 400
= 402 710
imp 3375 89
all 3376
imp 3377 89
= 408 1071
s 723
= 169 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 449
all 3385
all 3386
s 731
* 3388 5
s 3389
= 453 3390
imp 3391 89
all 3392
imp 3393 89
* 1 3390
+ 3395 240
= 17 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3394 3401
imp 3402 89
imp 3403 89
imp 3387 3404
imp 3405 89
imp 3406 89
imp 424 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 562
imp 3416 89
imp 3417 89
imp 3379 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3378 3432
imp 3433 89
imp 3374 3434
imp 3435 89
imp 3436 812
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 668
imp 3445 89
imp 3446 89
imp 336 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3367 3455
all 3456
imp 3457 89
imp 3363 3458
imp 3459 89
imp 3460 89
imp 371 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
= 239 3350
imp 3470 89
all 3471
imp 3472 89
+ 3355 127
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3367 831
all 3482
imp 3483 89
imp 3481 3484
imp 3485 89
imp 3486 89
imp 371 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 541 834
imp 3496 89
imp 3497 89
imp 371 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
* 127 1
+ 5 3507
= 17 3508
imp 3506 3509
imp 3495 3510
imp 3469 3511
all 3512
all 3513
all 3514
all 3515
all 3516
all 3517
imp 3518 3516
all 3519
all 3520
imp 3035 1695
imp 3522 89
imp 3523 89
imp 424 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 1710 2305
all 3533
all 3534
imp 3535 1729
imp 3536 89
imp 3537 89
imp 424 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
* 1 112
= 5 3547
imp 3548 89
imp 3546 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3532 3554
all 3555
all 3556
all 3557
imp 3535 1767
imp 3559 89
imp 3560 89
imp 424 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3546 104
imp 3569 3570
all 3571
all 3572
all 3573
all 3574
imp 1728 3198
imp 3576 89
imp 3577 89
imp 371 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3586 104
imp 3209 3587
all 3588
all 3589
all 3590
all 3591
all 3592
= 239 17
imp 3594 89
all 3595
imp 3596 89
+ 526 1
= 3598 127
imp 3599 89
all 3600
imp 3601 89
imp 3602 400
= 128 525
imp 3604 89
all 3605
imp 3606 89
= 2634 584
= 453 905
imp 3609 89
all 3610
imp 3611 89
+ 910 240
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 901 3621
imp 3622 89
imp 3623 89
imp 424 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 2662
imp 3633 89
imp 3634 89
imp 3608 3635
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
imp 3646 89
all 3647
imp 3648 89
imp 3607 3649
imp 3650 89
imp 3603 3651
imp 3652 89
* 5 584
s 3654
+ 3655 1
= 3656 435
imp 3657 89
all 3658
imp 3659 89
+ 440 3654
= 127 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 307 3668
imp 521 3669
all 3670
all 3671
imp 3672 542
imp 3673 89
imp 3674 89
imp 424 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 638
imp 3684 89
imp 3685 89
imp 3653 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 191
imp 3597 3695
all 3696
all 3697
all 3698
all 3699
imp 2469 641
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 668
imp 3709 89
imp 3710 89
imp 336 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 392 3719
all 3720
imp 3721 89
imp 388 3722
imp 3723 89
imp 3724 89
imp 371 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
* 5 609
s 3734
+ 3735 1
= 3736 435
imp 3737 89
all 3738
imp 3739 89
+ 440 3734
= 127 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
imp 307 3748
imp 1551 3749
all 3750
all 3751
imp 3752 1627
imp 3753 89
imp 3754 89
imp 424 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3733 3763
all 3764
all 3765
imp 3518 3766
all 3767
hyp
spec 3767 1 3769
mp 3518 3770 3769
gen 3771
intro 3772
intro 3773
s 373
* 3775 5
s 3776
= 372 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 112
= 17 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
= 7 2754
imp 3791 89
all 3792
imp 3793 89
+ 2881 1
= 3795 240
imp 3796 89
all 3797
imp 3798 89
imp 3799 400
= 402 1870
imp 3801 89
all 3802
imp 3803 89
= 408 903
= 169 455
imp 3806 89
all 3807
imp 3808 89
imp 3809 449
all 3810
all 3811
s 2421
* 3813 5
s 3814
= 453 3815
imp 3816 89
all 3817
imp 3818 89
* 1 3815
+ 3820 240
= 17 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
imp 3828 89
imp 3812 3829
imp 3830 89
imp 3831 89
imp 424 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 562
imp 3841 89
imp 3842 89
imp 3805 3843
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
imp 3854 89
all 3855
imp 3856 89
imp 3804 3857
imp 3858 89
imp 3800 3859
imp 3860 89
imp 3861 641
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 668
imp 3870 89
imp 3871 89
imp 336 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3794 3880
all 3881
imp 3882 89
imp 3790 3883
imp 3884 89
imp 3885 89
imp 371 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 1642 3749
all 3895
all 3896
imp 3897 1695
imp 3898 89
imp 3899 89
imp 424 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3894 3908
all 3909
imp 3765 3910
all 3911
= 356 240
imp 3913 89
all 3914
imp 3915 89
imp 3916 400
= 402 0
imp 3918 89
all 3919
imp 3920 89
= 408 0
= 453 358
imp 3923 89
all 3924
imp 3925 89
+ 363 240
= 17 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3926 3932
imp 3933 89
imp 3934 89
imp 1200 3935
imp 3936 89
imp 3937 89
imp 424 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 562
imp 3947 89
imp 3948 89
imp 3922 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3921 3963
imp 3964 89
imp 3917 3965
imp 3966 89
imp 3967 1152
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3975 668
imp 3976 89
imp 3977 89
imp 336 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 2353 3986
all 3987
imp 3988 89
imp 2349 3989
imp 3990 89
imp 3991 89
imp 371 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
* 5 526
s 4001
+ 4002 1
= 4003 435
imp 4004 89
all 4005
imp 4006 89
+ 440 4001
= 127 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4007 4013
imp 4014 89
imp 307 4015
imp 1197 4016
all 4017
all 4018
imp 4019 1680
imp 4020 89
imp 4021 89
imp 424 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4000 4030
all 4031
ind 3765
imp 1197 3749
all 4034
all 4035
imp 4036 1680
imp 4037 89
imp 4038 89
imp 424 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
= 1 5
imp 3967 641
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 668
imp 4057 89
imp 4058 89
imp 336 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 2353 4067
all 4068
imp 4069 89
imp 2349 4070
imp 4071 89
imp 4072 89
imp 371 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 1692
imp 4000 1692
all 4083
spec 2370 0 3769
spec 4084 5 4085
spec 4082 1 4086
mp 4000 4087 3769
refl 1
law 4089
subst 4048 1 51 4088 4090
spec 2401 6 3769
subst 4047 51 1 4091 4092
intro 4093
gen 4094
mp 4032 4033 4095
= 372 3285
imp 4097 89
all 4098
imp 4099 89
+ 3290 112
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 1119 3176
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 668
imp 4117 89
imp 4118 89
imp 336 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 3302 4127
all 4128
imp 4129 89
imp 4108 4130
imp 4131 89
imp 4132 89
imp 371 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 583 812
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 668
imp 4152 89
imp 4153 89
imp 336 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 3327 4162
all 4163
imp 4164 89
imp 1547 4165
imp 4166 89
imp 4167 89
imp 371 4168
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
imp 3143 641
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 668
imp 4188 89
imp 4189 89
imp 336 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 3327 4198
all 4199
imp 4200 89
imp 1547 4201
imp 4202 89
imp 4203 89
imp 371 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
all 4215
spec 3346 5 3769
spec 4216 17 4217
spec 4179 6 4218
= 169 609
imp 4220 89
all 4221
imp 4222 89
* 5 846
s 4224
+ 4225 1
= 4226 435
imp 4227 89
all 4228
imp 4229 89
+ 440 4224
= 127 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 307 4238
imp 4223 4239
all 4240
all 4241
= 239 3285
imp 4243 89
all 4244
imp 4245 89
+ 3290 127
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4246 4252
imp 4253 89
imp 4254 89
imp 4242 4255
imp 4256 89
imp 4257 89
imp 424 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
s 3348
* 4267 5
s 4268
= 372 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 112
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
s 609
= 7 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 4162
all 4288
imp 4289 89
imp 4282 4290
imp 4291 89
imp 4292 89
imp 371 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
* 5 454
s 4304
+ 4305 1
= 4306 435
imp 4307 89
all 4308
imp 4309 89
+ 440 4304
= 127 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4310 4316
imp 4317 89
imp 307 4318
imp 588 4319
all 4320
all 4321
imp 4322 625
imp 4323 89
imp 4324 89
imp 424 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 638
imp 4334 89
imp 4335 89
imp 3143 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 668
imp 4345 89
imp 4346 89
imp 336 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 3327 4355
all 4356
imp 4357 89
imp 1547 4358
imp 4359 89
imp 4360 89
imp 371 4361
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
imp 779 641
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 668
imp 4381 89
imp 4382 89
imp 336 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 3327 4391
all 4392
imp 4393 89
imp 1547 4394
imp 4395 89
imp 4396 89
imp 371 4397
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
all 4408
spec 3346 17 3769
spec 4409 112 4410
spec 4372 433 4411
= 169 846
imp 4413 89
all 4414
imp 4415 89
* 5 1870
s 4417
+ 4418 1
= 4419 435
imp 4420 89
all 4421
imp 4422 89
+ 440 4417
= 127 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 307 4431
imp 4416 4432
all 4433
all 4434
imp 3363 89
imp 4435 4436
imp 4437 89
imp 4438 89
imp 424 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
s 846
* 4448 5
s 4449
= 239 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 127
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
= 7 1870
imp 4464 89
all 4465
imp 4466 89
* 5 1063
s 4468
+ 4469 1
= 4470 435
imp 4471 89
all 4472
imp 4473 89
+ 440 4468
= 127 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 307 4482
imp 588 4483
all 4484
all 4485
imp 4486 625
imp 4487 89
imp 4488 89
imp 424 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 638
imp 4498 89
imp 4499 89
imp 779 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 668
imp 4509 89
imp 4510 89
imp 336 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4467 4519
all 4520
imp 4521 89
imp 4463 4522
imp 4523 89
imp 4524 89
imp 371 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
= 847 846
imp 4534 89
all 4535
imp 4536 89
imp 4537 400
= 847 407
imp 4539 89
all 4540
imp 4541 89
+ 394 112
= 4543 393
= 169 1071
imp 4545 89
all 4546
imp 4547 89
imp 4548 449
all 4549
all 4550
s 867
* 4552 5
s 4553
= 239 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 127
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4551 4568
imp 4569 89
imp 4570 89
imp 424 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 559
imp 4580 89
imp 4581 89
imp 894 4582
imp 4583 89
imp 4584 89
imp 4544 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4542 4599
imp 4600 89
imp 4538 4601
imp 4602 89
imp 2698 1135
all 4604
all 4605
= 372 2704
imp 4607 89
all 4608
imp 4609 89
+ 2709 112
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
imp 4606 4619
imp 4620 89
imp 4621 89
imp 424 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 638
imp 4631 89
imp 4632 89
imp 4603 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 1018
imp 4642 89
imp 4643 89
imp 4533 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
s 4283
* 4652 5
s 4653
= 372 4654
imp 4655 89
all 4656
imp 4657 89
* 1 4654
+ 4659 112
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4658 4665
imp 4666 89
= 7 4448
imp 4668 89
all 4669
imp 4670 89
imp 4671 4355
all 4672
imp 4673 89
imp 4667 4674
imp 4675 89
imp 4676 89
imp 371 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
= 7 1051
imp 4686 89
all 4687
imp 4688 89
+ 867 1
= 4690 240
imp 4691 89
all 4692
imp 4693 89
imp 4694 400
= 402 409
imp 4696 89
all 4697
imp 4698 89
= 408 454
v n22
= 169 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 449
all 4706
all 4707
s 3087
* 4709 5
s 4710
= 453 4711
imp 4712 89
all 4713
imp 4714 89
* 1 4711
+ 4716 240
= 17 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
imp 4724 89
imp 4708 4725
imp 4726 89
imp 4727 89
imp 424 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 562
imp 4737 89
imp 4738 89
imp 4700 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4699 4753
imp 4754 89
imp 4695 4755
imp 4756 89
* 5 425
s 4758
+ 4759 1
= 4760 435
imp 4761 89
all 4762
imp 4763 89
+ 440 4758
= 127 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
imp 4764 4770
imp 4771 89
imp 307 4772
imp 588 4773
all 4774
all 4775
imp 4776 625
imp 4777 89
imp 4778 89
imp 424 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 638
imp 4788 89
imp 4789 89
imp 4757 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 668
imp 4799 89
imp 4800 89
imp 336 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4689 4809
all 4810
imp 4811 89
imp 2896 4812
imp 4813 89
imp 4814 89
imp 371 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
= 2403 1870
imp 4824 89
all 4825
imp 4826 89
imp 4827 400
= 2403 584
imp 4829 89
all 4830
imp 4831 89
+ 903 112
= 4833 902
= 239 3815
imp 4835 89
all 4836
imp 4837 89
+ 3820 127
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 3812 4847
imp 4848 89
imp 4849 89
imp 424 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 559
imp 4859 89
imp 4860 89
imp 2448 4861
imp 4862 89
imp 4863 89
imp 4834 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4832 4878
imp 4879 89
imp 4828 4880
imp 4881 89
imp 2765 604
all 4883
all 4884
= 372 2771
imp 4886 89
all 4887
imp 4888 89
+ 2776 112
= 17 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 4897 89
imp 4885 4898
imp 4899 89
imp 4900 89
imp 424 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 638
imp 4910 89
imp 4911 89
imp 4882 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 1018
imp 4921 89
imp 4922 89
imp 4823 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4685 4931
imp 392 4519
all 4933
imp 4934 89
imp 388 4935
imp 4936 89
imp 4937 89
imp 371 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
+ 2421 1
= 4947 240
imp 4948 89
all 4949
imp 4950 89
imp 4951 400
= 402 1796
imp 4953 89
all 4954
imp 4955 89
= 408 1063
v n23
= 169 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 449
all 4963
all 4964
* 3380 5
s 4966
= 453 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 240
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 89
imp 4965 4981
imp 4982 89
imp 4983 89
imp 424 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 562
imp 4993 89
imp 4994 89
imp 4957 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 4956 5009
imp 5010 89
imp 4952 5011
imp 5012 89
* 5 3087
s 5014
+ 5015 1
= 5016 435
imp 5017 89
all 5018
imp 5019 89
+ 440 5014
= 127 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 307 5028
imp 588 5029
all 5030
all 5031
imp 5032 625
imp 5033 89
imp 5034 89
imp 424 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 638
imp 5044 89
imp 5045 89
imp 5013 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 668
imp 5055 89
imp 5056 89
imp 336 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 709 5065
all 5066
imp 5067 89
imp 705 5068
imp 5069 89
imp 5070 89
imp 371 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 1052 525
imp 5080 89
all 5081
imp 5082 89
imp 5083 400
= 853 955
imp 5085 89
all 5086
imp 5087 89
= 858 483
imp 1098 933
imp 5090 89
imp 5091 89
imp 5089 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5088 5106
imp 5107 89
imp 5084 5108
imp 5109 89
imp 959 3159
all 5111
all 5112
imp 5113 994
imp 5114 89
imp 5115 89
imp 424 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 638
imp 5125 89
imp 5126 89
imp 5110 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 1018
imp 5136 89
imp 5137 89
imp 5079 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 4946 5146
all 5147
imp 4757 641
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 668
imp 5157 89
imp 5158 89
imp 336 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 392 5167
all 5168
imp 5169 89
imp 388 5170
imp 5171 89
imp 5172 89
imp 371 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
+ 1071 1
= 5182 240
imp 5183 89
all 5184
imp 5185 89
imp 5186 400
= 402 721
imp 5188 89
all 5189
imp 5190 89
= 408 425
v n24
= 169 5193
imp 5194 89
all 5195
imp 5196 89
imp 5197 449
all 5198
all 5199
s 4701
* 5201 5
s 5202
= 453 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 240
= 17 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
imp 5216 89
imp 5200 5217
imp 5218 89
imp 5219 89
imp 424 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5228 562
imp 5229 89
imp 5230 89
imp 5192 5231
imp 5232 89
imp 5233 89
all 5234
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
imp 5191 5245
imp 5246 89
imp 5187 5247
imp 5248 89
imp 5249 812
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 668
imp 5258 89
imp 5259 89
imp 336 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 709 5268
all 5269
imp 5270 89
imp 705 5271
imp 5272 89
imp 5273 89
imp 371 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 395 525
imp 5283 89
all 5284
imp 5285 89
imp 5286 400
= 853 393
imp 5288 89
all 5289
imp 5290 89
= 858 409
imp 482 933
imp 5293 89
imp 5294 89
imp 5292 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5291 5309
imp 5310 89
imp 5287 5311
imp 5312 89
imp 5313 1008
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 1018
imp 5322 89
imp 5323 89
imp 5282 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5181 5332
all 5333
all 5334
spec 1033 112 3769
spec 5335 127 5336
spec 5148 261 5337
spec 4932 1 5338
mp 4301 5339 3769
= 169 1870
imp 5341 89
all 5342
imp 5343 89
* 5 1051
s 5345
+ 5346 1
= 5347 435
imp 5348 89
all 5349
imp 5350 89
+ 440 5345
= 127 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
imp 307 5359
imp 5344 5360
all 5361
all 5362
* 4283 5
s 5364
= 3598 5365
imp 5366 89
all 5367
imp 5368 89
* 1 5365
+ 5370 525
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5369 5376
imp 5377 89
imp 5378 89
imp 5363 5379
imp 5380 89
imp 5381 89
imp 424 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
= 169 1051
imp 5391 89
all 5392
imp 5393 89
* 5 394
s 5395
+ 5396 1
= 5397 435
imp 5398 89
all 5399
imp 5400 89
+ 440 5395
= 127 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 307 5409
imp 5394 5410
all 5411
all 5412
= 1784 4450
imp 5414 89
all 5415
imp 5416 89
+ 4455 608
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 5413 5426
imp 5427 89
imp 5428 89
imp 424 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
* 5 903
s 5438
+ 5439 1
= 5440 435
imp 5441 89
all 5442
imp 5443 89
+ 440 5438
= 127 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5444 5450
imp 5451 89
imp 307 5452
imp 2877 5453
all 5454
all 5455
= 372 2883
imp 5457 89
all 5458
imp 5459 89
+ 2888 112
= 17 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 89
imp 5456 5469
imp 5470 89
imp 5471 89
imp 424 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
* 112 526
= 1 240
= 240 1
* 525 112
+ 17 5484
* 608 127
+ 112 5486
= 5487 1
+ 112 5484
+ 127 5486
= 5490 1
* 112 525
+ 112 5492
* 127 609
= 1 5494
= 5494 1
+ 51 525
* 112 5497
+ 51 608
* 127 5499
= 5500 1
* 112 51
+ 5502 5492
* 127 51
* 127 608
+ 5504 5505
+ 1 5505
= 5506 5507
spec 53 112 3769
refl 5503
law 5510
subst 5508 5502 112 5509 5511
* 127 356
+ 5504 3507
= 5513 5514
* 240 8
* 240 5
* 240 1
+ 5517 5518
= 5516 5519
all 5520
spec 74 112 3769
spec 5521 51 5522
spec 5515 525 5523
subst 5501 5503 5493 5512 5524
= 5494 3507
= 609 1
+ 525 51
+ 608 1
+ 1 608
= 5529 5530
spec 15 525 3769
spec 5531 51 5532
+ 608 51
= 1 5534
= 5534 1
+ 525 0
s 5537
+ 608 0
s 5539
= 5540 193
add0 525
law 5542
refl 5538
law 5544
subst 5541 5537 525 5543 5545
addS 525 0
law 5547
subst 5536 5538 526 5546 5548
refl 5528
law 5550
subst 5535 5528 526 5549 5551
subst 5527 5528 5497 5533 5552
refl 5481
law 5554
subst 5526 526 5497 5553 5555
subst 5496 5498 5493 5525 5556
subst 5495 5481 5493 5557 5555
= 5490 128
* 608 1
* 1 608
= 5560 5561
spec 66 525 3769
spec 5562 112 5563
refl 5489
law 5565
subst 5559 5484 5492 5564 5566
subst 5491 5493 5481 5558 5567
+ 1 5486
= 5487 5569
= 112 1
= 18 1
+ 127 5
= 5573 1
+ 112 0
add0 112
law 5576
= 5573 128
= 3598 526
imp 5579 89
all 5580
imp 5581 89
= 1784 609
imp 5583 89
all 5584
imp 5585 89
imp 4920 191
imp 5586 5587
= 847 17
imp 5589 89
all 5590
imp 5591 89
= 1052 127
imp 5593 89
all 5594
imp 5595 89
imp 5596 400
= 128 955
imp 5598 89
all 5599
imp 5600 89
= 2634 483
imp 1098 2662
imp 5603 89
imp 5604 89
imp 5602 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5601 5619
imp 5620 89
imp 5597 5621
imp 5622 89
imp 521 3159
all 5624
all 5625
imp 5626 542
imp 5627 89
imp 5628 89
imp 424 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 638
imp 5638 89
imp 5639 89
imp 5623 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 191
imp 5592 5649
all 5650
= 2403 17
imp 5652 89
all 5653
imp 5654 89
= 395 127
imp 5656 89
all 5657
imp 5658 89
imp 5659 400
= 128 393
imp 5661 89
all 5662
imp 5663 89
= 2634 409
imp 482 2662
imp 5666 89
imp 5667 89
imp 5665 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5664 5682
imp 5683 89
imp 5660 5684
imp 5685 89
imp 5686 3686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 191
imp 5655 5695
all 5696
all 5697
spec 3699 240 3769
spec 5698 525 5699
spec 5651 241 5700
spec 5588 1 5701
spec 92 241 3769
mp 5582 5702 5703
mp 4641 5704 3769
refl 113
law 5706
subst 5578 1 0 5705 5707
subst 5574 5575 112 5577 5708
= 18 13
= 3598 4450
imp 5711 89
all 5712
imp 5713 89
+ 4455 525
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5722 4522
imp 5723 89
imp 5724 89
imp 371 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
= 453 2883
imp 5734 89
all 5735
imp 5736 89
+ 2888 240
= 17 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 4812
imp 5746 89
imp 5747 89
imp 371 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5468 4812
imp 5757 89
imp 5758 89
imp 371 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
= 17 1
imp 5767 5768
imp 5756 5769
= 7 394
imp 5771 89
all 5772
imp 5773 89
imp 5774 5065
all 5775
imp 5776 89
imp 2717 5777
imp 5778 89
imp 5779 89
imp 371 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 4618 5777
imp 5789 89
imp 5790 89
imp 371 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 104
imp 5788 5800
all 5801
* 5 723
s 5803
+ 5804 1
= 5805 435
imp 5806 89
all 5807
imp 5808 89
+ 440 5803
= 127 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 307 5817
imp 588 5818
all 5819
all 5820
imp 5821 625
imp 5822 89
imp 5823 89
imp 424 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 638
imp 5833 89
imp 5834 89
imp 5249 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 668
imp 5844 89
imp 5845 89
imp 336 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 3075 5854
all 5855
imp 5856 89
imp 1766 5857
imp 5858 89
imp 5859 89
imp 371 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 1728 5857
imp 5869 89
imp 5870 89
imp 371 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 104
imp 5868 5880
all 5881
all 5882
+ 455 1
= 5884 240
imp 5885 89
all 5886
imp 5887 89
imp 5888 400
= 402 454
imp 5890 89
all 5891
imp 5892 89
= 408 3087
v n25
= 169 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 449
all 5900
all 5901
s 4958
* 5903 5
s 5904
= 453 5905
imp 5906 89
all 5907
imp 5908 89
* 1 5905
+ 5910 240
= 17 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
imp 5918 89
imp 5902 5919
imp 5920 89
imp 5921 89
imp 424 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 562
imp 5931 89
imp 5932 89
imp 5894 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5893 5947
imp 5948 89
imp 5889 5949
imp 5950 89
imp 5951 3176
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 668
imp 5960 89
imp 5961 89
imp 336 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 3075 5970
all 5971
imp 5972 89
imp 1766 5973
imp 5974 89
imp 5975 89
imp 371 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 1728 5973
imp 5985 89
imp 5986 89
imp 371 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 104
imp 5984 5996
all 5997
all 5998
all 5999
spec 3592 240 3769
spec 6000 525 6001
spec 5883 241 6002
spec 5802 5 6003
spec 5770 112 6004
mp 4533 6005 3769
mp 5733 6006 3769
refl 8
law 6008
subst 5710 5 112 6007 6009
subst 5572 113 112 5709 6010
subst 5571 8 112 6011 3769
refl 5485
law 6013
subst 5570 17 112 6012 6014
subst 5488 5489 5481 5568 6015
s 4448
* 6017 5
s 6018
= 453 6019
imp 6020 89
all 6021
imp 6022 89
* 1 6019
+ 6024 240
= 17 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
= 7 2881
imp 6033 89
all 6034
imp 6035 89
imp 6036 4519
all 6037
imp 6038 89
imp 6032 6039
imp 6040 89
imp 6041 89
imp 371 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
= 1784 6019
imp 6051 89
all 6052
imp 6053 89
+ 6024 608
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 3436 4500
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 668
imp 6071 89
imp 6072 89
imp 336 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6036 6081
all 6082
imp 6083 89
imp 6062 6084
imp 6085 89
imp 6086 89
imp 371 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
s 2881
* 6096 5
s 6097
= 847 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 407
= 17 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
= 7 2702
imp 6112 89
all 6113
imp 6114 89
+ 4552 1
= 6116 240
imp 6117 89
all 6118
imp 6119 89
imp 6120 400
= 402 867
imp 6122 89
all 6123
imp 6124 89
= 408 455
= 169 5201
imp 6127 89
all 6128
imp 6129 89
imp 6130 449
all 6131
all 6132
s 4709
* 6134 5
s 6135
= 453 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 240
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 89
imp 6133 6150
imp 6151 89
imp 6152 89
imp 424 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 562
imp 6162 89
imp 6163 89
imp 6126 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6125 6178
imp 6179 89
imp 6121 6180
imp 6181 89
imp 6182 4790
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 668
imp 6191 89
imp 6192 89
imp 336 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6115 6201
all 6202
imp 6203 89
imp 6111 6204
imp 6205 89
imp 6206 89
imp 371 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
= 3598 6098
imp 6216 89
all 6217
imp 6218 89
+ 6103 525
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6219 6225
imp 6226 89
imp 6115 4809
all 6228
imp 6229 89
imp 6227 6230
imp 6231 89
imp 6232 89
imp 371 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
+ 112 5560
= 240 6242
imp 5767 6243
imp 6241 6244
imp 6215 6245
s 2702
* 6247 5
s 6248
= 2403 6249
imp 6250 89
all 6251
imp 6252 89
* 1 6249
+ 6254 584
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6253 6260
imp 6261 89
= 7 2769
imp 6263 89
all 6264
imp 6265 89
+ 3813 1
= 6267 240
imp 6268 89
all 6269
imp 6270 89
imp 6271 400
= 402 2421
imp 6273 89
all 6274
imp 6275 89
= 408 3095
= 169 5903
imp 6278 89
all 6279
imp 6280 89
imp 6281 449
all 6282
all 6283
s 3380
* 6285 5
s 6286
= 453 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 240
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 89
imp 6284 6301
imp 6302 89
imp 6303 89
imp 424 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 562
imp 6313 89
imp 6314 89
imp 6277 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6276 6329
imp 6330 89
imp 6272 6331
imp 6332 89
imp 6333 5046
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 668
imp 6342 89
imp 6343 89
imp 336 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6266 6352
all 6353
imp 6354 89
imp 6262 6355
imp 6356 89
imp 6357 89
imp 371 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
= 239 6249
imp 6367 89
all 6368
imp 6369 89
+ 6254 127
= 17 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
imp 6266 5065
all 6379
imp 6380 89
imp 6378 6381
imp 6382 89
imp 6383 89
imp 371 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
* 407 1
+ 5 6393
= 525 6394
imp 5799 6395
imp 6392 6396
imp 6366 6397
all 6398
s 2769
* 6400 5
s 6401
= 453 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 240
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
s 903
= 7 6416
imp 6417 89
all 6418
imp 6419 89
s 1071
+ 6421 1
= 6422 240
imp 6423 89
all 6424
imp 6425 89
imp 6426 400
= 402 1071
imp 6428 89
all 6429
imp 6430 89
= 408 731
s 5193
= 169 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 449
all 6438
all 6439
s 5201
* 6441 5
s 6442
= 453 6443
imp 6444 89
all 6445
imp 6446 89
* 1 6443
+ 6448 240
= 17 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6447 6454
imp 6455 89
imp 6456 89
imp 6440 6457
imp 6458 89
imp 6459 89
imp 424 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 562
imp 6469 89
imp 6470 89
imp 6432 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6431 6485
imp 6486 89
imp 6427 6487
imp 6488 89
imp 6489 5835
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 668
imp 6498 89
imp 6499 89
imp 336 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6420 6508
all 6509
imp 6510 89
imp 6415 6511
imp 6512 89
imp 6513 89
imp 371 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
= 239 6402
imp 6523 89
all 6524
imp 6525 89
+ 6407 127
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 6420 5854
all 6535
imp 6536 89
imp 6534 6537
imp 6538 89
imp 6539 89
imp 371 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
= 7 903
imp 6549 89
all 6550
imp 6551 89
imp 6552 5854
all 6553
imp 6554 89
imp 4897 6555
imp 6556 89
imp 6557 89
imp 371 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
* 584 1
+ 5 6567
= 17 6568
imp 6566 6569
imp 6548 6570
imp 6522 6571
all 6572
all 6573
s 455
+ 6575 1
= 6576 240
imp 6577 89
all 6578
imp 6579 89
imp 6580 400
= 402 455
imp 6582 89
all 6583
imp 6584 89
= 408 4709
s 5895
= 169 6587
imp 6588 89
all 6589
imp 6590 89
imp 6591 449
all 6592
all 6593
s 5903
* 6595 5
s 6596
= 453 6597
imp 6598 89
all 6599
imp 6600 89
* 1 6597
+ 6602 240
= 17 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6601 6608
imp 6609 89
imp 6610 89
imp 6594 6611
imp 6612 89
imp 6613 89
imp 424 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 562
imp 6623 89
imp 6624 89
imp 6586 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6585 6639
imp 6640 89
imp 6581 6641
imp 6642 89
* 5 4701
s 6644
+ 6645 1
= 6646 435
imp 6647 89
all 6648
imp 6649 89
+ 440 6644
= 127 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
imp 307 6658
imp 588 6659
all 6660
all 6661
imp 6662 625
imp 6663 89
imp 6664 89
imp 424 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 638
imp 6674 89
imp 6675 89
imp 6643 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 668
imp 6685 89
imp 6686 89
imp 336 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 3367 6695
all 6696
imp 6697 89
imp 3363 6698
imp 6699 89
imp 6700 89
imp 371 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 5951 6676
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 668
imp 6718 89
imp 6719 89
imp 336 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 3367 6728
all 6729
imp 6730 89
imp 3481 6731
imp 6732 89
imp 6733 89
imp 371 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 709 6728
all 6743
imp 6744 89
imp 541 6745
imp 6746 89
imp 6747 89
imp 371 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
* 955 1
+ 5 6757
= 17 6758
imp 6756 6759
imp 6742 6760
imp 6709 6761
all 6762
all 6763
all 6764
s 3095
+ 6766 1
= 6767 240
imp 6768 89
all 6769
imp 6770 89
imp 6771 400
= 402 3095
imp 6773 89
all 6774
imp 6775 89
= 408 3380
v n26
s 6778
= 169 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 449
all 6784
all 6785
s 6433
* 6787 5
s 6788
= 453 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 240
= 17 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
imp 6802 89
imp 6786 6803
imp 6804 89
imp 6805 89
imp 424 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 562
imp 6815 89
imp 6816 89
imp 6777 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6776 6831
imp 6832 89
imp 6772 6833
imp 6834 89
imp 6835 812
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 668
imp 6844 89
imp 6845 89
imp 336 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 3367 6854
all 6855
imp 6856 89
imp 3363 6857
imp 6858 89
imp 6859 89
imp 371 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 3095 1
= 6869 240
imp 6870 89
all 6871
imp 6872 89
imp 6873 400
= 402 1063
imp 6875 89
all 6876
imp 6877 89
= 408 723
= 169 6778
imp 6880 89
all 6881
imp 6882 89
imp 6883 449
all 6884
all 6885
* 6433 5
s 6887
= 453 6888
imp 6889 89
all 6890
imp 6891 89
* 1 6888
+ 6893 240
= 17 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6892 6899
imp 6900 89
imp 6901 89
imp 6886 6902
imp 6903 89
imp 6904 89
imp 424 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 562
imp 6914 89
imp 6915 89
imp 6879 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6878 6930
imp 6931 89
imp 6874 6932
imp 6933 89
imp 6934 812
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 668
imp 6943 89
imp 6944 89
imp 336 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 3367 6953
all 6954
imp 6955 89
imp 3481 6956
imp 6957 89
imp 6958 89
imp 371 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 709 6953
all 6968
imp 6969 89
imp 541 6970
imp 6971 89
imp 6972 89
imp 371 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 3509
imp 6967 6982
imp 6868 6983
all 6984
all 6985
all 6986
all 6987
imp 3518 6988
spec 3520 240 3769
spec 6989 525 6990
mp 3518 6991 3769
spec 6765 241 6992
spec 6574 127 6993
spec 6399 17 6994
spec 6246 112 6995
mp 6095 6996 3769
mp 6050 6997 3769
mp 5733 6998 3769
subst 5483 5485 5481 6016 6999
refl 127
law 7001
subst 5482 127 5481 7000 7002
imp 959 5410
all 7004
all 7005
= 3598 980
imp 7007 89
all 7008
imp 7009 89
+ 985 525
= 17 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
imp 7018 89
imp 7006 7019
imp 7020 89
imp 7021 89
imp 424 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 1866 5453
all 7031
all 7032
= 372 1872
imp 7034 89
all 7035
imp 7036 89
+ 1877 112
= 17 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7037 7043
imp 7044 89
imp 7045 89
imp 7033 7046
imp 7047 89
imp 7048 89
imp 424 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
* 112 1051
s 7058
+ 7059 1
= 7060 2883
imp 7061 89
all 7062
imp 7063 89
+ 2888 7058
= 17 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7064 7070
imp 7071 89
imp 7072 89
imp 5456 7073
imp 7074 89
imp 7075 89
imp 424 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7057 7084
* 5 710
s 7086
+ 7087 1
= 7088 435
imp 7089 89
all 7090
imp 7091 89
+ 440 7086
= 127 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
imp 307 7100
imp 1551 7101
all 7102
all 7103
imp 7104 1627
imp 7105 89
imp 7106 89
imp 424 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 1642 7101
all 7116
all 7117
* 112 394
s 7119
+ 7120 1
= 7121 375
imp 7122 89
all 7123
imp 7124 89
+ 380 7119
= 17 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7125 7131
imp 7132 89
imp 7133 89
imp 7118 7134
imp 7135 89
imp 7136 89
imp 424 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7115 7145
all 7146
spec 3065 526 3769
spec 7147 240 7148
spec 7085 112 7149
imp 5767 7057
spec 7151 112 3769
mp 5733 7152 3769
mp 7030 7150 7153
subst 5480 5481 127 7003 7154
intro 7155
mp 1017 3769 3769
intro 7157
intro 7158
mp 4642 3769 7159
intro 7160
dne 7161
mp 1017 7156 7162
intro 7163
mp 4641 3769 3769
intro 7165
intro 7166
mp 4642 3769 7167
intro 7168
dne 7169
mp 4641 7164 7170
intro 7171
mp 4643 3769 3769
intro 7173
intro 7174
mp 4645 3769 7175
intro 7176
dne 7177
mp 4643 7172 7178
intro 7179
mp 4533 3769 3769
intro 7181
intro 7182
mp 4645 3769 7183
intro 7184
dne 7185
mp 4533 7180 7186
intro 7187
mp 4646 7188 3769
mp 5437 3769 7189
intro 7190
gen 7191
mp 4648 3769 7192
intro 7193
dne 7194
mp 5390 3769 7195
intro 7196
gen 7197
mp 4651 5340 7198
intro 7199
dne 7200
mp 4447 3769 7201
intro 7202
gen 7203
mp 4303 4412 7204
intro 7205
dne 7206
mp 4266 3769 7207
intro 7208
gen 7209
mp 4143 4219 7210
intro 7211
dne 7212
intro 7213
gen 7214
intro 7215
gen 7216
mp 3912 4096 7217
intro 7218
gen 7219
mp 3768 3774 7220
intro 7221
= 17 0
= 69 1
spec 49 1 3769
= 69 64
imp 3213 191
imp 517 1947
imp 7228 89
imp 7229 89
imp 1830 7230
imp 7231 89
imp 7232 89
imp 3219 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 3218 7247
imp 7248 89
imp 7227 7249
imp 7250 89
imp 7251 191
imp 3213 7252
imp 5592 191
= 25 407
imp 7255 89
all 7256
imp 7257 89
= 1861 393
imp 894 1950
imp 7260 89
imp 7261 89
imp 7259 7262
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
imp 7273 89
all 7274
imp 7275 89
imp 7258 7276
imp 7277 89
imp 7254 7278
imp 7279 89
imp 7280 191
imp 5592 7281
all 7282
spec 1975 240 3769
spec 7283 112 7284
spec 7253 5 7285
mp 3602 7286 3769
mp 3653 7287 3769
refl 59
law 7289
subst 7226 5 0 7288 7290
subst 7224 48 0 7225 7291
subst 5571 59 0 7292 3769
intro 7293
mp 637 3769 3769
intro 7295
intro 7296
mp 3684 3769 7297
intro 7298
dne 7299
mp 637 7294 7300
intro 7301
mp 3683 3769 3769
intro 7303
intro 7304
mp 3684 3769 7305
intro 7306
dne 7307
mp 3683 7302 7308
intro 7309
mp 3685 3769 3769
intro 7311
intro 7312
mp 3687 3769 7313
intro 7314
dne 7315
mp 3685 7310 7316
intro 7317
mp 3653 3769 3769
intro 7319
intro 7320
mp 3687 3769 7321
intro 7322
dne 7323
mp 3653 7318 7324
intro 7325
mp 3688 7326 3769
mp 7223 3769 7327
intro 7328
gen 7329
mp 3690 3769 7330
intro 7331
dne 7332
mp 400 3769 7333
intro 7334
gen 7335
mp 3693 3769 7336
intro 7337
dne 7338
intro 7339
intro 7340
gen 7341
gen 7342
gen 7343
gen 7344
mp 3700 7222 7345
intro 7346
imp 4254 3305
imp 7348 89
imp 7349 89
imp 371 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 4108 3305
imp 7359 89
imp 7360 89
imp 371 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 104
imp 7358 7370
all 7371
all 7372
imp 3590 7373
all 7374
imp 1050 679
all 7376
imp 7377 89
imp 2155 7378
imp 7379 89
imp 7380 89
imp 371 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 1046 7378
imp 7390 89
imp 7391 89
imp 371 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 104
imp 7389 7401
all 7402
all 7403
ind 3590
imp 1050 3195
all 7406
imp 7407 89
imp 1046 7408
imp 7409 89
imp 7410 89
imp 371 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 191
imp 779 1152
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 668
imp 7429 89
imp 7430 89
imp 336 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 1050 7439
all 7440
imp 7441 89
imp 1046 7442
imp 7443 89
imp 7444 89
imp 371 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 191
all 7454
spec 1188 112 3769
spec 7455 17 7456
spec 7420 1 7457
mp 7400 7458 3769
subst 4048 1 0 7459 4090
spec 7420 5 7457
mp 7389 7461 3769
subst 5768 0 1 7460 7462
intro 7463
intro 7464
gen 7465
gen 7466
mp 7404 7405 7467
= 7 407
imp 7469 89
all 7470
imp 7471 89
imp 4757 4336
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 668
imp 7481 89
imp 7482 89
imp 336 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7472 7491
all 7492
imp 7493 89
imp 2577 7494
imp 7495 89
imp 7496 89
imp 371 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
= 2403 608
imp 7506 89
all 7507
imp 7508 89
imp 7509 400
= 5529 584
imp 7511 89
all 7512
imp 7513 89
+ 955 112
= 7515 902
= 239 1805
imp 7517 89
all 7518
imp 7519 89
+ 1810 127
= 17 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
imp 7528 89
imp 1803 7529
imp 7530 89
imp 7531 89
imp 424 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 559
imp 7541 89
imp 7542 89
imp 2448 7543
imp 7544 89
imp 7545 89
imp 7516 7546
imp 7547 89
imp 7548 89
all 7549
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
imp 7514 7560
imp 7561 89
imp 7510 7562
imp 7563 89
imp 1866 2485
all 7565
all 7566
imp 7567 7046
imp 7568 89
imp 7569 89
imp 424 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 638
imp 7579 89
imp 7580 89
imp 7564 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
= 112 8
imp 7590 89
imp 7589 7591
imp 7592 89
imp 7593 89
imp 7505 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
= 372 3350
imp 7602 89
all 7603
imp 7604 89
+ 3355 112
= 17 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7613 3484
imp 7614 89
imp 7615 89
imp 371 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
= 7 584
imp 7625 89
all 7626
imp 7627 89
imp 5013 4500
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 7636 668
imp 7637 89
imp 7638 89
imp 336 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7628 7647
all 7648
imp 7649 89
imp 1912 7650
imp 7651 89
imp 7652 89
imp 371 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
= 1052 407
imp 7662 89
all 7663
imp 7664 89
imp 7665 400
+ 407 1
= 7667 955
imp 7668 89
all 7669
imp 7670 89
+ 393 112
= 7672 483
= 239 869
imp 7674 89
all 7675
imp 7676 89
+ 874 127
= 17 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
imp 866 7686
imp 7687 89
imp 7688 89
imp 424 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 559
imp 7698 89
imp 7699 89
imp 1098 7700
imp 7701 89
imp 7702 89
imp 7673 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7671 7717
imp 7718 89
imp 7666 7719
imp 7720 89
imp 1991 1135
all 7722
all 7723
= 372 1996
imp 7725 89
all 7726
imp 7727 89
+ 2001 112
= 17 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7728 7734
imp 7735 89
imp 7736 89
imp 7724 7737
imp 7738 89
imp 7739 89
imp 424 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 638
imp 7749 89
imp 7750 89
imp 7721 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 1018
imp 7760 89
imp 7761 89
imp 7661 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7624 7770
imp 392 7491
all 7772
imp 7773 89
imp 388 7774
imp 7775 89
imp 7776 89
imp 371 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 5249 4790
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 668
imp 7794 89
imp 7795 89
imp 336 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 709 7804
all 7805
imp 7806 89
imp 705 7807
imp 7808 89
imp 7809 89
imp 371 7810
imp 7811 89
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 959 604
all 7819
all 7820
imp 7821 994
imp 7822 89
imp 7823 89
imp 424 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 638
imp 7833 89
imp 7834 89
imp 5313 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 1018
imp 7844 89
imp 7845 89
imp 7818 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7785 7854
all 7855
imp 5013 641
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 668
imp 7865 89
imp 7866 89
imp 336 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 392 7875
all 7876
imp 7877 89
imp 388 7878
imp 7879 89
imp 7880 89
imp 371 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 5951 812
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 668
imp 7898 89
imp 7899 89
imp 336 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 709 7908
all 7909
imp 7910 89
imp 705 7911
imp 7912 89
imp 7913 89
imp 371 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
= 3076 525
imp 7923 89
all 7924
imp 7925 89
imp 7926 400
= 853 902
imp 7928 89
all 7929
imp 7930 89
= 858 1796
imp 3122 933
imp 7933 89
imp 7934 89
imp 7932 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7931 7949
imp 7950 89
imp 7927 7951
imp 7952 89
imp 7953 1008
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 1018
imp 7962 89
imp 7963 89
imp 7922 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7889 7972
all 7973
all 7974
spec 1033 127 3769
spec 7975 112 7976
spec 7856 17 7977
spec 7771 5 7978
mp 7358 7979 3769
= 112 17
= 7 955
imp 7982 89
all 7983
imp 7984 89
imp 7985 7804
all 7986
imp 7987 89
imp 2033 7988
imp 7989 89
imp 7990 89
imp 371 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
= 395 584
imp 8000 89
all 8001
imp 8002 89
imp 8003 400
+ 584 1
= 8005 393
imp 8006 89
all 8007
imp 8008 89
+ 902 112
= 8010 409
= 239 2423
imp 8012 89
all 8013
imp 8014 89
+ 2428 127
= 17 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8015 8021
imp 8022 89
imp 8023 89
imp 2420 8024
imp 8025 89
imp 8026 89
imp 424 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 559
imp 8036 89
imp 8037 89
imp 482 8038
imp 8039 89
imp 8040 89
imp 8011 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8009 8055
imp 8056 89
imp 8004 8057
imp 8058 89
imp 487 604
all 8060
all 8061
= 372 492
imp 8063 89
all 8064
imp 8065 89
+ 497 112
= 17 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8066 8072
imp 8073 89
imp 8074 89
imp 8062 8075
imp 8076 89
imp 8077 89
imp 424 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 638
imp 8087 89
imp 8088 89
imp 8059 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
= 127 8
imp 8098 89
imp 8097 8099
imp 8100 89
imp 8101 89
imp 7999 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
= 453 5365
imp 8110 89
all 8111
imp 8112 89
+ 5370 240
= 17 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8113 8119
imp 8120 89
= 7 846
imp 8122 89
all 8123
imp 8124 89
imp 8125 7491
all 8126
imp 8127 89
imp 8121 8128
imp 8129 89
imp 8130 89
imp 371 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
= 372 4450
imp 8140 89
all 8141
imp 8142 89
+ 4455 112
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 4467 7647
all 8152
imp 8153 89
imp 8151 8154
imp 8155 89
imp 8156 89
imp 371 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
= 7 393
imp 8166 89
all 8167
imp 8168 89
imp 5951 5046
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 668
imp 8178 89
imp 8179 89
imp 336 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8169 8188
all 8189
imp 8190 89
imp 2647 8191
imp 8192 89
imp 8193 89
imp 371 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
= 3076 955
imp 8203 89
all 8204
imp 8205 89
imp 8206 400
+ 955 1
= 8208 902
imp 8209 89
all 8210
imp 8211 89
+ 483 112
= 8213 1796
= 239 1073
imp 8215 89
all 8216
imp 8217 89
+ 1078 127
= 17 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 89
imp 1070 8227
imp 8228 89
imp 8229 89
imp 424 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 559
imp 8239 89
imp 8240 89
imp 3122 8241
imp 8242 89
imp 8243 89
imp 8214 8244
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
imp 8255 89
all 8256
imp 8257 89
imp 8212 8258
imp 8259 89
imp 8207 8260
imp 8261 89
imp 898 3159
all 8263
all 8264
= 372 905
imp 8266 89
all 8267
imp 8268 89
+ 910 112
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
imp 424 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
imp 8289 638
imp 8290 89
imp 8291 89
imp 8262 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 1018
imp 8301 89
imp 8302 89
imp 8202 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8165 8311
imp 392 7804
all 8313
imp 8314 89
imp 388 8315
imp 8316 89
imp 8317 89
imp 371 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 6934 5835
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 668
imp 8335 89
imp 8336 89
imp 336 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 709 8345
all 8346
imp 8347 89
imp 705 8348
imp 8349 89
imp 8350 89
imp 371 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
= 711 525
imp 8360 89
all 8361
imp 8362 89
imp 8363 400
= 853 483
imp 8365 89
all 8366
imp 8367 89
= 858 721
imp 758 933
imp 8370 89
imp 8371 89
imp 8369 8372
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
imp 8383 89
all 8384
imp 8385 89
imp 8368 8386
imp 8387 89
imp 8364 8388
imp 8389 89
imp 959 795
all 8391
all 8392
imp 8393 994
imp 8394 89
imp 8395 89
imp 424 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 638
imp 8405 89
imp 8406 89
imp 8390 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 1018
imp 8416 89
imp 8417 89
imp 8359 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8326 8426
all 8427
imp 5951 641
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 668
imp 8437 89
imp 8438 89
imp 336 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
all 8445
imp 8446 89
imp 392 8447
all 8448
imp 8449 89
imp 388 8450
imp 8451 89
imp 8452 89
imp 371 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
+ 731 1
= 8462 240
imp 8463 89
all 8464
imp 8465 89
imp 8466 400
= 402 425
imp 8468 89
all 8469
imp 8470 89
= 408 4701
v n27
= 169 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 449
all 8478
all 8479
* 6587 5
s 8481
= 453 8482
imp 8483 89
all 8484
imp 8485 89
* 1 8482
+ 8487 240
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8486 8493
imp 8494 89
imp 8495 89
imp 8480 8496
imp 8497 89
imp 8498 89
imp 424 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 562
imp 8508 89
imp 8509 89
imp 8472 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8471 8524
imp 8525 89
imp 8467 8526
imp 8527 89
imp 8528 812
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 668
imp 8537 89
imp 8538 89
imp 336 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 709 8547
all 8548
imp 8549 89
imp 705 8550
imp 8551 89
imp 8552 89
imp 371 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
= 4690 525
imp 8562 89
all 8563
imp 8564 89
imp 8565 400
= 853 409
imp 8567 89
all 8568
imp 8569 89
= 858 454
imp 4736 933
imp 8572 89
imp 8573 89
imp 8571 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8570 8588
imp 8589 89
imp 8566 8590
imp 8591 89
imp 8592 1008
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 1018
imp 8601 89
imp 8602 89
imp 8561 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8461 8611
all 8612
all 8613
spec 1033 525 3769
spec 8614 240 8615
spec 8428 127 8616
spec 8312 17 8617
mp 8139 8618 3769
= 127 112
= 240 127
= 525 1
+ 112 17
= 2540 1
subst 5482 127 8 3769 7002
+ 1 112
= 8626 18
= 1 127
= 3598 1872
imp 8629 89
all 8630
imp 8631 89
+ 1877 525
= 17 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 7988
imp 8641 89
imp 8642 89
imp 371 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
= 1784 1996
imp 8652 89
all 8653
imp 8654 89
+ 2001 608
= 17 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8655 8661
imp 8662 89
imp 8663 8191
imp 8664 89
imp 8665 89
imp 371 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 7736 8191
imp 8675 89
imp 8676 89
imp 371 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
= 127 1
imp 8685 8686
imp 8674 8687
= 7 902
imp 8689 89
all 8690
imp 8691 89
imp 8692 8345
all 8693
imp 8694 89
imp 505 8695
imp 8696 89
imp 8697 89
imp 371 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8074 8695
imp 8707 89
imp 8708 89
imp 371 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 104
imp 8706 8718
all 8719
spec 8720 112 3769
spec 8688 5 8721
mp 8651 8722 3769
mp 7999 8723 3769
refl 112
law 8725
subst 8628 112 5 8724 8726
= 25 18
= 1 112
= 127 59
imp 8730 89
imp 8086 8731
imp 8732 89
imp 8733 89
imp 8059 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
= 112 5
= 127 17
= 711 393
imp 8744 89
all 8745
imp 8746 89
imp 8747 400
+ 393 1
= 8749 483
imp 8750 89
all 8751
imp 8752 89
+ 409 112
= 8754 721
= 239 457
imp 8756 89
all 8757
imp 8758 89
+ 462 127
= 17 8760
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8759 8765
imp 8766 89
imp 8767 89
imp 452 8768
imp 8769 89
imp 8770 89
imp 424 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 559
imp 8780 89
imp 8781 89
imp 758 8782
imp 8783 89
imp 8784 89
imp 8755 8785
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
imp 8796 89
all 8797
imp 8798 89
imp 8753 8799
imp 8800 89
imp 8748 8801
imp 8802 89
imp 1800 795
all 8804
all 8805
= 372 1805
imp 8807 89
all 8808
imp 8809 89
+ 1810 112
= 17 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8810 8816
imp 8817 89
imp 8818 89
imp 8806 8819
imp 8820 89
imp 8821 89
imp 424 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 8731
imp 8831 89
imp 8832 89
imp 8803 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
= 240 112
= 525 127
= 608 1
* 127 112
= 8844 1
* 5 17
* 17 112
= 8847 1
subst 5482 127 59 3769 7002
= 8847 70
imp 8806 1819
imp 8851 89
imp 8852 89
imp 424 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 863 4319
all 8862
all 8863
= 3598 869
imp 8865 89
all 8866
imp 8867 89
+ 874 525
= 17 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 8876 89
imp 8864 8877
imp 8878 89
imp 8879 89
imp 424 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
= 372 869
imp 8889 89
all 8890
imp 8891 89
+ 874 112
= 17 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8892 8898
imp 8899 89
imp 8900 89
imp 8864 8901
imp 8902 89
imp 8903 89
imp 424 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 5571
imp 8888 8913
imp 2417 4483
all 8915
all 8916
imp 8917 8024
imp 8918 89
imp 8919 89
imp 424 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
= 372 2423
imp 8929 89
all 8930
imp 8931 89
+ 2428 112
= 17 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8932 8938
imp 8939 89
imp 8940 89
imp 8917 8941
imp 8942 89
imp 8943 89
imp 424 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 104
imp 8928 8953
all 8954
imp 1710 4773
all 8956
all 8957
imp 8958 1767
imp 8959 89
imp 8960 89
imp 424 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8958 1729
imp 8970 89
imp 8971 89
imp 424 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 104
imp 8969 8981
all 8982
all 8983
spec 3574 393 3769
spec 8984 955 8985
spec 8955 17 8986
spec 8914 1 8987
mp 8861 8988 3769
mp 8830 8989 3769
refl 8846
law 8991
subst 8850 17 1 8990 8992
subst 8848 59 127 8849 8993
= 8844 3547
= 112 0
imp 8747 8996
* 59 608
= 8998 17
imp 8999 89
imp 553 9000
imp 9001 89
imp 9002 89
imp 8779 9003
imp 9004 89
imp 9005 89
imp 758 9006
imp 9007 89
imp 9008 89
imp 8755 9009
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
imp 9020 89
all 9021
imp 9022 89
imp 8753 9023
imp 9024 89
imp 8997 9025
imp 9026 89
= 4690 902
imp 9028 89
all 9029
imp 9030 89
imp 9031 1789
+ 902 1
= 9033 409
imp 9034 89
all 9035
imp 9036 89
+ 1796 112
= 9038 454
= 239 3097
imp 9040 89
all 9041
imp 9042 89
+ 3102 127
= 17 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 9043 9049
imp 9050 89
imp 9051 89
imp 3094 9052
imp 9053 89
imp 9054 89
imp 424 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 1836
imp 9064 89
imp 9065 89
imp 4736 9066
imp 9067 89
imp 9068 89
imp 9039 9069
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
imp 9080 89
all 9081
imp 9082 89
imp 9037 9083
imp 9084 89
imp 9032 9085
imp 9086 89
imp 9031 191
imp 9063 1947
imp 9089 89
imp 9090 89
imp 4736 9091
imp 9092 89
imp 9093 89
imp 9039 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9037 9108
imp 9109 89
imp 9088 9110
imp 9111 89
imp 9112 8686
imp 9087 9113
= 4947 483
imp 9115 89
all 9116
imp 9117 89
imp 9118 400
+ 483 1
= 9120 1796
imp 9121 89
all 9122
imp 9123 89
+ 721 112
= 9125 1063
= 239 733
imp 9127 89
all 9128
imp 9129 89
+ 738 127
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 730 9139
imp 9140 89
imp 9141 89
imp 424 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 559
imp 9151 89
imp 9152 89
imp 4992 9153
imp 9154 89
imp 9155 89
imp 9126 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
imp 9124 9170
imp 9171 89
imp 9119 9172
imp 9173 89
imp 9118 191
imp 9150 1947
imp 9176 89
imp 9177 89
imp 4992 9178
imp 9179 89
imp 9180 89
imp 9126 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9124 9195
imp 9196 89
imp 9175 9197
imp 9198 89
imp 9199 104
imp 9174 9200
all 9201
= 5182 112
imp 9203 89
all 9204
imp 9205 89
imp 9206 400
= 113 721
imp 9208 89
all 9209
imp 9210 89
= 1986 425
imp 5228 2048
imp 9213 89
imp 9214 89
imp 9212 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9211 9229
imp 9230 89
imp 9207 9231
imp 9232 89
imp 9206 191
imp 5228 2073
imp 9235 89
imp 9236 89
imp 9212 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9211 9251
imp 9252 89
imp 9234 9253
imp 9254 89
imp 9255 104
imp 9233 9256
all 9257
all 9258
spec 2099 902 3769
spec 9259 955 9260
spec 9202 112 9261
spec 9114 5 9262
mp 9027 9263 3769
mp 8803 9264 3769
refl 1313
law 9266
subst 8995 112 5 9265 9267
subst 8845 8846 127 8994 9268
subst 8843 1313 127 9269 3769
intro 9270
mp 8730 3769 3769
intro 9272
intro 9273
mp 8831 3769 9274
intro 9275
dne 9276
mp 8730 9271 9277
intro 9278
mp 8830 3769 3769
intro 9280
intro 9281
mp 8831 3769 9282
intro 9283
dne 9284
mp 8830 9279 9285
intro 9286
mp 8832 3769 3769
intro 9288
intro 9289
mp 8834 3769 9290
intro 9291
dne 9292
mp 8832 9287 9293
intro 9294
mp 8803 3769 3769
intro 9296
intro 9297
mp 8834 3769 9298
intro 9299
dne 9300
mp 8803 9295 9301
intro 9302
mp 8835 9303 3769
mp 8842 3769 9304
intro 9305
gen 9306
mp 8837 3769 9307
intro 9308
dne 9309
mp 8841 3769 9310
intro 9311
gen 9312
mp 8840 3769 9313
intro 9314
dne 9315
intro 9316
mp 8732 3769 9274
intro 9318
dne 9319
mp 8730 9317 9320
intro 9321
mp 8086 3769 3769
intro 9323
intro 9324
mp 8732 3769 9325
intro 9326
dne 9327
mp 8086 9322 9328
intro 9329
mp 8733 3769 3769
intro 9331
intro 9332
mp 8735 3769 9333
intro 9334
dne 9335
mp 8733 9330 9336
intro 9337
mp 8059 3769 3769
intro 9339
intro 9340
mp 8735 3769 9341
intro 9342
dne 9343
mp 8059 9338 9344
intro 9345
mp 8736 9346 3769
mp 8743 3769 9347
intro 9348
gen 9349
mp 8738 3769 9350
intro 9351
dne 9352
mp 8742 3769 9353
intro 9354
gen 9355
mp 8741 3769 9356
intro 9357
dne 9358
refl 17
law 9360
subst 8729 17 1 9359 9361
subst 8728 1 17 9362 6009
subst 8627 5 112 8727 9363
subst 8624 8 127 8625 9364
subst 8622 8623 127 9365 3769
intro 9366
mp 8098 3769 3769
intro 9368
intro 9369
mp 8100 3769 9370
intro 9371
dne 9372
mp 8098 9367 9373
intro 9374
mp 8097 3769 3769
intro 9376
intro 9377
mp 8100 3769 9378
intro 9379
dne 9380
mp 8097 9375 9381
intro 9382
mp 8101 3769 3769
intro 9384
intro 9385
mp 8103 3769 9386
intro 9387
dne 9388
mp 8101 9383 9389
intro 9390
mp 7999 3769 3769
intro 9392
intro 9393
mp 8103 3769 9394
intro 9395
dne 9396
mp 7999 9391 9397
intro 9398
mp 8104 9399 3769
mp 8621 3769 9400
intro 9401
gen 9402
mp 8106 3769 9403
intro 9404
dne 9405
mp 8620 3769 9406
intro 9407
gen 9408
mp 8109 8619 9409
intro 9410
dne 9411
intro 9412
mp 7590 3769 3769
intro 9414
intro 9415
mp 7592 3769 9416
intro 9417
dne 9418
mp 7590 9413 9419
intro 9420
mp 7589 3769 3769
intro 9422
intro 9423
mp 7592 3769 9424
intro 9425
dne 9426
mp 7589 9421 9427
intro 9428
mp 7593 3769 3769
intro 9430
intro 9431
mp 7595 3769 9432
intro 9433
dne 9434
mp 7593 9429 9435
intro 9436
mp 7505 3769 3769
intro 9438
intro 9439
mp 7595 3769 9440
intro 9441
dne 9442
mp 7505 9437 9443
intro 9444
mp 7596 9445 3769
mp 7981 3769 9446
intro 9447
gen 9448
mp 7598 3769 9449
intro 9450
dne 9451
mp 37 3769 9452
intro 9453
gen 9454
mp 7601 7980 9455
intro 9456
dne 9457
intro 9458
intro 9459
gen 9460
gen 9461
intro 9462
gen 9463
mp 7375 7468 9464
gen 9465
gen 9466
mp 3593 7347 9467
intro 9468
imp 4223 2305
all 9470
all 9471
imp 9472 4255
imp 9473 89
imp 9474 89
imp 424 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 4108 89
imp 9472 9484
imp 9485 89
imp 9486 89
imp 424 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 104
imp 9483 9496
all 9497
all 9498
imp 3573 9499
all 9500
imp 1197 3018
all 9502
all 9503
imp 9504 2156
imp 9505 89
imp 9506 89
imp 424 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9504 1680
imp 9516 89
imp 9517 89
imp 424 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 104
imp 9515 9527
all 9528
all 9529
ind 3573
imp 2319 1692
spec 2230 17 3769
spec 9532 1 9533
mp 9526 9534 3769
subst 4048 1 51 9535 4090
spec 9532 5 9533
mp 9515 9537 3769
subst 5768 51 1 9536 9538
intro 9539
intro 9540
gen 9541
gen 9542
mp 9530 9531 9543
* 1 127
= 17 9545
imp 9546 89
imp 3683 9547
imp 9548 89
imp 9549 89
all 9550
imp 4416 3669
all 9552
all 9553
imp 7613 89
imp 9554 9555
imp 9556 89
imp 9557 89
imp 424 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
* 1 240
= 5 9567
imp 9568 89
imp 3270 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9566 9574
imp 1642 3256
all 9576
all 9577
imp 9578 1695
imp 9579 89
imp 9580 89
imp 424 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 1710 975
all 9590
all 9591
imp 9592 1729
imp 9593 89
imp 9594 89
imp 424 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
* 1 525
= 5 9604
imp 9605 89
imp 9603 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9589 9611
all 9612
spec 3557 112 3769
spec 9613 17 9614
spec 9575 5 9615
mp 9483 9616 3769
= 17 9567
imp 9618 89
imp 3270 9619
imp 9620 89
imp 9621 89
all 9622
imp 3481 89
imp 9554 9624
imp 9625 89
imp 9626 89
imp 424 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 5344 3256
all 9636
all 9637
= 372 5365
imp 9639 89
all 9640
imp 9641 89
+ 5370 112
= 17 9643
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 9642 9648
imp 9649 89
imp 9650 89
imp 9638 9651
imp 9652 89
imp 9653 89
imp 424 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
imp 1005 9606
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9662 9667
imp 1642 975
all 9669
all 9670
imp 9671 1695
imp 9672 89
imp 9673 89
imp 424 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 1710 2485
all 9683
all 9684
imp 9685 1729
imp 9686 89
imp 9687 89
imp 424 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
= 5 5561
imp 9697 89
imp 9696 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9682 9703
all 9704
spec 3557 127 3769
spec 9705 112 9706
spec 9668 5 9707
mp 9635 9708 3769
* 17 525
= 9710 1
mp 9618 3769 3769
intro 9712
intro 9713
mp 9620 3769 9714
intro 9715
dne 9716
subst 8729 17 9567 9717 9361
= 9710 9604
imp 3259 2578
imp 9720 89
imp 9721 89
imp 424 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 978 2554
imp 9731 89
imp 9732 89
imp 424 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 1005 5768
imp 9741 9742
imp 7567 2034
imp 9744 89
imp 9745 89
imp 424 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 7578 104
imp 9754 9755
all 9756
spec 9757 5 3769
spec 9743 1 9758
= 112 2372
imp 9760 89
imp 9730 9761
mp 9730 3769 3769
intro 9763
intro 9764
mp 9762 3769 9765
intro 9766
dne 9767
mp 9730 9759 9768
mp 3270 3769 3769
intro 9770
intro 9771
mp 9620 3769 9772
intro 9773
dne 9774
mp 3270 9769 9775
refl 2372
law 9777
subst 9719 5 1 9776 9778
subst 9711 9567 17 9718 9779
mp 9760 3769 3769
intro 9781
intro 9782
mp 9762 3769 9783
intro 9784
dne 9785
subst 8686 2372 17 9780 9786
mp 7981 3769 9787
intro 9788
gen 9789
mp 9623 9709 9790
intro 9791
dne 9792
mp 37 3769 9793
intro 9794
gen 9795
mp 9551 9617 9796
intro 9797
dne 9798
intro 9799
intro 9800
gen 9801
gen 9802
intro 9803
gen 9804
mp 9501 9544 9805
gen 9806
mp 3575 9469 9807
intro 9808
imp 9551 89
= 112 9567
imp 9811 89
imp 3270 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
* 241 17
s 9818
= 7 9819
imp 9820 89
all 9821
imp 9822 89
* 1 9819
+ 9824 5
= 112 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9823 9830
imp 9831 89
imp 9832 89
all 9833
= 240 300
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 298 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
all 9844
spec 1300 5 3769
spec 9845 1 9846
spec 1298 112 9847
= 127 9604
imp 9849 89
imp 1005 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
spec 9853 1 3769
= 127 417
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 416 9861
imp 9862 89
= 525 300
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 298 9868
imp 9869 89
= 525 3661
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 3660 9875
imp 9876 89
imp 9870 9877
imp 521 9878
all 9879
all 9880
= 169 528
imp 9882 89
all 9883
imp 9884 89
+ 533 17
= 127 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9885 9891
imp 9892 89
imp 9893 89
imp 9881 9894
imp 9895 89
imp 9896 89
imp 9863 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
spec 3268 17 3769
* 51 17
s 9904
= 412 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 51
= 112 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
* 433 127
s 9919
= 2292 9920
imp 9921 89
all 9922
imp 9923 89
* 1 9920
+ 9925 2290
= 240 9926
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9924 9931
imp 9932 89
imp 1613 9933
imp 1710 9934
all 9935
all 9936
imp 9937 9833
imp 9938 89
imp 9939 89
imp 9918 9940
imp 9941 89
spec 9900 5 3769
mp 9918 3769 3769
= 372 846
imp 9945 89
all 9946
imp 9947 89
= 7 1344
imp 9949 89
all 9950
imp 9951 89
* 1 1344
+ 9953 5
= 525 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9952 9959
imp 9960 89
* 652 240
s 9962
= 3656 9963
imp 9964 89
all 9965
imp 9966 89
* 1 9963
+ 9968 3654
= 525 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9967 9974
imp 9975 89
imp 9961 9976
imp 9948 9977
* 433 525
s 9979
= 3243 9980
imp 9981 89
all 9982
imp 9983 89
* 1 9980
+ 9985 3241
= 608 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9984 9991
imp 9992 89
imp 1471 9993
imp 5344 9994
all 9995
spec 9996 5 3769
spec 9978 1 9997
= 5529 609
imp 9999 89
all 10000
imp 10001 89
= 372 407
imp 10003 89
all 10004
imp 10005 89
= 7667 5
imp 10007 89
all 10008
imp 10009 89
= 372 5
imp 10011 89
all 10012
imp 10013 89
imp 10010 10014
imp 10006 10015
= 239 5
imp 10017 89
all 10018
imp 10019 89
imp 108 10020
imp 3597 10021
all 10022
spec 125 6 3769
spec 10023 525 10024
spec 10016 526 10025
mp 1710 10026 3769
spec 102 525 3769
mp 10002 10027 10028
mp 4223 9998 10029
mp 1613 10030 3769
intro 10031
intro 10032
gen 10033
gen 10034
mp 9937 3769 10035
mp 9832 10036 3769
intro 10037
mp 9939 9944 10038
intro 10039
mp 9942 9943 10040
intro 10041
mp 9902 9903 10042
intro 10043
mp 3270 3769 10044
* 2754 17
s 10046
= 2201 10047
imp 10048 89
all 10049
imp 10050 89
* 1 10047
+ 10052 2199
= 112 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10051 10058
imp 10059 89
= 239 10047
imp 10061 89
all 10062
imp 10063 89
+ 10052 127
= 112 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10064 10070
imp 10071 89
* 3348 112
s 10073
= 453 10074
imp 10075 89
all 10076
imp 10077 89
* 1 10074
+ 10079 240
= 127 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10078 10085
imp 10086 89
= 7 10074
imp 10088 89
all 10089
imp 10090 89
+ 10079 5
= 127 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10091 10097
imp 10098 89
imp 10099 8686
imp 10087 10100
* 4283 127
s 10102
= 169 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 17
= 240 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
= 7 10103
imp 10117 89
all 10118
imp 10119 89
+ 10108 5
= 240 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10120 10126
imp 10127 89
imp 10128 104
imp 10116 10129
all 10130
= 169 1344
imp 10132 89
all 10133
imp 10134 89
+ 9953 17
= 525 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
imp 9961 104
imp 10143 10144
all 10145
all 10146
= 608 329
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 327 10152
imp 10153 89
= 608 341
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 340 10159
imp 10160 89
imp 10161 104
imp 10154 10162
all 10163
all 10164
all 10165
spec 354 17 3769
spec 10166 5 10167
spec 10147 238 10168
spec 10131 112 10169
spec 10101 9567 10170
mp 10072 10171 3769
= 453 241
imp 10173 89
all 10174
imp 10175 89
* 526 112
s 10177
= 7 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 5
= 127 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
= 3005 10074
imp 10192 89
all 10193
imp 10194 89
+ 10079 3003
= 127 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10195 10201
imp 10202 89
imp 10191 10203
imp 5582 10204
imp 4223 9934
all 10206
spec 10207 127 3769
spec 10205 1 10208
spec 92 238 3769
mp 10176 10209 10210
mp 9832 10211 3769
mp 10060 10172 10212
mp 9811 10045 10213
intro 10214
mp 9814 9856 10215
intro 10216
mp 9855 3769 10217
intro 10218
gen 10219
mp 9834 9848 10220
intro 10221
dne 10222
intro 10223
mp 388 3769 3769
intro 10225
intro 10226
mp 3522 3769 10227
intro 10228
dne 10229
mp 388 10224 10230
intro 10231
mp 3035 3769 3769
intro 10233
intro 10234
mp 3522 3769 10235
intro 10236
dne 10237
mp 3035 10232 10238
intro 10239
mp 3523 3769 3769
intro 10241
intro 10242
mp 3525 3769 10243
intro 10244
dne 10245
mp 3523 10240 10246
intro 10247
mp 424 3769 3769
intro 10249
intro 10250
mp 3525 3769 10251
intro 10252
dne 10253
mp 424 10248 10254
intro 10255
mp 3526 10256 3769
mp 9817 3769 10257
intro 10258
gen 10259
mp 3528 3769 10260
intro 10261
dne 10262
mp 9810 3769 10263
intro 10264
gen 10265
mp 3531 3769 10266
intro 10267
dne 10268
intro 10269
gen 10270
gen 10271
gen 10272
mp 3558 9809 10273
intro 10274
imp 6182 812
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 668
imp 10284 89
imp 10285 89
imp 336 10286
imp 10287 89
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 3367 10294
all 10295
imp 10296 89
imp 3363 10297
imp 10298 89
imp 10299 89
imp 371 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 4757 812
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 668
imp 10317 89
imp 10318 89
imp 336 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 3367 10327
all 10328
imp 10329 89
imp 3481 10330
imp 10331 89
imp 10332 89
imp 371 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 709 10327
all 10342
imp 10343 89
imp 541 10344
imp 10345 89
imp 10346 89
imp 371 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 3509
imp 10341 10356
imp 10308 10357
all 10358
all 10359
all 10360
all 10361
spec 3517 5 3769
spec 10362 1 10363
intro 10364
gen 10365
gen 10366
mp 3521 10275 10367
intro 10368
imp 693 89
all 10370
imp 10371 89
imp 3344 10372
all 10373
imp 1185 89
all 10375
imp 10376 89
ind 3344
spec 10375 0 3769
imp 1119 2502
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 668
imp 10388 89
imp 10389 89
imp 336 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
all 10396
imp 10397 89
imp 1050 10398
all 10399
imp 10400 89
imp 371 10401
imp 10402 89
imp 10403 89
imp 371 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
spec 2536 5 3769
spec 10412 1 10413
mp 2535 10379 10414
intro 10415
mp 10377 10378 10416
imp 7369 89
all 10418
imp 10419 89
imp 3281 89
all 10421
= 453 112
imp 10423 89
all 10424
imp 10425 89
imp 10426 191
= 113 240
imp 10428 89
all 10429
imp 10430 89
= 1986 407
imp 2265 2073
imp 10433 89
imp 10434 89
imp 10432 10435
imp 10436 89
imp 10437 89
all 10438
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
imp 10431 10449
imp 10450 89
imp 10427 10451
imp 10452 89
imp 10453 89
all 10454
= 3598 17
imp 10456 89
all 10457
imp 10458 89
imp 10459 191
= 25 525
imp 10461 89
all 10462
imp 10463 89
= 1861 584
imp 3632 1950
imp 10466 89
imp 10467 89
imp 10465 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10464 10482
imp 10483 89
imp 10460 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
spec 3001 112 3769
spec 10489 5 10490
imp 1016 89
all 10492
imp 10493 89
imp 3683 89
all 10495
imp 1551 3256
all 10497
all 10498
imp 10499 1627
imp 10500 89
imp 10501 89
imp 424 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
spec 3070 112 3769
spec 10513 17 10514
imp 7589 89
all 10516
imp 10517 89
= 1313 59
imp 10519 89
imp 1005 10520
imp 10521 89
imp 10522 89
imp 954 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
spec 10516 59 3769
imp 3213 7223
* 59 525
= 10534 17
imp 10535 89
imp 553 10536
imp 10537 89
imp 10538 89
imp 517 10539
imp 10540 89
imp 10541 89
imp 1830 10542
imp 10543 89
imp 10544 89
imp 3219 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 3218 10559
imp 10560 89
imp 10533 10561
imp 10562 89
= 69 70
imp 10564 89
imp 3270 10565
imp 10566 89
imp 10567 89
imp 10563 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
spec 10529 5 3769
= 59 59
imp 10575 89
imp 3683 10576
imp 10577 89
imp 10578 89
imp 3653 10579
imp 10580 89
spec 10571 1 3769
mp 10575 7303 7290
intro 10583
mp 10578 7319 10584
intro 10585
mp 10581 10582 10586
intro 10587
mp 10573 10574 10588
intro 10589
mp 10531 10532 10590
intro 10591
mp 10518 3769 10592
intro 10593
gen 10594
mp 10496 10515 10595
intro 10596
dne 10597
mp 10494 3769 10598
intro 10599
gen 10600
mp 10455 10491 10601
intro 10602
dne 10603
imp 7624 89
all 10605
imp 10606 89
spec 10605 8 3769
= 453 528
imp 10609 89
all 10610
imp 10611 89
+ 533 240
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
imp 10620 834
imp 10621 89
imp 10622 89
imp 371 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
s 1861
+ 10632 1
= 10633 3350
imp 10634 89
all 10635
imp 10636 89
+ 3355 1861
= 17 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10637 10643
imp 10644 89
imp 10645 3484
imp 10646 89
imp 10647 89
imp 371 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 1016 10656
imp 10631 10657
= 3283 5365
imp 10659 89
all 10660
imp 10661 89
+ 5370 2540
= 17 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10662 10668
imp 10669 89
imp 10670 8128
imp 10671 89
imp 10672 89
imp 371 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 7589 10681
imp 7505 10682
all 10683
imp 3075 7647
all 10685
imp 10686 89
imp 1766 10687
imp 10688 89
imp 10689 89
imp 371 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 3302 7647
all 10699
imp 10700 89
imp 3298 10701
imp 10702 89
imp 10703 89
imp 371 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 1160 10712
imp 10698 10713
all 10714
all 10715
imp 5249 3176
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 668
imp 10725 89
imp 10726 89
imp 336 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 3075 10735
all 10736
imp 10737 89
imp 1766 10738
imp 10739 89
imp 10740 89
imp 371 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 583 3273
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 3302 10735
all 10758
imp 10759 89
imp 3298 10760
imp 10761 89
imp 10762 89
imp 371 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10757 10771
imp 10749 10772
all 10773
all 10774
all 10775
spec 3322 127 3769
spec 10776 112 10777
spec 10716 17 10778
spec 10684 5 10779
spec 10658 1 10780
mp 3209 10781 3769
mp 3281 10782 3769
mp 3316 10608 10783
intro 10784
mp 10607 3769 10785
intro 10786
gen 10787
mp 10422 10604 10788
intro 10789
dne 10790
mp 10420 3769 10791
intro 10792
gen 10793
mp 3343 3769 10794
intro 10795
dne 10796
intro 10797
gen 10798
mp 10374 10417 10799
gen 10800
gen 10801
mp 3347 10369 10802
intro 10803
s 2797
+ 10805 1
= 10806 3350
imp 10807 89
all 10808
imp 10809 89
+ 3355 2797
= 17 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10810 10816
imp 10817 89
imp 10818 3484
imp 10819 89
imp 10820 89
imp 371 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
+ 525 240
s 10830
+ 10831 1
= 10832 5365
imp 10833 89
all 10834
imp 10835 89
+ 5370 10830
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
imp 10844 8128
imp 10845 89
imp 10846 89
imp 371 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
= 7 1341
imp 10856 89
all 10857
imp 10858 89
* 1 1341
+ 10860 5
= 525 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
imp 10868 307
imp 5344 10869
all 10870
all 10871
imp 10872 89
imp 10844 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 1471 307
imp 5394 10881
all 10882
all 10883
imp 10884 89
imp 8151 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
= 584 1559
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 1557 10898
imp 10899 89
imp 10900 307
imp 1551 10901
all 10902
all 10903
imp 10904 89
imp 1547 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
all 10913
all 10914
spec 1582 5 3769
spec 10915 1 10916
spec 1580 238 10917
spec 10893 8623 10918
+ 608 525
s 10920
+ 10921 1
= 10922 4450
imp 10923 89
all 10924
imp 10925 89
+ 4455 10920
= 17 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10926 10932
imp 10933 89
imp 10934 8154
imp 10935 89
imp 10936 89
imp 371 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
+ 407 608
s 10946
+ 10947 1
= 10948 2883
imp 10949 89
all 10950
imp 10951 89
+ 2888 10946
= 17 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 4689 7804
all 10961
imp 10962 89
imp 10960 10963
imp 10964 89
imp 10965 89
imp 371 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
= 112 364
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 362 10979
imp 10980 89
= 112 10927
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10926 10986
imp 10987 89
= 525 329
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 327 10993
imp 10994 89
= 525 660
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 658 11000
imp 11001 89
imp 11002 89
imp 7636 11003
imp 11004 89
imp 11005 89
imp 10995 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 4467 11014
all 11015
imp 11016 89
imp 10988 11017
imp 11018 89
imp 11019 89
imp 10981 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
spec 10972 5 3769
spec 11023 1 3769
* 51 112
s 11028
= 356 11029
imp 11030 89
all 11031
imp 11032 89
* 1 11029
+ 11034 0
= 127 11035
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 11033 11040
imp 11041 89
= 356 609
imp 11043 89
all 11044
imp 11045 89
= 356 846
imp 11047 89
all 11048
imp 11049 89
* 51 127
s 11051
= 7 11052
imp 11053 89
all 11054
imp 11055 89
* 1 11052
+ 11057 5
= 240 11058
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 11056 11063
imp 11064 89
= 7 9905
imp 11066 89
all 11067
imp 11068 89
+ 9910 5
= 112 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 11065 11077
imp 11050 11078
spec 10871 0 3769
spec 11079 0 11080
spec 1216 525 3769
mp 11046 11081 11082
mp 11042 11083 3769
mp 371 3769 11084
mp 10844 3769 3769
= 1 608
imp 11087 89
* 261 525
s 11089
= 169 11090
imp 11091 89
all 11092
imp 11093 89
* 1 11090
+ 11095 17
= 608 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 11094 11101
imp 11102 89
* 652 525
s 11104
= 651 11105
imp 11106 89
all 11107
imp 11108 89
* 1 11105
+ 11110 18
= 608 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11109 11116
imp 11117 89
imp 11118 89
imp 7480 11119
imp 11120 89
imp 11121 89
imp 11103 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
* 261 608
s 11130
= 169 11131
imp 11132 89
all 11133
imp 11134 89
* 1 11131
+ 11136 17
= 407 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11135 11142
imp 11143 89
* 652 608
s 11145
= 651 11146
imp 11147 89
all 11148
imp 11149 89
* 1 11146
+ 11151 18
= 407 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11150 11157
imp 11158 89
imp 11159 89
imp 7636 11160
imp 11161 89
imp 11162 89
imp 11144 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 7628 11171
spec 11172 1 3769
mp 7472 11173 3769
* 238 240
s 11175
= 169 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 17
= 525 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
= 4947 525
imp 11190 89
all 11191
imp 11192 89
imp 11193 400
= 853 1796
imp 11195 89
all 11196
imp 11197 89
= 858 1063
imp 4992 933
imp 11200 89
imp 11201 89
imp 11199 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11198 11216
imp 11217 89
imp 11194 11218
imp 11219 89
imp 959 4483
all 11221
all 11222
imp 11223 994
imp 11224 89
imp 11225 89
imp 424 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 638
imp 11235 89
imp 11236 89
imp 11220 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
* 373 240
s 11246
= 651 11247
imp 11248 89
all 11249
imp 11250 89
* 1 11247
+ 11252 18
= 525 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11251 11258
imp 11259 89
imp 11260 89
imp 11245 11261
imp 11262 89
imp 11263 89
imp 11189 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
* 241 525
s 11273
= 169 11274
imp 11275 89
all 11276
imp 11277 89
* 1 11274
+ 11279 17
= 608 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11278 11285
imp 11286 89
= 5182 608
imp 11288 89
all 11289
imp 11290 89
imp 11291 400
= 5529 721
imp 11293 89
all 11294
imp 11295 89
= 7515 425
imp 5228 7543
imp 11298 89
imp 11299 89
imp 11297 11300
imp 11301 89
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11296 11314
imp 11315 89
imp 11292 11316
imp 11317 89
imp 1866 4773
all 11319
all 11320
imp 11321 7046
imp 11322 89
imp 11323 89
imp 424 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 638
imp 11333 89
imp 11334 89
imp 11318 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
* 2754 525
s 11344
= 651 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 18
= 608 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
imp 11358 89
imp 11343 11359
imp 11360 89
imp 11361 89
imp 11287 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
= 372 11176
imp 11371 89
all 11372
imp 11373 89
+ 11181 112
= 525 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11374 11380
imp 11381 89
s 135
+ 11383 1
= 11384 11247
imp 11385 89
all 11386
imp 11387 89
+ 11252 135
= 525 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11388 11394
imp 11395 89
imp 11396 89
imp 11245 11397
imp 11398 89
imp 11399 89
imp 11382 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
spec 11368 5 3769
spec 11403 1 3769
= 372 1051
imp 11408 89
all 11409
imp 11410 89
= 239 394
imp 11412 89
all 11413
imp 11414 89
* 238 608
s 11416
= 7 11417
imp 11418 89
all 11419
imp 11420 89
* 1 11417
+ 11422 5
= 407 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11421 11428
imp 11429 89
= 7 11176
imp 11431 89
all 11432
imp 11433 89
+ 11181 5
= 525 11435
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 11434 11440
imp 11441 89
imp 11430 11442
imp 11415 11443
imp 2698 1599
all 11445
spec 11446 17 3769
spec 11444 5 11447
mp 11411 11448 3769
mp 11103 11449 3769
mp 336 3769 11450
mp 7480 3769 3769
+ 652 1
= 11453 1051
imp 11454 89
all 11455
imp 11456 89
= 2933 394
imp 11458 89
all 11459
imp 11460 89
* 373 608
s 11462
= 7 11463
imp 11464 89
all 11465
imp 11466 89
* 1 11463
+ 11468 5
= 407 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
= 7 11247
imp 11477 89
all 11478
imp 11479 89
+ 11252 5
= 525 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 11480 11486
imp 11487 89
imp 11476 11488
imp 11461 11489
spec 11446 168 3769
spec 11490 8 11491
= 372 955
imp 11493 89
all 11494
imp 11495 89
= 2933 6
imp 11497 89
all 11498
imp 11499 89
imp 10020 11500
spec 175 168 3769
spec 11501 584 11502
mp 11496 11503 3769
mp 11457 11492 11504
mp 11118 11505 3769
mp 667 11452 11506
intro 11507
mp 7482 11451 11508
intro 11509
mp 7485 11407 11510
intro 11511
mp 11405 11406 11512
intro 11513
intro 11514
mp 11118 3769 3769
intro 11516
intro 11517
mp 11120 3769 11518
intro 11519
dne 11520
mp 11118 11515 11521
intro 11522
intro 11452
intro 11524
mp 11120 3769 11525
intro 11526
dne 11527
mp 7480 11523 11528
intro 11529
mp 11121 3769 3769
intro 11531
intro 11532
mp 11123 3769 11533
intro 11534
dne 11535
mp 11121 11530 11536
intro 11537
mp 11103 3769 3769
intro 11539
intro 11540
mp 11123 3769 11541
intro 11542
dne 11543
mp 11103 11538 11544
intro 11545
mp 11124 11546 3769
mp 11370 3769 11547
intro 11548
gen 11549
mp 11126 3769 11550
intro 11551
dne 11552
mp 11272 3769 11553
intro 11554
gen 11555
mp 11129 11174 11556
intro 11557
dne 11558
intro 11559
= 8 407
imp 11561 89
all 11562
imp 11563 89
spec 210 1 3769
spec 209 608 11565
spec 1248 1 3769
spec 1247 608 11567
mp 8125 11568 3769
mp 11564 11566 11569
mp 11088 11570 3769
mp 7472 11560 11571
mp 7491 3769 11572
intro 11573
= 651 9963
imp 11575 89
all 11576
imp 11577 89
+ 9968 18
= 525 11579
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
imp 11578 11584
imp 11585 89
imp 11586 89
imp 7636 11587
imp 11588 89
imp 11589 89
imp 10143 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
subst 4048 1 608 3769 4090
* 1870 112
s 11600
= 847 11601
imp 11602 89
all 11603
imp 11604 89
* 1 11601
+ 11606 407
= 127 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11605 11612
imp 11613 89
imp 8830 638
imp 11615 89
imp 11616 89
imp 8803 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
+ 407 5
s 11626
+ 11627 1
* 2881 112
s 11629
= 11628 11630
imp 11631 89
all 11632
imp 11633 89
* 1 11630
+ 11635 11626
= 127 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11634 11641
imp 11642 89
imp 11643 89
imp 11625 11644
imp 11645 89
imp 11646 89
imp 11614 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
* 1051 127
s 11653
= 169 11654
imp 11655 89
all 11656
imp 11657 89
* 1 11654
+ 11659 17
= 240 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11658 11665
imp 11666 89
imp 9031 400
imp 9063 559
imp 11669 89
imp 11670 89
imp 4736 11671
imp 11672 89
imp 11673 89
imp 9039 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 9037 11688
imp 11689 89
imp 11668 11690
imp 11691 89
imp 8912 638
imp 11693 89
imp 11694 89
imp 11692 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
* 2702 127
s 11704
= 651 11705
imp 11706 89
all 11707
imp 11708 89
* 1 11705
+ 11710 18
= 240 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11709 11716
imp 11717 89
imp 11718 89
imp 11703 11719
imp 11720 89
imp 11721 89
imp 11667 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
spec 11728 525 3769
* 846 17
s 11730
= 1784 11731
imp 11732 89
all 11733
imp 11734 89
* 1 11731
+ 11736 608
= 112 11737
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 11735 11742
imp 11743 89
= 608 59
imp 11745 89
imp 8289 11746
imp 11747 89
imp 11748 89
imp 8262 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
* 4448 17
s 11758
= 10922 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 10920
= 112 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
imp 11772 89
imp 11757 11773
imp 11774 89
imp 11775 89
imp 11744 11776
imp 11777 89
spec 11650 240 3769
* 846 127
s 11780
= 1784 11781
imp 11782 89
all 11783
imp 11784 89
* 1 11781
+ 11786 608
= 240 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11785 11792
imp 11793 89
* 1870 240
s 11795
= 7 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 5
= 525 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
= 7 11601
imp 11810 89
all 11811
imp 11812 89
+ 11606 5
= 127 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
imp 11809 11821
imp 4827 11822
imp 1471 1613
imp 5394 11824
all 11825
spec 11826 608 3769
spec 11823 525 11827
spec 92 609 3769
mp 4537 11828 11829
mp 11794 11830 3769
mp 11744 3769 11831
mp 11757 3769 3769
mp 11772 11833 3769
intro 11834
mp 11775 11832 11835
intro 11836
mp 11778 11779 11837
intro 11838
mp 11652 11729 11839
intro 11840
subst 11598 608 1 11599 11841
mp 7491 3769 11842
intro 11843
mp 11088 11574 11844
intro 11845
dne 11846
intro 11847
gen 11848
mp 8127 11086 11849
intro 11850
mp 10846 11085 11851
intro 11852
mp 10849 11027 11853
intro 11854
mp 11025 11026 11855
intro 11856
intro 11857
mp 10872 3769 3769
intro 11859
intro 11860
mp 10874 3769 11861
intro 11862
dne 11863
mp 10872 11858 11864
intro 11865
intro 11086
intro 11867
mp 10874 3769 11868
intro 11869
dne 11870
mp 10844 11866 11871
intro 11872
mp 10875 11873 3769
mp 10974 3769 11874
intro 11875
gen 11876
mp 10877 3769 11877
intro 11878
dne 11879
mp 10945 3769 11880
intro 11881
gen 11882
mp 10880 10919 11883
intro 11884
dne 11885
intro 11886
mp 3197 3769 3769
intro 11888
intro 11889
mp 3199 3769 11890
intro 11891
dne 11892
mp 3197 11887 11893
intro 11894
mp 1766 3769 3769
intro 11896
intro 11897
mp 3199 3769 11898
intro 11899
dne 11900
mp 1766 11895 11901
intro 11902
mp 3200 3769 3769
intro 11904
intro 11905
mp 3202 3769 11906
intro 11907
dne 11908
mp 3200 11903 11909
intro 11910
mp 371 3769 3769
intro 11912
intro 11913
mp 3202 3769 11914
intro 11915
dne 11916
mp 371 11911 11917
intro 11918
mp 3203 11919 3769
mp 10855 3769 11920
intro 11921
gen 11922
mp 3205 3769 11923
intro 11924
dne 11925
mp 10829 3769 11926
intro 11927
gen 11928
mp 3208 3769 11929
intro 11930
dne 11931
intro 11932
intro 11933
gen 11934
gen 11935
gen 11936
gen 11937
gen 11938
mp 3323 10804 11939
intro 11940
imp 3532 89
all 11942
imp 11943 89
imp 3069 11944
all 11945
imp 2228 89
all 11947
imp 11948 89
ind 3069
spec 11947 51 3769
spec 2401 1 3769
mp 2401 11951 11952
intro 11953
mp 11949 11950 11954
imp 9495 89
all 11956
imp 11957 89
* 1 17
spec 11956 11959 3769
s 5492
+ 11961 1
= 11962 3285
imp 11963 89
all 11964
imp 11965 89
+ 3290 5492
= 17 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11966 11972
imp 11973 89
imp 11974 89
imp 9472 11975
imp 11976 89
imp 11977 89
imp 424 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 3546 11986
imp 1551 3669
all 11988
all 11989
imp 11990 1627
imp 11991 89
imp 11992 89
imp 424 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
imp 1642 3669
all 12002
all 12003
* 112 608
s 12005
+ 12006 1
= 12007 375
imp 12008 89
all 12009
imp 12010 89
+ 380 12005
= 17 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12011 12017
imp 12018 89
imp 12019 89
imp 12004 12020
imp 12021 89
imp 12022 89
imp 424 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12001 12031
all 12032
spec 3065 17 3769
spec 12033 5 12034
spec 11987 1 12035
mp 3032 12036 3769
mp 3062 11960 12037
intro 12038
mp 11958 3769 12039
intro 12040
gen 12041
mp 3068 3769 12042
intro 12043
dne 12044
intro 12045
gen 12046
mp 11946 11955 12047
gen 12048
mp 3071 11941 12049
intro 12050
* 127 525
s 12052
+ 12053 1
= 12054 3285
imp 12055 89
all 12056
imp 12057 89
+ 3290 12052
= 17 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12058 12064
imp 12065 89
imp 12066 89
imp 9472 12067
imp 12068 89
imp 12069 89
imp 424 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
* 240 608
s 12079
+ 12080 1
= 12081 3350
imp 12082 89
all 12083
imp 12084 89
+ 3355 12079
= 17 12086
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12085 12091
imp 12092 89
imp 12093 89
imp 9554 12094
imp 12095 89
imp 12096 89
imp 424 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 4416 10869
all 12106
all 12107
imp 12108 89
imp 12093 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 5344 10881
all 12117
all 12118
imp 12119 89
imp 9650 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
* 17 127
spec 1580 261 10917
spec 12128 12129 12130
* 525 407
s 12132
+ 12133 1
= 12134 5365
imp 12135 89
all 12136
imp 12137 89
+ 5370 12132
= 17 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12138 12144
imp 12145 89
imp 12146 89
imp 9638 12147
imp 12148 89
imp 12149 89
imp 424 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 5394 975
all 12159
all 12160
* 608 584
s 12162
+ 12163 1
= 12164 4450
imp 12165 89
all 12166
imp 12167 89
+ 4455 12162
= 17 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 12168 12174
imp 12175 89
imp 12176 89
imp 12161 12177
imp 12178 89
imp 12179 89
imp 424 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
= 112 417
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 416 12193
imp 12194 89
= 240 3248
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 3247 12200
imp 12201 89
imp 9841 12202
imp 5344 12203
all 12204
all 12205
= 112 12139
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12138 12211
imp 12212 89
imp 12213 89
imp 12206 12214
imp 12215 89
imp 12216 89
imp 12195 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
spec 12186 5 3769
spec 12220 1 3769
= 412 11029
imp 12225 89
all 12226
imp 12227 89
+ 11034 51
= 127 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12228 12234
imp 12235 89
= 356 526
imp 12237 89
all 12238
imp 12239 89
imp 11046 11078
spec 12107 0 3769
spec 12241 51 12242
spec 1216 240 3769
mp 12240 12243 12244
mp 12236 12245 3769
mp 424 3769 12246
= 5 608
imp 12248 89
* 433 240
s 12250
= 3656 12251
imp 12252 89
all 12253
imp 12254 89
* 1 12251
+ 12256 3654
= 525 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12255 12262
imp 12263 89
+ 433 1
= 12265 846
imp 12266 89
all 12267
imp 12268 89
= 11453 1870
imp 12270 89
all 12271
imp 12272 89
= 7 11105
imp 12274 89
all 12275
imp 12276 89
+ 11110 5
= 608 12278
imp 12279 89
all 12280
imp 12281 89
imp 12282 89
imp 12277 12283
imp 12284 89
= 7 654
imp 12286 89
all 12287
imp 12288 89
+ 659 5
= 240 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12289 12295
imp 12296 89
imp 12285 12297
imp 12273 12298
* 1 407
imp 1566 10868
imp 5394 12301
all 12302
spec 12303 6 3769
spec 12299 12300 12304
= 11453 6
imp 12306 89
all 12307
imp 12308 89
imp 10014 12309
spec 175 6 3769
spec 12310 608 12311
mp 521 12312 3769
mp 12269 12305 12313
= 372 584
imp 12315 89
all 12316
imp 12317 89
= 7 11090
imp 12319 89
all 12320
imp 12321 89
+ 11095 5
= 608 12323
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 12322 12328
imp 12329 89
= 3243 11105
imp 12331 89
all 12332
imp 12333 89
+ 11110 3241
= 608 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12334 12340
imp 12341 89
imp 12330 12342
imp 12318 12343
* 433 608
s 12345
= 962 12346
imp 12347 89
all 12348
imp 12349 89
* 1 12346
+ 12351 960
= 407 12352
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
imp 12350 12357
imp 12358 89
imp 1566 12359
imp 959 12360
all 12361
spec 12362 5 3769
spec 12344 1 12363
mp 521 12364 3769
all 12303
imp 2877 1599
all 12367
all 12368
= 372 1870
imp 12370 89
all 12371
imp 12372 89
imp 348 12330
imp 12373 12374
imp 12369 12375
* 168 584
s 12377
= 7 12378
imp 12379 89
all 12380
imp 12381 89
* 1 12378
+ 12383 5
= 955 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12382 12389
imp 12390 89
imp 12391 1566
imp 2698 12392
all 12393
all 12394
imp 10868 1566
imp 5394 12396
imp 12395 12397
all 12398
* 168 955
s 12400
= 7 12401
imp 12402 89
all 12403
imp 12404 89
* 1 12401
+ 12406 5
= 393 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12405 12412
imp 12413 89
imp 12414 1598
imp 1456 12415
all 12416
all 12417
imp 1471 1598
imp 1606 12419
imp 12418 12420
all 12421
all 12422
* 168 393
s 12424
= 7 12425
imp 12426 89
all 12427
imp 12428 89
* 1 12425
+ 12430 5
= 902 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12429 12436
imp 12437 89
= 955 1464
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 1462 12443
imp 12444 89
imp 12438 12445
imp 1456 12446
all 12447
all 12448
= 407 1512
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 1510 12454
imp 12455 89
imp 12456 12391
imp 1606 12457
imp 12449 12458
all 12459
all 12460
all 12461
* 168 902
s 12463
= 7 12464
imp 12465 89
all 12466
imp 12467 89
* 1 12464
+ 12469 5
= 483 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12468 12475
imp 12476 89
imp 12477 1471
imp 1456 12478
all 12479
all 12480
imp 1613 12414
imp 1606 12482
imp 12481 12483
all 12484
all 12485
all 12486
all 12487
= 409 1591
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 1589 12493
imp 12494 89
imp 12495 1471
imp 1456 12496
all 12497
all 12498
= 902 1464
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 1462 12504
imp 12505 89
imp 1613 12506
imp 1606 12507
imp 12499 12508
all 12509
all 12510
all 12511
all 12512
all 12513
spec 1622 240 3769
spec 12514 127 12515
spec 12488 112 12516
spec 12462 17 12517
spec 12423 609 12518
spec 12399 5 12519
spec 12376 1 12520
mp 12366 12521 3769
mp 4416 12522 3769
mp 307 12523 3769
mp 10868 12365 12524
mp 12264 12314 12525
intro 12526
imp 5768 89
imp 12528 10014
imp 121 12529
spec 210 5 3769
spec 12530 608 12531
= 372 6
imp 12533 89
all 12534
imp 12535 89
imp 12536 121
spec 1248 5 3769
spec 12537 608 12538
mp 4416 12539 3769
mp 7258 12532 12540
mp 12249 12541 3769
mp 521 12527 12542
mp 3668 3769 12543
intro 12544
* 17 955
s 12546
+ 12547 1
s 6
* 12549 127
s 12550
= 12548 12551
imp 12552 89
all 12553
imp 12554 89
* 1 12551
+ 12556 12546
= 240 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12555 12562
imp 12563 89
= 1 17
refl 5
law 12566
subst 12565 5 608 3769 12567
* 2881 127
s 12569
= 3243 12570
imp 12571 89
all 12572
imp 12573 89
* 1 12570
+ 12575 3241
= 240 12576
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
imp 12574 12581
imp 12582 89
* 846 112
s 12584
= 7 12585
imp 12586 89
all 12587
imp 12588 89
* 1 12585
+ 12590 5
= 127 12591
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 12589 12596
imp 12597 89
= 1784 12585
imp 12599 89
all 12600
imp 12601 89
+ 12590 608
= 127 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12602 12608
imp 12609 89
* 1870 127
s 12611
= 847 12612
imp 12613 89
all 12614
imp 12615 89
* 1 12612
+ 12617 407
= 240 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12616 12623
imp 12624 89
= 7 12612
imp 12626 89
all 12627
imp 12628 89
+ 12617 5
= 240 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12629 12635
imp 12636 89
imp 12637 8843
imp 12625 12638
* 1051 240
s 12640
= 169 12641
imp 12642 89
all 12643
imp 12644 89
* 1 12641
+ 12646 17
= 525 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12645 12652
imp 12653 89
= 7 12641
imp 12655 89
all 12656
imp 12657 89
+ 12646 5
= 525 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12658 12664
imp 12665 89
imp 12666 104
imp 12654 12667
all 12668
imp 12330 104
imp 11103 12670
all 12671
all 12672
= 407 329
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 327 12678
imp 12679 89
= 407 341
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 340 12685
imp 12686 89
imp 12687 104
imp 12680 12688
all 12689
all 12690
all 12691
spec 354 112 3769
spec 12692 17 12693
spec 12673 608 12694
spec 12669 525 12695
spec 12639 1 12696
* 846 240
s 12698
= 1784 12699
imp 12700 89
all 12701
imp 12702 89
* 1 12699
+ 12704 608
= 525 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
* 1870 525
s 12713
= 7 12714
imp 12715 89
all 12716
imp 12717 89
* 1 12714
+ 12719 5
= 608 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12718 12725
imp 12726 89
imp 12727 12637
imp 4827 12728
spec 12303 608 3769
spec 12729 525 12730
mp 4537 12731 11829
mp 12712 12732 3769
mp 12610 12697 12733
= 169 1385
imp 12735 89
all 12736
imp 12737 89
* 1 1385
+ 12739 17
= 240 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12738 12745
imp 12746 89
subst 12747 5 608 3769 3769
mp 12598 12734 12748
subst 12583 525 1 12749 3769
subst 12564 608 5 12568 12750
mp 3668 3769 12751
intro 12752
mp 12249 12545 12753
intro 12754
dne 12755
intro 12756
intro 12757
gen 12758
gen 12759
mp 9554 3769 12760
mp 12093 12761 3769
intro 12762
mp 12096 12247 12763
intro 12764
mp 12099 12224 12765
intro 12766
mp 12222 12223 12767
intro 12768
intro 12769
mp 12108 3769 3769
intro 12771
intro 12772
mp 12110 3769 12773
intro 12774
dne 12775
mp 12108 12770 12776
intro 12777
mp 12093 3769 3769
intro 12779
intro 12780
mp 12110 3769 12781
intro 12782
dne 12783
mp 12093 12778 12784
intro 12785
mp 12111 12786 3769
mp 12188 3769 12787
intro 12788
gen 12789
mp 12113 3769 12790
intro 12791
dne 12792
mp 12158 3769 12793
intro 12794
gen 12795
mp 12116 12131 12796
intro 12797
dne 12798
intro 12799
mp 1547 3769 3769
intro 12801
intro 12802
mp 3022 3769 12803
intro 12804
dne 12805
mp 1547 12800 12806
intro 12807
mp 3021 3769 3769
intro 12809
intro 12810
mp 3022 3769 12811
intro 12812
dne 12813
mp 3021 12808 12814
intro 12815
mp 3023 3769 3769
intro 12817
intro 12818
mp 3025 3769 12819
intro 12820
dne 12821
mp 3023 12816 12822
intro 12823
mp 3025 3769 10251
intro 12825
dne 12826
mp 424 12824 12827
intro 12828
mp 3026 12829 3769
mp 12105 3769 12830
intro 12831
gen 12832
mp 3028 3769 12833
intro 12834
dne 12835
mp 12078 3769 12836
intro 12837
gen 12838
mp 3031 3769 12839
intro 12840
dne 12841
intro 12842
gen 12843
gen 12844
gen 12845
mp 3066 12051 12846
intro 12847
= 11453 17
imp 12849 89
all 12850
imp 12851 89
imp 12852 191
= 25 261
imp 12854 89
all 12855
imp 12856 89
= 1861 526
imp 5745 89
imp 2880 12859
imp 12860 89
imp 12861 89
imp 424 12862
imp 12863 89
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
imp 12870 1950
imp 12871 89
imp 12872 89
imp 12858 12873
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
imp 12857 12887
imp 12888 89
imp 12853 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
all 12894
imp 3001 12895
all 12896
imp 1221 191
= 25 0
imp 12899 89
all 12900
imp 12901 89
= 1861 0
imp 3946 1950
imp 12904 89
imp 12905 89
imp 12903 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12902 12920
imp 12921 89
imp 12898 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
all 12927
ind 3001
imp 1225 2538
imp 216 89
all 12931
imp 12932 89
= 2540 0
imp 3946 2598
imp 12935 89
imp 12936 89
imp 12934 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12933 12951
imp 12952 89
imp 12930 12953
imp 12954 89
spec 12925 0 3769
imp 1225 12955
spec 2621 0 3769
spec 12957 1 12958
= 0 1
imp 12960 89
imp 12961 1225
imp 97 12962
spec 210 0 3769
spec 12963 1 12964
spec 97 1 3769
mp 97 12965 12966
refl 0
law 12968
subst 191 0 1 3769 12969
mp 191 3769 12970
intro 12971
mp 12961 12967 12972
mp 1225 12959 12973
mp 12955 12956 12974
intro 12975
mp 12927 3769 12976
intro 12977
imp 1225 2113
imp 3946 2840
imp 12980 89
imp 12981 89
imp 12934 12982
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
imp 12933 12996
imp 12997 89
imp 12979 12998
imp 12999 89
spec 12925 51 3769
subst 4048 1 0 3769 4090
spec 2197 0 3769
subst 13000 0 1 13002 13003
mp 13000 13001 13004
intro 13005
mp 12927 3769 13006
intro 13007
mp 192 12978 13008
intro 13009
dne 13010
gen 13011
mp 12928 12929 13012
spec 198 1 3769
mp 192 13014 3769
= 2933 112
imp 13016 89
all 13017
imp 13018 89
imp 13019 191
= 113 238
imp 13021 89
all 13022
imp 13023 89
= 1986 609
imp 2967 2073
imp 13026 89
imp 13027 89
imp 13025 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13024 13042
imp 13043 89
imp 13020 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 3597 191
= 25 127
imp 13051 89
all 13052
imp 13053 89
= 1861 608
imp 2021 1950
imp 13056 89
imp 13057 89
imp 13055 13058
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
imp 13054 13072
imp 13073 89
imp 13050 13074
imp 13075 89
imp 13076 89
all 13077
= 453 17
imp 13079 89
all 13080
imp 13081 89
imp 13082 191
= 25 240
imp 13084 89
all 13085
imp 13086 89
= 1861 407
imp 2265 1950
imp 13089 89
imp 13090 89
imp 13088 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13087 13105
imp 13106 89
imp 13083 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
spec 13112 1 3769
= 2755 127
imp 13114 89
all 13115
imp 13116 89
imp 13117 191
= 128 241
imp 13119 89
all 13120
imp 13121 89
= 2634 846
imp 2659 1947
imp 13124 89
imp 13125 89
imp 2796 13126
imp 13127 89
imp 13128 89
imp 13123 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13122 13143
imp 13144 89
imp 13118 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
= 453 261
imp 13151 89
all 13152
imp 13153 89
imp 13154 191
= 372 240
imp 13156 89
all 13157
imp 13158 89
= 2872 407
imp 2265 2911
imp 13161 89
imp 13162 89
imp 13160 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13159 13177
imp 13178 89
imp 13155 13179
imp 13180 89
imp 13181 89
all 13182
spec 10489 6 3769
+ 3348 1
= 13185 240
imp 13186 89
all 13187
imp 13188 89
imp 13189 191
= 402 526
imp 13191 89
all 13192
imp 13193 89
= 408 1870
= 169 867
imp 13196 89
all 13197
imp 13198 89
imp 13199 449
all 13200
all 13201
* 6416 5
s 13203
= 453 13204
imp 13205 89
all 13206
imp 13207 89
* 1 13204
+ 13209 240
= 17 13210
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 13208 13215
imp 13216 89
imp 13217 89
imp 13202 13218
imp 13219 89
imp 13220 89
imp 424 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 7230
imp 13230 89
imp 13231 89
imp 13195 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13194 13246
imp 13247 89
imp 13190 13248
imp 13249 89
imp 13250 89
all 13251
imp 13252 89
imp 13117 216
imp 2659 2803
imp 13255 89
imp 13256 89
imp 2796 13257
imp 13258 89
imp 13259 89
imp 13123 13260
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
imp 13271 89
all 13272
imp 13273 89
imp 13122 13274
imp 13275 89
imp 13254 13276
imp 13277 89
spec 13251 8 3769
= 13185 5
imp 13280 89
all 13281
imp 13282 89
= 18 0
imp 13283 13284
= 8 526
imp 13286 89
all 13287
imp 13288 89
= 2540 1870
* 59 10830
= 13291 17
imp 13292 89
imp 553 13293
imp 13294 89
imp 13295 89
imp 2589 13296
imp 13297 89
imp 13298 89
imp 13229 13299
imp 13300 89
imp 13301 89
imp 13290 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13289 13316
imp 13317 89
imp 13285 13318
imp 13319 89
subst 8628 112 168 3769 8726
imp 10426 400
imp 2265 2048
imp 13323 89
imp 13324 89
imp 10432 13325
imp 13326 89
imp 13327 89
all 13328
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
imp 10431 13339
imp 13340 89
imp 13322 13341
imp 13342 89
imp 3602 7223
imp 2659 10539
imp 13345 89
imp 13346 89
imp 3632 13347
imp 13348 89
imp 13349 89
imp 3608 13350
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
imp 13361 89
all 13362
imp 13363 89
imp 3607 13364
imp 13365 89
imp 13344 13366
imp 13367 89
= 3598 238
imp 13369 89
all 13370
imp 13371 89
imp 13372 191
= 239 525
imp 13374 89
all 13375
imp 13376 89
= 2693 584
imp 3632 2732
imp 13379 89
imp 13380 89
imp 13378 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13377 13395
imp 13396 89
imp 13373 13397
imp 13398 89
= 13185 238
imp 13400 89
all 13401
imp 13402 89
imp 13403 12899
= 239 526
imp 13405 89
all 13406
imp 13407 89
= 2693 1870
+ 525 127
* 59 13410
= 13411 17
imp 13412 89
imp 553 13413
imp 13414 89
imp 13415 89
imp 2729 13416
imp 13417 89
imp 13418 89
imp 13229 13419
imp 13420 89
imp 13421 89
imp 13409 13422
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13408 13436
imp 13437 89
imp 13404 13438
imp 13439 89
imp 13399 13440
imp 13368 13441
= 1784 241
imp 13443 89
all 13444
imp 13445 89
imp 13446 191
= 453 608
imp 13448 89
all 13449
imp 13450 89
+ 846 112
= 13452 955
= 239 2771
imp 13454 89
all 13455
imp 13456 89
+ 2776 127
= 17 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13457 13463
imp 13464 89
imp 13465 89
imp 2768 13466
imp 13467 89
imp 13468 89
imp 424 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 1947
imp 13478 89
imp 13479 89
imp 1830 13480
imp 13481 89
imp 13482 89
imp 13453 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13451 13497
imp 13498 89
imp 13447 13499
imp 13500 89
+ 4283 1
= 13502 241
imp 13503 89
all 13504
imp 13505 89
imp 13506 216
= 453 609
imp 13508 89
all 13509
imp 13510 89
= 13452 1051
= 169 2421
imp 13513 89
all 13514
imp 13515 89
imp 13516 449
all 13517
all 13518
* 3368 5
s 13520
= 453 13521
imp 13522 89
all 13523
imp 13524 89
* 1 13521
+ 13526 240
= 17 13527
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
imp 13525 13532
imp 13533 89
imp 13534 89
imp 13519 13535
imp 13536 89
imp 13537 89
imp 424 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13477 2803
imp 13547 89
imp 13548 89
imp 13546 13549
imp 13550 89
imp 13551 89
imp 13512 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 13511 13566
imp 13567 89
imp 13507 13568
imp 13569 89
imp 13501 13570
imp 3240 13571
all 13572
= 847 112
imp 13574 89
all 13575
imp 13576 89
imp 13577 400
= 113 407
imp 13579 89
all 13580
imp 13581 89
= 1986 393
imp 894 2048
imp 13584 89
imp 13585 89
imp 13583 13586
imp 13587 89
imp 13588 89
all 13589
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
imp 13582 13600
imp 13601 89
imp 13578 13602
imp 13603 89
= 847 261
imp 13605 89
all 13606
imp 13607 89
imp 13608 191
= 2872 393
imp 894 2911
imp 13611 89
imp 13612 89
imp 13610 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 10006 13627
imp 13628 89
imp 13609 13629
imp 13630 89
+ 4448 1
= 13632 261
imp 13633 89
all 13634
imp 13635 89
imp 13636 216
= 2872 394
= 453 4554
imp 13639 89
all 13640
imp 13641 89
+ 4559 240
= 17 13643
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13642 13648
imp 13649 89
imp 13650 89
imp 4551 13651
imp 13652 89
imp 13653 89
imp 424 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 2970
imp 13663 89
imp 13664 89
imp 13638 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 9948 13679
imp 13680 89
imp 13637 13681
imp 13682 89
imp 13631 13683
imp 13604 13684
all 13685
all 13686
spec 2996 127 3769
spec 13687 17 13688
spec 13573 5 13689
spec 13442 1 13690
mp 13343 13691 3769
mp 13181 13692 3769
subst 13320 168 112 13321 13693
mp 13278 13279 13694
intro 13695
mp 13253 3769 13696
intro 13697
gen 13698
mp 13183 13184 13699
intro 13700
dne 13701
mp 13150 3769 13702
intro 13703
gen 13704
mp 13078 13113 13705
intro 13706
dne 13707
mp 13049 3769 13708
intro 13709
gen 13710
mp 196 13015 13711
intro 13712
dne 13713
mp 12894 3769 13714
intro 13715
= 12265 5
imp 13717 89
all 13718
imp 13719 89
imp 13720 2113
= 8 168
imp 13722 89
all 13723
imp 13724 89
= 2540 241
imp 5394 449
all 13727
all 13728
= 453 4450
imp 13730 89
all 13731
imp 13732 89
+ 4455 240
= 17 13734
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 13733 13739
imp 13740 89
imp 13741 89
imp 13729 13742
imp 13743 89
imp 13744 89
imp 424 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 2840
imp 13754 89
imp 13755 89
imp 13726 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13725 13770
imp 13771 89
imp 13721 13772
imp 13773 89
spec 12892 51 3769
= 11453 5
imp 13776 89
all 13777
imp 13778 89
imp 13779 2113
= 8 261
imp 13781 89
all 13782
imp 13783 89
= 2540 526
imp 12870 2840
imp 13786 89
imp 13787 89
imp 13785 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13784 13802
imp 13803 89
imp 13780 13804
imp 13805 89
spec 2197 6 3769
subst 13806 0 1 13002 13807
mp 13774 13775 13808
intro 13809
mp 12894 3769 13810
intro 13811
mp 192 13716 13812
intro 13813
dne 13814
gen 13815
intro 13816
gen 13817
mp 12897 13013 13818
mp 3002 12848 13819
intro 13820
imp 1980 89
imp 7981 89
= 17 112
imp 13824 89
imp 5571 89
imp 13826 10020
imp 1504 13827
spec 210 17 3769
spec 13828 112 13829
= 453 5
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
= 8 240
imp 13836 89
all 13837
imp 13838 89
imp 13835 13839
spec 1192 112 3769
spec 13840 17 13841
mp 13822 13842 3769
mp 1985 13830 13843
subst 8729 17 112 3769 9361
mp 7981 3769 13845
intro 13846
mp 13825 13844 13847
imp 2759 13284
imp 2729 13296
imp 13850 89
imp 13851 89
imp 2796 13852
imp 13853 89
imp 13854 89
imp 2761 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 245 13869
imp 13870 89
imp 13849 13871
imp 13872 89
imp 2687 400
imp 2729 559
imp 13875 89
imp 13876 89
imp 2265 13877
imp 13878 89
imp 13879 89
imp 2694 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 2692 13894
imp 13895 89
imp 13874 13896
imp 13897 89
imp 2628 7223
imp 2265 13347
imp 13900 89
imp 13901 89
imp 2635 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 2633 13916
imp 13917 89
imp 13899 13918
imp 13919 89
+ 238 5
= 13921 240
= 3598 240
imp 13923 89
all 13924
imp 13925 89
imp 13926 8996
= 402 525
imp 13928 89
all 13929
imp 13930 89
= 408 584
imp 517 9003
imp 13933 89
imp 13934 89
imp 3632 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13931 13952
imp 13953 89
imp 13927 13954
imp 13955 89
= 3598 241
imp 13957 89
all 13958
imp 13959 89
imp 13960 191
= 453 525
imp 13962 89
all 13963
imp 13964 89
= 13452 584
imp 3632 13480
imp 13967 89
imp 13968 89
imp 13966 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13965 13983
imp 13984 89
imp 13961 13985
imp 13986 89
= 13185 241
imp 13988 89
all 13989
imp 13990 89
= 113 0
imp 13991 13992
= 453 526
imp 13994 89
all 13995
imp 13996 89
= 13452 1870
+ 608 127
* 59 13999
= 14000 17
imp 14001 89
imp 553 14002
imp 14003 89
imp 14004 89
imp 13477 14005
imp 14006 89
imp 14007 89
imp 13229 14008
imp 14009 89
imp 14010 89
imp 13998 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 13997 14025
imp 14026 89
imp 13993 14027
imp 14028 89
imp 13987 14029
imp 13956 14030
imp 13922 14031
+ 241 17
= 14033 525
imp 1788 400
imp 1830 933
imp 14036 89
imp 14037 89
imp 1795 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 1794 14052
imp 14053 89
imp 14035 14054
imp 14055 89
= 1784 526
imp 14057 89
all 14058
imp 14059 89
imp 14060 191
= 3598 608
imp 14062 89
all 14063
imp 14064 89
+ 1870 112
= 14066 955
= 239 13204
imp 14068 89
all 14069
imp 14070 89
+ 13209 127
= 17 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 14071 14077
imp 14078 89
imp 14079 89
imp 13202 14080
imp 14081 89
imp 14082 89
imp 424 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14088 89
all 14089
imp 14090 89
imp 14091 1947
imp 14092 89
imp 14093 89
imp 1830 14094
imp 14095 89
imp 14096 89
imp 14067 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 14065 14111
imp 14112 89
imp 14061 14113
imp 14114 89
= 13502 526
imp 14116 89
all 14117
imp 14118 89
imp 14119 216
= 3598 609
imp 14121 89
all 14122
imp 14123 89
= 14066 1051
imp 14091 2803
imp 14126 89
imp 14127 89
imp 13546 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14124 14145
imp 14146 89
imp 14120 14147
imp 14148 89
imp 14115 14149
imp 14056 14150
imp 14034 14151
all 14152
+ 526 17
= 14154 608
= 847 608
imp 14156 89
all 14157
imp 14158 89
imp 14159 400
= 5529 407
imp 14161 89
all 14162
imp 14163 89
= 7515 393
imp 894 7543
imp 14166 89
imp 14167 89
imp 14165 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14164 14182
imp 14183 89
imp 14160 14184
imp 14185 89
= 847 609
imp 14187 89
all 14188
imp 14189 89
imp 14190 191
= 1784 407
imp 14192 89
all 14193
imp 14194 89
+ 1051 112
= 14196 393
= 239 13521
imp 14198 89
all 14199
imp 14200 89
+ 13526 127
= 17 14202
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 14201 14207
imp 14208 89
imp 14209 89
imp 13519 14210
imp 14211 89
imp 14212 89
imp 424 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 1947
imp 14222 89
imp 14223 89
imp 894 14224
imp 14225 89
imp 14226 89
imp 14197 14227
imp 14228 89
imp 14229 89
all 14230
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
imp 14195 14241
imp 14242 89
imp 14191 14243
imp 14244 89
= 13632 609
imp 14246 89
all 14247
imp 14248 89
imp 14249 216
= 1784 846
imp 14251 89
all 14252
imp 14253 89
= 14196 394
imp 14221 2803
imp 14256 89
imp 14257 89
imp 13662 14258
imp 14259 89
imp 14260 89
imp 14255 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14254 14275
imp 14276 89
imp 14250 14277
imp 14278 89
imp 14245 14279
imp 14186 14280
imp 14155 14281
all 14282
all 14283
= 2623 407
= 2403 127
imp 14286 89
all 14287
imp 14288 89
imp 14289 400
= 128 584
imp 14291 89
all 14292
imp 14293 89
= 2634 902
imp 2448 2662
imp 14296 89
imp 14297 89
imp 14295 14298
imp 14299 89
imp 14300 89
all 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14294 14312
imp 14313 89
imp 14290 14314
imp 14315 89
= 2403 238
imp 14317 89
all 14318
imp 14319 89
imp 14320 191
= 239 584
imp 14322 89
all 14323
imp 14324 89
= 2693 902
imp 2448 2732
imp 14327 89
imp 14328 89
imp 14326 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14325 14343
imp 14344 89
imp 14321 14345
imp 14346 89
= 3795 238
imp 14348 89
all 14349
imp 14350 89
imp 14351 216
= 239 1870
imp 14353 89
all 14354
imp 14355 89
= 2693 903
imp 3840 2806
imp 14358 89
imp 14359 89
imp 14357 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
all 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14356 14374
imp 14375 89
imp 14352 14376
imp 14377 89
imp 14347 14378
imp 14316 14379
imp 14285 14380
all 14381
all 14382
all 14383
spec 2834 127 3769
spec 14384 112 14385
spec 14284 1 14386
spec 14153 17 14387
spec 14032 5 14388
mp 2868 14389 3769
mp 13920 14390 3769
mp 13898 14391 3769
mp 13873 3769 14392
intro 14393
gen 14394
mp 2870 13848 14395
intro 14396
dne 14397
mp 2991 3769 14398
intro 14399
imp 2759 191
imp 2796 2732
imp 14402 89
imp 14403 89
imp 2761 14404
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
imp 14415 89
all 14416
imp 14417 89
imp 245 14418
imp 14419 89
imp 14401 14420
imp 14421 89
= 1 18
= 13 51
= 372 112
imp 14425 89
all 14426
imp 14427 89
imp 14428 2113
= 113 112
imp 14430 89
all 14431
imp 14432 89
= 1986 525
imp 2045 2173
imp 14435 89
imp 14436 89
imp 1897 14437
imp 14438 89
imp 14439 89
imp 14434 14440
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
imp 14451 89
all 14452
imp 14453 89
imp 14433 14454
imp 14455 89
imp 14429 14456
imp 14457 89
imp 14428 400
imp 1897 2048
imp 14460 89
imp 14461 89
imp 14434 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14433 14476
imp 14477 89
imp 14459 14478
imp 14479 89
= 239 127
imp 14481 89
all 14482
imp 14483 89
imp 14484 7223
= 128 127
imp 14486 89
all 14487
imp 14488 89
= 2634 608
imp 2021 13347
imp 14491 89
imp 14492 89
imp 14490 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14489 14507
imp 14508 89
imp 14485 14509
imp 14510 89
imp 14484 191
imp 2021 13126
imp 14513 89
imp 14514 89
imp 14490 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 14489 14529
imp 14530 89
imp 14512 14531
imp 14532 89
imp 14533 5768
imp 14511 14534
= 453 240
imp 14536 89
all 14537
imp 14538 89
imp 14539 400
= 402 240
imp 14541 89
all 14542
imp 14543 89
= 408 407
imp 2265 562
imp 14546 89
imp 14547 89
imp 14545 14548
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
imp 14544 14562
imp 14563 89
imp 14540 14564
imp 14565 89
imp 14539 191
imp 2265 7230
imp 14568 89
imp 14569 89
imp 14545 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14544 14584
imp 14585 89
imp 14567 14586
imp 14587 89
imp 14588 104
imp 14566 14589
all 14590
= 3598 112
imp 14592 89
all 14593
imp 14594 89
imp 14595 400
= 113 525
imp 14597 89
all 14598
imp 14599 89
= 1986 584
imp 3632 2048
imp 14602 89
imp 14603 89
imp 14601 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14600 14618
imp 14619 89
imp 14596 14620
imp 14621 89
imp 14595 191
imp 3632 2073
imp 14624 89
imp 14625 89
imp 14601 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14600 14640
imp 14641 89
imp 14623 14642
imp 14643 89
imp 14644 104
imp 14622 14645
all 14646
all 14647
spec 2099 17 3769
spec 14648 17 14649
spec 14591 5 14650
spec 14535 51 14651
= 7 127
imp 14653 89
all 14654
imp 14655 89
imp 14656 7223
= 2634 127
imp 2143 13347
imp 14659 89
imp 14660 89
imp 14658 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 1504 14675
imp 14676 89
imp 14657 14677
imp 14678 89
subst 14679 112 17 3769 3769
mp 14480 14652 14680
spec 2861 17 3769
mp 14458 14681 14682
subst 12565 5 51 14683 12567
= 356 51
imp 2753 191
imp 2687 14686
imp 10486 191
imp 10459 14688
all 14689
spec 1975 112 3769
spec 14690 168 14691
spec 14687 1 14692
= 7 238
imp 14694 89
all 14695
imp 14696 89
subst 8628 112 17 3769 8726
spec 92 168 3769
subst 14697 17 112 14698 14699
mp 2866 14693 14700
mp 2932 14701 3769
subst 4048 1 0 14702 4090
add0 51
law 14704
subst 14685 0 1 14703 14705
subst 14424 51 5 14684 14706
subst 14423 8 51 14707 6009
imp 14697 2113
= 2693 127
imp 2729 2173
imp 14711 89
imp 14712 89
imp 2143 14713
imp 14714 89
imp 14715 89
imp 14710 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 10020 14730
imp 14731 89
imp 14709 14732
imp 14733 89
= 261 193
refl 168
law 14736
subst 14735 17 112 14698 14737
spec 2861 168 3769
subst 14734 168 261 14738 14739
subst 14422 51 8 14708 14740
mp 2991 3769 14741
intro 14742
mp 13823 14400 14743
intro 14744
dne 14745
mp 2991 3769 14746
intro 14747
= 13 0
imp 2628 191
imp 2265 13126
imp 14751 89
imp 14752 89
imp 2635 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 2633 14767
imp 14768 89
imp 14750 14769
imp 14770 89
imp 14771 191
imp 2628 14772
spec 14690 17 14691
spec 14773 5 14774
mp 1980 14775 3769
mp 2069 14776 3769
subst 12565 5 0 14777 12567
= 2 0
= 113 261
imp 14780 89
all 14781
imp 14782 89
imp 1504 13834
imp 2628 14784
= 3598 5
imp 14786 89
all 14787
imp 14788 89
imp 108 14789
imp 10459 14790
all 14791
spec 125 261 3769
spec 14792 17 14793
spec 14785 168 14794
mp 1980 14795 3769
spec 102 17 3769
mp 14783 14796 14797
mp 2866 14693 14798
mp 2932 14799 3769
subst 4048 1 0 14800 4090
add0 0
law 14802
subst 14779 0 1 14801 14803
subst 14749 0 5 14778 14804
subst 14423 8 0 14805 6009
= 2755 5
imp 14807 89
all 14808
imp 14809 89
imp 14810 2538
= 8 241
imp 14812 89
all 14813
imp 14814 89
= 2540 846
imp 2796 2598
imp 14817 89
imp 14818 89
imp 14816 14819
imp 14820 89
imp 14821 89
all 14822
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
imp 14815 14833
imp 14834 89
imp 14811 14835
imp 14836 89
imp 14810 14837
spec 2621 261 3769
spec 14838 168 14839
= 2755 6
imp 14841 89
all 14842
imp 14843 89
imp 13834 14844
spec 175 261 3769
spec 14845 17 14846
mp 1980 14847 3769
mp 2937 14840 14848
subst 14422 0 8 14806 14849
mp 2991 3769 14850
intro 14851
mp 13822 14748 14852
intro 14853
dne 14854
intro 14855
intro 14856
gen 14857
gen 14858
gen 14859
gen 14860
mp 2997 13821 14861
intro 14862
spec 1678 1 3769
= 169 17
imp 14865 89
all 14866
imp 14867 89
imp 14868 2113
= 25 17
imp 14870 89
all 14871
imp 14872 89
= 1861 240
imp 1924 2173
imp 14875 89
imp 14876 89
imp 2565 14877
imp 14878 89
imp 14879 89
imp 14874 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14873 14894
imp 14895 89
imp 14869 14896
imp 14897 89
* 52 51
= 14899 1
+ 5 0
= 14901 5
+ 17 0
= 14903 17
= 2168 5
imp 14905 14458
imp 1691 14906
imp 1778 14907
imp 1778 14908
imp 14904 14909
= 5575 112
imp 10620 89
imp 524 14912
imp 14913 89
imp 14914 89
imp 424 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 705 89
imp 524 14924
imp 14925 89
imp 14926 89
imp 424 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
imp 14484 2113
imp 2659 2173
imp 14937 89
imp 14938 89
imp 2021 14939
imp 14940 89
imp 14941 89
imp 14490 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14489 14956
imp 14957 89
imp 14936 14958
imp 14959 89
imp 2169 14960
imp 1691 14961
imp 14935 14962
imp 14923 14963
imp 14911 14964
all 14965
+ 127 0
= 14967 127
imp 14539 2113
imp 517 2173
imp 14970 89
imp 14971 89
imp 2265 14972
imp 14973 89
imp 14974 89
imp 14545 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14544 14989
imp 14990 89
imp 14969 14991
imp 14992 89
imp 2169 14993
imp 1691 14994
imp 2589 14995
imp 2143 14996
imp 14968 14997
all 14998
all 14999
= 3598 525
imp 15001 89
all 15002
imp 15003 89
imp 15004 2113
= 853 525
imp 15006 89
all 15007
imp 15008 89
= 858 584
imp 930 2173
imp 15011 89
imp 15012 89
imp 3632 15013
imp 15014 89
imp 15015 89
imp 15010 15016
imp 15017 89
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15009 15030
imp 15031 89
imp 15005 15032
imp 15033 89
imp 2169 15034
imp 553 15035
imp 1924 15036
imp 2565 15037
imp 14874 15038
all 15039
all 15040
all 15041
= 1784 608
imp 15043 89
all 15044
imp 15045 89
imp 15046 1789
= 5529 608
imp 15048 89
all 15049
imp 15050 89
= 7515 955
imp 7540 1836
imp 15053 89
imp 15054 89
imp 1830 15055
imp 15056 89
imp 15057 89
imp 15052 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
all 15070
imp 15071 89
imp 15051 15072
imp 15073 89
imp 15047 15074
imp 15075 89
imp 1926 15076
imp 553 15077
imp 2045 15078
imp 1897 15079
imp 14434 15080
all 15081
all 15082
all 15083
all 15084
imp 851 1789
imp 894 1839
imp 15087 89
imp 15088 89
imp 859 15089
imp 15090 89
imp 15091 89
all 15092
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
imp 857 15103
imp 15104 89
imp 15086 15105
imp 15106 89
imp 1926 15107
imp 553 15108
imp 1924 15109
imp 2021 15110
imp 13055 15111
all 15112
all 15113
all 15114
all 15115
all 15116
spec 2111 5 3769
spec 15117 5 15118
spec 15085 51 15119
spec 15042 0 15120
spec 15000 1 15121
spec 14966 1 15122
spec 14910 51 15123
add0 5
law 15125
mp 14902 15124 15126
mp 1638 15127 3769
mp 1638 15128 3769
mp 1212 15129 3769
* 5 51
* 15131 51
= 15132 1
spec 53 1 3769
= 15132 52
refl 14899
law 15136
subst 15135 52 1 15134 15137
subst 15133 52 1 15134 15138
mp 14900 15130 15139
mp 14898 3769 15140
intro 15141
gen 15142
mp 1677 14864 15143
intro 15144
dne 15145
gen 15146
mp 2862 14863 15147
intro 15148
imp 1900 994
imp 15150 89
imp 15151 89
imp 424 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
spec 1678 127 3769
imp 13991 13284
imp 13477 13296
imp 15165 89
imp 15166 89
imp 13229 15167
imp 15168 89
imp 15169 89
imp 13998 15170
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
imp 15181 89
all 15182
imp 15183 89
imp 13997 15184
imp 15185 89
imp 15164 15186
imp 15187 89
= 8623 0
imp 14119 15189
* 59 10920
= 15191 17
imp 15192 89
imp 553 15193
imp 15194 89
imp 15195 89
imp 14091 15196
imp 15197 89
imp 15198 89
imp 13546 15199
imp 15200 89
imp 15201 89
imp 14125 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 14124 15216
imp 15217 89
imp 15190 15218
imp 15219 89
imp 14249 12934
* 59 10946
= 15222 17
imp 15223 89
imp 553 15224
imp 15225 89
imp 15226 89
imp 14221 15227
imp 15228 89
imp 15229 89
imp 13662 15230
imp 15231 89
imp 15232 89
imp 14255 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 14254 15247
imp 15248 89
imp 15221 15249
imp 15250 89
* 241 1
* 527 15252
* 15253 2540
* 609 17
= 15254 15255
+ 12585 1
= 15257 4450
imp 15258 89
all 15259
imp 15260 89
+ 4455 12584
= 17 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 15261 15267
imp 15268 89
imp 15269 89
imp 13729 15270
imp 15271 89
imp 15272 89
imp 424 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
+ 12612 1
= 15282 2883
imp 15283 89
all 15284
imp 15285 89
+ 2888 12611
= 17 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 15286 15292
imp 15293 89
imp 15294 89
imp 2880 15295
imp 15296 89
imp 15297 89
imp 424 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 15303 89
all 15304
imp 15305 89
+ 12641 1
= 15307 2704
imp 15308 89
all 15309
imp 15310 89
+ 2709 12640
= 17 15312
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
imp 15311 15317
imp 15318 89
imp 15319 89
imp 2701 15320
imp 15321 89
imp 15322 89
imp 424 15323
imp 15324 89
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
+ 526 241
= 15332 609
+ 609 526
= 15334 846
* 394 525
s 15336
+ 15337 1
= 15338 2771
imp 15339 89
all 15340
imp 15341 89
+ 2776 15336
= 17 15343
imp 15344 89
all 15345
imp 15346 89
imp 15347 89
imp 15342 15348
imp 15349 89
imp 15350 89
imp 2768 15351
imp 15352 89
imp 15353 89
imp 424 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 2880 5469
imp 15363 89
imp 15364 89
imp 424 15365
imp 15366 89
imp 15367 89
all 15368
imp 15369 89
imp 15370 89
all 15371
imp 15372 89
* 15255 1
* 15374 2797
= 15375 12584
= 3795 846
imp 15377 89
all 15378
imp 15379 89
= 2797 0
imp 15380 15381
= 847 1870
imp 15383 89
all 15384
imp 15385 89
= 4543 903
+ 584 407
* 59 15388
= 15389 17
imp 15390 89
imp 553 15391
imp 15392 89
imp 15393 89
imp 4579 15394
imp 15395 89
imp 15396 89
imp 3840 15397
imp 15398 89
imp 15399 89
imp 15387 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15386 15414
imp 15415 89
imp 15382 15416
imp 15417 89
imp 15376 15418
imp 15373 15419
imp 15331 15420
imp 15362 15421
imp 15335 15422
+ 846 609
= 15424 1870
* 903 608
s 15426
+ 15427 1
= 15428 13204
imp 15429 89
all 15430
imp 15431 89
+ 13209 15426
= 17 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
imp 15440 89
imp 13202 15441
imp 15442 89
imp 15443 89
imp 424 15444
imp 15445 89
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 2701 4619
imp 15453 89
imp 15454 89
imp 424 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
= 13291 12611
+ 2702 1
= 15465 1870
imp 15466 89
all 15467
imp 15468 89
= 10830 0
imp 15469 15470
= 2403 1051
imp 15472 89
all 15473
imp 15474 89
= 4833 710
= 169 3095
imp 15477 89
all 15478
imp 15479 89
imp 15480 449
all 15481
all 15482
* 6421 5
s 15484
= 453 15485
imp 15486 89
all 15487
imp 15488 89
* 1 15485
+ 15490 240
= 17 15491
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
imp 15489 15496
imp 15497 89
imp 15498 89
imp 15483 15499
imp 15500 89
imp 15501 89
imp 424 15502
imp 15503 89
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
+ 955 584
* 59 15511
= 15512 17
imp 15513 89
imp 553 15514
imp 15515 89
imp 15516 89
imp 4858 15517
imp 15518 89
imp 15519 89
imp 15510 15520
imp 15521 89
imp 15522 89
imp 15476 15523
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
all 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
imp 15475 15537
imp 15538 89
imp 15471 15539
imp 15540 89
imp 15464 15541
imp 15463 15542
imp 13477 15543
imp 15452 15544
imp 15425 15545
all 15546
+ 1870 846
= 15548 1051
imp 2768 4898
imp 15550 89
imp 15551 89
imp 424 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
all 15558
imp 15559 89
+ 2769 1
= 15561 1051
imp 15562 89
all 15563
imp 15564 89
= 10920 0
imp 15565 15566
= 1052 394
imp 15568 89
all 15569
imp 15570 89
+ 710 112
= 15572 867
= 169 731
imp 15574 89
all 15575
imp 15576 89
imp 15577 449
all 15578
all 15579
* 6575 5
s 15581
= 453 15582
imp 15583 89
all 15584
imp 15585 89
* 1 15582
+ 15587 240
= 17 15588
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
imp 15586 15593
imp 15594 89
imp 15595 89
imp 15580 15596
imp 15597 89
imp 15598 89
imp 424 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
= 239 15485
imp 15608 89
all 15609
imp 15610 89
+ 15490 127
= 17 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15611 15617
imp 15618 89
imp 15619 89
imp 15483 15620
imp 15621 89
imp 15622 89
imp 424 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
+ 393 955
* 59 15632
= 15633 17
imp 15634 89
imp 553 15635
imp 15636 89
imp 15637 89
imp 15631 15638
imp 15639 89
imp 15640 89
imp 15607 15641
imp 15642 89
imp 15643 89
imp 15573 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15571 15658
imp 15659 89
imp 15567 15660
imp 15661 89
imp 15192 15662
imp 15560 15663
imp 14091 15664
imp 13546 15665
imp 15549 15666
all 15667
all 15668
+ 6416 1
= 15670 394
imp 15671 89
all 15672
imp 15673 89
= 10946 0
imp 15674 15675
= 395 903
imp 15677 89
all 15678
imp 15679 89
+ 867 112
= 15681 2421
= 169 4709
imp 15683 89
all 15684
imp 15685 89
imp 15686 449
all 15687
all 15688
* 6766 5
s 15690
= 453 15691
imp 15692 89
all 15693
imp 15694 89
* 1 15691
+ 15696 240
= 17 15697
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 15695 15702
imp 15703 89
imp 15704 89
imp 15689 15705
imp 15706 89
imp 15707 89
imp 424 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
= 239 15582
imp 15717 89
all 15718
imp 15719 89
+ 15587 127
= 17 15721
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 15720 15726
imp 15727 89
imp 15728 89
imp 15580 15729
imp 15730 89
imp 15731 89
imp 424 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
+ 902 393
* 59 15741
= 15742 17
imp 15743 89
imp 553 15744
imp 15745 89
imp 15746 89
imp 15740 15747
imp 15748 89
imp 15749 89
imp 15716 15750
imp 15751 89
imp 15752 89
imp 15682 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 15680 15767
imp 15768 89
imp 15676 15769
imp 15770 89
imp 15223 15771
imp 553 15772
imp 14221 15773
imp 13662 15774
imp 14255 15775
all 15776
all 15777
all 15778
= 3369 903
imp 15780 89
all 15781
imp 15782 89
imp 15783 1789
= 3076 710
imp 15785 89
all 15786
imp 15787 89
+ 2421 112
= 15789 1071
= 239 15691
imp 15791 89
all 15792
imp 15793 89
+ 15696 127
= 17 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15794 15800
imp 15801 89
imp 15802 89
imp 15689 15803
imp 15804 89
imp 15805 89
imp 424 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 1836
imp 15815 89
imp 15816 89
imp 3415 15817
imp 15818 89
imp 15819 89
imp 15790 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15788 15834
imp 15835 89
imp 15784 15836
imp 15837 89
imp 1926 15838
imp 553 15839
imp 4579 15840
imp 3840 15841
imp 15387 15842
all 15843
all 15844
all 15845
all 15846
= 1861 710
= 6116 525
imp 15849 89
all 15850
imp 15851 89
imp 15852 1789
= 853 867
imp 15854 89
all 15855
imp 15856 89
= 858 455
imp 6161 1839
imp 15859 89
imp 15860 89
imp 15858 15861
imp 15862 89
imp 15863 89
all 15864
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
imp 15857 15875
imp 15876 89
imp 15853 15877
imp 15878 89
imp 1926 15879
imp 553 15880
imp 1924 15881
imp 15510 15882
imp 15848 15883
all 15884
all 15885
all 15886
all 15887
all 15888
spec 2111 609 3769
spec 15889 526 15890
spec 15847 2540 15891
spec 15779 241 15892
spec 15669 15255 15893
spec 15547 527 15894
spec 15423 15252 15895
= 15334 1
+ 526 240
s 15898
+ 609 525
s 15900
= 15901 193
refl 15899
law 15903
subst 15902 15898 608 3769 15904
+ 240 525
+ 51 15906
+ 51 15907
= 1 15901
= 15901 1
+ 15907 51
+ 525 608
+ 51 15912
+ 15913 51
= 15914 1
+ 15906 51
+ 51 15916
+ 15912 51
+ 51 15918
= 15919 356
= 15918 1
+ 240 5497
+ 525 356
+ 51 853
= 15923 15924
+ 608 8
+ 5 5529
= 15926 15927
all 15928
spec 34 240 3769
spec 15929 51 15930
spec 15925 525 15931
+ 240 5528
+ 525 5534
= 15934 853
refl 15933
law 15936
subst 15935 5528 5497 5533 15937
+ 15912 1
+ 525 5529
= 15939 15940
+ 608 5
+ 15942 1
= 15943 15926
all 15944
spec 23 240 3769
spec 15945 525 15946
spec 15941 51 15947
subst 15921 15933 15922 15938 15948
subst 15921 15922 15907 15932 15949
refl 15917
law 15951
subst 15920 15916 15907 15950 15952
+ 15913 1
+ 51 15939
= 15954 15955
+ 51 5
+ 15957 1
+ 51 8
= 15958 15959
all 15960
spec 23 51 3769
spec 15961 15906 15962
spec 15956 51 15963
subst 15915 15917 15908 15953 15964
s 15907
= 1 15914
+ 15907 0
s 15968
+ 15913 0
s 15970
= 15971 193
add0 15907
law 15973
refl 15969
law 15975
subst 15972 15968 15907 15974 15976
addS 15907 0
law 15978
subst 15915 15969 15966 15977 15979
refl 15911
law 15981
subst 15967 15911 15966 15980 15982
= 15900 1
+ 5497 240
+ 5499 525
= 15986 1
+ 51 10830
+ 51 10920
= 15989 356
spec 5531 240 5532
refl 15988
law 15992
subst 15990 10830 15906 15991 15993
+ 5499 1
+ 51 5529
= 15995 15996
spec 15961 525 15962
spec 15997 240 15998
subst 15987 15988 15907 15994 15999
+ 1 525
= 15900 16001
refl 15898
law 16003
subst 16002 526 5497 5553 16004
subst 15984 15985 15907 16000 16005
subst 15902 15898 15907 16006 15904
subst 15910 15966 15911 15983 16007
subst 15910 15911 15908 15965 16008
subst 15909 15899 15908 16009 15904
+ 51 240
+ 5497 16011
+ 5499 5497
= 16013 1
+ 525 16011
+ 51 16015
+ 608 5497
+ 51 16017
= 16018 356
= 16017 1
+ 608 356
= 16021 15996
+ 407 8
+ 5 7667
= 16023 16024
all 16025
spec 34 525 3769
spec 16026 51 16027
spec 16022 240 16028
subst 16020 15988 15907 15994 16029
refl 16016
law 16031
subst 16019 16015 15907 16030 16032
spec 15997 16011 15998
subst 16014 16016 15908 16033 16034
+ 5497 241
+ 5499 526
= 16037 15995
= 526 1
+ 240 51
= 853 16001
spec 15 240 3769
spec 16041 51 16042
= 1 5528
= 5528 1
+ 240 0
s 16046
= 5538 193
add0 240
law 16049
refl 16047
law 16051
subst 16048 16046 240 16050 16052
addS 240 0
law 16054
subst 16045 16047 241 16053 16055
refl 16040
law 16057
subst 16044 16040 241 16056 16058
subst 16039 16040 16011 16043 16059
refl 16036
law 16061
subst 16038 241 16011 16060 16062
+ 1 526
= 15334 16064
refl 15332
law 16066
subst 16065 526 5497 5553 16067
subst 15897 16036 16012 16063 16068
subst 15897 16012 15908 16035 16069
subst 15897 15908 15899 16010 16070
subst 15897 15899 609 15905 16071
mp 15333 15896 16072
imp 490 8075
imp 16074 89
imp 16075 89
imp 424 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
* 394 112
s 16085
+ 16086 1
= 16087 2771
imp 16088 89
all 16089
imp 16090 89
+ 2776 16085
= 17 16092
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 16091 16097
imp 16098 89
imp 16099 89
imp 2768 16100
imp 16101 89
imp 16102 89
imp 424 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16084 16111
spec 1674 608 3769
spec 16112 17 16113
mp 2021 16114 3769
mp 15331 16073 16115
imp 1994 7737
imp 16117 89
imp 16118 89
imp 424 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
* 1051 112
s 16128
+ 16129 1
= 16130 2704
imp 16131 89
all 16132
imp 16133 89
+ 2709 16128
= 17 16135
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 16134 16140
imp 16141 89
imp 16142 89
imp 2701 16143
imp 16144 89
imp 16145 89
imp 424 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16127 16154
spec 1674 525 3769
spec 16155 5 16156
mp 2045 16157 3769
mp 15306 16116 16158
imp 1869 7046
imp 16160 89
imp 16161 89
imp 424 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
+ 11601 1
= 16171 2883
imp 16172 89
all 16173
imp 16174 89
+ 2888 11600
= 17 16176
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 16175 16181
imp 16182 89
imp 16183 89
imp 2880 16184
imp 16185 89
imp 16186 89
imp 424 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16170 16195
spec 1674 240 3769
spec 16196 1 16197
mp 15160 16198 3769
mp 15281 16159 16199
* 15255 527
* 16201 2797
= 16202 1
* 5 15252
* 16204 127
* 526 16205
* 527 1
* 16207 112
* 241 16208
+ 16206 16209
* 17 527
* 16211 240
* 609 16212
* 15255 5
* 16214 127
* 526 16215
+ 16213 16216
= 16217 1
* 526 17
+ 16219 9818
* 609 112
+ 16221 10177
* 193 112
= 16222 16223
= 1 407
= 1 15900
subst 16226 15898 608 3769 16004
refl 608
law 16228
subst 16225 608 15898 16227 16229
= 16222 1
* 17 240
+ 16232 9710
+ 17 16233
+ 17 16234
* 15899 17
* 15901 112
= 1 16237
= 16237 1
* 15908 17
+ 51 15913
* 16241 112
= 16242 1
* 15907 17
+ 9904 16244
* 15913 112
+ 11028 16246
= 16247 1
+ 17 16244
+ 112 16246
= 16250 113
= 16246 1
* 15906 17
+ 9904 16253
* 15912 112
+ 11028 16255
= 16256 1
+ 17 16253
+ 112 16255
= 16259 113
= 16255 1
* 240 17
* 525 17
+ 16262 16263
* 608 112
+ 5484 16265
= 16266 1
+ 16232 16263
+ 5492 16265
+ 5492 1
= 16269 16270
spec 5562 17 5563
refl 16268
law 16273
subst 16271 16263 9710 16272 16274
+ 1 16265
= 16266 16276
* 525 1
= 16278 9604
spec 66 240 3769
spec 16279 17 16280
refl 16264
law 16282
subst 16277 16262 16232 16281 16283
subst 16267 16268 16233 16275 16284
* 15912 1
+ 16278 5560
= 16286 16287
* 15942 1
+ 5560 59
= 16289 16290
all 16291
spec 80 240 3769
spec 16292 525 16293
spec 16288 17 16294
subst 16261 16264 16233 16285 16295
refl 16258
law 16297
subst 16260 16253 16233 16296 16298
+ 1 16255
= 16256 16300
spec 56 17 3769
refl 16254
law 16303
subst 16301 9904 17 16302 16304
subst 16257 16258 16234 16299 16305
* 15913 1
+ 55 16286
= 16307 16308
* 15957 1
+ 55 59
= 16310 16311
all 16312
spec 80 51 3769
spec 16313 15906 16314
spec 16309 17 16315
subst 16252 16254 16234 16306 16316
refl 16249
law 16318
subst 16251 16244 16234 16317 16319
+ 1 16246
= 16247 16321
refl 16245
law 16323
subst 16322 9904 17 16302 16324
subst 16248 16249 16235 16320 16325
* 16241 1
+ 55 16307
= 16327 16328
spec 16313 15907 16314
spec 16329 17 16330
subst 16243 16245 16235 16326 16331
= 16237 3547
refl 16236
law 16334
subst 16333 15899 15908 16009 16335
subst 16239 16240 16235 16332 16336
subst 16238 16236 16235 16337 16335
+ 17 9710
+ 17 16232
+ 16339 16340
+ 112 12005
+ 16342 5493
= 16343 1
+ 9710 16340
+ 17 16345
+ 12005 5493
+ 112 16347
= 16348 113
= 16347 1
+ 9710 16232
+ 17 16351
+ 12005 5492
+ 112 16353
= 16354 113
+ 12005 1
+ 1 12005
= 16356 16357
spec 15 9710 3769
spec 16358 16232 16359
refl 16352
law 16361
subst 16355 16351 16233 16360 16362
+ 12005 113
+ 112 16356
= 16364 16365
* 127 407
+ 16367 8
+ 16367 1
+ 5 16369
= 16368 16370
all 16371
spec 34 9710 3769
spec 16372 17 16373
spec 16366 16232 16374
subst 16350 16352 16234 16363 16375
refl 16346
law 16377
subst 16349 16345 16234 16376 16378
+ 16342 1
= 16380 16365
+ 5573 1
+ 127 8
= 16382 16383
all 16384
spec 23 17 3769
spec 16385 9710 16386
spec 16381 16340 16387
subst 16344 16346 16235 16379 16388
+ 16339 9818
+ 16342 10177
= 16391 16380
= 10177 1
* 16011 17
* 5497 112
= 16395 1
+ 9904 16262
+ 11028 5484
= 16398 1
+ 17 16262
= 5489 113
refl 16400
law 16402
subst 16401 16262 16232 16281 16403
+ 1 5484
= 16398 16405
refl 16397
law 16407
subst 16406 9904 17 16302 16408
subst 16399 16400 16340 16404 16409
* 5497 1
+ 55 16278
= 16411 16412
spec 16313 240 16314
spec 16413 17 16414
subst 16396 16397 16340 16410 16415
= 10177 3547
refl 9818
law 16418
subst 16417 241 16011 16060 16419
subst 16393 16394 16340 16416 16420
refl 16390
law 16422
subst 16392 9818 16340 16421 16423
+ 1 10177
= 16222 16425
= 16221 1
* 5497 17
* 5499 112
= 16429 1
+ 9904 16263
+ 11028 16265
= 16432 1
+ 17 16263
+ 112 16265
= 16435 113
refl 16434
law 16437
subst 16436 16263 9710 16272 16438
= 16432 16276
refl 16431
law 16441
subst 16440 9904 17 16302 16442
subst 16433 16434 16339 16439 16443
* 5499 1
+ 55 5560
= 16445 16446
spec 16313 525 16314
spec 16447 17 16448
subst 16430 16431 16339 16444 16449
= 16221 3547
refl 16219
law 16452
subst 16451 526 5497 5553 16453
subst 16427 16428 16339 16450 16454
refl 16220
law 16456
subst 16426 16219 16339 16455 16457
subst 16231 16390 16341 16424 16458
subst 16231 16341 16235 16389 16459
subst 16231 16235 16236 16338 16460
subst 16224 15898 608 16230 16461
* 609 1
+ 16463 16216
= 16464 16222
= 1 16212
+ 525 241
= 16467 608
imp 14159 1789
imp 894 15055
imp 16470 89
imp 16471 89
imp 14165 16472
imp 16473 89
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
all 16484
imp 16485 89
imp 14164 16486
imp 16487 89
imp 16469 16488
imp 16489 89
= 2403 407
imp 16491 89
all 16492
imp 16493 89
= 240 0
imp 16494 16495
= 7667 584
imp 16497 89
all 16498
imp 16499 89
= 7672 902
* 59 584
= 16502 17
imp 16503 89
imp 553 16504
imp 16505 89
imp 16506 89
imp 7697 16507
imp 16508 89
imp 16509 89
imp 2448 16510
imp 16511 89
imp 16512 89
imp 16501 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
all 16525
imp 16526 89
imp 16500 16527
imp 16528 89
imp 16496 16529
imp 16530 89
+ 608 526
= 16532 407
= 3598 492
imp 16534 89
all 16535
imp 16536 89
+ 497 525
= 17 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 16537 16543
imp 16544 89
imp 16545 89
imp 490 16546
imp 16547 89
imp 16548 89
imp 424 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
* 70 240
= 16558 112
imp 15373 16559
imp 2021 16560
imp 16557 16561
imp 16533 16562
imp 16531 16563
= 1052 584
imp 16565 89
all 16566
imp 16567 89
= 525 0
imp 16568 16569
= 8005 955
imp 16571 89
all 16572
imp 16573 89
= 8010 483
* 59 955
= 16576 17
imp 16577 89
imp 553 16578
imp 16579 89
imp 16580 89
imp 8035 16581
imp 16582 89
imp 16583 89
imp 1098 16584
imp 16585 89
imp 16586 89
imp 16575 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
imp 16574 16601
imp 16602 89
imp 16570 16603
imp 16604 89
+ 407 609
= 16606 584
= 1784 905
imp 16608 89
all 16609
imp 16610 89
+ 910 608
= 17 16612
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16611 16617
imp 16618 89
imp 16619 89
imp 901 16620
imp 16621 89
imp 16622 89
imp 424 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
= 10534 127
imp 15463 16632
imp 517 16633
imp 16631 16634
imp 16607 16635
imp 16605 16636
all 16637
= 395 955
imp 16639 89
all 16640
imp 16641 89
= 608 0
imp 16642 16643
= 8208 393
imp 16645 89
all 16646
imp 16647 89
= 8213 409
* 59 393
= 16650 17
imp 16651 89
imp 553 16652
imp 16653 89
imp 16654 89
imp 8238 16655
imp 16656 89
imp 16657 89
imp 482 16658
imp 16659 89
imp 16660 89
imp 16649 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
imp 16648 16675
imp 16676 89
imp 16644 16677
imp 16678 89
+ 584 846
= 16680 955
imp 15560 8999
imp 930 16682
imp 1830 16683
imp 16681 16684
imp 16679 16685
all 16686
all 16687
= 3076 393
imp 16689 89
all 16690
imp 16691 89
= 407 0
imp 16692 16693
= 8749 902
imp 16695 89
all 16696
imp 16697 89
= 8754 1796
* 59 902
= 16700 17
imp 16701 89
imp 553 16702
imp 16703 89
imp 16704 89
imp 8779 16705
imp 16706 89
imp 16707 89
imp 3122 16708
imp 16709 89
imp 16710 89
imp 16699 16711
imp 16712 89
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16698 16725
imp 16726 89
imp 16694 16727
imp 16728 89
imp 553 1832
imp 7540 16730
imp 894 16731
imp 14165 16732
imp 16729 16733
all 16734
all 16735
all 16736
= 711 902
imp 16738 89
all 16739
imp 16740 89
imp 16741 1789
= 9033 483
imp 16743 89
all 16744
imp 16745 89
= 9038 721
imp 758 9066
imp 16748 89
imp 16749 89
imp 16747 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16746 16764
imp 16765 89
imp 16742 16766
imp 16767 89
imp 7697 1927
imp 2448 16769
imp 16501 16770
imp 16768 16771
all 16772
all 16773
all 16774
all 16775
imp 8565 1789
imp 4736 1839
imp 16778 89
imp 16779 89
imp 8571 16780
imp 16781 89
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
imp 8570 16794
imp 16795 89
imp 16777 16796
imp 16797 89
= 1861 483
imp 1098 1928
imp 16799 16800
imp 16798 16801
all 16802
all 16803
all 16804
all 16805
all 16806
spec 1937 608 3769
spec 16807 525 16808
spec 16776 127 16809
spec 16737 241 16810
spec 16688 17 16811
spec 16638 5 16812
spec 16564 15252 16813
mp 16490 16814 3769
= 16532 1
subst 16226 15898 15907 16006 16004
= 16532 5529
refl 16467
law 16819
subst 16818 241 16011 16060 16820
subst 16816 16015 15907 16030 16821
subst 16816 15907 15898 16817 16822
subst 16816 15898 608 3769 16823
mp 16468 16815 16824
mp 2021 16825 3769
mp 2045 16826 3769
mp 15281 16827 16199
refl 16205
law 16829
subst 16466 16205 17 16828 16830
* 526 1
+ 16221 16832
= 16833 16222
= 1 16215
= 15898 608
imp 14190 8996
imp 14221 9003
imp 16838 89
imp 16839 89
imp 894 16840
imp 16841 89
imp 16842 89
imp 14197 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
all 16855
imp 16856 89
imp 14195 16857
imp 16858 89
imp 16837 16859
imp 16860 89
= 2403 846
imp 16862 89
all 16863
imp 16864 89
imp 16865 1789
= 847 584
imp 16867 89
all 16868
imp 16869 89
= 4543 902
imp 4579 1836
imp 16872 89
imp 16873 89
imp 2448 16874
imp 16875 89
imp 16876 89
imp 16871 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 16870 16891
imp 16892 89
imp 16866 16893
imp 16894 89
= 15900 407
* 15374 127
= 16897 112
imp 16170 16898
imp 15331 16899
imp 16557 16900
imp 16896 16901
imp 16895 16902
= 1052 1870
imp 16904 89
all 16905
imp 16906 89
imp 16907 16495
= 2403 955
imp 16909 89
all 16910
imp 16911 89
= 4833 483
imp 4858 16507
imp 16914 89
imp 16915 89
imp 1098 16916
imp 16917 89
imp 16918 89
imp 16913 16919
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
imp 16930 89
all 16931
imp 16932 89
imp 16912 16933
imp 16934 89
imp 16908 16935
imp 16936 89
+ 846 608
= 16938 584
= 554 127
imp 16127 16940
imp 13477 16941
imp 16631 16942
imp 16939 16943
imp 16937 16944
all 16945
= 395 1051
imp 16947 89
all 16948
imp 16949 89
imp 16950 16569
= 1052 393
imp 16952 89
all 16953
imp 16954 89
= 15572 409
imp 15631 16581
imp 16957 89
imp 16958 89
imp 482 16959
imp 16960 89
imp 16961 89
imp 16956 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16955 16976
imp 16977 89
imp 16951 16978
imp 16979 89
+ 1870 407
= 16981 955
imp 16084 10535
imp 14091 16983
imp 1830 16984
imp 16982 16985
imp 16980 16986
all 16987
all 16988
= 3076 394
imp 16990 89
all 16991
imp 16992 89
imp 16993 16643
= 395 902
imp 16995 89
all 16996
imp 16997 89
= 15681 1796
imp 15740 16655
imp 17000 89
imp 17001 89
imp 3122 17002
imp 17003 89
imp 17004 89
imp 16999 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 16998 17019
imp 17020 89
imp 16994 17021
imp 17022 89
imp 553 8999
imp 14221 17024
imp 894 17025
imp 14197 17026
imp 17023 17027
all 17028
all 17029
all 17030
= 711 903
imp 17032 89
all 17033
imp 17034 89
imp 17035 1789
= 3076 483
imp 17037 89
all 17038
imp 17039 89
= 15789 721
imp 758 15817
imp 17042 89
imp 17043 89
imp 17041 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17040 17058
imp 17059 89
imp 17036 17060
imp 17061 89
imp 4579 1927
imp 2448 17063
imp 16871 17064
imp 17062 17065
all 17066
all 17067
all 17068
all 17069
spec 16807 526 16808
spec 17070 112 17071
spec 17031 240 17072
spec 16989 17 17073
spec 16946 527 17074
spec 16903 1 17075
mp 16861 17076 3769
mp 16836 17077 3769
mp 2021 17078 3769
mp 15306 17079 16158
mp 15160 17080 3769
refl 16208
law 17082
subst 16835 16208 17 17081 17083
subst 16834 17 16208 17084 16457
subst 16465 17 16205 16831 17085
subst 16218 16220 15255 16462 17086
* 5 112
* 1 17088
* 5 3036
* 1 17090
* 240 525
* 112 17092
* 5 17093
* 1 17094
* 5 5492
* 1 17096
* 5 127
* 1 17098
* 127 240
* 5 17100
* 1 17101
* 127 17092
* 5 17103
* 1 17104
* 5 12052
* 1 17106
+ 17105 17107
+ 17102 17108
+ 17099 17109
+ 17097 17110
+ 17095 17111
+ 17091 17112
+ 17089 17113
= 1 16217
+ 17095 17097
+ 17091 17116
+ 17089 17117
+ 17110 17118
* 5 16232
* 17 17092
* 5 17121
* 525 608
* 240 17123
* 17 17124
* 5 17125
* 17 12079
* 5 17127
+ 17126 17128
+ 17122 17129
+ 17120 17130
* 5 12129
* 17 12052
* 5 17133
* 127 17123
* 17 17135
* 5 17136
* 17 5505
* 5 17138
+ 17137 17139
+ 17134 17140
+ 17132 17141
+ 17131 17142
= 17143 1
+ 17097 17109
+ 17095 17145
+ 17091 17146
+ 17089 17147
+ 17099 17148
+ 17139 17130
+ 17137 17150
+ 17134 17151
+ 17132 17152
+ 17120 17153
= 17154 1
+ 17099 17147
+ 17089 17156
+ 17120 17152
+ 17132 17158
+ 17132 1
= 17159 17160
= 17158 1
+ 17099 17146
+ 17091 17163
+ 17120 17151
+ 17134 17165
+ 17134 1
= 17166 17167
= 17165 1
+ 17099 17145
+ 17095 17170
+ 17120 17150
+ 17137 17172
+ 17137 1
= 17173 17174
+ 17139 1
+ 17120 17176
+ 17120 1
+ 17139 17178
= 17177 17179
* 17 5492
+ 17181 8
+ 17181 1
+ 5 17183
= 17182 17184
all 17185
spec 34 17099 3769
spec 17186 17097 17187
spec 17180 17109 17188
refl 17171
law 17190
subst 17175 17170 17111 17189 17191
+ 17120 17174
+ 17137 17178
= 17193 17194
spec 17186 17095 17187
spec 17195 17145 17196
subst 17169 17171 17112 17192 17197
refl 17164
law 17199
subst 17168 17163 17112 17198 17200
+ 17120 17167
+ 17134 17178
= 17202 17203
spec 17186 17091 17187
spec 17204 17146 17205
subst 17162 17164 17113 17201 17206
refl 17157
law 17208
subst 17161 17156 17113 17207 17209
+ 17120 17160
+ 17132 17178
= 17211 17212
spec 17186 17089 17187
spec 17213 17147 17214
subst 17155 17157 17114 17210 17215
+ 17109 17118
+ 17099 17217
+ 17130 17142
+ 17120 17219
= 17220 17178
= 17219 1
+ 17097 17108
+ 17095 17223
+ 17091 17224
+ 17089 17225
+ 17102 17226
+ 17139 17129
+ 17137 17228
+ 17134 17229
+ 17132 17230
+ 17122 17231
= 17232 1
+ 17102 17225
+ 17089 17234
+ 17122 17230
+ 17132 17236
= 17237 17160
= 17236 1
+ 17102 17224
+ 17091 17240
+ 17122 17229
+ 17134 17242
= 17243 17167
= 17242 1
+ 17102 17223
+ 17095 17246
+ 17122 17228
+ 17137 17248
= 17249 17174
+ 17122 17176
+ 17122 1
+ 17139 17252
= 17251 17253
* 112 17123
* 17 17255
+ 17256 8
+ 17256 1
+ 5 17258
= 17257 17259
all 17260
spec 34 17102 3769
spec 17261 17097 17262
spec 17254 17108 17263
refl 17247
law 17265
subst 17250 17246 17145 17264 17266
+ 17122 17174
+ 17137 17252
= 17268 17269
spec 17261 17095 17262
spec 17270 17223 17271
subst 17245 17247 17146 17267 17272
refl 17241
law 17274
subst 17244 17240 17146 17273 17275
+ 17122 17167
+ 17134 17252
= 17277 17278
spec 17261 17091 17262
spec 17279 17224 17280
subst 17239 17241 17147 17276 17281
refl 17235
law 17283
subst 17238 17234 17147 17282 17284
+ 17122 17160
+ 17132 17252
= 17286 17287
spec 17261 17089 17262
spec 17288 17225 17289
subst 17233 17235 17148 17285 17290
+ 17108 17118
+ 17102 17292
+ 17129 17142
+ 17122 17294
= 17295 17252
= 17294 1
+ 17097 17107
+ 17095 17298
+ 17091 17299
+ 17089 17300
+ 17105 17301
+ 17139 17128
+ 17137 17303
+ 17134 17304
+ 17132 17305
+ 17126 17306
= 17307 1
+ 17105 17300
+ 17089 17309
+ 17126 17305
+ 17132 17311
= 17312 17160
= 17311 1
+ 17105 17299
+ 17091 17315
+ 17126 17304
+ 17134 17317
= 17318 17167
= 17317 1
+ 17105 17298
+ 17095 17321
+ 17126 17303
+ 17137 17323
= 17324 17174
+ 17126 17176
+ 17126 1
+ 17139 17327
= 17326 17328
* 608 407
* 525 17330
* 112 17331
* 17 17332
+ 17333 8
+ 17333 1
+ 5 17335
= 17334 17336
all 17337
spec 34 17105 3769
spec 17338 17097 17339
spec 17329 17107 17340
refl 17322
law 17342
subst 17325 17321 17223 17341 17343
+ 17126 17174
+ 17137 17327
= 17345 17346
spec 17338 17095 17339
spec 17347 17298 17348
subst 17320 17322 17224 17344 17349
refl 17316
law 17351
subst 17319 17315 17224 17350 17352
+ 17126 17167
+ 17134 17327
= 17354 17355
spec 17338 17091 17339
spec 17356 17299 17357
subst 17314 17316 17225 17353 17358
refl 17310
law 17360
subst 17313 17309 17225 17359 17361
+ 17126 17160
+ 17132 17327
= 17363 17364
spec 17338 17089 17339
spec 17365 17300 17366
subst 17308 17310 17226 17362 17367
+ 17107 17118
+ 17105 17369
+ 17128 17142
+ 17126 17371
= 17372 17327
= 17371 1
+ 17107 17117
+ 17089 17375
+ 17128 17141
+ 17132 17377
= 17378 17160
= 17377 1
+ 17107 17116
+ 17091 17381
+ 17128 17140
+ 17134 17383
= 17384 17167
= 17383 1
+ 17107 17097
+ 17095 17387
+ 17128 17139
+ 17137 17389
= 17390 17174
+ 17128 1
+ 1 17128
= 17392 17393
spec 15 17107 3769
spec 17394 17097 17395
refl 17388
law 17397
subst 17391 17387 17298 17396 17398
+ 17128 17174
+ 17137 17392
= 17400 17401
* 112 12132
* 17 17403
+ 17404 8
+ 17404 1
+ 5 17406
= 17405 17407
all 17408
spec 34 17107 3769
spec 17409 17095 17410
spec 17402 17097 17411
subst 17386 17388 17299 17399 17412
refl 17382
law 17414
subst 17385 17381 17299 17413 17415
+ 17128 17167
+ 17134 17392
= 17417 17418
spec 17409 17091 17410
spec 17419 17116 17420
subst 17380 17382 17300 17416 17421
refl 17376
law 17423
subst 17379 17375 17300 17422 17424
+ 17128 17160
+ 17132 17392
= 17426 17427
spec 17409 17089 17410
spec 17428 17117 17429
subst 17374 17376 17301 17425 17430
refl 17370
law 17432
subst 17373 17369 17301 17431 17433
+ 17129 1
+ 17126 17392
= 17435 17436
+ 17333 5
+ 17438 1
= 17439 17334
all 17440
spec 23 17105 3769
spec 17441 17107 17442
spec 17437 17118 17443
subst 17297 17370 17302 17434 17444
subst 17297 17302 17226 17368 17445
refl 17293
law 17447
subst 17296 17292 17226 17446 17448
+ 17130 1
+ 17122 17435
= 17450 17451
+ 17256 5
+ 17453 1
= 17454 17257
all 17455
spec 23 17102 3769
spec 17456 17108 17457
spec 17452 17118 17458
subst 17222 17293 17227 17449 17459
subst 17222 17227 17148 17291 17460
refl 17218
law 17462
subst 17221 17217 17148 17461 17463
+ 17131 1
+ 17120 17450
= 17465 17466
+ 17181 5
+ 17468 1
= 17469 17182
all 17470
spec 23 17099 3769
spec 17471 17109 17472
spec 17467 17118 17473
subst 17144 17218 17149 17464 17474
subst 17144 17149 17114 17216 17475
+ 17110 16209
+ 17131 16216
= 17478 17465
= 16216 1
+ 17089 17097
* 16011 17481
+ 17132 17139
* 5497 17483
= 17484 1
+ 17091 17095
+ 17481 17486
+ 17134 17137
+ 17483 17488
= 17489 1
+ 17097 17486
+ 17089 17491
+ 17139 17488
+ 17132 17493
= 17494 17160
= 17493 1
+ 17097 17095
+ 17091 17497
+ 17139 17137
+ 17134 17499
= 17500 17167
+ 1 17139
= 17176 17502
spec 15 17097 3769
spec 17503 17095 17504
refl 17498
law 17506
subst 17501 17497 17116 17505 17507
+ 17139 17167
+ 17134 17176
= 17509 17510
* 240 407
* 112 17512
* 17 17513
+ 17514 8
+ 17514 1
+ 5 17516
= 17515 17517
all 17518
spec 34 17097 3769
spec 17519 17091 17520
spec 17511 17095 17521
subst 17496 17498 17117 17508 17522
refl 17492
law 17524
subst 17495 17491 17117 17523 17525
+ 17483 1
+ 17132 17176
= 17527 17528
* 17 3036
+ 17530 5
+ 17531 1
+ 17530 8
= 17532 17533
all 17534
spec 23 17089 3769
spec 17535 17097 17536
spec 17529 17486 17537
subst 17490 17492 17118 17526 17538
* 51 17481
* 240 17481
+ 17540 17541
* 51 17483
* 525 17483
+ 17543 17544
= 17545 1
+ 17481 17541
+ 17483 17544
= 17548 17527
= 17544 1
* 240 17089
* 240 17097
+ 17551 17552
* 525 17132
* 525 17139
+ 17554 17555
= 17556 1
+ 17091 17552
+ 17134 17555
= 17559 17167
= 17555 1
* 240 17096
* 1 17562
* 525 17138
* 5 17564
= 17565 59
= 17564 1
* 240 5492
* 5 17568
* 525 5505
* 17 17570
= 17571 70
= 17570 1
* 3036 525
* 12052 1
* 127 16278
= 17575 17576
* 5517 1
* 240 59
= 17578 17579
all 17580
spec 86 112 3769
spec 17581 240 17582
spec 17577 525 17583
* 240 112
* 17585 525
* 525 127
* 17587 608
= 17588 5561
spec 16279 112 16280
refl 17586
law 17591
subst 17589 17585 3036 17590 17592
= 1 17588
* 17587 1
* 525 3507
= 17595 17596
* 608 5
* 17598 1
* 608 59
= 17599 17600
all 17601
spec 86 240 3769
spec 17602 112 17603
spec 17597 525 17604
subst 17594 17586 17568 17605 17592
subst 17573 17586 17574 17593 17606
subst 17573 17574 17093 17584 17607
refl 17569
law 17609
subst 17572 17568 17093 17608 17610
* 2372 5492
* 9710 1
* 17 16278
= 17613 17614
* 148 1
* 112 59
= 17616 17617
all 17618
spec 86 5 3769
spec 17619 240 17620
spec 17615 5492 17621
* 5517 5492
* 16263 5505
* 1 5505
= 17624 17625
spec 16279 5 16280
refl 17623
law 17628
subst 17626 5517 2372 17627 17629
= 1 17624
* 16263 1
* 525 70
= 17632 17633
spec 17602 5 17603
spec 17634 5492 17635
subst 17631 17623 17562 17636 17629
subst 17567 17623 17612 17630 17637
subst 17567 17612 17569 17622 17638
subst 17567 17569 17094 17611 17639
refl 17563
law 17641
subst 17566 17562 17094 17640 17642
* 9567 17096
* 2199 1
* 5 16278
= 17645 17646
spec 86 1 3769
spec 85 240 17648
spec 17647 17096 17649
* 5518 17096
* 525 5
* 17652 17138
* 1 17138
= 17653 17654
spec 16279 1 16280
refl 17651
law 17657
subst 17655 5518 9567 17656 17658
= 1 17653
* 17652 1
* 525 59
= 17661 17662
spec 17602 1 17603
spec 17663 17096 17664
subst 17660 17651 17552 17665 17658
subst 17561 17651 17644 17659 17666
subst 17561 17644 17563 17650 17667
subst 17561 17563 17095 17643 17668
refl 17558
law 17670
subst 17560 17552 17095 17669 17671
+ 1 17555
= 17556 17673
= 17554 1
* 240 17088
* 1 17676
* 525 12129
* 5 17678
= 17679 59
= 17678 1
* 5 17585
* 17 17587
= 17683 70
refl 17682
law 17685
subst 17684 17585 3036 17590 17686
* 2372 112
spec 17615 112 17621
* 5517 112
* 16263 127
= 17691 9545
refl 17690
law 17693
subst 17692 5517 2372 17627 17694
= 1 17691
spec 17634 112 17635
subst 17696 17690 17676 17697 17694
subst 17681 17690 17688 17695 17698
subst 17681 17688 17682 17689 17699
subst 17681 17682 17090 17687 17700
refl 17677
law 17702
subst 17680 17676 17090 17701 17703
* 9567 17088
spec 17647 17088 17649
* 5518 17088
* 17652 12129
* 1 12129
= 17708 17709
refl 17707
law 17711
subst 17710 5518 9567 17656 17712
= 1 17708
spec 17663 17088 17664
subst 17714 17707 17551 17715 17712
subst 17675 17707 17705 17713 17716
subst 17675 17705 17677 17706 17717
subst 17675 17677 17091 17704 17718
refl 17553
law 17720
subst 17674 17551 17091 17719 17721
subst 17557 17558 17486 17672 17722
* 525 17160
+ 17554 16278
= 17724 17725
* 608 8
+ 17598 5560
= 17727 17728
all 17729
spec 74 240 3769
spec 17730 17089 17731
spec 17726 17097 17732
subst 17550 17553 17486 17723 17733
refl 17547
law 17735
subst 17549 17541 17486 17734 17736
+ 1 17544
= 17545 17738
= 17543 1
* 51 17089
* 51 17097
+ 17741 17742
* 51 17132
* 51 17139
+ 17744 17745
= 17746 1
+ 17089 17742
+ 17132 17745
= 17749 17160
spec 56 17097 3769
refl 17748
law 17752
subst 17750 17742 17097 17751 17753
+ 1 17745
= 17746 17755
spec 56 17089 3769
refl 17743
law 17758
subst 17756 17741 17089 17757 17759
subst 17747 17748 17481 17754 17760
* 51 17160
+ 17744 55
= 17762 17763
* 51 8
+ 357 55
= 17765 17766
all 17767
spec 74 51 3769
spec 17768 17089 17769
spec 17764 17097 17770
subst 17740 17743 17481 17761 17771
refl 17542
law 17773
subst 17739 17540 17481 17772 17774
subst 17546 17547 17487 17737 17775
spec 16413 17481 16414
subst 17485 17542 17487 17776 17777
subst 17485 17487 17118 17539 17778
* 16011 16208
* 5497 16215
= 17781 16411
= 16215 1
* 1 2199
+ 64 17784
* 17785 112
* 17 608
* 5 17787
+ 8846 17788
* 17789 127
= 17790 1
* 64 112
* 17784 112
+ 17792 17793
* 8846 127
* 17788 127
+ 17795 17796
= 17797 1
+ 17089 17793
+ 17132 17796
= 17800 17160
= 17796 1
* 2199 112
* 1 17803
* 17787 127
* 5 17805
= 17806 59
= 17805 1
* 5 5484
* 17 5486
= 17810 70
refl 17809
law 17812
subst 17811 5484 5492 5564 17813
* 17787 1
* 17 5560
= 17815 17816
spec 17619 525 17620
spec 17817 112 17818
subst 17808 17809 17096 17814 17819
refl 17804
law 17821
subst 17807 17803 17096 17820 17822
* 17788 1
* 5 17815
= 17824 17825
spec 85 2199 17648
spec 17826 112 17827
subst 17802 17804 17097 17823 17828
refl 17799
law 17830
subst 17801 17793 17097 17829 17831
+ 1 17796
= 17797 17833
* 8846 1
* 5 70
= 17835 17836
spec 85 5 17648
spec 17837 112 17838
refl 17794
law 17840
subst 17834 17792 17089 17839 17841
subst 17798 17799 17481 17832 17842
* 17789 1
+ 17835 17824
= 17844 17845
+ 8847 5
* 17847 1
* 8847 1
+ 17849 59
= 17848 17850
all 17851
spec 80 64 3769
spec 17852 17784 17853
spec 17846 112 17854
subst 17791 17794 17481 17843 17855
= 16215 9545
= 16214 1
+ 5 2199
* 17859 1
+ 17 17787
* 17861 5
= 17862 1
+ 59 17645
* 17787 5
+ 69 17865
= 17866 1
+ 64 17645
+ 8846 17865
+ 8846 1
= 17869 17870
= 17865 1
* 5 9604
* 17 3003
= 17874 1
* 64 525
spec 17837 525 17838
* 69 608
= 17878 5561
= 70 11959
spec 66 5 3769
spec 17880 1 17881
refl 10534
law 17883
subst 17879 59 64 17882 17884
= 1 17878
spec 17619 1 17620
spec 84 525 17887
subst 17886 10534 17873 17888 17884
subst 17875 10534 17876 17885 17889
subst 17875 17876 17784 17877 17890
* 17 17598
= 17892 70
spec 5562 1 5563
refl 17646
law 17895
subst 17893 16278 9604 17894 17896
spec 17817 1 17818
subst 17872 17646 17873 17897 17898
subst 17872 17873 17784 17891 17899
refl 17868
law 17901
subst 17871 17645 17784 17900 17902
+ 1 17865
= 17866 17904
refl 17864
law 17906
subst 17905 59 64 17882 17907
subst 17867 17868 17785 17903 17908
* 17861 1
+ 70 17815
= 17910 17911
* 135 1
+ 1234 59
= 17913 17914
all 17915
spec 80 5 3769
spec 17916 2199 17917
spec 17912 1 17918
subst 17863 17864 17785 17909 17919
= 16214 64
= 15255 1
* 5497 5
* 5499 17
= 17924 1
+ 357 17652
* 608 17
+ 9904 17927
= 17928 1
+ 5 17652
+ 17 17927
= 17931 25
spec 5562 5 5563
refl 17930
law 17934
subst 17932 17652 2199 17933 17935
+ 1 17927
= 17928 17937
spec 56 5 3769
refl 17926
law 17940
subst 17938 357 5 17939 17941
subst 17929 17930 17859 17936 17942
spec 16447 5 16448
subst 17925 17926 17859 17943 17944
= 15255 11959
refl 527
law 17947
subst 17946 526 5497 5553 17948
subst 17922 17923 17859 17945 17949
refl 16207
law 17951
subst 17921 527 17859 17950 17952
subst 17858 17860 17785 17920 17953
subst 17857 16207 17785 17954 17083
subst 17783 17786 17481 17856 17955
refl 17780
law 17957
subst 17782 16208 17481 17956 17958
* 1 16215
= 16216 17960
refl 16209
law 17962
subst 17961 241 16011 16060 17963
subst 17480 17780 17482 17959 17964
subst 17480 17482 17118 17779 17965
refl 17477
law 17967
subst 17479 16209 17118 17966 17968
+ 1 16216
= 16217 17970
= 16213 1
+ 17099 17102
* 5497 17973
+ 17120 17122
* 5499 17975
= 17976 1
+ 17973 17108
+ 17975 1
+ 17120 17252
= 17979 17980
spec 17471 17102 17472
spec 17981 17108 17982
* 51 17973
* 525 17973
+ 17984 17985
* 51 17975
* 608 17975
+ 17987 17988
= 17989 1
+ 17973 17985
+ 17975 17988
= 17992 17979
= 17988 1
+ 17107 17105
spec 17394 17105 17395
* 525 17099
* 525 17102
+ 17997 17998
* 608 17120
* 608 17122
+ 18000 18001
= 18002 1
+ 17107 17998
+ 17128 18001
= 18005 17392
= 18001 1
* 525 17101
* 1 18008
* 608 17121
* 5 18010
= 18011 59
= 18010 1
* 525 17100
* 5 18014
* 608 17092
* 17 18016
= 18017 70
= 18016 1
* 525 240
* 127 18020
* 608 525
* 240 18022
= 18023 5518
spec 5562 240 5563
refl 18021
law 18026
subst 18024 18020 17092 18025 18027
* 12052 240
* 12079 1
* 240 5560
= 18030 18031
all 17663
spec 86 127 3769
spec 18033 525 18034
spec 18032 240 18035
* 17587 240
* 608 240
* 18038 525
= 18039 9604
spec 5562 127 5563
refl 18037
law 18042
subst 18040 17587 12052 18041 18043
= 1 18039
* 18038 1
* 608 5518
= 18046 18047
* 407 5
* 18049 1
* 407 59
= 18050 18051
all 18052
spec 86 525 3769
spec 18053 127 18054
spec 18048 240 18055
subst 18045 18037 18014 18056 18043
subst 18019 18037 18029 18044 18057
subst 18019 18029 18021 18036 18058
subst 18019 18021 17103 18028 18059
refl 18015
law 18061
subst 18018 18014 17103 18060 18062
* 2199 17100
spec 17817 17100 17818
* 17652 17100
* 17927 17092
* 1 17092
= 18067 18068
refl 18066
law 18070
subst 18069 17652 2199 17933 18071
= 1 18067
* 17927 1
* 608 70
= 18074 18075
spec 18053 5 18054
spec 18076 17100 18077
subst 18073 18066 18008 18078 18071
subst 18013 18066 18064 18072 18079
subst 18013 18064 18015 18065 18080
subst 18013 18015 17104 18063 18081
refl 18009
law 18083
subst 18012 18008 17104 18082 18084
* 9604 17101
* 3003 1
* 5 5560
= 18087 18088
spec 85 525 17648
spec 18089 17101 18090
* 16278 17101
* 17598 17121
* 1 17121
= 18093 18094
refl 18092
law 18096
subst 18095 16278 9604 17894 18097
= 1 18093
spec 18053 1 18054
spec 17601 17101 18100
subst 18099 18092 17998 18101 18097
subst 18007 18092 18086 18098 18102
subst 18007 18086 18009 18091 18103
subst 18007 18009 17105 18085 18104
refl 18004
law 18106
subst 18006 17998 17105 18105 18107
+ 1 18001
= 18002 18109
= 18000 1
* 525 17098
* 1 18112
* 608 16232
* 5 18114
= 18115 59
= 18114 1
* 5 17587
* 17 18038
= 18119 70
refl 18118
law 18121
subst 18120 17587 12052 18041 18122
* 2199 127
spec 17817 127 17818
* 17652 127
* 17927 240
= 18127 9567
refl 18126
law 18129
subst 18128 17652 2199 17933 18130
= 1 18127
spec 18076 127 18077
subst 18132 18126 18112 18133 18130
subst 18117 18126 18124 18131 18134
subst 18117 18124 18118 18125 18135
subst 18117 18118 17106 18123 18136
refl 18113
law 18138
subst 18116 18112 17106 18137 18139
* 9604 17098
spec 18089 17098 18090
* 16278 17098
* 17598 16232
* 1 16232
= 18144 18145
refl 18143
law 18147
subst 18146 16278 9604 17894 18148
= 1 18144
spec 17601 17098 18100
subst 18150 18143 17997 18151 18148
subst 18111 18143 18141 18149 18152
subst 18111 18141 18113 18142 18153
subst 18111 18113 17107 18140 18154
refl 17999
law 18156
subst 18110 17997 17107 18155 18157
subst 18003 18004 17995 18108 18158
* 608 17178
+ 18000 5560
= 18160 18161
* 407 8
+ 18049 6393
= 18163 18164
all 18165
spec 74 525 3769
spec 18166 17099 18167
spec 18162 17102 18168
subst 17994 17999 17995 18159 18169
subst 17994 17995 17108 17996 18170
refl 17991
law 18172
subst 17993 17985 17108 18171 18173
+ 1 17988
= 17989 18175
= 17987 1
* 51 17099
* 51 17102
+ 18178 18179
* 51 17120
* 51 17122
+ 18181 18182
= 18183 1
+ 17099 18179
+ 17120 18182
= 18186 17178
spec 56 17102 3769
refl 18185
law 18189
subst 18187 18179 17102 18188 18190
+ 1 18182
= 18183 18192
spec 56 17099 3769
refl 18180
law 18195
subst 18193 18178 17099 18194 18196
subst 18184 18185 17973 18191 18197
* 51 17178
+ 18181 55
= 18199 18200
spec 17768 17099 17769
spec 18201 17102 18202
subst 18177 18180 17973 18198 18203
refl 17986
law 18205
subst 18176 17984 17973 18204 18206
subst 17990 17991 17978 18174 18207
spec 16447 17973 16448
subst 17977 17986 17978 18208 18209
subst 17977 17978 17110 17983 18210
* 5497 16205
* 5499 16212
= 18213 16445
= 16212 1
* 1 2372
+ 64 18216
* 18217 127
* 5 9710
+ 8846 18219
* 18220 240
= 18221 1
* 64 127
* 18216 127
+ 18223 18224
* 8846 240
* 18219 240
+ 18226 18227
= 18228 1
+ 17099 18224
+ 17120 18227
= 18231 17178
= 18227 1
* 2372 127
* 1 18234
* 9710 240
* 5 18236
= 18237 59
= 18236 1
* 240 127
* 5 18240
* 17 18020
= 18242 70
spec 16279 127 16280
refl 18241
law 18245
subst 18243 18240 17100 18244 18246
spec 17615 127 17621
subst 18239 18241 17101 18247 18248
refl 18235
law 18250
subst 18238 18234 17101 18249 18251
* 18219 1
* 5 17613
= 18253 18254
spec 85 2372 17648
spec 18255 127 18256
subst 18233 18235 17102 18252 18257
refl 18230
law 18259
subst 18232 18224 17102 18258 18260
+ 1 18227
= 18228 18262
spec 17837 127 17838
refl 18225
law 18265
subst 18263 18223 17099 18264 18266
subst 18229 18230 17973 18261 18267
* 18220 1
+ 17835 18253
= 18269 18270
spec 17852 18216 17853
spec 18271 127 18272
subst 18222 18225 17973 18268 18273
= 16212 9567
= 16211 1
+ 1 9567
* 5 18277
* 17 17859
= 18279 1
* 5 9567
+ 59 18281
* 17 2199
+ 69 18283
= 18284 1
+ 64 18281
+ 8846 18283
= 18287 17870
= 18283 1
* 64 240
spec 17837 240 17838
* 69 525
= 18292 9604
refl 554
law 18294
subst 18293 59 64 17882 18295
= 1 18292
spec 84 240 17887
subst 18297 554 18281 18298 18295
subst 18289 554 18290 18296 18299
subst 18289 18290 18216 18291 18300
refl 18286
law 18302
subst 18288 18281 18216 18301 18303
+ 1 18283
= 18284 18305
refl 18282
law 18307
subst 18306 59 64 17882 18308
subst 18285 18286 18217 18304 18309
* 112 8
+ 148 1234
= 18311 18312
all 18313
spec 74 5 3769
spec 18314 1 18315
spec 72 9567 18316
subst 18280 18282 18217 18310 18317
= 16211 70
= 527 1
* 16011 1
= 17923 1
+ 55 5518
= 17926 1
+ 1 5518
= 17930 8
refl 18325
law 18327
subst 18326 5518 9567 17656 18328
+ 1 17652
= 17926 18330
spec 56 1 3769
refl 18323
law 18333
subst 18331 55 1 18332 18334
subst 18324 18325 18277 18329 18335
spec 16413 1 16414
subst 18322 18323 18277 18336 18337
= 527 64
refl 15252
law 18340
subst 18339 241 16011 16060 18341
subst 18320 18321 18277 18338 18342
refl 16204
law 18344
subst 18319 15252 18277 18343 18345
subst 18276 18278 18217 18318 18346
subst 18275 16204 18217 18347 16830
subst 18215 18218 17973 18274 18348
refl 18212
law 18350
subst 18214 16205 17973 18349 18351
* 1 16212
= 16213 18353
refl 16206
law 18355
subst 18354 526 5497 5553 18356
subst 17972 18212 17974 18352 18357
subst 17972 17974 17110 18211 18358
refl 16210
law 18360
subst 17971 16206 17110 18359 18361
subst 16218 17477 17119 17969 18362
subst 16218 17119 17114 17476 18363
subst 17115 16210 17114 18364 18361
* 5 17092
* 1 18366
+ 18367 17784
+ 18216 18368
+ 64 18369
+ 112 127
* 18370 18371
* 17 17123
* 5 18373
+ 18374 17788
+ 18219 18375
+ 8846 18376
+ 127 240
* 18377 18378
= 18379 1
+ 17089 17099
+ 18381 17147
+ 17132 17120
+ 18383 17152
= 18384 1
+ 18383 1
= 18386 17212
spec 17535 17099 17536
spec 18387 17147 18388
subst 18385 17157 17114 17210 18389
* 64 18371
* 18369 18371
+ 18391 18392
* 8846 18378
* 18376 18378
+ 18394 18395
= 18396 1
+ 18381 18392
+ 18383 18395
= 18399 18386
= 18395 1
+ 17091 17102
+ 18402 17224
+ 17134 17122
+ 18404 17229
= 18405 1
+ 18404 1
= 18407 17278
* 112 12079
* 17 18409
+ 18410 5
+ 18411 1
+ 18410 8
= 18412 18413
all 18414
spec 23 17091 3769
spec 18415 17102 18416
spec 18408 17224 18417
subst 18406 17241 17147 17276 18418
* 18216 18371
* 18368 18371
+ 18420 18421
* 18219 18378
* 18375 18378
+ 18423 18424
= 18425 1
+ 18402 18421
+ 18404 18424
= 18428 18407
= 18424 1
+ 17095 17105
+ 18431 17298
+ 17137 17126
+ 18433 17303
= 18434 1
+ 18433 1
= 18436 17346
* 240 17330
* 112 18438
* 17 18439
+ 18440 5
+ 18441 1
+ 18440 8
= 18442 18443
all 18444
spec 23 17095 3769
spec 18445 17105 18446
spec 18437 17298 18447
subst 18435 17322 17224 17344 18448
* 18367 18371
* 17784 18371
+ 18450 18451
* 18374 18378
* 17788 18378
+ 18453 18454
= 18455 1
+ 18431 18451
+ 18433 18454
= 18458 18436
= 18454 1
* 17784 127
+ 17793 18461
* 17788 240
+ 17796 18463
= 18464 1
+ 17097 18461
+ 17139 18463
= 18467 17176
= 18463 1
* 1 18124
* 17787 240
* 5 18471
= 18472 59
= 18471 1
subst 18474 18118 17106 18123 18125
refl 18470
law 18476
subst 18473 18124 17106 18475 18477
spec 17826 127 17827
subst 18469 18470 17107 18478 18479
refl 18466
law 18481
subst 18468 18461 17107 18480 18482
+ 1 18463
= 18464 18484
refl 18462
law 18486
subst 18485 17793 17097 17829 18487
subst 18465 18466 17298 18483 18488
* 17788 128
+ 17796 17824
= 18490 18491
* 112 407
* 17 18493
* 18494 8
* 18494 5
* 18494 1
+ 18496 18497
= 18495 18498
all 18499
spec 74 17784 3769
spec 18500 112 18501
spec 18492 127 18502
subst 18460 18462 17298 18489 18503
refl 18457
law 18505
subst 18459 18451 17298 18504 18506
+ 1 18454
= 18455 18508
= 18453 1
* 18367 112
* 18367 127
+ 18511 18512
* 18374 127
* 18374 240
+ 18514 18515
= 18516 1
+ 17095 18512
+ 17137 18515
= 18519 17174
= 18515 1
* 18366 127
* 1 18522
* 18373 240
* 5 18524
= 18525 59
= 18524 1
* 17092 127
* 5 18528
* 17123 240
* 17 18530
= 18531 70
= 18530 1
* 240 12052
* 525 12079
= 18535 1
* 17100 525
* 17092 1
* 240 16278
= 18538 18539
spec 18033 240 18034
spec 18540 525 18541
* 18240 525
* 18020 608
= 18544 5561
refl 18543
law 18546
subst 18545 18240 17100 18244 18547
= 1 18544
* 18020 1
* 525 5518
= 18550 18551
spec 17602 127 17603
spec 18552 525 18553
subst 18549 18543 18534 18554 18547
subst 18536 18543 18537 18548 18555
subst 18536 18537 17103 18542 18556
* 240 17587
* 525 18038
= 18559 16278
refl 18558
law 18561
subst 18560 17587 12052 18041 18562
* 17123 1
* 525 5560
= 18564 18565
spec 17602 525 17603
spec 18566 127 18567
subst 18533 18558 18534 18563 18568
subst 18533 18534 17103 18557 18569
refl 18529
law 18571
subst 18532 18528 17103 18570 18572
* 18373 1
* 17 18564
= 18574 18575
spec 17619 17092 17620
spec 18576 127 18577
subst 18527 18529 17104 18573 18578
refl 18523
law 18580
subst 18526 18522 17104 18579 18581
* 18374 1
* 5 18574
= 18583 18584
spec 85 18366 17648
spec 18585 127 18586
subst 18521 18523 17105 18582 18587
refl 18518
law 18589
subst 18520 18512 17105 18588 18590
+ 1 18515
= 18516 18592
= 18514 1
* 18366 112
* 1 18595
* 18373 127
* 5 18597
= 18598 59
= 18597 1
* 17092 112
* 5 18601
* 17123 127
* 17 18603
= 18604 70
= 18603 1
* 240 5484
* 525 5486
= 18608 16278
refl 18607
law 18610
subst 18609 5484 5492 5564 18611
spec 18566 112 18567
subst 18606 18607 17568 18612 18613
subst 18606 17568 17093 17608 18614
refl 18602
law 18616
subst 18605 18601 17093 18615 18617
spec 18576 112 18577
subst 18600 18602 17094 18618 18619
refl 18596
law 18621
subst 18599 18595 17094 18620 18622
spec 18585 112 18586
subst 18594 18596 17095 18623 18624
refl 18513
law 18626
subst 18593 18511 17095 18625 18627
subst 18517 18518 18431 18591 18628
* 18374 128
+ 18514 18583
= 18630 18631
* 112 17330
* 17 18633
* 18634 8
* 18634 5
* 18634 1
+ 18636 18637
= 18635 18638
all 18639
spec 74 18367 3769
spec 18640 112 18641
spec 18632 127 18642
subst 18510 18513 18431 18629 18643
refl 18452
law 18645
subst 18509 18450 18431 18644 18646
subst 18456 18457 18432 18507 18647
* 18375 1
+ 18583 17824
= 18649 18650
+ 18634 5
* 18652 1
+ 18637 59
= 18653 18654
all 18655
spec 80 18367 3769
spec 18656 17784 18657
spec 18651 18371 18658
subst 18430 18452 18432 18648 18659
subst 18430 18432 17224 18449 18660
refl 18427
law 18662
subst 18429 18421 17224 18661 18663
+ 1 18424
= 18425 18665
= 18423 1
* 18216 112
+ 18668 18224
* 18219 127
+ 18670 18227
= 18671 1
+ 17091 18224
+ 17134 18227
= 18674 17167
refl 18673
law 18676
subst 18675 18224 17102 18258 18677
= 18671 18262
= 18670 1
* 1 17688
* 9710 127
* 5 18682
= 18683 59
= 18682 1
subst 18685 17682 17090 17687 17689
refl 18681
law 18687
subst 18684 17688 17090 18686 18688
spec 18255 112 18256
subst 18680 18681 17091 18689 18690
refl 18669
law 18692
subst 18679 18668 17091 18691 18693
subst 18672 18673 18402 18678 18694
* 18219 128
+ 18670 18253
= 18696 18697
* 17 12005
* 18699 8
* 18699 5
* 18699 1
+ 18701 18702
= 18700 18703
all 18704
spec 74 18216 3769
spec 18705 112 18706
spec 18698 127 18707
subst 18667 18669 18402 18695 18708
refl 18422
law 18710
subst 18666 18420 18402 18709 18711
subst 18426 18427 18403 18664 18712
* 18376 1
+ 18253 18649
= 18714 18715
+ 18699 5
* 18717 1
+ 18702 59
= 18718 18719
all 18720
spec 80 18216 3769
spec 18721 18368 18722
spec 18716 18371 18723
subst 18401 18422 18403 18713 18724
subst 18401 18403 17147 18419 18725
refl 18398
law 18727
subst 18400 18392 17147 18726 18728
+ 1 18395
= 18396 18730
= 18394 1
+ 17792 18223
+ 17795 18226
= 18734 1
+ 17089 18223
+ 17132 18226
= 18737 17160
refl 18736
law 18739
subst 18738 18223 17099 18264 18740
+ 1 18226
= 18734 18742
refl 18733
law 18744
subst 18743 17792 17089 17839 18745
subst 18735 18736 18381 18741 18746
* 8846 128
+ 17795 17835
= 18748 18749
* 8847 8
* 8847 5
+ 18752 17849
= 18751 18753
all 18754
spec 74 64 3769
spec 18755 112 18756
spec 18750 127 18757
subst 18732 18733 18381 18747 18758
refl 18393
law 18760
subst 18731 18391 18381 18759 18761
subst 18397 18398 18382 18729 18762
* 18377 1
+ 17835 18714
= 18764 18765
spec 17852 18369 17853
spec 18766 18371 18767
subst 18380 18393 18382 18763 18768
subst 18380 18382 17114 18390 18769
* 18370 2540
* 18377 2797
= 18772 18764
+ 1 240
= 402 18774
spec 15 127 3769
spec 18775 112 18776
refl 18771
law 18778
subst 18773 2540 18371 18777 18779
* 1 2797
= 16202 18781
= 16201 1
* 17859 18277
* 17861 17859
= 18785 1
+ 18217 18368
+ 18220 1
+ 18219 1
+ 8846 18789
= 18788 18790
+ 17847 1
+ 8847 8
= 18792 18793
all 18794
spec 23 64 3769
spec 18795 18216 18796
spec 18791 18368 18797
* 2199 18277
+ 18278 18799
* 17787 17859
+ 18279 18801
= 18802 1
+ 18217 18799
+ 18220 18801
= 18805 18788
= 18801 1
+ 17784 18367
+ 17788 1
+ 1 17788
= 18809 18810
spec 15 17784 3769
spec 18811 18367 18812
* 2199 9567
+ 17645 18814
* 17787 2199
+ 17865 18816
= 18817 1
+ 17784 18814
+ 17788 18816
= 18820 18809
= 18816 1
* 5 18068
* 5 17123
* 17 18824
= 18825 1
* 64 17092
spec 17837 17092 17838
* 59 17092
* 69 17123
* 1 17123
= 18830 18831
refl 18829
law 18833
subst 18832 59 64 17882 18834
= 1 18830
spec 84 17092 17887
subst 18836 18829 18823 18837 18834
subst 18826 18829 18827 18835 18838
subst 18826 18827 18367 18828 18839
* 525 9567
* 5 18841
* 608 2199
* 17 18843
= 18844 70
= 18843 1
* 1 18020
* 5 18022
= 18848 59
refl 18847
law 18850
subst 18849 18020 17092 18025 18851
* 9604 240
spec 18089 240 18090
* 16278 240
* 17598 525
= 18856 9604
refl 18855
law 18858
subst 18857 16278 9604 17894 18859
= 1 18856
spec 17601 240 18100
subst 18861 18855 18841 18862 18859
subst 18846 18855 18853 18860 18863
subst 18846 18853 18847 18854 18864
subst 18846 18847 18068 18852 18865
refl 18842
law 18867
subst 18845 18841 18068 18866 18868
spec 17817 9567 17818
subst 18822 18842 18823 18869 18870
subst 18822 18823 18367 18840 18871
refl 18819
law 18873
subst 18821 18814 18367 18872 18874
+ 1 18816
= 18817 18876
refl 18815
law 18878
subst 18877 17645 17784 17900 18879
subst 18818 18819 18808 18875 18880
* 17787 8
+ 17865 17815
= 18882 18883
* 18493 8
* 18493 5
* 18493 1
+ 18886 18887
= 18885 18888
all 18889
spec 74 2199 3769
spec 18890 1 18891
spec 18884 9567 18892
subst 18807 18815 18808 18881 18893
subst 18807 18808 18368 18813 18894
refl 18804
law 18896
subst 18806 18799 18368 18895 18897
+ 1 18801
= 18802 18899
refl 18800
law 18901
subst 18900 18278 18217 18318 18902
subst 18803 18804 18787 18898 18903
spec 17912 18277 17918
subst 18786 18800 18787 18904 18905
subst 18786 18787 18370 18798 18906
* 17859 15252
* 17861 527
= 18909 17910
refl 18908
law 18911
subst 18910 15252 18277 18343 18912
* 1 527
= 16201 18914
refl 15253
law 18916
subst 18915 527 17859 17950 18917
subst 18783 18908 18784 18913 18918
subst 18783 18784 18370 18907 18919
refl 15254
law 18921
subst 18782 15253 18370 18920 18922
subst 16203 18771 18372 18780 18923
subst 16203 18372 17114 18770 18924
subst 16203 17114 16210 18365 18925
subst 16203 16210 15255 17087 18926
mp 15256 16200 18927
mp 15251 3769 18928
intro 18929
gen 18930
mp 15162 15163 18931
intro 18932
dne 18933
mp 15220 3769 18934
intro 18935
gen 18936
mp 15162 15163 18937
intro 18938
dne 18939
mp 15188 3769 18940
intro 18941
gen 18942
mp 15162 15163 18943
intro 18944
dne 18945
intro 18946
intro 18947
intro 18948
gen 18949
gen 18950
gen 18951
gen 18952
gen 18953
mp 2835 15149 18954
intro 18955
intro 12969
mp 2539 3769 18957
spec 181 5 3769
imp 108 10014
imp 1942 18960
spec 10023 1 10024
spec 18961 5 18962
mp 186 18963 3769
mp 204 18964 3769
mp 14868 18959 18965
intro 18966
dne 18967
intro 18968
mp 2616 18958 18969
intro 18970
intro 18971
gen 18972
gen 18973
mp 2622 18956 18974
intro 18975
= 0 364
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 362 18981
imp 18982 89
= 0 329
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
imp 327 18988
imp 18989 89
= 847 240
imp 18991 89
all 18992
imp 18993 89
imp 18994 400
= 402 407
imp 18996 89
all 18997
imp 18998 89
= 408 393
imp 894 562
imp 19001 89
imp 19002 89
imp 19000 19003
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
imp 18999 19017
imp 19018 89
imp 18995 19019
imp 19020 89
imp 588 975
all 19022
all 19023
imp 19024 625
imp 19025 89
imp 19026 89
imp 424 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 638
imp 19036 89
imp 19037 89
imp 19021 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
= 0 660
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 658 19051
imp 19052 89
imp 19053 89
imp 19046 19054
imp 19055 89
imp 19056 89
imp 18990 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 1050 19065
all 19066
imp 19067 89
imp 18983 19068
imp 19069 89
imp 19070 89
imp 18983 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
spec 2533 0 3769
* 51 0
s 19078
= 356 19079
imp 19080 89
all 19081
imp 19082 89
* 1 19079
+ 19084 0
= 0 19085
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
imp 19083 19090
imp 19091 89
* 261 0
s 19093
= 169 19094
imp 19095 89
all 19096
imp 19097 89
* 1 19094
+ 19099 17
= 0 19100
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
imp 19098 19105
imp 19106 89
* 652 0
s 19108
= 651 19109
imp 19110 89
all 19111
imp 19112 89
* 1 19109
+ 19114 18
= 0 19115
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 19113 19120
imp 19121 89
imp 19122 89
imp 3281 19123
imp 19124 89
imp 19125 89
imp 19107 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
all 19132
imp 19133 89
imp 1050 19134
all 19135
imp 19136 89
imp 19092 19137
imp 19138 89
imp 19139 89
imp 19092 19140
imp 19141 89
spec 19074 0 3769
spec 1216 19078 3769
mp 19083 3769 19144
* 0 19079
+ 19146 0
= 0 19147
spec 19087 0 3769
= 1 19147
= 19147 1
+ 0 0
+ 1 0
= 19147 19153
= 19146 1
* 0 51
spec 49 51 3769
= 19146 48
= 19079 193
mul0 51
law 19160
refl 19079
law 19162
subst 19159 19078 0 19161 19163
refl 19146
law 19165
subst 19158 19079 51 19164 19166
subst 19155 19156 0 19157 19167
refl 19147
law 19169
subst 19154 19146 0 19168 19170
subst 19151 19152 0 14803 19171
subst 19150 19147 0 19172 19170
mp 19148 19149 19173
intro 19174
mp 19089 19145 19175
intro 19176
mp 19092 3769 19177
spec 181 1 3769
imp 97 186
imp 1197 19180
all 18961
spec 125 193 3769
spec 19182 0 19183
spec 19181 1 19184
mp 1050 19185 3769
mp 97 19186 12966
mp 180 19179 19187
intro 19188
dne 19189
intro 19190
gen 19191
mp 19136 19178 19192
intro 19193
mp 19139 19178 19194
intro 19195
mp 19142 19143 19196
intro 19197
mp 19076 19077 19198
intro 19199
gen 19200
gen 19201
mp 2537 18976 19202
intro 19203
= 51 417
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 416 19209
imp 19210 89
= 51 300
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
imp 298 19216
imp 19217 89
s 17098
+ 19219 1
= 19220 435
imp 19221 89
all 19222
imp 19223 89
+ 440 17098
= 51 19225
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
imp 19224 19230
imp 19231 89
imp 19218 19232
imp 1197 19233
all 19234
all 19235
imp 19211 89
imp 19236 19237
imp 19238 89
imp 19239 89
imp 19211 19240
imp 19241 89
imp 19242 89
all 19243
imp 19244 89
spec 2399 51 3769
* 51 51
s 19247
= 412 19248
imp 19249 89
all 19250
imp 19251 89
* 1 19248
+ 19253 51
= 51 19254
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
imp 19252 19259
imp 19260 89
* 168 51
s 19262
= 7 19263
imp 19264 89
all 19265
imp 19266 89
* 1 19263
+ 19268 5
= 51 19269
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
imp 19267 19274
imp 19275 89
s 17088
+ 19277 1
* 433 51
s 19279
= 19278 19280
imp 19281 89
all 19282
imp 19283 89
* 1 19280
+ 19285 17088
= 51 19286
imp 19287 89
all 19288
imp 19289 89
imp 19290 89
imp 19284 19291
imp 19292 89
imp 19276 19293
imp 1197 19294
all 19295
all 19296
imp 19261 89
imp 19297 19298
imp 19299 89
imp 19300 89
imp 19261 19301
imp 19302 89
spec 19243 51 3769
+ 411 0
= 19305 19248
spec 19250 0 3769
= 19305 1
+ 51 51
= 1 19248
= 19248 1
= 1 19309
= 19309 1
+ 51 0
s 19314
= 19315 193
refl 19315
law 19317
subst 19316 19314 51 14705 19318
addS 51 0
law 19320
subst 19313 19315 411 19319 19321
refl 19309
law 19323
subst 19312 19309 411 19322 19324
= 19248 193
spec 56 51 3769
refl 19248
law 19328
subst 19326 19247 51 19327 19329
subst 19311 411 19309 19325 19330
subst 19310 19248 19309 19331 19329
+ 19309 0
add0 19309
law 19334
= 19305 19153
refl 19305
law 19337
subst 19336 411 19309 19325 19338
subst 19308 19333 19309 19335 19339
subst 19308 19309 19248 19332 19340
mp 19306 19307 19341
intro 19342
mp 19252 3769 19343
* 0 19248
+ 19345 51
= 51 19346
spec 19256 0 3769
= 1 19346
= 19346 1
+ 0 51
spec 3 51 3769
+ 1 51
= 19346 19353
= 19345 1
* 0 19309
spec 49 19309 3769
= 19345 48
refl 19345
law 19359
subst 19358 19248 19309 19331 19360
subst 19355 19356 0 19357 19361
refl 19346
law 19363
subst 19354 19345 0 19362 19364
subst 19350 19351 51 19352 19365
subst 19349 19346 51 19366 19364
mp 19347 19348 19367
intro 19368
mp 19258 19344 19369
intro 19370
mp 19261 3769 19371
= 2 17
imp 19373 89
all 19374
imp 19375 89
= 372 0
imp 19377 89
all 19378
imp 19379 89
imp 97 10014
imp 19380 19381
spec 10023 0 10024
spec 19382 5 19383
mp 1197 19384 3769
spec 97 5 3769
mp 19376 19385 19386
mp 14868 18959 19387
intro 19388
dne 19389
intro 19390
intro 19391
gen 19392
gen 19393
mp 19297 3769 19394
mp 19261 19395 19371
intro 19396
mp 19300 19372 19397
intro 19398
mp 19303 19304 19399
intro 19400
mp 19245 19246 19401
intro 19402
gen 19403
mp 2402 19204 19404
intro 19405
imp 2155 7408
imp 19407 89
imp 19408 89
imp 371 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
= 1784 0
imp 19418 89
all 19419
imp 19420 89
imp 19421 400
= 2 608
imp 19423 89
all 19424
imp 19425 89
= 2115 955
imp 1830 2268
imp 19428 89
imp 19429 89
imp 19427 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
imp 19426 19444
imp 19445 89
imp 19422 19446
imp 19447 89
imp 1197 3256
all 19449
all 19450
imp 19451 1680
imp 19452 89
imp 19453 89
imp 424 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
imp 19462 638
imp 19463 89
imp 19464 89
imp 19448 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 1018
imp 19474 89
imp 19475 89
imp 19417 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 2353 679
all 19484
imp 19485 89
imp 2349 19486
imp 19487 89
imp 19488 89
imp 371 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
imp 1050 831
all 19498
imp 19499 89
imp 2155 19500
imp 19501 89
imp 19502 89
imp 371 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
all 19509
imp 19510 89
= 847 0
imp 19512 89
all 19513
imp 19514 89
imp 19515 400
= 2 407
imp 19517 89
all 19518
imp 19519 89
= 2115 393
imp 894 2268
imp 19522 89
imp 19523 89
imp 19521 19524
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
imp 19520 19538
imp 19539 89
imp 19516 19540
imp 19541 89
imp 1197 975
all 19543
all 19544
imp 19545 1680
imp 19546 89
imp 19547 89
imp 424 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
imp 19556 638
imp 19557 89
imp 19558 89
imp 19542 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 1018
imp 19568 89
imp 19569 89
imp 19511 19570
imp 19571 89
imp 19572 89
all 19573
imp 19574 89
imp 19575 89
all 19576
imp 19577 89
imp 19497 19578
imp 392 3195
all 19580
imp 19581 89
imp 388 19582
imp 19583 89
imp 19584 89
imp 371 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 709 7491
all 19594
imp 19595 89
imp 705 19596
imp 19597 89
imp 19598 89
imp 371 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
= 2403 525
imp 19608 89
all 19609
imp 19610 89
imp 19611 400
= 853 584
imp 19613 89
all 19614
imp 19615 89
= 858 902
imp 2448 933
imp 19618 89
imp 19619 89
imp 19617 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19616 19634
imp 19635 89
imp 19612 19636
imp 19637 89
imp 959 2485
all 19639
all 19640
imp 19641 994
imp 19642 89
imp 19643 89
imp 424 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 638
imp 19653 89
imp 19654 89
imp 19638 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
all 19661
imp 19662 89
imp 19663 1018
imp 19664 89
imp 19665 89
imp 19607 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 19593 19674
all 19675
imp 392 4391
all 19677
imp 19678 89
imp 388 19679
imp 19680 89
imp 19681 89
imp 371 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 5013 812
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 668
imp 19699 89
imp 19700 89
imp 336 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 709 19709
all 19710
imp 19711 89
imp 705 19712
imp 19713 89
imp 19714 89
imp 371 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
imp 5110 1008
imp 19724 89
imp 19725 89
all 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 1018
imp 19732 89
imp 19733 89
imp 19723 19734
imp 19735 89
imp 19736 89
all 19737
imp 19738 89
imp 19739 89
all 19740
imp 19741 89
imp 19690 19742
all 19743
all 19744
spec 1033 17 3769
spec 19745 5 19746
spec 19676 0 19747
spec 19579 1 19748
mp 2367 19749 3769
= 5 51
= 17 51
+ 0 5
= 19753 1
= 19753 2
imp 19567 1692
= 2403 0
imp 19757 89
all 19758
imp 19759 89
imp 19760 400
= 2 584
imp 19762 89
all 19763
imp 19764 89
= 2115 902
imp 2448 2268
imp 19767 89
imp 19768 89
imp 19766 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
imp 19765 19783
imp 19784 89
imp 19761 19785
imp 19786 89
imp 19787 2322
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 19795 1692
all 19796
spec 2333 127 3769
spec 19797 112 19798
spec 19756 1 19799
mp 19473 19800 3769
refl 2
law 19802
subst 19755 1 51 19801 19803
subst 19754 19351 51 19352 19804
imp 1046 19500
imp 19806 89
imp 19807 89
imp 371 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
all 19814
imp 19815 89
imp 19816 191
imp 4757 1152
imp 19818 89
imp 19819 89
all 19820
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
imp 19825 668
imp 19826 89
imp 19827 89
imp 336 19828
imp 19829 89
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 1050 19836
all 19837
imp 19838 89
imp 1046 19839
imp 19840 89
imp 19841 89
imp 371 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 19850 191
all 19851
spec 1188 127 3769
spec 19852 112 19853
spec 19817 5 19854
mp 19417 19855 3769
subst 5710 5 0 19856 6009
subst 5572 2 51 19805 19857
subst 5571 8 51 19858 3769
intro 19859
mp 19474 3769 7159
intro 19861
dne 19862
mp 1017 19860 19863
intro 19864
mp 19473 3769 3769
intro 19866
intro 19867
mp 19474 3769 19868
intro 19869
dne 19870
mp 19473 19865 19871
intro 19872
mp 19475 3769 3769
intro 19874
intro 19875
mp 19477 3769 19876
intro 19877
dne 19878
mp 19475 19873 19879
intro 19880
mp 19417 3769 3769
intro 19882
intro 19883
mp 19477 3769 19884
intro 19885
dne 19886
mp 19417 19881 19887
intro 19888
mp 19478 19889 3769
mp 19752 3769 19890
intro 19891
gen 19892
mp 19480 3769 19893
intro 19894
dne 19895
mp 19751 3769 19896
intro 19897
gen 19898
mp 19483 19750 19899
intro 19900
dne 19901
intro 19902
gen 19903
gen 19904
gen 19905
mp 2371 19406 19906
intro 19907
= 357 1
= 357 55
imp 1197 3669
all 19911
all 19912
imp 19913 1680
imp 19914 89
imp 19915 89
imp 424 19916
imp 19917 89
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 19924 1692
spec 2230 112 3769
spec 19925 1 19926
mp 2319 19927 3769
refl 55
law 19929
subst 19910 1 51 19928 19930
subst 19909 19247 51 19327 19931
imp 2235 2113
imp 2265 2176
imp 19934 89
imp 19935 89
imp 2241 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
all 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 2240 19950
imp 19951 89
imp 19933 19952
imp 19953 89
= 3598 0
imp 19955 89
all 19956
imp 19957 89
imp 19958 7223
= 2 525
imp 19960 89
all 19961
imp 19962 89
= 2115 584
imp 2167 10539
imp 19965 89
imp 19966 89
imp 3632 19967
imp 19968 89
imp 19969 89
imp 19964 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19963 19984
imp 19985 89
imp 19959 19986
imp 19987 89
imp 19958 191
imp 2167 1947
imp 19990 89
imp 19991 89
imp 3632 19992
imp 19993 89
imp 19994 89
imp 19964 19995
imp 19996 89
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
all 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 19963 20009
imp 20010 89
imp 19989 20011
imp 20012 89
imp 20013 5768
imp 19988 20014
imp 19421 191
imp 1830 19992
imp 20017 89
imp 20018 89
imp 19427 20019
imp 20020 89
imp 20021 89
all 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 19426 20033
imp 20034 89
imp 20016 20035
imp 20036 89
imp 20037 104
imp 19448 20038
all 20039
imp 13577 191
imp 894 2073
imp 20042 89
imp 20043 89
imp 13583 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 20055 89
all 20056
imp 20057 89
imp 13582 20058
imp 20059 89
imp 20041 20060
imp 20061 89
imp 20062 104
imp 13604 20063
all 20064
all 20065
spec 2099 127 3769
spec 20066 0 20067
spec 20040 5 20068
spec 20015 51 20069
mp 2289 20070 3769
spec 2197 127 3769
mp 19954 20071 20072
subst 7226 5 51 20073 7290
subst 7224 55 51 19932 20074
subst 5571 59 51 20075 3769
intro 20076
mp 2320 3769 7297
intro 20078
dne 20079
mp 637 20077 20080
intro 20081
mp 2319 3769 3769
intro 20083
intro 20084
mp 2320 3769 20085
intro 20086
dne 20087
mp 2319 20082 20088
intro 20089
mp 2321 3769 3769
intro 20091
intro 20092
mp 2323 3769 20093
intro 20094
dne 20095
mp 2321 20090 20096
intro 20097
mp 2289 3769 3769
intro 20099
intro 20100
mp 2323 3769 20101
intro 20102
dne 20103
mp 2289 20098 20104
intro 20105
mp 2324 20106 3769
mp 19752 3769 20107
intro 20108
gen 20109
mp 2326 3769 20110
intro 20111
dne 20112
mp 19751 3769 20113
intro 20114
gen 20115
mp 2329 3769 20116
intro 20117
dne 20118
intro 20119
gen 20120
gen 20121
gen 20122
mp 2334 19908 20123
intro 20124
= 239 9905
imp 20126 89
all 20127
imp 20128 89
+ 9910 127
= 112 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
imp 20129 20135
imp 20136 89
imp 11077 5571
imp 20137 20138
= 169 11029
imp 20140 89
all 20141
imp 20142 89
+ 11034 17
= 127 20144
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
imp 20143 20149
imp 20150 89
= 7 11029
imp 20152 89
all 20153
imp 20154 89
+ 11034 5
= 127 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20155 20161
imp 20162 89
imp 20163 104
imp 20151 20164
all 20165
= 525 341
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 340 20171
imp 20172 89
imp 20173 104
imp 10995 20174
all 20175
all 20176
all 20177
spec 354 5 3769
spec 20178 1 20179
spec 352 0 20180
spec 20166 17 20181
spec 20139 51 20182
mp 1046 20183 3769
mp 424 20184 3769
intro 20185
mp 1046 3769 3769
intro 20187
intro 20188
mp 2218 3769 20189
intro 20190
dne 20191
mp 1046 20186 20192
intro 20193
mp 2217 3769 3769
intro 20195
intro 20196
mp 2218 3769 20197
intro 20198
dne 20199
mp 2217 20194 20200
intro 20201
mp 2219 3769 3769
intro 20203
intro 20204
mp 2221 3769 20205
intro 20206
dne 20207
mp 2219 20202 20208
intro 20209
mp 2221 3769 10251
intro 20211
dne 20212
mp 424 20210 20213
intro 20214
mp 2222 20215 3769
mp 19752 3769 20216
intro 20217
gen 20218
mp 2224 3769 20219
intro 20220
dne 20221
mp 19751 3769 20222
intro 20223
gen 20224
mp 2227 3769 20225
intro 20226
dne 20227
intro 20228
gen 20229
gen 20230
mp 2231 20125 20231
intro 20232
imp 1197 2113
= 2115 240
imp 2565 2176
imp 20236 89
imp 20237 89
imp 20235 20238
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 19376 20252
imp 20253 89
imp 20234 20254
imp 20255 89
* 55 51
= 20257 1
= 19753 5
+ 0 17
= 20260 17
= 20257 5
imp 19380 2113
= 2 112
imp 20264 89
all 20265
imp 20266 89
= 2115 525
imp 1897 2176
imp 20269 89
imp 20270 89
imp 20268 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
all 20283
imp 20284 89
imp 20267 20285
imp 20286 89
imp 20263 20287
imp 20288 89
imp 20262 20289
imp 1740 20290
imp 1212 20291
imp 1778 20292
imp 20261 20293
= 2115 112
= 239 0
imp 20296 89
all 20297
imp 20298 89
imp 20299 2113
= 2 127
imp 20301 89
all 20302
imp 20303 89
= 2115 608
imp 2021 2176
imp 20306 89
imp 20307 89
imp 20305 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20304 20322
imp 20323 89
imp 20300 20324
imp 20325 89
imp 2169 20326
imp 553 20327
imp 2167 20328
imp 14923 20329
imp 20295 20330
all 20331
+ 0 127
= 20333 127
imp 2119 625
imp 20335 89
imp 20336 89
imp 424 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
all 20343
imp 20344 89
imp 2169 19954
imp 20345 20346
imp 2167 20347
imp 2143 20348
imp 20334 20349
all 20350
all 20351
imp 19958 2113
imp 3632 2176
imp 20354 89
imp 20355 89
imp 19964 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 19963 20370
imp 20371 89
imp 20353 20372
imp 20373 89
imp 2169 20374
imp 553 20375
imp 2167 20376
imp 2565 20377
imp 20235 20378
all 20379
all 20380
all 20381
imp 19421 1789
imp 2167 1836
imp 20384 89
imp 20385 89
imp 1830 20386
imp 20387 89
imp 20388 89
imp 19427 20389
imp 20390 89
imp 20391 89
all 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
imp 20397 89
all 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
imp 19426 20403
imp 20404 89
imp 20383 20405
imp 20406 89
imp 1926 20407
imp 553 20408
imp 2167 20409
imp 1897 20410
imp 20268 20411
all 20412
all 20413
all 20414
all 20415
spec 15117 0 15118
spec 20416 51 20417
spec 20382 5 20418
spec 20352 1 20419
spec 20332 51 20420
spec 20294 1 20421
spec 3 5 3769
mp 20259 20422 20423
mp 1638 20424 3769
mp 1212 20425 3769
mp 1638 20426 3769
* 357 51
= 20428 1
= 20428 52
refl 20257
law 20431
subst 20430 55 1 18332 20432
subst 20429 52 1 15134 20433
mp 20258 20427 20434
mp 20256 3769 20435
intro 20436
gen 20437
mp 1677 14864 20438
intro 20439
dne 20440
gen 20441
mp 2198 20233 20442
intro 20443
spec 181 525 3769
= 5529 5
imp 20446 89
all 20447
imp 20448 89
= 847 5
imp 20450 89
all 20451
imp 20452 89
imp 20449 20453
imp 14159 20454
= 2403 5
imp 20456 89
all 20457
imp 20458 89
imp 108 20459
imp 5655 20460
all 20461
spec 125 526 3769
spec 20462 240 20463
spec 20455 525 20464
mp 1788 20465 3769
spec 1792 112 3769
mp 1862 20467 3769
intro 20468
mp 1794 20466 20469
mp 15046 20445 20470
intro 20471
dne 20472
intro 20473
mp 1790 3769 20474
+ 407 525
= 20476 584
imp 16170 9000
imp 20478 89
imp 20479 89
imp 517 20480
imp 20481 89
imp 20482 89
imp 3632 20483
imp 20484 89
imp 20485 89
imp 20477 20486
imp 20487 89
imp 20488 89
all 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
spec 1854 112 3769
+ 608 240
= 20499 407
= 1784 492
imp 20501 89
all 20502
imp 20503 89
+ 497 608
= 17 20505
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
imp 20504 20510
imp 20511 89
imp 20512 89
imp 490 20513
imp 20514 89
imp 20515 89
imp 424 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 16632 89
imp 15160 20525
imp 20526 89
imp 20527 89
imp 2659 20528
imp 20529 89
imp 20530 89
imp 20524 20531
imp 20532 89
imp 20533 89
imp 20500 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
spec 20495 17 3769
= 13410 608
= 3598 1996
imp 20545 89
all 20546
imp 20547 89
+ 2001 525
= 17 20549
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 20548 20554
imp 20555 89
imp 20556 89
imp 1994 20557
imp 20558 89
imp 20559 89
imp 424 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 20565 89
all 20566
imp 20567 89
imp 16559 89
imp 20345 20569
imp 20570 89
imp 20571 89
imp 1897 20572
imp 20573 89
imp 20574 89
imp 20568 20575
imp 20576 89
imp 20577 89
imp 20544 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
spec 20540 5 3769
spec 20581 1 3769
mp 1862 3769 3769
mp 1897 3769 3769
mp 1924 3769 3769
mp 553 3769 3769
mp 1926 20589 3769
intro 20590
mp 1946 20588 20591
intro 20592
mp 1949 20587 20593
intro 20594
mp 1952 20586 20595
intro 20596
mp 1955 20585 20597
intro 20598
mp 20583 20584 20599
intro 20600
mp 20542 20543 20601
intro 20602
mp 20497 20498 20603
intro 20604
intro 20605
mp 1857 20475 20606
intro 20607
intro 20608
intro 20609
intro 20610
intro 20611
intro 20612
gen 20613
gen 20614
gen 20615
gen 20616
gen 20617
gen 20618
gen 20619
mp 2112 20444 20620
intro 20621
imp 553 89
all 20623
spec 1678 17 3769
= 69 193
imp 20626 89
all 20627
= 59 0
imp 20629 89
spec 198 59 3769
= 0 59
imp 1225 12961
spec 189 0 3769
spec 20633 59 20634
= 356 148
imp 20636 89
all 20637
imp 20638 89
imp 1225 20639
imp 1438 20640
spec 1232 5 3769
spec 20641 1 20642
imp 16127 1225
spec 1753 525 3769
spec 20644 5 20645
mp 2045 20646 3769
mp 1221 20643 20647
imp 20345 1225
spec 1753 112 3769
spec 20649 1 20650
mp 553 20651 3769
mp 1225 20648 20652
mp 1229 20635 20653
= 1 69
subst 20655 59 0 3769 7290
mp 20632 20654 20656
intro 20657
mp 20630 20631 20658
= 525 240
* 525 193
* 240 193
= 20661 20662
* 608 193
= 20664 20661
= 608 525
imp 20665 20666
* 407 193
= 20668 221
= 407 5
imp 20669 20670
all 20671
spec 229 525 3769
spec 20672 240 20673
spec 20667 1 20674
= 5560 16278
* 608 1313
= 20677 1
* 240 69
* 1313 608
= 20680 1
* 69 240
* 1313 525
= 20683 1
* 525 1313
= 1 20685
= 20685 1
* 240 8846
* 525 8847
= 20689 1
* 5 16262
* 17 5484
= 20692 70
refl 20691
law 20694
subst 20693 16262 16232 16281 20695
* 2372 17
spec 17615 17 17621
* 5517 17
* 16263 112
= 20700 3547
refl 20699
law 20702
subst 20701 5517 2372 17627 20703
= 1 20700
spec 17634 17 17635
subst 20705 20699 20688 20706 20703
subst 20690 20699 20697 20704 20707
subst 20690 20697 20691 20698 20708
subst 20690 20691 17120 20696 20709
= 20685 16278
= 1234 3547
spec 66 17 3769
spec 20712 5 20713
refl 20679
law 20715
subst 20711 69 8846 20714 20716
subst 20687 20688 17120 20710 20717
subst 20686 20679 17120 20718 20716
* 17 1234
= 17849 20720
spec 17619 17 17620
spec 20721 240 20722
= 20683 9604
refl 20682
law 20725
subst 20724 69 8846 20714 20726
subst 20684 18226 17120 20723 20727
subst 20684 17120 20679 20719 20728
= 1 20683
= 13999 407
+ 407 240
= 20732 584
* 1234 525
= 20734 127
imp 15160 20735
imp 16557 20736
imp 16631 20737
imp 20733 20738
imp 16605 20739
+ 584 525
= 20741 955
= 847 1805
imp 20743 89
all 20744
imp 20745 89
+ 1810 407
= 17 20747
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
imp 20746 20752
imp 20753 89
imp 20754 89
imp 1803 20755
imp 20756 89
imp 20757 89
imp 424 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
all 20764
imp 20765 89
= 8998 240
imp 16170 20767
imp 930 20768
imp 20766 20769
imp 20742 20770
imp 16679 20771
all 20772
+ 955 608
= 20774 393
imp 16127 1832
imp 7540 20776
imp 894 20777
imp 20775 20778
imp 16729 20779
all 20780
all 20781
= 584 0
imp 16741 20783
* 59 483
= 20785 17
imp 20786 89
imp 553 20787
imp 20788 89
imp 20789 89
imp 9063 20790
imp 20791 89
imp 20792 89
imp 758 20793
imp 20794 89
imp 20795 89
imp 16747 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 16746 20810
imp 20811 89
imp 20784 20812
imp 20813 89
imp 553 16503
imp 7697 20815
imp 2448 20816
imp 16501 20817
imp 20814 20818
all 20819
all 20820
all 20821
= 4690 483
imp 20823 89
all 20824
imp 20825 89
imp 20826 1789
= 9120 409
imp 20828 89
all 20829
imp 20830 89
= 9125 454
imp 9150 1836
imp 20833 89
imp 20834 89
imp 4736 20835
imp 20836 89
imp 20837 89
imp 20832 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
all 20847
imp 20848 89
imp 20849 89
all 20850
imp 20851 89
imp 20831 20852
imp 20853 89
imp 20827 20854
imp 20855 89
imp 8035 1927
imp 1098 20857
imp 16575 20858
imp 20856 20859
all 20860
all 20861
all 20862
all 20863
imp 11193 1789
imp 4992 1839
imp 20866 89
imp 20867 89
imp 11199 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 11198 20882
imp 20883 89
imp 20865 20884
imp 20885 89
= 1861 409
imp 482 1928
imp 20887 20888
imp 20886 20889
all 20890
all 20891
all 20892
all 20893
all 20894
spec 1937 407 3769
spec 20895 608 20896
spec 20864 240 20897
spec 20822 127 20898
spec 20782 112 20899
spec 20773 17 20900
spec 20740 5 20901
mp 16531 20902 3769
mp 20731 20903 3769
mp 16557 20904 3769
mp 2021 20905 3769
mp 2589 20906 3769
subst 20730 20682 112 20907 20726
subst 8686 20682 20679 20729 20908
imp 16494 16569
imp 7697 16581
imp 20911 89
imp 20912 89
imp 2448 20913
imp 20914 89
imp 20915 89
imp 16501 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 20921 89
all 20922
imp 20923 89
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
all 20928
imp 20929 89
imp 16500 20930
imp 20931 89
imp 20910 20932
imp 20933 89
imp 16568 16643
imp 8035 16655
imp 20936 89
imp 20937 89
imp 1098 20938
imp 20939 89
imp 20940 89
imp 16575 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
all 20953
imp 20954 89
imp 16574 20955
imp 20956 89
imp 20935 20957
imp 20958 89
* 1234 608
= 20960 127
imp 15160 20961
imp 16557 20962
imp 16631 20963
imp 20733 20964
imp 20959 20965
imp 16642 16693
imp 8238 16705
imp 20968 89
imp 20969 89
imp 482 20970
imp 20971 89
imp 20972 89
imp 16649 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 16648 20987
imp 20988 89
imp 20967 20989
imp 20990 89
= 1831 240
imp 16170 20992
imp 930 20993
imp 20766 20994
imp 20742 20995
imp 20991 20996
all 20997
imp 16692 20783
imp 8779 20790
imp 21000 89
imp 21001 89
imp 3122 21002
imp 21003 89
imp 21004 89
imp 16699 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
all 21011
imp 21012 89
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
all 21017
imp 21018 89
imp 16698 21019
imp 21020 89
imp 20999 21021
imp 21022 89
imp 16127 16503
imp 7540 21024
imp 894 21025
imp 20775 21026
imp 21023 21027
all 21028
all 21029
= 955 0
imp 16741 21031
* 59 409
= 21033 17
imp 21034 89
imp 553 21035
imp 21036 89
imp 21037 89
imp 9063 21038
imp 21039 89
imp 21040 89
imp 758 21041
imp 21042 89
imp 21043 89
imp 16747 21044
imp 21045 89
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
all 21056
imp 21057 89
imp 16746 21058
imp 21059 89
imp 21032 21060
imp 21061 89
imp 553 16577
imp 7697 21063
imp 2448 21064
imp 16501 21065
imp 21062 21066
all 21067
all 21068
all 21069
spec 20864 525 20897
spec 21070 127 21071
spec 21030 112 21072
spec 20998 17 21073
spec 20966 5 21074
mp 20934 21075 3769
mp 20731 21076 3769
mp 16557 21077 3769
mp 2021 21078 3769
mp 2589 21079 3769
subst 20681 112 20679 20909 21080
= 1 20680
* 8846 525
spec 20721 525 20722
= 20680 5561
refl 18292
law 21086
subst 21085 69 8846 20714 21087
subst 20681 21083 18219 21084 21088
subst 21082 18292 18219 21089 21087
* 525 8846
* 608 8847
= 21092 1
* 5 16263
* 17 16265
= 21095 70
refl 21094
law 21097
subst 21096 16263 9710 16272 21098
* 2199 17
spec 17817 17 17818
* 17652 17
* 17927 112
= 21103 3547
refl 21102
law 21105
subst 21104 17652 2199 17933 21106
= 1 21103
spec 18076 17 18077
subst 21108 21102 21091 21109 21106
subst 21093 21102 21100 21107 21110
subst 21093 21100 21094 21101 21111
subst 21093 21094 18219 21099 21112
= 20677 5560
* 525 69
refl 21115
law 21116
subst 21114 69 8846 20714 21117
subst 20678 21091 18219 21113 21118
subst 20678 18219 18292 21090 21119
subst 20678 18292 20679 21081 21120
subst 20676 69 193 3769 21121
mp 20663 20675 21122
mp 20660 3769 21123
intro 21124
gen 21125
mp 20628 20659 21126
intro 21127
dne 21128
mp 8621 3769 21129
intro 21130
gen 21131
mp 20624 20625 21132
intro 21133
dne 21134
mp 8620 3769 21135
intro 21136
gen 21137
mp 15162 15163 21138
intro 21139
dne 21140
mp 7981 3769 21141
intro 21142
gen 21143
mp 15162 15163 21144
intro 21145
dne 21146
mp 37 3769 21147
intro 21148
gen 21149
mp 1984 13843 21150
intro 21151
dne 21152
mp 104 3769 21153
intro 21154
spec 14773 1 14774
mp 1980 21156 3769
mp 2094 21157 3769
subst 4048 1 0 21158 4090
subst 5768 0 1 21159 14777
mp 104 3769 21160
intro 21161
mp 13822 21155 21162
intro 21163
dne 21164
intro 21165
intro 21166
gen 21167
gen 21168
gen 21169
gen 21170
mp 2100 20622 21171
intro 21172
mp 1943 3769 3769
intro 21174
intro 21175
mp 1970 3769 21176
intro 21177
dne 21178
mp 1942 21179 3769
intro 21180
intro 21181
gen 21182
gen 21183
gen 21184
mp 1976 21173 21185
intro 21186
mp 1857 3769 3769
intro 21188
intro 21189
mp 1859 3769 21190
intro 21191
dne 21192
mp 1794 21193 20469
= 20682 112
= 20683 127
* 8844 608
= 21197 240
* 18240 407
= 21199 525
* 18020 584
= 21201 1
= 2403 1805
imp 21203 89
all 21204
imp 21205 89
+ 1810 584
= 17 21207
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 21206 21212
imp 21213 89
imp 21214 89
imp 1803 21215
imp 21216 89
imp 21217 89
imp 424 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
= 1052 869
imp 21227 89
all 21228
imp 21229 89
+ 874 955
= 17 21231
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
imp 21230 21236
imp 21237 89
imp 21238 89
imp 866 21239
imp 21240 89
imp 21241 89
imp 424 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
all 21248
imp 21249 89
imp 866 8901
imp 21251 89
imp 21252 89
imp 424 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 21261 8843
imp 21250 21262
imp 2420 8941
imp 21264 89
imp 21265 89
imp 424 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
imp 21274 104
imp 8035 21275
all 21276
spec 1782 955 3769
spec 21277 525 21278
spec 21263 17 21279
mp 21226 21280 3769
mp 1830 21281 3769
refl 525
law 21283
subst 11087 525 17 21282 21284
* 9567 584
= 21286 112
= 1 525
= 847 905
imp 21289 89
all 21290
imp 21291 89
+ 910 407
= 17 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 21292 21298
imp 21299 89
imp 21300 89
imp 901 21301
imp 21302 89
imp 21303 89
imp 424 21304
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 1803 8819
imp 21313 89
imp 21314 89
imp 424 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 21323 8622
imp 21226 21324
imp 21261 104
imp 7697 21326
all 21327
spec 1782 584 3769
spec 21328 240 21329
spec 21325 5 21330
mp 21312 21331 3769
mp 930 21332 3769
refl 240
law 21334
subst 21288 240 5 21333 21335
* 70 584
= 21337 112
imp 8663 89
imp 1994 21339
imp 21340 89
imp 21341 89
imp 424 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
= 847 492
imp 21351 89
all 21352
imp 21353 89
+ 497 407
= 17 21355
imp 21356 89
all 21357
imp 21358 89
imp 21359 89
imp 21354 21360
imp 21361 89
imp 21362 89
imp 490 21363
imp 21364 89
imp 21365 89
imp 424 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
all 21372
imp 21373 89
imp 16084 5483
imp 21374 21375
imp 901 8278
imp 21377 89
imp 21378 89
imp 424 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 21387 104
imp 930 21388
all 21389
spec 1782 608 3769
spec 21390 127 21391
spec 21376 1 21392
mp 21350 21393 3769
imp 1456 449
all 21395
all 21396
* 261 5
s 21398
= 239 21399
imp 21400 89
all 21401
imp 21402 89
* 1 21399
+ 21404 127
= 17 21405
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 21403 21410
imp 21411 89
imp 21412 89
imp 21397 21413
imp 21414 89
imp 21415 89
imp 424 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
+ 584 608
= 858 21425
+ 1 127
+ 1 407
= 21427 21428
= 127 407
imp 21429 21430
= 18774 13
= 240 5
imp 21432 21433
all 21434
spec 46 112 3769
spec 21435 608 21436
spec 21431 584 21437
+ 955 127
= 21439 1
+ 955 407
= 1 21441
refl 21425
law 21443
subst 21442 21425 955 3769 21444
subst 21440 955 21425 21445 3769
mp 21426 21438 21446
subst 21424 112 608 21447 3769
mp 16127 21394 21448
subst 5482 127 1 21449 7002
subst 21338 1 127 21450 3769
subst 21287 5 240 21336 21451
subst 21202 17 525 21285 21452
intro 21453
mp 1832 3769 3769
intro 21455
intro 21456
mp 1834 3769 21457
intro 21458
dne 21459
mp 1832 21454 21460
intro 21461
intro 20589
intro 21463
mp 1834 3769 21464
intro 21465
dne 21466
mp 553 21462 21467
intro 21468
mp 1835 3769 3769
intro 21470
intro 21471
mp 1837 3769 21472
intro 21473
dne 21474
mp 1835 21469 21475
intro 21476
mp 930 3769 3769
intro 21478
intro 21479
mp 1837 3769 21480
intro 21481
dne 21482
mp 930 21477 21483
intro 21484
mp 1838 3769 3769
intro 21486
intro 21487
mp 1840 3769 21488
intro 21489
dne 21490
mp 1838 21485 21491
intro 21492
mp 1830 3769 3769
intro 21494
intro 21495
mp 1840 3769 21496
intro 21497
dne 21498
mp 1830 21493 21499
intro 21500
mp 1841 3769 3769
intro 21502
intro 21503
mp 1843 3769 21504
intro 21505
dne 21506
mp 1841 21501 21507
intro 21508
mp 1795 3769 3769
intro 21510
intro 21511
mp 1843 3769 21512
intro 21513
dne 21514
mp 1795 21509 21515
intro 21516
mp 1844 21517 3769
mp 21200 3769 21518
intro 21519
gen 21520
mp 1846 3769 21521
intro 21522
dne 21523
mp 21198 3769 21524
intro 21525
gen 21526
mp 1849 3769 21527
intro 21528
dne 21529
mp 21196 3769 21530
intro 21531
gen 21532
mp 1852 3769 21533
intro 21534
dne 21535
mp 21195 3769 21536
intro 21537
gen 21538
mp 1855 21194 21539
intro 21540
dne 21541
intro 21542
intro 21543
intro 21544
intro 21545
intro 21546
gen 21547
gen 21548
gen 21549
gen 21550
gen 21551
gen 21552
gen 21553
mp 1938 21187 21554
intro 21555
imp 4223 449
all 21557
all 21558
imp 21559 4255
imp 21560 89
imp 21561 89
imp 424 21562
imp 21563 89
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 21559 9484
imp 21571 89
imp 21572 89
imp 424 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
imp 21578 89
all 21579
imp 21580 89
imp 21581 104
imp 21570 21582
all 21583
all 21584
imp 1782 21585
all 21586
imp 1691 104
imp 2167 21588
all 21589
all 21590
ind 1782
spec 1693 1 3769
mp 1691 21593 3769
subst 4048 1 51 21594 4090
spec 1693 5 3769
mp 2167 21596 3769
subst 5768 51 1 21595 21597
intro 21598
intro 21599
gen 21600
gen 21601
mp 21591 21592 21602
= 17 266
imp 21604 89
imp 553 21605
imp 21606 89
imp 21607 89
all 21608
imp 4416 449
all 21610
all 21611
imp 21612 9555
imp 21613 89
imp 21614 89
imp 424 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
all 21621
imp 21622 89
= 5 249
imp 21624 89
imp 20345 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 21623 21630
spec 1750 17 3769
spec 21631 5 21632
mp 21570 21633 3769
= 17 249
imp 21635 89
imp 20345 21636
imp 21637 89
imp 21638 89
all 21639
imp 21612 9624
imp 21641 89
imp 21642 89
imp 424 21643
imp 21644 89
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 5344 449
all 21652
all 21653
imp 21654 9651
imp 21655 89
imp 21656 89
imp 424 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
= 5 15252
imp 21666 89
imp 15160 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 21665 21672
spec 1750 112 3769
spec 21673 5 21674
mp 21651 21675 3769
= 9818 1
mp 21635 3769 3769
intro 21678
intro 21679
mp 21637 3769 21680
intro 21681
dne 21682
subst 8729 17 249 21683 9361
= 9818 15252
imp 15160 5768
imp 2565 21686
imp 16170 104
imp 2045 21688
all 21689
spec 21690 5 3769
spec 21687 1 21691
= 112 246
imp 21693 89
imp 2589 21694
mp 2589 3769 3769
intro 21696
intro 21697
mp 21695 3769 21698
intro 21699
dne 21700
mp 2589 21692 21701
mp 20345 3769 3769
intro 21703
intro 21704
mp 21637 3769 21705
intro 21706
dne 21707
mp 20345 21702 21708
refl 246
law 21710
subst 21685 5 1 21709 21711
subst 21677 249 17 21684 21712
mp 21693 3769 3769
intro 21714
intro 21715
mp 21695 3769 21716
intro 21717
dne 21718
subst 8686 246 17 21713 21719
mp 7981 3769 21720
intro 21721
gen 21722
mp 21640 21676 21723
intro 21724
dne 21725
mp 37 3769 21726
intro 21727
gen 21728
mp 21609 21634 21729
intro 21730
dne 21731
intro 21732
intro 21733
gen 21734
gen 21735
intro 21736
gen 21737
mp 21587 21603 21738
mp 1783 21556 21739
intro 21740
imp 1706 1225
all 21742
imp 1753 21743
all 21744
imp 1691 1225
all 21746
ind 1753
spec 1216 0 3769
subst 1225 51 1 21595 21749
intro 21750
gen 21751
mp 21747 21748 21752
= 5 266
imp 21754 89
imp 553 21755
imp 21756 89
imp 21757 89
all 21758
imp 21759 89
imp 21581 21760
spec 1750 5 3769
spec 21761 1 21762
mp 1706 21763 3769
subst 12565 5 1741 3769 12567
= 356 261
imp 21766 89
all 21767
imp 21768 89
= 356 238
imp 21770 89
all 21771
imp 21772 89
= 356 246
imp 21774 89
all 21775
imp 21776 89
imp 1225 21777
imp 21773 21778
spec 1232 168 3769
spec 21779 1 21780
spec 1216 17 3769
mp 21769 21781 21782
imp 553 1225
spec 21784 1 3769
mp 1740 21785 3769
mp 1225 21783 21786
subst 1225 1741 5 21765 21787
intro 21788
mp 1742 3769 3769
intro 21790
intro 21791
mp 1744 3769 21792
intro 21793
dne 21794
mp 1742 21789 21795
intro 21796
mp 1740 3769 3769
intro 21798
intro 21799
mp 1744 3769 21800
intro 21801
dne 21802
mp 1740 21797 21803
intro 21804
mp 1745 21805 3769
mp 1221 3769 21806
intro 21807
gen 21808
mp 1747 21764 21809
intro 21810
dne 21811
intro 21812
gen 21813
intro 21814
gen 21815
mp 21745 21753 21816
mp 1754 21741 21817
intro 21818
imp 21609 89
= 112 249
imp 21821 89
imp 20345 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
= 127 15252
imp 21828 89
imp 15160 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
spec 21832 1 3769
= 525 441
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
imp 439 21840
imp 21841 89
imp 9870 21842
imp 521 21843
all 21844
all 21845
imp 21846 9894
imp 21847 89
imp 21848 89
imp 9863 21849
imp 21850 89
imp 21851 89
all 21852
imp 21853 89
spec 20343 17 3769
= 432 9920
imp 21856 89
all 21857
imp 21858 89
+ 9925 430
= 240 21860
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
imp 21859 21865
imp 21866 89
imp 1613 21867
imp 1710 21868
all 21869
all 21870
imp 21871 9833
imp 21872 89
imp 21873 89
imp 9918 21874
imp 21875 89
spec 21852 5 3769
+ 21399 1
= 21878 9963
imp 21879 89
all 21880
imp 21881 89
+ 9968 21398
= 525 21883
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
imp 21882 21888
imp 21889 89
imp 9961 21890
imp 9948 21891
= 432 9980
imp 21893 89
all 21894
imp 21895 89
+ 9985 430
= 608 21897
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
imp 21896 21902
imp 21903 89
imp 1471 21904
imp 5344 21905
all 21906
spec 21907 5 3769
spec 21892 1 21908
mp 4223 21909 10029
mp 1613 21910 3769
intro 21911
intro 21912
gen 21913
gen 21914
mp 21871 3769 21915
mp 9832 21916 3769
intro 21917
mp 21873 9944 21918
intro 21919
mp 21876 21877 21920
intro 21921
mp 21854 21855 21922
intro 21923
mp 20345 3769 21924
+ 1715 1
= 21926 10047
imp 21927 89
all 21928
imp 21929 89
+ 10052 1714
= 112 21931
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
imp 21930 21936
imp 21937 89
spec 10101 249 10170
mp 10072 21939 3769
+ 528 1
= 21941 10074
imp 21942 89
all 21943
imp 21944 89
+ 10079 527
= 127 21946
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
imp 21945 21951
imp 21952 89
imp 10191 21953
imp 5582 21954
imp 4223 21868
all 21956
spec 21957 127 3769
spec 21955 1 21958
mp 10176 21959 10210
mp 9832 21960 3769
mp 21938 21940 21961
mp 21821 21925 21962
intro 21963
mp 21824 21835 21964
intro 21965
mp 21834 3769 21966
intro 21967
gen 21968
mp 9834 9848 21969
intro 21970
dne 21971
intro 21972
mp 1696 3769 10227
intro 21974
dne 21975
mp 388 21973 21976
intro 21977
mp 1645 3769 3769
intro 21979
intro 21980
mp 1696 3769 21981
intro 21982
dne 21983
mp 1645 21978 21984
intro 21985
mp 1697 3769 3769
intro 21987
intro 21988
mp 1699 3769 21989
intro 21990
dne 21991
mp 1697 21986 21992
intro 21993
mp 1699 3769 10251
intro 21995
dne 21996
mp 424 21994 21997
intro 21998
mp 1700 21999 3769
mp 21827 3769 22000
intro 22001
gen 22002
mp 1702 3769 22003
intro 22004
dne 22005
mp 21820 3769 22006
intro 22007
gen 22008
mp 1705 3769 22009
intro 22010
dne 22011
intro 22012
gen 22013
gen 22014
mp 1751 21819 22015
intro 22016
mp 1681 3769 20189
intro 22018
dne 22019
mp 1046 20186 22020
intro 22021
mp 1200 3769 3769
intro 22023
intro 22024
mp 1681 3769 22025
intro 22026
dne 22027
mp 1200 22022 22028
intro 22029
mp 1682 3769 3769
intro 22031
intro 22032
mp 1684 3769 22033
intro 22034
dne 22035
mp 1682 22030 22036
intro 22037
mp 1684 3769 10251
intro 22039
dne 22040
mp 424 22038 22041
intro 22042
mp 1685 22043 3769
mp 19752 3769 22044
intro 22045
gen 22046
mp 1687 3769 22047
intro 22048
dne 22049
mp 19751 3769 22050
intro 22051
gen 22052
mp 1690 3769 22053
intro 22054
dne 22055
intro 22056
gen 22057
mp 1694 22017 22058
intro 22059
imp 1706 89
all 22061
imp 22062 89
imp 1678 22063
all 22064
imp 1691 89
all 22066
imp 22067 89
ind 1678
spec 22066 51 3769
mp 1212 22070 3769
intro 22071
mp 22068 22069 22072
imp 21581 89
all 22074
imp 22075 89
spec 22074 58 3769
* 241 112
s 22078
+ 22079 1
= 22080 3285
imp 22081 89
all 22082
imp 22083 89
+ 3290 22078
= 17 22085
imp 22086 89
all 22087
imp 22088 89
imp 22089 89
imp 22084 22090
imp 22091 89
imp 22092 89
imp 21559 22093
imp 22094 89
imp 22095 89
imp 424 22096
imp 22097 89
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
all 22102
imp 22103 89
imp 1740 22104
spec 1674 5 3769
spec 22105 1 22106
mp 1638 22107 3769
mp 1672 22077 22108
intro 22109
mp 22076 3769 22110
intro 22111
gen 22112
mp 1677 3769 22113
intro 22114
dne 22115
intro 22116
gen 22117
mp 22065 22073 22118
mp 1679 22060 22119
intro 22120
* 241 127
s 22122
+ 22123 1
= 22124 3285
imp 22125 89
all 22126
imp 22127 89
+ 3290 22122
= 17 22129
imp 22130 89
all 22131
imp 22132 89
imp 22133 89
imp 22128 22134
imp 22135 89
imp 22136 89
imp 21559 22137
imp 22138 89
imp 22139 89
imp 424 22140
imp 22141 89
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
* 526 240
s 22149
+ 22150 1
= 22151 3350
imp 22152 89
all 22153
imp 22154 89
+ 3355 22149
= 17 22156
imp 22157 89
all 22158
imp 22159 89
imp 22160 89
imp 22155 22161
imp 22162 89
imp 22163 89
imp 21612 22164
imp 22165 89
imp 22166 89
imp 424 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
imp 22163 12109
imp 22176 89
imp 22177 89
all 22178
imp 22179 89
imp 22180 89
all 22181
* 261 17
spec 12128 22183 12130
* 609 525
s 22185
+ 22186 1
= 22187 5365
imp 22188 89
all 22189
imp 22190 89
+ 5370 22185
= 17 22192
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
imp 22191 22197
imp 22198 89
imp 22199 89
imp 21654 22200
imp 22201 89
imp 22202 89
imp 424 22203
imp 22204 89
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
all 22209
imp 22210 89
* 846 608
s 22212
+ 22213 1
= 22214 4450
imp 22215 89
all 22216
imp 22217 89
+ 4455 22212
= 17 22219
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
imp 22218 22224
imp 22225 89
imp 22226 89
imp 13729 22227
imp 22228 89
imp 22229 89
imp 424 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
= 240 441
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 439 22243
imp 22244 89
imp 9841 22245
imp 5344 22246
all 22247
all 22248
= 112 22192
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
imp 22191 22254
imp 22255 89
imp 22256 89
imp 22249 22257
imp 22258 89
imp 22259 89
imp 12195 22260
imp 22261 89
imp 22262 89
all 22263
imp 22264 89
spec 22236 5 3769
spec 22263 1 3769
= 432 12251
imp 22268 89
all 22269
imp 22270 89
+ 12256 430
= 525 22272
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 22271 22277
imp 22278 89
spec 12299 58 12304
mp 12269 22280 12313
= 21878 11105
imp 22282 89
all 22283
imp 22284 89
+ 11110 21398
= 608 22286
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
imp 22285 22291
imp 22292 89
imp 12330 22293
imp 12318 22294
= 432 12346
imp 22296 89
all 22297
imp 22298 89
+ 12351 430
= 407 22300
imp 22301 89
all 22302
imp 22303 89
imp 22304 89
imp 22299 22305
imp 22306 89
imp 1566 22307
imp 959 22308
all 22309
spec 22310 5 3769
spec 22295 1 22311
mp 521 22312 3769
mp 10868 22313 12524
mp 22279 22281 22314
intro 22315
mp 521 22316 12542
mp 448 3769 22317
intro 22318
* 6 17
s 22320
+ 22321 1
= 22322 12551
imp 22323 89
all 22324
imp 22325 89
+ 12556 22320
= 240 22327
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
imp 22326 22332
imp 22333 89
+ 1872 1
= 22335 12570
imp 22336 89
all 22337
imp 22338 89
+ 12575 1871
= 240 22340
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
imp 22339 22345
imp 22346 89
subst 22347 525 1 12749 3769
subst 22334 608 5 12568 22348
mp 448 3769 22349
intro 22350
mp 12249 22319 22351
intro 22352
dne 22353
intro 22354
intro 22355
gen 22356
gen 22357
mp 21612 3769 22358
mp 22163 22359 3769
intro 22360
mp 22166 12247 22361
intro 22362
mp 22169 22267 22363
intro 22364
mp 22265 22266 22365
intro 22366
intro 22367
mp 22176 3769 12773
intro 22369
dne 22370
mp 12108 22368 22371
intro 22372
mp 22163 3769 3769
intro 22374
intro 22375
mp 22176 3769 22376
intro 22377
dne 22378
mp 22163 22373 22379
intro 22380
mp 22177 22381 3769
mp 22238 3769 22382
intro 22383
gen 22384
mp 22179 3769 22385
intro 22386
dne 22387
mp 22211 3769 22388
intro 22389
gen 22390
mp 22182 22184 22391
intro 22392
dne 22393
intro 22394
mp 1628 3769 12803
intro 22396
dne 22397
mp 1547 22395 22398
intro 22399
mp 1626 3769 3769
intro 22401
intro 22402
mp 1628 3769 22403
intro 22404
dne 22405
mp 1626 22400 22406
intro 22407
mp 1629 3769 3769
intro 22409
intro 22410
mp 1631 3769 22411
intro 22412
dne 22413
mp 1629 22408 22414
intro 22415
mp 1631 3769 10251
intro 22417
dne 22418
mp 424 22416 22419
intro 22420
mp 1632 22421 3769
mp 22175 3769 22422
intro 22423
gen 22424
mp 1634 3769 22425
intro 22426
dne 22427
mp 22148 3769 22428
intro 22429
gen 22430
mp 1637 3769 22431
intro 22432
dne 22433
intro 22434
gen 22435
gen 22436
mp 1675 22121 22437
intro 22438
= 7 11131
imp 22440 89
all 22441
imp 22442 89
+ 11136 5
= 407 22444
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
imp 22443 22449
imp 22450 89
imp 22451 89
all 22452
imp 1598 89
all 22454
imp 22455 89
= 955 300
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
imp 298 22461
imp 22462 89
imp 22463 89
all 22464
imp 22465 89
all 22466
spec 1300 525 3769
spec 22467 240 22468
spec 22456 5 22469
* 238 407
s 22471
= 7 22472
imp 22473 89
all 22474
imp 22475 89
* 1 22472
+ 22477 5
= 584 22478
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
imp 22476 22483
imp 22484 89
* 238 525
s 22486
= 169 22487
imp 22488 89
all 22489
imp 22490 89
* 1 22487
+ 22492 17
= 608 22493
imp 22494 89
all 22495
imp 22496 89
imp 22497 89
imp 22491 22498
imp 22499 89
= 7 22487
imp 22501 89
all 22502
imp 22503 89
+ 22492 5
= 608 22505
imp 22506 89
all 22507
imp 22508 89
imp 22509 89
imp 22504 22510
imp 22511 89
imp 22512 104
imp 22500 22513
* 241 608
s 22515
= 169 22516
imp 22517 89
all 22518
imp 22519 89
* 1 22516
+ 22521 17
= 407 22522
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
imp 22520 22527
imp 22528 89
= 7 22516
imp 22530 89
all 22531
imp 22532 89
+ 22521 5
= 407 22534
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 22533 22539
imp 22540 89
imp 22541 104
imp 22529 22542
all 22543
* 261 407
s 22545
= 169 22546
imp 22547 89
all 22548
imp 22549 89
* 1 22546
+ 22551 17
= 584 22552
imp 22553 89
all 22554
imp 22555 89
imp 22556 89
imp 22550 22557
imp 22558 89
= 7 22546
imp 22560 89
all 22561
imp 22562 89
+ 22551 5
= 584 22564
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
imp 22563 22569
imp 22570 89
imp 22571 104
imp 22559 22572
all 22573
all 22574
= 955 329
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 327 22580
imp 22581 89
= 955 341
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 340 22587
imp 22588 89
imp 22589 104
imp 22582 22590
all 22591
all 22592
all 22593
spec 354 240 3769
spec 22594 127 22595
spec 22575 17 22596
spec 22544 1 22597
spec 22514 5 22598
imp 22485 22512
imp 2692 22600
imp 1551 12392
all 22602
spec 22603 17 3769
spec 22601 1 22604
mp 2871 22605 3769
mp 22451 22606 3769
mp 9961 22599 22607
mp 10143 22608 3769
subst 22485 1 5 22609 3769
mp 11144 3769 22610
intro 22611
gen 22612
mp 22453 22470 22613
intro 22614
dne 22615
intro 22616
intro 22617
intro 22618
gen 22619
gen 22620
gen 22621
gen 22622
gen 22623
gen 22624
gen 22625
mp 1623 22439 22626
intro 22627
imp 1328 1264
imp 1225 22629
all 22630
+ 240 17
+ 22632 1
= 22633 5
imp 22634 89
all 22635
imp 22636 89
imp 22637 89
imp 22631 22638
imp 22639 89
imp 22640 89
imp 1225 22641
imp 22642 89
imp 22643 89
all 22644
+ 1986 1
= 22646 5
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
imp 1267 22651
imp 22652 89
imp 22653 89
imp 1225 22654
imp 22655 89
imp 22656 89
all 22657
imp 22658 89
spec 1277 113 3769
spec 22659 5 22660
imp 1598 307
imp 1710 22662
all 22663
all 22664
imp 22665 89
imp 1766 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
imp 1566 1519
imp 1551 22675
all 22676
all 22677
imp 22678 89
all 22679
= 402 5
imp 22681 89
all 22682
imp 22683 89
imp 13839 1264
imp 1225 22685
all 22686
= 853 5
imp 22688 89
all 22689
imp 22690 89
imp 1598 1519
imp 1710 22692
all 22693
all 22694
imp 22695 89
all 22696
imp 22697 89
imp 22691 22698
imp 22687 22699
imp 1225 22700
imp 12391 1519
imp 1456 22702
all 22703
all 22704
imp 22705 89
all 22706
imp 22707 89
imp 20449 22708
imp 1267 22709
imp 1225 22710
all 22711
= 393 1464
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 1462 22717
imp 22718 89
imp 22719 1519
imp 1456 22720
all 22721
all 22722
imp 22723 89
all 22724
imp 22725 89
imp 10010 22726
imp 1267 22727
imp 1225 22728
all 22729
all 22730
spec 1532 127 3769
spec 22731 112 22732
spec 22712 17 22733
spec 22701 1 22734
mp 1225 22735 3769
mp 22631 22736 3769
= 402 22632
imp 22738 89
all 22739
imp 22740 89
= 853 1986
imp 22742 89
all 22743
imp 22744 89
imp 22650 22691
imp 22745 22746
= 5529 17
imp 22748 89
all 22749
imp 22750 89
imp 108 20449
imp 22751 22752
all 22753
spec 125 127 3769
spec 22754 5573 22755
spec 22747 1 22756
= 5573 5573
spec 22739 5 3769
refl 5573
law 22760
mp 22758 22759 22761
intro 22762
mp 22741 22757 22763
mp 22637 22764 3769
mp 22684 22737 22765
imp 12391 307
imp 521 22767
all 22768
all 22769
imp 22770 89
imp 10620 22771
imp 22772 89
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
= 239 22079
imp 22780 89
all 22781
imp 22782 89
* 1 22079
+ 22784 127
= 5 22785
imp 22786 89
all 22787
imp 22788 89
imp 22789 89
imp 22783 22790
imp 22791 89
= 127 10861
imp 22793 89
all 22794
imp 22795 89
imp 22796 89
imp 10859 22797
imp 22798 89
= 112 10861
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
imp 10859 22804
imp 22805 89
imp 22799 22806
imp 1710 22807
all 22808
all 22809
imp 22810 89
imp 22792 22811
imp 22812 89
imp 22813 89
all 22814
imp 13839 1376
imp 1225 22816
all 22817
= 8 525
imp 22819 89
all 22820
imp 22821 89
imp 22822 1442
imp 1225 22823
all 22824
* 526 127
s 22826
= 169 22827
imp 22828 89
all 22829
imp 22830 89
* 1 22827
+ 22832 17
= 5 22833
imp 22834 89
all 22835
imp 22836 89
imp 22837 89
imp 22831 22838
imp 22839 89
= 240 1464
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
imp 1462 22845
imp 22846 89
imp 22847 1478
imp 521 22848
all 22849
all 22850
imp 22851 89
imp 22840 22852
imp 22853 89
imp 22854 89
all 22855
imp 22856 89
imp 1260 22857
imp 22825 22858
imp 1438 22859
imp 1260 1332
imp 1225 22861
all 22862
= 5 10136
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
imp 10135 22868
imp 22869 89
= 525 1559
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
imp 1557 22875
imp 22876 89
= 112 1559
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 1557 22882
imp 22883 89
imp 22877 22884
imp 1456 22885
all 22886
all 22887
imp 22888 89
imp 22870 22889
imp 22890 89
imp 22891 89
all 22892
imp 22893 89
imp 1328 22894
imp 22863 22895
imp 1324 22896
all 22897
spec 1494 1 3769
spec 1493 5 22899
spec 22898 112 22900
spec 22860 17 22901
mp 1221 22902 3769
mp 22818 22903 3769
= 22646 17
imp 22905 89
all 22906
imp 22907 89
= 113 1986
imp 22909 89
all 22910
imp 22911 89
= 128 13999
imp 22913 89
all 22914
imp 22915 89
+ 13999 1
= 22917 5
imp 22918 89
all 22919
imp 22920 89
imp 22921 1504
imp 22916 22922
= 402 17
imp 22924 89
all 22925
imp 22926 89
imp 108 22684
imp 22927 22928
all 22929
spec 125 17 3769
spec 22930 22632 22931
spec 22923 5 22932
+ 17 240
= 22934 22632
spec 22910 240 3769
= 113 8626
spec 15 17 3769
spec 22937 240 22938
mp 22935 22936 22939
intro 22940
mp 22912 22933 22941
mp 22908 22942 3769
mp 117 22904 22943
= 3598 611
imp 22945 89
all 22946
imp 22947 89
+ 616 525
= 17 22949
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
imp 22948 22954
imp 22955 89
imp 12414 307
imp 588 22957
all 22958
all 22959
imp 22960 89
imp 22956 22961
imp 22962 89
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
spec 22967 1 3769
imp 1598 22806
imp 1710 22971
all 22972
all 22973
imp 22974 89
imp 22792 22975
imp 22976 89
spec 22774 17 3769
mp 22792 3769 3769
= 240 12323
imp 22980 89
all 22981
imp 22982 89
imp 22983 89
imp 12322 22984
imp 22985 89
= 127 12323
imp 22987 89
all 22988
imp 22989 89
imp 22990 89
imp 12322 22991
imp 22992 89
imp 22986 22993
imp 10006 22994
= 240 1559
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 1557 23000
imp 23001 89
imp 22877 23002
imp 588 23003
all 23004
spec 23005 5 3769
spec 22995 1 23006
mp 1710 23007 3769
* 261 584
s 23009
= 7 23010
imp 23011 89
all 23012
imp 23013 89
* 1 23010
+ 23015 5
= 955 23016
imp 23017 89
all 23018
imp 23019 89
imp 23020 89
imp 23014 23021
imp 23022 89
imp 23023 22986
imp 10006 23024
imp 12414 22877
imp 588 23026
all 23027
spec 23028 5 3769
spec 23025 1 23029
mp 1710 23030 3769
mp 1598 23031 3769
mp 22799 23008 23032
intro 23033
intro 23034
gen 23035
gen 23036
mp 22974 22979 23037
intro 23038
mp 22977 22978 23039
intro 23040
mp 22776 22970 23041
intro 23042
intro 23043
mp 22810 3769 3769
intro 23045
intro 23046
mp 22812 3769 23047
intro 23048
dne 23049
mp 22810 23044 23050
intro 23051
intro 22979
intro 23053
mp 22812 3769 23054
intro 23055
dne 23056
mp 22792 23052 23057
intro 23058
mp 22813 23059 3769
mp 22969 3769 23060
intro 23061
gen 23062
mp 22815 22944 23063
intro 23064
dne 23065
mp 22779 3769 23066
intro 23067
gen 23068
mp 22680 22766 23069
intro 23070
dne 23071
intro 23072
mp 22637 3769 3769
intro 23074
intro 23075
mp 22639 3769 23076
intro 23077
dne 23078
mp 22637 23073 23079
intro 23080
mp 22631 3769 3769
intro 23082
intro 23083
mp 22639 3769 23084
intro 23085
dne 23086
mp 22631 23081 23087
intro 23088
mp 22640 3769 3769
intro 23090
intro 23091
mp 22642 3769 23092
intro 23093
dne 23094
mp 22640 23089 23095
intro 23096
mp 1225 3769 3769
intro 23098
intro 23099
mp 22642 3769 23100
intro 23101
dne 23102
mp 1225 23097 23103
intro 23104
mp 22643 23105 3769
mp 22674 3769 23106
intro 23107
gen 23108
mp 22645 22661 23109
intro 23110
dne 23111
gen 23112
gen 23113
gen 23114
gen 23115
mp 1583 22628 23116
intro 23117
= 169 127
imp 23119 89
all 23120
imp 23121 89
imp 1566 22806
imp 23122 23123
all 23124
all 23125
imp 23126 89
all 23127
imp 23128 89
imp 1260 23129
all 23130
spec 23130 5 3769
spec 92 5 3769
mp 14873 23132 23133
intro 23134
= 169 238
imp 23136 89
all 23137
imp 23138 89
imp 23139 23123
all 23140
all 23141
imp 23142 89
all 23143
imp 23144 89
imp 1383 23145
imp 23130 23146
all 23147
imp 1197 1520
all 23149
all 23150
imp 23151 89
all 23152
imp 23153 89
imp 19376 23154
ind 23130
= 0 300
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
imp 298 23161
imp 23162 89
imp 10868 23163
imp 1197 23164
all 23165
all 23166
spec 23152 0 3769
mp 23167 23168 19394
intro 23169
intro 23170
mp 23155 23156 23171
mp 1260 3769 3769
= 169 241
imp 23174 89
all 23175
imp 23176 89
imp 1598 1478
imp 23177 23178
all 23179
all 23180
imp 23181 89
all 23182
imp 23183 89
imp 12330 89
all 23185
imp 1566 89
all 23187
imp 23188 89
= 584 300
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 298 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
all 23199
spec 1300 240 3769
spec 23200 127 23201
spec 23189 5 23202
imp 12391 22884
imp 1642 23204
all 23205
all 23206
imp 23207 89
all 23208
imp 23209 89
= 5 11182
imp 23211 89
all 23212
imp 23213 89
imp 23214 89
imp 11180 23215
imp 23216 89
imp 23002 22884
imp 1551 23218
all 23219
all 23220
imp 23221 89
imp 23217 23222
imp 23223 89
imp 23224 89
all 23225
= 59 525
imp 23227 89
all 23228
imp 23229 89
imp 13839 23230
imp 1225 23231
all 23232
= 5 11280
imp 23234 89
all 23235
imp 23236 89
imp 23237 89
imp 11278 23238
imp 23239 89
= 525 1591
imp 23241 89
all 23242
imp 23243 89
imp 23244 89
imp 1589 23245
imp 23246 89
= 112 1591
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 1589 23252
imp 23253 89
imp 23247 23254
imp 1710 23255
all 23256
all 23257
imp 23258 89
imp 23240 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 13839 23264
imp 23233 23265
imp 3916 23266
= 356 525
imp 23268 89
all 23269
imp 23270 89
= 59 608
imp 23272 89
all 23273
imp 23274 89
imp 1260 23275
imp 1225 23276
all 23277
= 5 11137
imp 23279 89
all 23280
imp 23281 89
imp 23282 89
imp 11135 23283
imp 23284 89
= 608 12384
imp 23286 89
all 23287
imp 23288 89
imp 23289 89
imp 12382 23290
imp 23291 89
= 112 12384
imp 23293 89
all 23294
imp 23295 89
imp 23296 89
imp 12382 23297
imp 23298 89
imp 23292 23299
imp 1456 23300
all 23301
all 23302
imp 23303 89
imp 23285 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 22822 23309
imp 23278 23310
imp 23271 23311
all 23312
= 407 1464
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
imp 1462 23318
imp 23319 89
imp 23320 1478
imp 1456 23321
all 23322
all 23323
imp 23324 89
imp 1452 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
imp 1260 23330
imp 1445 23331
imp 1438 23332
all 23333
all 23334
spec 1494 5 3769
spec 23335 112 23336
spec 23313 17 23337
spec 23267 1 23338
mp 1324 23339 3769
= 8 608
imp 23341 89
all 23342
imp 23343 89
imp 23344 23230
imp 1225 23345
spec 23346 1 3769
mp 1225 23347 3769
imp 22684 108
imp 13087 23349
spec 125 1 3769
spec 124 112 23351
spec 23350 240 23352
mp 1328 23353 3769
mp 3607 23354 3769
mp 22822 23348 23355
intro 23356
intro 23357
gen 23358
mp 1335 23340 23359
= 5529 127
imp 23361 89
all 23362
imp 23363 89
imp 10010 108
imp 7258 23365
spec 124 525 23351
spec 23366 112 23367
imp 11430 11564
= 8 584
imp 23370 89
all 23371
imp 23372 89
imp 1598 23373
all 23374
= 8 955
imp 23376 89
all 23377
imp 23378 89
imp 22463 23379
all 23380
all 23381
spec 1499 525 3769
spec 23382 240 23383
spec 23375 17 23384
spec 23369 1 23385
mp 12330 23386 3769
mp 23344 23368 23387
mp 23364 23388 3769
mp 1328 23360 23389
imp 12414 23254
imp 4223 23391
all 23392
all 23393
imp 23394 89
all 23395
imp 23396 89
spec 23395 1 3769
= 5 240
imp 23399 89
= 372 608
imp 23401 89
all 23402
imp 23403 89
= 525 22564
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 22563 23409
imp 23410 89
= 127 22564
imp 23412 89
all 23413
imp 23414 89
imp 23415 89
imp 22563 23416
imp 23417 89
imp 23411 23418
imp 23404 23419
= 240 12384
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
imp 12382 23425
imp 23426 89
imp 23292 23427
imp 521 23428
all 23429
spec 23430 5 3769
spec 23420 1 23431
mp 1551 23432 3769
* 261 955
s 23434
= 7 23435
imp 23436 89
all 23437
imp 23438 89
* 1 23435
+ 23440 5
= 393 23441
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
imp 23439 23446
imp 23447 89
imp 23448 23411
imp 23404 23449
imp 12438 23292
imp 521 23451
all 23452
spec 23453 5 3769
spec 23450 1 23454
mp 1551 23455 3769
mp 12391 23456 3769
mp 23002 23433 23457
intro 23458
spec 12530 240 12531
spec 12537 240 12538
mp 1642 23461 3769
mp 10464 23460 23462
mp 23400 23463 3769
mp 1551 23459 23464
mp 22884 3769 23465
intro 23466
* 6 407
s 23468
= 169 23469
imp 23470 89
all 23471
imp 23472 89
* 1 23469
+ 23474 17
= 127 23475
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
imp 23473 23480
imp 23481 89
subst 12565 5 240 3769 12567
* 526 584
s 23484
= 7 23485
imp 23486 89
all 23487
imp 23488 89
* 1 23485
+ 23490 5
= 955 23491
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
imp 23489 23496
imp 23497 89
* 609 407
s 23499
= 7 23500
imp 23501 89
all 23502
imp 23503 89
* 1 23500
+ 23505 5
= 127 23506
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
imp 23504 23511
imp 23512 89
= 239 23485
imp 23514 89
all 23515
imp 23516 89
+ 23490 127
= 955 23518
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
imp 23517 23523
imp 23524 89
* 609 955
s 23526
= 453 23527
imp 23528 89
all 23529
imp 23530 89
* 1 23527
+ 23532 240
= 393 23533
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
imp 23531 23538
imp 23539 89
= 7 23527
imp 23541 89
all 23542
imp 23543 89
+ 23532 5
= 393 23545
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 23544 23550
imp 23551 89
imp 23552 8686
imp 23540 23553
* 846 393
s 23555
= 169 23556
imp 23557 89
all 23558
imp 23559 89
* 1 23556
+ 23561 17
= 902 23562
imp 23563 89
all 23564
imp 23565 89
imp 23566 89
imp 23560 23567
imp 23568 89
= 7 23556
imp 23570 89
all 23571
imp 23572 89
+ 23561 5
= 902 23574
imp 23575 89
all 23576
imp 23577 89
imp 23578 89
imp 23573 23579
imp 23580 89
imp 23581 104
imp 23569 23582
all 23583
* 261 902
s 23585
= 169 23586
imp 23587 89
all 23588
imp 23589 89
* 1 23586
+ 23591 17
= 483 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
imp 23590 23597
imp 23598 89
= 7 23586
imp 23600 89
all 23601
imp 23602 89
+ 23591 5
= 483 23604
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
imp 23603 23609
imp 23610 89
imp 23611 104
imp 23599 23612
all 23613
all 23614
= 409 329
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
imp 327 23620
imp 23621 89
= 409 341
imp 23623 89
all 23624
imp 23625 89
imp 23626 89
imp 340 23627
imp 23628 89
imp 23629 104
imp 23622 23630
all 23631
all 23632
all 23633
spec 354 584 3769
spec 23634 407 23635
spec 23615 240 23636
spec 23584 112 23637
spec 23554 1 23638
mp 23525 23639 3769
mp 23498 23640 3769
subst 23513 112 1 23641 3769
intro 23642
* 6 955
s 23644
= 169 23645
imp 23646 89
all 23647
imp 23648 89
* 1 23645
+ 23650 17
= 393 23651
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
imp 23649 23656
imp 23657 89
subst 21288 240 5 23483 21335
subst 23658 5 240 23659 3769
mp 23498 23643 23660
subst 23482 240 5 23483 23661
mp 22884 3769 23662
intro 23663
mp 23400 23467 23664
intro 23665
dne 23666
intro 23667
intro 23668
gen 23669
gen 23670
mp 23207 23398 23671
intro 23672
intro 23673
mp 23221 3769 3769
intro 23675
intro 23676
mp 23223 3769 23677
intro 23678
dne 23679
mp 23221 23674 23680
intro 23681
mp 23217 3769 3769
intro 23683
intro 23684
mp 23223 3769 23685
intro 23686
dne 23687
mp 23217 23682 23688
intro 23689
mp 23224 23690 3769
mp 23397 3769 23691
intro 23692
gen 23693
mp 23226 23390 23694
intro 23695
dne 23696
mp 23210 3769 23697
intro 23698
gen 23699
mp 23186 23203 23700
intro 23701
dne 23702
mp 23184 3769 23703
intro 23704
gen 23705
mp 23128 23173 23706
intro 23707
dne 23708
intro 23709
= 25 168
imp 23711 89
all 23712
imp 23713 89
imp 186 108
imp 23714 23715
spec 124 193 23351
spec 23716 17 23717
spec 102 1 3769
mp 102 23718 23719
mp 1383 23720 3769
mp 1260 23710 23721
intro 23722
intro 23723
gen 23724
mp 23148 23172 23725
mp 23131 23135 23726
intro 23727
intro 23728
intro 23729
gen 23730
gen 23731
gen 23732
gen 23733
mp 1533 23118 23734
intro 23735
mp 304 3769 3769
intro 23737
intro 23738
mp 306 3769 23739
intro 23740
dne 23741
+ 5 299
= 23743 127
spec 13085 299 3769
* 5 323
+ 17 23746
= 23747 1
subst 5482 127 300 3769 7002
= 25 42
spec 15 5 3769
spec 23750 299 23751
subst 23748 300 127 23749 23752
mp 23744 23745 23753
intro 23754
mp 13087 3769 23755
intro 23756
gen 23757
mp 303 23742 23758
intro 23759
dne 23760
intro 23761
gen 23762
gen 23763
gen 23764
gen 23765
mp 1500 23736 23766
intro 23767
* 6 240
s 23769
* 23770 1
* 11176 17
s 23772
= 23771 23773
imp 23774 89
all 23775
imp 23776 89
imp 14656 23777
all 23778
imp 23779 89
all 23780
imp 204 1332
imp 1225 23782
all 23783
* 6 525
s 23785
* 23786 1
* 11090 17
s 23788
= 23787 23789
imp 23790 89
all 23791
imp 23792 89
imp 1383 23793
all 23794
imp 23795 89
all 23796
imp 23797 89
imp 23784 23798
imp 1324 23799
spec 1400 17 3769
spec 23800 5 23801
mp 1438 23802 3769
mp 1445 23803 3769
= 5 11375
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
imp 11374 23809
imp 23810 89
imp 1566 22884
imp 1551 23812
all 23813
all 23814
imp 23815 89
imp 23811 23816
imp 23817 89
imp 23818 89
all 23819
imp 23820 89
* 323 5
s 23822
* 322 240
+ 23824 17
* 23823 23825
+ 240 23826
= 23827 329
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
imp 327 23832
imp 23833 89
* 11274 112
s 23835
* 11273 608
+ 23837 127
* 23836 23838
+ 608 23839
= 23840 1464
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 1462 23845
imp 23846 89
imp 1471 23847
imp 1456 23848
all 23849
all 23850
imp 23851 89
imp 23834 23852
imp 23853 89
s 308
* 293 127
+ 23856 5
* 23855 23857
+ 127 23858
spec 23819 23859 3769
= 25 322
imp 23861 89
all 23862
imp 23863 89
imp 121 12536
spec 175 5 3769
spec 23865 293 23866
= 128 322
imp 23868 89
all 23869
imp 23870 89
imp 22684 121
imp 10431 23872
= 128 17
imp 23874 89
all 23875
imp 23876 89
imp 108 1504
imp 23877 23878
all 23879
spec 125 5 3769
spec 23880 112 23881
spec 23873 293 23882
mp 13054 23883 3769
+ 11051 1
= 23885 322
imp 23886 89
all 23887
imp 23888 89
= 128 11051
imp 23890 89
all 23891
imp 23892 89
* 51 240
= 402 23894
imp 23895 89
all 23896
imp 23897 89
+ 23894 1
= 23899 5
imp 23900 89
all 23901
imp 23902 89
imp 23903 22684
imp 23898 23904
= 853 17
imp 23906 89
all 23907
imp 23908 89
imp 108 22691
imp 23909 23910
all 23911
spec 125 112 3769
spec 23912 11028 23913
spec 23905 293 23914
= 112 11028
imp 8686 22684
spec 110 112 3769
spec 23917 11028 23918
= 1 11051
spec 56 112 3769
refl 11028
law 23922
subst 23920 11028 112 23921 23923
mp 23916 23919 23924
mp 23893 23915 23925
= 23899 246
imp 23927 89
all 23928
imp 23929 89
imp 22684 23930
imp 21773 23931
= 356 241
imp 23933 89
all 23934
imp 23935 89
+ 9904 1
= 23937 1714
imp 23938 89
all 23939
imp 23940 89
imp 108 23941
imp 23936 23942
all 23943
= 23937 148
imp 23945 89
all 23946
imp 23947 89
imp 108 23948
imp 1438 23949
all 23950
all 23951
spec 157 51 3769
spec 23952 168 23953
spec 23944 112 23954
spec 23932 112 23955
mp 21769 23956 21782
spec 92 112 3769
mp 14489 23957 23958
mp 23889 23926 23959
mp 23871 23884 23960
mp 23864 23867 23961
mp 327 3769 23962
* 1 23857
+ 23964 127
* 23965 294
+ 23966 5
= 23859 23967
spec 23829 23965 3769
s 1415
* 23970 23825
+ 240 23971
* 1 23825
+ 23973 240
* 23974 323
+ 23975 17
= 23972 23976
* 11176 1
s 23978
* 11175 525
+ 23980 5
* 23979 23981
+ 525 23982
* 1 23981
+ 23984 525
* 23985 11176
+ 23986 5
= 23983 23987
all 23988
* 11274 1
s 23990
* 11273 17
+ 23992 5
* 23991 23993
+ 17 23994
* 1 23993
+ 23996 17
* 23997 11274
+ 23998 5
= 23995 23999
all 24000
all 24001
spec 1413 293 3769
spec 24002 127 24003
spec 23989 5 24004
spec 23977 1 24005
mp 23968 23969 24006
intro 24007
mp 23831 23963 24008
intro 24009
mp 23834 3769 24010
* 1458 1
= 24012 23839
imp 24013 89
all 24014
imp 24015 89
* 11131 1
= 24017 5
imp 24018 89
all 24019
imp 24020 89
= 11626 11137
imp 24022 89
all 24023
imp 24024 89
imp 24025 89
imp 11135 24026
imp 24027 89
imp 24021 24028
imp 11144 24029
+ 23980 112
* 23773 24031
= 169 22472
imp 24033 89
all 24034
imp 24035 89
+ 22477 17
= 584 24037
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
imp 24036 24042
imp 24043 89
* 22472 1
= 24045 5
imp 24046 89
all 24047
imp 24048 89
+ 584 5
= 24050 24037
imp 24051 89
all 24052
imp 24053 89
imp 24054 89
imp 24036 24055
imp 24056 89
imp 24049 24057
imp 24044 24058
all 24059
= 169 23010
imp 24061 89
all 24062
imp 24063 89
+ 23015 17
= 955 24065
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 24064 24070
imp 24071 89
* 23010 1
= 24073 5
imp 24074 89
all 24075
imp 24076 89
+ 955 5
= 24078 24065
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
imp 24064 24083
imp 24084 89
imp 24077 24085
imp 24072 24086
all 24087
all 24088
= 393 329
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
imp 327 24094
imp 24095 89
+ 393 5
= 24097 329
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
imp 327 24102
imp 24103 89
imp 1419 24104
imp 24096 24105
all 24106
all 24107
all 24108
spec 1433 525 3769
spec 24109 240 24110
spec 24089 5 24111
spec 24060 1 24112
spec 24030 24032 24113
mp 1471 24114 3769
= 24012 23836
imp 24116 89
all 24117
imp 24118 89
* 526 608
s 24120
* 24121 127
s 24122
= 24017 24123
imp 24124 89
all 24125
imp 24126 89
* 24123 5
= 24017 24128
imp 24129 89
all 24130
imp 24131 89
imp 24127 24132
= 24045 17
imp 24134 89
all 24135
imp 24136 89
= 24045 69
imp 24138 89
all 24139
imp 24140 89
imp 24137 24141
all 24142
spec 1245 23770 3769
spec 24143 23773 24144
spec 24133 24031 24145
* 6 608
s 24147
* 24148 1
= 24149 24123
imp 24150 89
all 24151
imp 24152 89
imp 3075 24153
spec 24154 5 3769
mp 1456 24155 3769
mp 24119 24146 24156
mp 24016 24115 24157
intro 24158
intro 24159
gen 24160
gen 24161
mp 23851 24011 24162
intro 24163
mp 23854 23860 24164
intro 24165
mp 23821 3769 24166
intro 24167
gen 24168
mp 23781 23804 24169
intro 24170
dne 24171
intro 24172
intro 24173
intro 24174
gen 24175
gen 24176
gen 24177
gen 24178
mp 1495 23768 24179
intro 24180
mp 327 3769 3769
intro 24182
intro 24183
mp 335 3769 24184
intro 24185
dne 24186
mp 327 3769 24187
mp 333 3769 3769
intro 24189
intro 24190
mp 335 3769 24191
intro 24192
dne 24193
+ 525 17
= 24195 11375
imp 24196 89
all 24197
imp 24198 89
= 23978 17
imp 24200 89
all 24201
+ 11279 127
= 2634 24203
imp 24204 89
all 24205
imp 24206 89
* 8 11176
+ 24208 112
= 24195 24209
spec 24205 8 3769
* 18 11274
+ 24212 127
= 8626 24213
* 5 11176
+ 24215 112
subst 11087 525 24216 3769 21284
* 17 11274
+ 24218 127
+ 24219 1
= 24220 24213
* 11274 5
= 1 24222
refl 23978
law 24224
subst 24223 23978 17 3769 24225
subst 8729 17 23978 24226 9361
+ 24219 24222
= 24228 1
* 1 17100
+ 2372 112
+ 17101 24231
+ 5 24232
+ 9567 24233
+ 24230 24234
+ 1 24235
= 1 24213
= 24213 1
+ 17101 2372
+ 5 24239
+ 9567 24240
+ 24230 24241
+ 1 24242
+ 24243 112
+ 17121 9710
+ 17 24245
+ 2199 24246
+ 18366 24247
+ 5 24248
+ 24249 127
= 24250 1
+ 24242 112
+ 1 24252
+ 24248 127
+ 5 24254
= 24255 8
= 24254 1
+ 24241 112
+ 24230 24258
+ 24247 127
+ 18366 24260
+ 18366 1
= 24261 24262
= 24260 1
+ 24240 112
+ 9567 24265
+ 24246 127
+ 2199 24267
+ 2199 1
= 24268 24269
= 24267 1
+ 24239 112
+ 5 24272
+ 24245 127
+ 17 24274
= 24275 25
+ 24245 1
+ 9710 1
+ 17121 24278
= 24277 24279
+ 17255 5
+ 24281 1
+ 17255 8
= 24282 24283
all 24284
spec 23 17101 3769
spec 24285 2372 24286
spec 24280 112 24287
refl 24273
law 24289
subst 24276 24272 24232 24288 24290
+ 24246 1
+ 17 24277
= 24292 24293
+ 112 8
= 159 24295
all 24296
spec 23 5 3769
spec 24297 24239 24298
spec 24294 112 24299
subst 24271 24273 24233 24291 24300
refl 24266
law 24302
subst 24270 24265 24233 24301 24303
+ 24247 1
+ 2199 24292
= 24305 24306
+ 17787 5
+ 24308 1
+ 17787 8
= 24309 24310
all 24311
spec 23 9567 3769
spec 24312 24240 24313
spec 24307 112 24314
subst 24264 24266 24234 24304 24315
refl 24259
law 24317
subst 24263 24258 24234 24316 24318
+ 24248 1
+ 18366 24305
= 24320 24321
+ 18373 5
+ 24323 1
+ 18373 8
= 24324 24325
all 24326
spec 23 24230 3769
spec 24327 24241 24328
spec 24322 112 24329
subst 24257 24259 24235 24319 24330
refl 24253
law 24332
subst 24256 24252 24235 24331 24333
+ 24249 1
+ 5 24320
= 24335 24336
spec 23 1 3769
spec 22 24242 24338
spec 24337 112 24339
subst 24251 24253 24236 24334 24340
= 24213 21427
= 24212 1
+ 17100 240
+ 51 24344
* 13 24345
+ 5 17
+ 17092 525
+ 51 24348
* 24347 24349
= 24350 1
+ 24230 9567
+ 1 24352
+ 24353 24240
+ 18366 2199
+ 5 24355
+ 24356 24246
= 24357 1
+ 24352 24240
+ 1 24359
+ 24355 24246
+ 5 24361
= 24362 8
+ 24355 1
+ 18366 24269
= 24364 24365
spec 24327 9567 24328
spec 24366 24240 24367
refl 24360
law 24369
subst 24363 24359 24242 24368 24370
+ 24356 1
+ 5 24364
= 24372 24373
spec 22 24352 24338
spec 24374 24240 24375
subst 24358 24360 24243 24371 24376
* 1 24345
* 5 24345
+ 24378 24379
* 5 24349
* 17 24349
+ 24381 24382
= 24383 1
+ 24353 24379
+ 24356 24382
= 24386 24372
= 24382 1
* 5 24344
+ 15131 24389
* 17 51
* 17 24348
+ 24391 24392
= 24393 1
+ 5 24389
+ 17 24392
= 24396 25
+ 17092 1
* 17 24398
+ 17121 70
= 24399 24400
spec 18314 17100 18315
spec 24401 240 24402
refl 24395
law 24404
subst 24397 24389 24239 24403 24405
+ 1 24392
= 24393 24407
spec 53 5 3769
refl 24390
law 24410
subst 24408 15131 5 24409 24411
subst 24394 24395 24240 24406 24412
* 17 356
+ 24391 70
= 24414 24415
spec 18314 51 18315
spec 24416 24344 24417
subst 24388 24390 24240 24413 24418
refl 24385
law 24420
subst 24387 24379 24240 24419 24421
+ 1 24382
= 24383 24423
= 24381 1
* 1 24344
+ 52 24426
* 5 24348
+ 15131 24428
= 24429 1
+ 1 24426
+ 5 24428
= 24432 8
* 5 24398
+ 18366 59
= 24434 24435
spec 74 1 3769
spec 73 17100 24437
spec 24436 240 24438
refl 24431
law 24440
subst 24433 24426 24352 24439 24441
+ 1 24428
= 24429 24443
refl 24427
law 24445
subst 24444 52 1 15134 24446
subst 24430 24431 24353 24442 24447
* 5 356
+ 15131 59
= 24449 24450
spec 73 51 24437
spec 24451 24344 24452
subst 24425 24427 24353 24448 24453
refl 24380
law 24455
subst 24424 24378 24353 24454 24456
subst 24384 24385 24354 24422 24457
* 24347 1
+ 59 70
= 24459 24460
spec 80 1 3769
spec 79 5 24462
spec 24461 24345 24463
subst 24351 24380 24354 24458 24464
subst 24351 24354 24243 24377 24465
* 13 11176
* 24347 11274
= 24468 24459
= 11274 1
+ 24344 51
+ 24348 51
= 24472 1
+ 17100 16011
+ 17092 356
+ 51 24398
= 24475 24476
+ 17123 8
+ 17123 1
+ 5 24479
= 24478 24480
all 24481
spec 34 17100 3769
spec 24482 51 24483
spec 24477 240 24484
+ 17100 16040
+ 17092 5528
= 24487 24398
refl 24486
law 24489
subst 24488 16040 16011 16043 24490
+ 24348 1
+ 17092 853
= 24492 24493
+ 17123 5
+ 24495 1
= 24496 24478
all 24497
spec 23 17100 3769
spec 24498 240 24499
spec 24494 51 24500
subst 24473 24486 24474 24491 24501
subst 24473 24474 24345 24485 24502
s 24344
= 1 24472
+ 24344 0
s 24506
+ 24348 0
s 24508
= 24509 193
add0 24344
law 24511
refl 24507
law 24513
subst 24510 24506 24344 24512 24514
addS 24344 0
law 24516
subst 24473 24507 24504 24515 24517
refl 24471
law 24519
subst 24505 24471 24504 24518 24520
= 11274 193
= 11273 1
+ 51 127
* 24524 240
* 16011 525
= 24526 1
+ 240 17100
spec 16041 17100 16042
+ 23894 17100
* 51 525
+ 24531 17092
+ 1 17092
= 24532 24533
spec 56 240 3769
refl 24530
law 24536
subst 24534 23894 240 24535 24537
= 18321 18323
spec 16313 127 16314
spec 24539 240 24540
subst 24527 24530 24528 24538 24541
subst 24527 24528 24344 24529 24542
= 11273 9604
= 241 1
+ 127 51
spec 18775 51 18776
= 1 16040
= 16040 1
s 14967
= 16047 193
add0 127
law 24552
refl 24550
law 24554
subst 24551 14967 127 24553 24555
addS 127 0
law 24557
subst 24549 24550 238 24556 24558
refl 24546
law 24560
subst 24548 24546 238 24559 24561
subst 24545 24546 24524 24547 24562
refl 11175
law 24564
subst 24544 238 24524 24563 24565
subst 24523 24525 24344 24543 24566
refl 11176
law 24568
subst 24522 11175 24344 24567 24569
subst 24470 24504 24471 24521 24570
subst 24470 24471 24345 24503 24571
refl 24467
law 24573
subst 24469 11176 24345 24572 24574
= 24212 11279
spec 23750 1 23751
refl 24208
law 24578
subst 24576 8 13 24577 24579
subst 24343 24467 24346 24575 24580
subst 24343 24346 24243 24466 24581
refl 24209
law 24583
subst 24342 24208 24243 24582 24584
subst 24238 24244 24236 24341 24585
subst 24237 24209 24236 24586 24584
+ 24233 24353
+ 9710 127
+ 17121 24589
+ 17 24590
+ 24591 24356
= 24592 1
+ 9567 24232
+ 24230 24594
+ 1 24595
+ 5 24596
+ 2199 24590
+ 18366 24598
+ 5 24599
+ 17 24600
= 24601 1
+ 5 24595
+ 1 24603
+ 17 24599
+ 5 24605
= 24606 8
= 24605 1
+ 5 24594
+ 24230 24609
+ 17 24598
+ 18366 24611
= 24612 24262
+ 17 24269
+ 2199 25
= 24614 24615
+ 5 113
= 24295 24617
all 24618
spec 34 5 3769
spec 24619 9567 24620
spec 24616 24232 24621
refl 24610
law 24623
subst 24613 24609 24234 24622 24624
+ 17 24262
+ 18366 25
= 24626 24627
spec 24619 24230 24620
spec 24628 24594 24629
subst 24608 24610 24235 24625 24630
refl 24604
law 24632
subst 24607 24603 24235 24631 24633
spec 24619 1 24620
spec 32 24595 24635
subst 24602 24604 24236 24634 24636
+ 24232 24353
+ 5 24638
+ 24590 24356
+ 17 24640
= 24641 25
= 24640 1
+ 9567 24231
+ 24230 24644
+ 1 24645
+ 17101 24646
+ 2199 24589
+ 18366 24648
+ 5 24649
+ 17121 24650
= 24651 1
+ 17101 24645
+ 1 24653
+ 17121 24649
+ 5 24655
= 24656 8
= 24655 1
+ 17101 24644
+ 24230 24659
+ 17121 24648
+ 18366 24661
= 24662 24262
+ 17121 24269
+ 17121 1
+ 2199 24665
= 24664 24666
+ 17255 1
+ 5 24668
= 24283 24669
all 24670
spec 34 17101 3769
spec 24671 9567 24672
spec 24667 24231 24673
refl 24660
law 24675
subst 24663 24659 24594 24674 24676
+ 17121 24262
+ 18366 24665
= 24678 24679
spec 24671 24230 24672
spec 24680 24644 24681
subst 24658 24660 24595 24677 24682
refl 24654
law 24684
subst 24657 24653 24595 24683 24685
+ 17121 8
+ 5 24665
= 24687 24688
spec 24671 1 24672
spec 24689 24645 24690
subst 24652 24654 24596 24686 24691
+ 24231 24353
+ 17101 24693
+ 24589 24356
+ 17121 24695
= 24696 24665
= 24695 1
+ 9567 112
+ 24230 24699
+ 1 24700
+ 2372 24701
+ 2199 127
+ 18366 24703
+ 5 24704
+ 9710 24705
= 24706 1
+ 2372 24700
+ 1 24708
+ 9710 24704
+ 5 24710
= 24711 8
= 24710 1
+ 2372 24699
+ 24230 24714
+ 9710 24703
+ 18366 24716
= 24717 24262
+ 9710 24269
+ 2199 24278
= 24719 24720
+ 12005 8
+ 5 16356
= 24722 24723
all 24724
spec 34 2372 3769
spec 24725 9567 24726
spec 24721 112 24727
refl 24715
law 24729
subst 24718 24714 24644 24728 24730
+ 9710 24262
+ 18366 24278
= 24732 24733
spec 24725 24230 24726
spec 24734 24699 24735
subst 24713 24715 24645 24731 24736
refl 24709
law 24738
subst 24712 24708 24645 24737 24739
+ 9710 8
+ 5 24278
= 24741 24742
spec 24725 1 24726
spec 24743 24700 24744
subst 24707 24709 24646 24740 24745
+ 112 24353
+ 2372 24747
+ 127 24356
+ 9710 24749
= 24750 24278
= 24749 1
+ 112 24352
+ 1 24753
+ 127 24355
+ 5 24755
= 24756 8
= 24755 1
+ 112 9567
+ 24230 24759
+ 127 2199
+ 18366 24761
= 24762 24262
= 128 21427
spec 15 112 3769
spec 24764 9567 24765
refl 24760
law 24767
subst 24763 24759 24699 24766 24768
+ 127 24262
+ 18366 128
= 24770 24771
+ 240 8
+ 5 402
= 24773 24774
all 24775
spec 34 112 3769
spec 24776 24230 24777
spec 24772 9567 24778
subst 24758 24760 24700 24769 24779
refl 24754
law 24781
subst 24757 24753 24700 24780 24782
+ 5 128
= 16383 24784
spec 24776 1 24777
spec 24785 24352 24786
subst 24752 24754 24701 24783 24787
refl 24748
law 24789
subst 24751 24747 24701 24788 24790
+ 24589 1
+ 9710 128
= 24792 24793
+ 12005 5
+ 24795 1
= 24796 24722
all 24797
spec 23 2372 3769
spec 24798 112 24799
spec 24794 24353 24800
subst 24698 24748 24702 24791 24801
subst 24698 24702 24646 24746 24802
refl 24694
law 24804
subst 24697 24693 24646 24803 24805
+ 24590 1
+ 17121 24792
= 24807 24808
spec 24285 24231 24286
spec 24809 24353 24810
subst 24643 24694 24647 24806 24811
subst 24643 24647 24596 24692 24812
refl 24639
law 24814
subst 24642 24638 24596 24813 24815
+ 24591 1
+ 17 24807
= 24817 24818
spec 24297 24232 24298
spec 24819 24353 24820
subst 24593 24639 24597 24816 24821
subst 24593 24597 24236 24637 24822
+ 24233 23978
+ 24591 24222
= 24825 24817
= 24222 1
* 24345 1
* 24349 5
= 24829 1
* 24344 1
+ 55 24831
* 24348 5
+ 357 24833
= 24834 1
+ 1 24831
+ 5 24833
= 24837 8
= 24833 1
* 17100 1
+ 24840 5518
* 17092 5
+ 24842 17652
= 24843 1
+ 24230 5518
+ 18366 17652
= 24846 24262
refl 24845
law 24848
subst 24847 5518 9567 17656 24849
= 24843 18330
= 24842 1
* 127 9567
* 240 2199
= 24854 1
* 9545 240
* 2372 1
* 5 5518
= 24857 24858
spec 85 127 17648
spec 24859 240 24860
* 3507 240
* 5517 525
= 24863 9604
= 5518 9567
spec 66 127 3769
spec 24865 1 24866
refl 24862
law 24868
subst 24864 3507 9545 24867 24869
= 1 24863
spec 18033 1 18034
spec 17580 240 24872
subst 24871 24862 24853 24873 24869
subst 24855 24862 24856 24870 24874
subst 24855 24856 24230 24861 24875
* 127 5518
* 240 17652
= 24878 5518
refl 24877
law 24880
subst 24879 5518 9567 17656 24881
spec 18540 1 18541
subst 24852 24877 24853 24882 24883
subst 24852 24853 24230 24876 24884
refl 24841
law 24886
subst 24851 24840 24230 24885 24887
subst 24844 24845 24352 24850 24888
* 24348 1
+ 18538 16278
= 24890 24891
* 24495 1
+ 18564 59
= 24893 24894
all 24895
spec 80 17100 3769
spec 24896 240 24897
spec 24892 1 24898
subst 24839 24841 24352 24889 24899
refl 24836
law 24901
subst 24838 24831 24352 24900 24902
+ 1 24833
= 24834 24904
refl 24832
law 24906
subst 24905 55 1 18332 24907
subst 24835 24836 24353 24903 24908
* 24349 1
+ 55 24890
= 24910 24911
spec 16313 24344 16314
spec 24912 1 24913
subst 24830 24832 24353 24909 24914
= 24222 64
subst 24916 11176 24345 24572 24225
subst 24827 24828 24353 24915 24917
refl 24824
law 24919
subst 24826 23978 24353 24918 24920
+ 1 24222
= 24228 24922
= 24219 1
= 24219 21427
= 24218 1
= 24218 70
refl 24215
law 24928
subst 24927 11176 24345 24572 24929
subst 24926 24379 24240 24419 24930
refl 24216
law 24932
subst 24925 24215 24240 24931 24933
subst 24924 24265 24233 24301 24934
+ 24216 23978
refl 24936
law 24937
subst 24923 24216 24233 24935 24938
subst 24229 24824 24588 24921 24939
subst 24229 24588 24236 24823 24940
subst 24229 24236 24209 24587 24941
subst 24221 23978 17 24227 24942
subst 24214 24216 525 24217 24943
mp 24210 24211 24944
intro 24945
mp 24207 3769 24946
intro 24947
gen 24948
mp 24202 3769 24949
intro 24950
dne 24951
mp 24199 3769 24952
intro 24953
gen 24954
mp 332 24194 24955
intro 24956
dne 24957
mp 1424 24188 24958
intro 24959
intro 24960
intro 24961
gen 24962
gen 24963
gen 24964
gen 24965
gen 24966
mp 1434 24181 24967
intro 24968
+ 8844 17
* 1534 24970
+ 112 24971
= 24972 1
* 1 8847
* 112 112
* 17 24975
* 1 24976
+ 17 8847
+ 5 24978
+ 24977 24979
+ 24974 24980
+ 17089 24981
+ 64 24982
* 5 24970
+ 24984 112
* 24985 238
+ 24986 17
= 1 24987
= 24987 1
+ 24977 24978
+ 24974 24990
+ 17089 24991
+ 64 24992
+ 24993 5
* 112 127
* 5 24995
* 127 127
* 112 24997
* 5 24998
+ 112 24995
+ 24999 25000
+ 24996 25001
+ 17132 25002
+ 8846 25003
+ 25004 17
= 25005 1
+ 24992 5
+ 64 25007
+ 25003 17
+ 8846 25009
= 25010 17870
= 25009 1
+ 24991 5
+ 17089 25013
+ 25002 17
+ 17132 25015
= 25016 17160
= 25015 1
+ 24990 5
+ 24974 25019
+ 25001 17
+ 24996 25021
+ 24996 1
= 25022 25023
= 25021 1
+ 24978 5
+ 24977 25026
+ 25000 17
+ 24999 25028
+ 24999 1
= 25029 25030
= 25028 1
+ 5 8847
+ 17 25033
+ 112 25
+ 17 113
= 25035 25036
all 24785
spec 34 17 3769
spec 25038 5 25039
spec 25037 8847 25040
+ 17 17847
+ 24995 17
+ 112 25043
= 25044 113
+ 24995 1
+ 1 24995
= 25046 25047
spec 15 8847 3769
spec 25048 5 25049
refl 25042
law 25051
subst 25045 17847 25033 25050 25052
+ 25000 1
+ 112 25046
= 25054 25055
spec 16385 8847 16386
spec 25056 5 25057
subst 25032 25042 25034 25053 25058
subst 25032 25034 24979 25041 25059
refl 25027
law 25061
subst 25031 25026 24979 25060 25062
+ 25001 1
+ 24999 25054
= 25064 25065
* 240 240
* 127 25067
* 17 25068
+ 25069 5
+ 25070 1
+ 25069 8
= 25071 25072
all 25073
spec 23 24977 3769
spec 25074 24978 25075
spec 25066 5 25076
subst 25025 25027 24980 25063 25077
refl 25020
law 25079
subst 25024 25019 24980 25078 25080
+ 25002 1
+ 24996 25064
= 25082 25083
* 17 17100
+ 25085 5
+ 25086 1
+ 25085 8
= 25087 25088
all 25089
spec 23 24974 3769
spec 25090 24990 25091
spec 25084 5 25092
subst 25018 25020 24981 25081 25093
refl 25014
law 25095
subst 25017 25013 24981 25094 25096
+ 25003 1
+ 17132 25082
= 25098 25099
spec 17535 24991 17536
spec 25100 5 25101
subst 25012 25014 24982 25097 25102
refl 25008
law 25104
subst 25011 25007 24982 25103 25105
+ 25004 1
+ 8846 25098
= 25107 25108
spec 18795 24992 18796
spec 25109 5 25110
subst 25006 25008 24983 25106 25111
= 24987 42
= 24986 1
+ 24974 17
+ 64 25115
+ 51 112
* 25116 25117
+ 24996 112
+ 8846 25119
* 25120 24524
= 25121 1
+ 64 17089
+ 25123 24991
+ 8846 17132
+ 25125 1
+ 8846 17160
= 25126 25127
spec 18795 17089 18796
spec 25128 24991 25129
* 64 25117
* 25115 25117
+ 25131 25132
* 8846 24524
* 25119 24524
+ 25134 25135
= 25136 1
+ 25123 25132
+ 25125 25135
= 25139 25126
= 25135 1
+ 24974 24977
+ 25142 24978
+ 24996 24999
+ 25144 1
+ 24996 25030
= 25145 25146
spec 25090 24977 25091
spec 25147 24978 25148
* 24974 25117
* 17 25117
+ 25150 25151
* 24996 24524
* 112 24524
+ 25153 25154
= 25155 1
+ 25142 25151
+ 25144 25154
= 25158 25145
= 25154 1
+ 24391 8847
+ 5502 24995
= 25162 25047
spec 53 17 3769
refl 25161
law 25165
subst 25163 24391 17 25164 25166
* 112 356
+ 5502 1234
= 25168 25169
* 127 8
* 127 5
+ 25172 3507
= 25171 25173
all 25174
spec 74 17 3769
spec 25175 51 25176
spec 25170 112 25177
subst 25160 25161 24978 25167 25178
refl 25157
law 25180
subst 25159 25151 24978 25179 25181
+ 1 25154
= 25155 25183
= 25153 1
* 24974 51
* 24974 112
+ 25186 25187
* 24996 51
* 24996 127
+ 25189 25190
= 25191 1
+ 24974 25187
+ 24996 25190
= 25194 25023
= 25190 1
* 8847 112
* 1 25197
* 24995 127
* 5 25199
= 25200 59
* 24995 1
* 112 3507
= 25202 25203
* 25172 1
* 127 59
= 25205 25206
all 25207
spec 86 17 3769
spec 25208 112 25209
spec 25204 112 25210
refl 25198
law 25212
subst 25201 25197 24976 25211 25213
* 24996 1
* 5 25202
= 25215 25216
spec 85 8847 17648
spec 25217 112 25218
subst 25196 25198 24977 25214 25219
refl 25193
law 25221
subst 25195 25187 24977 25220 25222
+ 1 25190
= 25191 25224
spec 53 24974 3769
refl 25188
law 25227
subst 25225 25186 24974 25226 25228
subst 25192 25193 25142 25223 25229
* 24996 356
+ 25189 25215
= 25231 25232
* 25085 8
* 25085 5
* 25085 1
+ 25235 25236
= 25234 25237
all 25238
spec 74 24974 3769
spec 25239 51 25240
spec 25233 112 25241
subst 25185 25188 25142 25230 25242
refl 25152
law 25244
subst 25184 25150 25142 25243 25245
subst 25156 25157 25143 25182 25246
* 25119 1
+ 25215 1234
= 25248 25249
* 25086 1
+ 25236 59
= 25251 25252
all 25253
spec 80 24974 3769
spec 25254 17 25255
spec 25250 25117 25256
subst 25141 25152 25143 25247 25257
subst 25141 25143 24991 25149 25258
refl 25138
law 25260
subst 25140 25132 24991 25259 25261
+ 1 25135
= 25136 25263
= 25134 1
* 64 51
+ 25266 17792
* 8846 51
+ 25268 17795
= 25269 1
+ 64 17792
+ 8846 17795
= 25272 17870
refl 25271
law 25274
subst 25273 17792 17089 17839 25275
+ 1 17795
= 25269 25277
spec 53 64 3769
refl 25267
law 25280
subst 25278 25266 64 25279 25281
subst 25270 25271 25123 25276 25282
* 8846 356
+ 25268 17835
= 25284 25285
spec 18755 51 18756
spec 25286 112 25287
subst 25265 25267 25123 25283 25288
refl 25133
law 25290
subst 25264 25131 25123 25289 25291
subst 25137 25138 25124 25262 25292
* 25120 1
+ 17835 25248
= 25294 25295
spec 17852 25115 17853
spec 25296 25117 25297
subst 25122 25133 25124 25293 25298
subst 25122 25124 24993 25130 25299
* 25116 261
* 25120 238
= 25302 25294
= 238 1
+ 112 51
spec 24764 51 24765
= 1 24546
= 24546 1
s 5575
= 24550 193
refl 25309
law 25311
subst 25310 5575 112 5577 25312
addS 112 0
law 25314
subst 25308 25309 261 25313 25315
refl 25305
law 25317
subst 25307 25305 261 25316 25318
subst 25304 25305 25117 25306 25319
refl 25301
law 25321
subst 25303 261 25117 25320 25322
* 1 238
= 24986 25324
= 24985 1
+ 64 24974
+ 25327 17
+ 8846 24996
+ 25329 1
+ 8846 25023
= 25330 25331
spec 18795 24974 18796
spec 25332 17 25333
= 24985 8626
= 24984 1
* 1 25033
* 5 25
+ 8846 59
= 25338 25339
spec 73 5 24437
spec 25340 8847 25341
= 24984 59
= 24970 1
= 24970 42
= 3507 9545
spec 66 112 3769
spec 25346 17 25347
refl 1403
law 25349
subst 25345 1313 8847 25348 25350
subst 25344 17847 25033 25050 25351
refl 1406
law 25353
subst 25343 1403 25033 25352 25354
subst 25336 25337 25327 25342 25355
refl 1407
law 25357
subst 25335 1406 25327 25356 25358
subst 25326 25328 25116 25334 25359
refl 1408
law 25361
subst 25325 1407 25116 25360 25362
subst 25114 25301 25118 25323 25363
subst 25114 25118 24993 25300 25364
refl 1409
law 25366
subst 25113 1408 24993 25365 25367
subst 24989 24994 24983 25112 25368
subst 24988 1409 24983 25369 25367
+ 24977 25033
+ 24974 25371
+ 17089 25372
+ 64 25373
+ 17 25374
+ 17 24995
+ 24999 25376
+ 24996 25377
+ 17132 25378
+ 8846 25379
+ 112 25380
= 25381 1
+ 17 25373
+ 64 25383
+ 112 25379
+ 8846 25385
= 25386 17870
= 25385 1
+ 17 25372
+ 17089 25389
+ 112 25378
+ 17132 25391
= 25392 17160
= 25391 1
+ 17 25371
+ 24974 25395
+ 112 25377
+ 24996 25397
= 25398 25023
= 25397 1
+ 24977 25034
+ 112 25376
+ 24999 25402
= 25403 25030
refl 25401
law 25405
subst 25404 25034 24979 25041 25406
+ 112 25030
+ 24999 113
= 25408 25409
spec 25038 24977 25039
spec 25410 25033 25411
subst 25400 25401 24980 25407 25412
refl 25396
law 25414
subst 25399 25395 24980 25413 25415
+ 112 25023
+ 24996 113
= 25417 25418
spec 25038 24974 25039
spec 25419 25371 25420
subst 25394 25396 24981 25416 25421
refl 25390
law 25423
subst 25393 25389 24981 25422 25424
+ 112 17160
+ 17132 113
= 25426 25427
spec 25038 17089 25039
spec 25428 25372 25429
subst 25388 25390 24982 25425 25430
refl 25384
law 25432
subst 25387 25383 24982 25431 25433
+ 112 17870
+ 8846 113
= 25435 25436
spec 25038 64 25039
spec 25437 25373 25438
subst 25382 25384 24983 25434 25439
= 24972 113
= 24971 1
+ 1 3547
+ 51 25443
* 25444 25033
+ 5 17098
+ 51 25446
* 25447 25376
= 25448 1
+ 17089 25142
+ 64 25450
+ 25033 25451
+ 17132 25144
+ 8846 25453
+ 25376 25454
= 25455 1
+ 24977 8847
+ 24974 25457
+ 17089 25458
+ 64 25459
+ 5 25460
+ 24999 24995
+ 24996 25462
+ 17132 25463
+ 8846 25464
+ 17 25465
= 25466 1
+ 5 25459
+ 64 25468
+ 17 25464
+ 8846 25470
= 25471 17870
= 25470 1
+ 5 25458
+ 17089 25474
+ 17 25463
+ 17132 25476
= 25477 17160
= 25476 1
+ 5 25457
+ 24974 25480
+ 17 25462
+ 24996 25482
= 25483 25023
+ 17 25030
+ 24999 25
= 25485 25486
spec 24619 24977 24620
spec 25487 8847 25488
refl 25481
law 25490
subst 25484 25480 25371 25489 25491
+ 17 25023
+ 24996 25
= 25493 25494
spec 24619 24974 24620
spec 25495 25457 25496
subst 25479 25481 25372 25492 25497
refl 25475
law 25499
subst 25478 25474 25372 25498 25500
+ 17 17160
+ 17132 25
= 25502 25503
spec 24619 17089 24620
spec 25504 25458 25505
subst 25473 25475 25373 25501 25506
refl 25469
law 25508
subst 25472 25468 25373 25507 25509
+ 17 17870
+ 8846 25
= 25511 25512
spec 24619 64 24620
spec 25513 25459 25514
subst 25467 25469 25374 25510 25515
+ 8847 25451
+ 5 25517
+ 24995 25454
+ 17 25519
= 25520 25
= 25519 1
+ 8847 25450
+ 64 25523
+ 24995 25453
+ 8846 25525
= 25526 17870
= 25525 1
+ 8847 25142
+ 17089 25529
+ 24995 25144
+ 17132 25531
= 25532 17160
= 25531 1
+ 8847 24977
+ 24974 25535
+ 24995 24999
+ 24996 25537
= 25538 25023
spec 25048 24977 25049
refl 25536
law 25541
subst 25539 25535 25457 25540 25542
+ 24995 25023
+ 24996 25046
= 25544 25545
+ 17100 8
+ 17100 1
+ 5 25548
= 25547 25549
all 25550
spec 34 8847 3769
spec 25551 24974 25552
spec 25546 24977 25553
subst 25534 25536 25458 25543 25554
refl 25530
law 25556
subst 25533 25529 25458 25555 25557
+ 24995 17160
+ 17132 25046
= 25559 25560
spec 25551 17089 25552
spec 25561 25142 25562
subst 25528 25530 25459 25558 25563
refl 25524
law 25565
subst 25527 25523 25459 25564 25566
+ 24995 17870
+ 8846 25046
= 25568 25569
spec 25551 64 25552
spec 25570 25450 25571
subst 25522 25524 25460 25567 25572
refl 25518
law 25574
subst 25521 25517 25460 25573 25575
+ 25376 1
+ 17 25046
= 25577 25578
spec 24297 8847 24298
spec 25579 25451 25580
subst 25456 25518 25461 25576 25581
subst 25456 25461 25374 25516 25582
* 51 25033
* 25443 25033
+ 25584 25585
* 51 25376
* 25446 25376
+ 25587 25588
= 25589 1
+ 25033 25585
+ 25376 25588
= 25592 25577
= 25588 1
+ 17089 24977
+ 25327 25595
+ 17132 24999
+ 25329 25597
= 25598 1
+ 24974 25595
+ 64 25600
+ 24996 25597
+ 8846 25602
= 25603 17870
+ 24996 17160
+ 17132 25023
= 25605 25606
+ 25085 1
+ 5 25608
= 25088 25609
all 25610
spec 34 24974 3769
spec 25611 17089 25612
spec 25607 24977 25613
refl 25601
law 25615
subst 25604 25600 25450 25614 25616
spec 25332 25595 25333
subst 25599 25601 25451 25617 25618
* 3547 25033
+ 25337 25620
* 5 25376
* 17098 25376
+ 25622 25623
= 25624 1
+ 25327 25620
+ 25329 25623
= 25627 25330
= 25623 1
* 3547 5
* 3547 8847
+ 25630 25631
* 17098 17
* 17098 24995
+ 25633 25634
= 25635 1
+ 17089 25631
+ 17132 25634
= 25638 17160
= 25634 1
* 112 8847
* 1 25641
* 127 24995
* 5 25643
= 25644 59
= 25643 1
* 1313 112
* 8844 127
= 25648 9545
refl 25647
law 25650
subst 25649 1313 8847 25348 25651
= 1 25648
* 8844 1
* 127 1234
= 25654 25655
spec 17581 17 17582
spec 25656 112 25657
subst 25653 25647 25641 25658 25651
subst 25646 25647 25197 25652 25659
subst 25646 25197 24976 25211 25660
refl 25642
law 25662
subst 25645 25641 24976 25661 25663
* 17098 1
* 5 3507
= 25665 25666
spec 85 112 17648
spec 25667 8847 25668
subst 25640 25642 24977 25664 25669
refl 25637
law 25671
subst 25639 25631 24977 25670 25672
+ 1 25634
= 25635 25674
= 25633 1
* 1 148
* 5 146
= 25678 59
spec 25346 5 25347
refl 25677
law 25681
subst 25679 148 17088 25680 25682
spec 25667 5 25668
subst 25676 25677 17089 25683 25684
refl 25632
law 25686
subst 25675 25630 17089 25685 25687
subst 25636 25637 25595 25673 25688
* 17098 25
+ 25633 25665
= 25690 25691
* 16232 8
* 16232 5
* 16232 1
+ 25694 25695
= 25693 25696
all 25697
spec 74 3547 3769
spec 25698 5 25699
spec 25692 8847 25700
subst 25629 25632 25595 25689 25701
refl 25626
law 25703
subst 25628 25620 25595 25702 25704
+ 1 25623
= 25624 25706
refl 25621
law 25708
subst 25707 25337 25327 25342 25709
subst 25625 25626 25596 25705 25710
* 25446 1
+ 59 25665
= 25712 25713
spec 79 3547 24462
spec 25714 25033 25715
subst 25594 25621 25596 25711 25716
subst 25594 25596 25451 25619 25717
refl 25591
law 25719
subst 25593 25585 25451 25718 25720
+ 1 25588
= 25589 25722
= 25587 1
* 51 8847
+ 357 25725
* 51 24995
+ 9904 25727
= 25728 1
+ 5 25725
+ 17 25727
= 25731 25
spec 56 8847 3769
refl 25730
law 25734
subst 25732 25725 8847 25733 25735
+ 1 25727
= 25728 25737
refl 25726
law 25739
subst 25738 357 5 17939 25740
subst 25729 25730 25033 25736 25741
* 51 25
+ 9904 55
= 25743 25744
spec 17768 5 17769
spec 25745 8847 25746
subst 25724 25726 25033 25742 25747
refl 25586
law 25749
subst 25723 25584 25033 25748 25750
subst 25590 25591 25452 25721 25751
* 25447 1
+ 55 25712
= 25753 25754
spec 16313 25443 16314
spec 25755 25033 25756
subst 25449 25586 25452 25752 25757
subst 25449 25452 25374 25583 25758
* 25444 1403
* 25447 24970
= 25761 25753
refl 25760
law 25763
subst 25762 1403 25033 25352 25764
* 1 24970
= 24971 25766
= 1534 1
+ 25443 51
+ 25446 51
= 25770 1
+ 51 3547
+ 1 25772
+ 5 356
= 25774 15959
spec 34 1 3769
spec 33 51 25776
spec 25775 3547 25777
+ 3547 51
+ 1 25779
+ 17098 51
+ 5 25781
= 25782 8
+ 17098 1
+ 1 17098
= 25784 25785
spec 15 3547 3769
spec 25786 51 25787
refl 25780
law 25789
subst 25783 25779 25772 25788 25790
+ 25446 1
+ 5 25784
= 25792 25793
spec 22 3547 24338
spec 25794 51 25795
subst 25771 25780 25773 25791 25796
subst 25771 25773 25444 25778 25797
s 25443
= 1 25770
+ 25443 0
s 25801
+ 25446 0
s 25803
= 25804 193
add0 25443
law 25806
refl 25802
law 25808
subst 25805 25801 25443 25807 25809
addS 25443 0
law 25811
subst 25771 25802 25799 25810 25812
refl 25769
law 25814
subst 25800 25769 25799 25813 25815
= 1534 193
= 246 1
* 25117 1
* 24524 5
= 25820 1
+ 55 1234
+ 357 25172
= 25823 1
+ 1 1234
+ 5 25172
= 25826 8
spec 25346 1 25347
refl 25825
law 25829
subst 25827 1234 3547 25828 25830
+ 1 25172
= 25823 25832
refl 25822
law 25834
subst 25833 55 1 18332 25835
subst 25824 25825 25443 25831 25836
* 24524 1
+ 55 3507
= 25838 25839
spec 16313 112 16314
spec 25840 1 25841
subst 25821 25822 25443 25837 25842
= 246 64
refl 266
law 25845
subst 25844 261 25117 25320 25846
subst 25818 25819 25443 25843 25847
refl 1402
law 25849
subst 25817 266 25443 25848 25850
subst 25768 25799 25769 25816 25851
subst 25768 25769 25444 25798 25852
refl 1404
law 25854
subst 25767 1402 25444 25853 25855
subst 25442 25760 25445 25765 25856
subst 25442 25445 25374 25759 25857
refl 1405
law 25859
subst 25441 1404 25374 25858 25860
subst 24973 25375 24983 25440 25861
subst 24973 24983 1409 25370 25862
gen 25863
gen 25864
gen 25865
gen 25866
mp 1414 24969 25867
intro 25868
imp 1383 23777
all 25870
imp 25871 89
all 25872
imp 25873 89
imp 204 25874
all 25875
spec 25875 1 3769
spec 92 1 3769
mp 92 25877 25878
intro 25879
imp 278 23777
all 25881
imp 25882 89
all 25883
imp 25884 89
imp 234 25885
imp 25875 25886
all 25887
imp 1050 1392
all 25889
imp 25890 89
all 25891
imp 25892 89
imp 97 25893
ind 25875
* 6 112
s 25896
* 25897 1
* 294 0
s 25899
= 25898 25900
imp 25901 89
all 25902
imp 25903 89
imp 1050 25904
all 25905
spec 25891 0 3769
mp 25906 25907 19192
intro 25908
intro 25909
mp 25894 25895 25910
spec 23716 5 23717
mp 102 25912 23719
mp 234 25913 3769
mp 204 3769 25914
* 11274 17
s 25916
= 23787 25917
imp 25918 89
all 25919
imp 25920 89
imp 14697 25921
all 25922
imp 25923 89
all 25924
imp 25925 89
* 1344 5
= 25927 23979
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
all 25932
* 1458 5
= 25934 23991
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 14656 25941
imp 14489 25942
imp 23233 25943
imp 3916 25944
imp 22822 23275
imp 1225 25946
all 25947
* 1553 5
s 24017
= 25949 25950
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
all 25955
imp 25956 89
imp 234 25957
imp 13087 25958
imp 25948 25959
imp 23271 25960
all 25961
= 356 608
imp 25963 89
all 25964
imp 25965 89
= 59 407
imp 25967 89
all 25968
imp 25969 89
imp 1328 25970
imp 1225 25971
all 25972
* 1585 5
* 22546 1
s 25975
= 25974 25976
imp 25977 89
all 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
imp 234 25983
imp 1339 25984
imp 25973 25985
imp 25966 25986
all 25987
all 25988
spec 1360 112 3769
spec 25989 17 25990
spec 25962 17 25991
spec 25945 5 25992
mp 1324 25993 3769
mp 1335 25994 3769
spec 92 17 3769
mp 14433 25995 25996
mp 1606 25997 3769
* 24121 17
s 25999
= 24149 26000
imp 26001 89
all 26002
imp 26003 89
imp 392 26004
all 26005
imp 26006 89
all 26007
imp 26008 89
* 23469 1
* 23500 17
s 26011
= 26010 26012
imp 26013 89
all 26014
imp 26015 89
imp 3302 26016
all 26017
imp 26018 89
all 26019
imp 26020 89
* 127 26000
+ 26022 17
* 24121 26023
s 26024
= 24149 26025
imp 26026 89
all 26027
imp 26028 89
imp 392 26029
all 26030
* 17 23979
+ 26032 1
spec 26019 26033 3769
* 1585 1
= 26035 5
imp 26036 89
all 26037
imp 26038 89
s 24222
* 23836 26040
* 112 26040
+ 26042 5
* 11274 26043
s 26044
= 1 26025
* 24121 1
s 26047
* 127 26048
+ 26049 1
* 24121 26050
s 26051
* 24123 26048
= 26052 26053
* 23500 1
s 26055
* 5 26056
+ 26057 1
* 23500 26058
s 26059
* 23500 5
s 26061
* 26062 26056
= 26060 26063
all 26064
spec 1371 11274 3769
spec 26065 112 26066
spec 26054 5 26067
refl 26045
law 26069
subst 26046 26045 26041 26068 26070
imp 8628 89
* 24123 26000
= 24149 26073
imp 26074 89
all 26075
imp 26076 89
* 23500 240
s 26078
= 26035 26079
imp 26080 89
all 26081
imp 26082 89
* 26079 5
= 26035 26084
imp 26085 89
all 26086
imp 26087 89
imp 26083 26088
= 24073 17
imp 26090 89
all 26091
imp 26092 89
= 24073 69
imp 26094 89
all 26095
imp 26096 89
imp 26093 26097
all 26098
* 193 525
s 26100
spec 1245 26101 3769
spec 26099 23836 26102
spec 26089 26040 26103
= 26010 26079
imp 26105 89
all 26106
imp 26107 89
imp 3075 26108
spec 26109 1 3769
spec 209 127 11565
spec 1247 127 11567
mp 392 26112 3769
mp 13839 26111 26113
mp 26072 26114 3769
mp 3327 26110 26115
mp 24153 26104 26116
mp 26077 3769 26117
intro 26118
* 23500 112
s 26120
* 26079 26121
= 26010 26122
imp 26123 89
all 26124
imp 26125 89
subst 4048 1 127 3769 4090
* 526 407
s 26128
* 26129 1
= 26130 5
imp 26131 89
all 26132
imp 26133 89
* 26040 23836
= 1 26073
* 24123 1
* 1 24123
= 26137 26138
spec 66 23836 3769
spec 26139 26040 26140
refl 26041
law 26142
subst 26136 26041 26135 26141 26143
* 22516 1
= 26145 26000
imp 26146 89
all 26147
imp 26148 89
= 26130 26121
imp 26150 89
all 26151
imp 26152 89
* 26121 5
= 26130 26154
imp 26155 89
all 26156
imp 26157 89
imp 26153 26158
* 609 584
s 26160
* 26161 1
= 26162 17
imp 26163 89
all 26164
imp 26165 89
= 26162 69
imp 26167 89
all 26168
imp 26169 89
imp 26166 26170
all 26171
spec 1245 22487 3769
spec 26172 26040 26173
spec 26159 23836 26174
* 22487 17
= 26176 26040
spec 26147 17 3769
mp 26177 26178 3769
intro 26179
mp 26149 26175 26180
subst 26134 26135 26041 26144 26181
subst 26126 127 1 26127 26182
mp 26077 3769 26183
intro 26184
mp 26072 26119 26185
intro 26186
dne 26187
subst 26039 26041 26045 26071 26188
intro 26189
gen 26190
mp 26031 26034 26191
intro 26192
mp 26021 3769 26193
intro 26194
gen 26195
mp 25930 3769 26196
intro 26197
dne 26198
mp 26009 3769 26199
intro 26200
gen 26201
mp 25933 25998 26202
intro 26203
dne 26204
mp 25926 3769 26205
intro 26206
gen 26207
mp 25873 25915 26208
intro 26209
dne 26210
intro 26211
intro 26212
gen 26213
mp 25888 25911 26214
mp 25876 25880 26215
intro 26216
intro 26217
gen 26218
gen 26219
mp 1401 25869 26220
intro 26221
s 148
* 17 26223
+ 26224 5
* 112 26225
s 26226
= 26227 1
* 17 17
* 5 26229
* 1 26230
+ 11959 8846
+ 26231 26232
+ 51 26233
s 1313
* 26235 26223
= 1 26236
= 26236 1
+ 51 8846
+ 51 11959
* 26239 26240
+ 51 8847
+ 51 17088
* 26242 26243
= 26244 1
+ 26231 8846
+ 26240 26246
* 5 24976
+ 26248 8847
+ 26243 26249
= 26250 1
+ 11959 26246
+ 51 26252
+ 17088 26249
+ 51 26254
= 26255 356
+ 26248 1
+ 17088 26257
+ 17088 1
+ 26248 26259
= 26258 26260
+ 12129 8
+ 12129 1
+ 5 26263
= 26262 26264
all 26265
spec 34 11959 3769
spec 26266 26231 26267
spec 26261 8846 26268
refl 26253
law 26270
subst 26256 26252 26233 26269 26271
+ 26243 1
+ 51 26259
= 26273 26274
spec 15961 11959 15962
spec 26275 26246 26276
subst 26251 26253 26234 26272 26277
* 51 26240
* 8846 26240
+ 26279 26280
* 51 26243
* 8847 26243
+ 26282 26283
= 26284 1
+ 26240 26280
+ 26243 26283
= 26287 26273
= 26283 1
+ 8846 26231
+ 8847 1
+ 1 8847
= 26291 26292
spec 15 8846 3769
spec 26293 26231 26294
* 8846 11959
+ 25268 26296
* 8847 51
* 8847 17088
+ 26298 26299
= 26300 1
+ 8846 26296
+ 8847 26299
= 26303 26291
= 26299 1
* 1 26229
* 5 26306
* 5 24975
* 17 26308
= 26309 1
* 64 26229
spec 17837 26229 17838
* 59 26229
* 69 24975
* 1 24975
= 26314 26315
refl 26313
law 26317
subst 26316 59 64 17882 26318
= 1 26314
spec 84 26229 17887
subst 26320 26313 26307 26321 26318
subst 26310 26313 26311 26319 26322
subst 26310 26311 26231 26312 26323
* 17 11959
* 5 26325
* 112 17088
* 17 26327
= 26328 70
= 26327 1
* 11959 17
* 17088 1
* 5 1234
= 26332 26333
spec 85 17 17648
spec 26334 17 26335
* 70 17
* 148 112
= 26338 3547
spec 20712 1 20713
refl 26337
law 26341
subst 26339 70 11959 26340 26342
= 1 26338
spec 25208 1 25209
spec 17618 17 26345
subst 26344 26337 26325 26346 26342
subst 26330 26337 26331 26343 26347
subst 26330 26331 26306 26336 26348
refl 26326
law 26350
subst 26329 26325 26306 26349 26351
spec 20721 11959 20722
subst 26305 26326 26307 26352 26353
subst 26305 26307 26231 26324 26354
refl 26302
law 26356
subst 26304 26296 26231 26355 26357
+ 1 26299
= 26300 26359
spec 53 8846 3769
refl 26297
law 26362
subst 26360 25268 8846 26361 26363
subst 26301 26302 26290 26358 26364
* 8847 356
+ 26298 17849
= 26366 26367
* 24995 8
* 24995 5
+ 26370 25202
= 26369 26371
all 26372
spec 74 8846 3769
spec 26373 51 26374
spec 26368 11959 26375
subst 26289 26297 26290 26365 26376
subst 26289 26290 26246 26295 26377
refl 26286
law 26379
subst 26288 26280 26246 26378 26380
+ 1 26283
= 26284 26382
= 26282 1
* 51 11959
+ 19247 26385
* 51 17088
+ 19247 26387
= 26388 1
+ 51 26385
+ 51 26387
= 26391 356
spec 56 11959 3769
refl 26390
law 26394
subst 26392 26385 11959 26393 26395
+ 1 26387
= 26388 26397
refl 26386
law 26399
subst 26398 19247 51 19327 26400
subst 26389 26390 26240 26396 26401
* 51 356
+ 19247 55
= 26403 26404
spec 17768 51 17769
spec 26405 11959 26406
subst 26384 26386 26240 26402 26407
refl 26281
law 26409
subst 26383 26279 26240 26408 26410
subst 26285 26286 26247 26381 26411
* 26242 1
+ 55 17849
= 26413 26414
spec 16313 8846 16314
spec 26415 26240 26416
subst 26245 26281 26247 26412 26417
subst 26245 26247 26234 26278 26418
* 26239 1362
* 26242 26223
= 26421 26413
= 26223 1
+ 11959 51
+ 1 17088
= 26259 26425
spec 15 11959 3769
spec 26426 51 26427
s 11959
+ 17088 51
= 1 26430
= 26430 1
+ 11959 0
s 26433
+ 17088 0
s 26435
= 26436 193
add0 11959
law 26438
refl 26434
law 26440
subst 26437 26433 11959 26439 26441
addS 11959 0
law 26443
subst 26432 26434 26429 26442 26444
refl 26424
law 26446
subst 26431 26424 26429 26445 26447
= 26223 193
refl 1362
law 26450
subst 26449 70 11959 26340 26451
subst 26423 26429 26424 26448 26452
subst 26423 26424 26240 26428 26453
refl 26420
law 26455
subst 26422 1362 26240 26454 26456
* 1 26223
= 26236 26458
= 26235 1
+ 8846 51
spec 26293 51 26294
s 8846
+ 8847 51
= 1 26464
= 26464 1
+ 8846 0
s 26467
+ 8847 0
s 26469
= 26470 193
add0 8846
law 26472
refl 26468
law 26474
subst 26471 26467 8846 26473 26475
addS 8846 0
law 26477
subst 26466 26468 26463 26476 26478
refl 26461
law 26480
subst 26465 26461 26463 26479 26481
= 26235 193
refl 1367
law 26484
subst 26483 69 8846 20714 26485
subst 26460 26463 26461 26482 26486
subst 26460 26461 26239 26462 26487
refl 1368
law 26489
subst 26459 1367 26239 26488 26490
subst 26238 26420 26241 26457 26491
subst 26238 26241 26234 26419 26492
subst 26237 1368 26234 26493 26490
+ 26233 51
+ 17088 8847
+ 26248 26496
+ 26497 51
= 26498 1
+ 51 26232
+ 26231 26500
+ 26248 356
+ 51 26257
= 26502 26503
* 17 24998
+ 26505 8
+ 26505 1
+ 5 26507
= 26506 26508
all 26509
spec 34 26231 3769
spec 26510 51 26511
spec 26504 26232 26512
+ 26232 51
+ 26231 26514
+ 26496 51
+ 26248 26516
= 26517 26257
= 26516 1
+ 11959 26239
+ 17088 356
= 26521 26274
spec 26266 51 26267
spec 26522 8846 26523
+ 11959 26461
+ 17088 26464
= 26526 26259
refl 26525
law 26528
subst 26527 26461 26239 26462 26529
+ 26496 1
+ 17088 26291
= 26531 26532
+ 12129 5
+ 26534 1
= 26535 26262
all 26536
spec 23 11959 3769
spec 26537 8846 26538
spec 26533 51 26539
subst 26519 26525 26520 26530 26540
subst 26519 26520 26500 26524 26541
refl 26515
law 26543
subst 26518 26514 26500 26542 26544
+ 26497 1
+ 26248 26531
= 26546 26547
+ 26505 5
+ 26549 1
= 26550 26506
all 26551
spec 23 26231 3769
spec 26552 26232 26553
spec 26548 51 26554
subst 26499 26515 26501 26545 26555
subst 26499 26501 26234 26513 26556
s 26233
= 1 26498
+ 26233 0
s 26560
+ 26497 0
s 26562
= 26563 193
add0 26233
law 26565
refl 26561
law 26567
subst 26564 26560 26233 26566 26568
addS 26233 0
law 26570
subst 26499 26561 26558 26569 26571
refl 26495
law 26573
subst 26559 26495 26558 26572 26574
= 26227 193
= 26226 1
* 1 8846
+ 26578 5
+ 1 26579
* 17 26580
* 5 8847
+ 26582 17
+ 5 26583
* 112 26584
= 26585 1
* 17 26579
+ 70 26587
* 112 26583
+ 148 26589
= 26590 1
+ 11959 26587
+ 17088 26589
= 26593 26259
= 26589 1
* 17 26578
+ 26596 69
* 112 26582
+ 26598 1313
= 26599 1
+ 26231 69
+ 26248 1313
= 26602 26257
refl 26601
law 26604
subst 26603 69 8846 20714 26605
+ 1 1313
= 26599 26607
= 26598 1
* 17 8846
* 1 26610
* 5 25641
= 26612 59
= 25641 1
* 8846 17
spec 20721 17 20722
* 69 17
= 25647 3547
refl 26617
law 26619
subst 26618 69 8846 20714 26620
= 1 25647
* 1313 1
* 112 70
= 26623 26624
spec 25208 5 25209
spec 26625 17 26626
subst 26622 26617 26610 26627 26620
subst 26614 26617 26615 26621 26628
subst 26614 26615 26230 26616 26629
refl 26611
law 26631
subst 26613 26610 26230 26630 26632
* 11959 8846
spec 26334 8846 26335
* 70 8846
* 148 8847
= 26637 24974
refl 26636
law 26639
subst 26638 70 11959 26340 26640
= 1 26637
spec 17618 8846 26345
subst 26642 26636 26596 26643 26640
subst 26609 26636 26634 26641 26644
subst 26609 26634 26611 26635 26645
subst 26609 26611 26231 26633 26646
refl 26597
law 26648
subst 26608 26596 26231 26647 26649
subst 26600 26601 26246 26606 26650
+ 26582 1
* 112 26652
+ 26598 1234
= 26653 26654
spec 25175 26578 25176
spec 26655 5 26656
subst 26595 26597 26246 26651 26657
refl 26592
law 26659
subst 26594 26587 26246 26658 26660
+ 1 26589
= 26590 26662
refl 26588
law 26664
subst 26663 70 11959 26340 26665
subst 26591 26592 26252 26661 26666
spec 25175 1 25176
spec 18313 26579 26668
subst 26586 26588 26252 26667 26669
subst 26586 26252 26233 26269 26670
= 26226 1234
= 26225 1
+ 26579 1
+ 26583 5
= 26675 1
+ 26578 13
+ 26582 8
+ 5 26652
= 26678 26679
* 17 24995
+ 26681 8
+ 26681 1
+ 5 26683
= 26682 26684
all 26685
spec 34 26578 3769
spec 26686 1 26687
spec 26680 5 26688
+ 26578 8
+ 26582 18
= 26691 26652
refl 26690
law 26693
subst 26692 8 13 24577 26694
+ 26583 1
+ 26582 25
= 26696 26697
+ 26681 5
+ 26699 1
= 26700 26682
all 26701
spec 23 26578 3769
spec 26702 5 26703
spec 26698 1 26704
subst 26676 26690 26677 26695 26705
subst 26676 26677 26580 26689 26706
= 26225 13
= 26224 1
* 5 26240
* 17 26243
= 26711 1
+ 5 26578
spec 23750 26578 23751
* 5 11959
+ 15131 26715
* 17 17088
+ 24391 26717
= 26718 1
+ 5 26715
+ 17 26717
= 26721 25
= 26717 1
* 64 17
spec 17837 17 17838
* 59 17
* 69 112
= 26727 3547
refl 26726
law 26729
subst 26728 59 64 17882 26730
= 1 26727
spec 84 17 17887
subst 26732 26726 26715 26733 26730
subst 26723 26726 26724 26731 26734
subst 26723 26724 26578 26725 26735
refl 26720
law 26737
subst 26722 26715 26578 26736 26738
+ 1 26717
= 26718 26740
refl 26716
law 26742
subst 26741 15131 5 24409 26743
subst 26719 26720 26713 26739 26744
spec 24416 11959 24417
subst 26712 26716 26713 26745 26746
subst 26712 26713 26579 26714 26747
= 26224 70
refl 1363
law 26750
subst 26749 1362 26240 26454 26751
subst 26709 26710 26579 26748 26752
refl 1364
law 26754
subst 26708 1363 26579 26753 26755
subst 26673 26674 26580 26707 26756
refl 1365
law 26758
subst 26672 1364 26580 26757 26759
subst 26577 26581 26233 26671 26760
refl 1366
law 26762
subst 26576 1365 26233 26761 26763
subst 26228 26558 26495 26575 26764
subst 26228 26495 26234 26557 26765
subst 26228 26234 1368 26494 26766
gen 26767
gen 26768
gen 26769
mp 1372 26222 26770
intro 26771
* 11090 5
* 22487 1
s 26774
= 26773 26775
imp 26776 89
all 26777
imp 26778 89
imp 26779 89
all 26780
imp 26781 89
= 58 240
imp 26783 89
all 26784
spec 23232 193 3769
spec 1216 1 3769
mp 1216 26786 26787
imp 1504 186
imp 23122 26789
spec 19182 17 19183
spec 26790 112 26791
+ 193 5
= 26793 17
spec 1381 5 3769
+ 6 17
= 26796 1
+ 51 13
+ 168 5
= 1 26799
= 26799 1
+ 51 17
+ 26802 5
= 26803 1
+ 51 18
= 26805 356
refl 15959
law 26807
subst 26806 8 13 24577 26808
+ 26802 1
+ 51 25
= 26810 26811
spec 15961 5 15962
spec 26812 1 26813
subst 26804 15959 26798 26809 26814
= 26799 13
= 168 1
+ 5 51
spec 23750 51 23751
+ 17 51
= 1 26820
= 26820 1
s 14901
s 14903
= 26824 193
refl 26823
law 26826
subst 26825 14901 5 15126 26827
addS 5 0
law 26829
subst 26822 26823 6 26828 26830
refl 26818
law 26832
subst 26821 26818 6 26831 26833
subst 26817 26818 15957 26819 26834
refl 7
law 26836
subst 26816 6 15957 26835 26837
subst 26801 15958 26798 26815 26838
subst 26800 7 26798 26839 26837
+ 356 5
spec 15961 1 15962
spec 15960 5 26842
= 26796 42
= 6 1
spec 15 1 3769
spec 14 51 26846
= 1 26818
= 26818 1
s 19153
= 26823 193
add0 1
law 26852
refl 26850
law 26854
subst 26851 19153 1 26853 26855
addS 1 0
law 26857
subst 26849 26850 193 26856 26858
refl 19353
law 26860
subst 26848 19353 193 26859 26861
subst 26845 19353 356 26847 26862
refl 26793
law 26864
subst 26844 193 356 26863 26865
subst 26797 26841 26798 26843 26866
subst 26797 26798 7 26840 26867
subst 26797 7 17 3769 26868
mp 26794 26795 26869
intro 26870
mp 1383 26792 26871
mp 1985 26872 3769
mp 14656 26788 26873
* 11417 5
s 26145
= 26875 26876
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
all 26881
imp 26882 89
* 11090 1
* 11089 11089
* 11089 26885
s 26886
= 26884 26887
imp 26888 89
all 26889
= 356 11089
imp 26891 89
all 26892
imp 26893 89
spec 1311 1340 3769
spec 21779 240 21780
mp 21769 26896 21782
mp 23271 26897 3769
mp 26894 26895 26898
* 241 407
s 26900
* 26901 5
s 26130
= 26902 26903
imp 26904 89
all 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
* 238 17
* 238 11416
* 26911 26912
+ 26913 5
* 11417 26914
= 26915 26876
imp 26916 89
all 26917
imp 26918 89
* 261 11089
* 21398 26920
+ 26921 1
spec 26908 26922 3769
* 11090 26922
* 22487 26921
s 26925
= 26924 26926
spec 26917 26921 3769
= 26915 1
* 11090 26921
+ 26930 26884
* 11417 26913
+ 26932 26875
= 26933 1
+ 26930 26887
* 11416 11416
* 11416 26936
s 26937
+ 26932 26938
= 26939 1
* 1457 26921
s 26941
+ 26930 26942
* 11130 26913
s 26944
+ 26932 26945
= 26946 1
+ 11090 1457
* 26948 26921
s 26949
+ 11417 11130
* 26951 26913
s 26952
* 1 26913
s 26954
= 26953 26955
= 1 22516
= 22516 1
+ 261 168
* 26959 525
s 26960
+ 238 261
* 26962 608
s 26963
= 26964 1
+ 11089 1457
s 26966
= 1 26951
+ 11417 1
+ 11416 1
s 26970
= 26969 26971
spec 11 11089 3769
spec 26972 1457 26973
refl 26948
law 26975
subst 26968 26948 26967 26974 26976
= 26964 193
* 26962 1
+ 249 266
= 26979 26980
+ 241 5
* 26982 1
+ 15252 59
= 26983 26984
all 26985
spec 80 261 3769
spec 26986 168 26987
spec 26981 525 26988
refl 26961
law 26990
subst 26978 26960 26966 26989 26991
subst 26965 26967 26948 26977 26992
s 5561
= 22516 26994
s 2623
= 1 26962
addS 261 17
law 26998
refl 26959
law 27000
subst 26997 26959 26996 26999 27001
= 241 193
+ 238 112
= 1 27004
refl 2623
law 27006
subst 27005 2623 127 3769 27007
refl 238
law 27009
subst 27003 127 2623 27008 27010
subst 24545 26996 26959 27002 27011
refl 22487
law 27013
subst 26995 238 26959 27012 27014
subst 26958 26961 26948 26993 27015
subst 26957 22487 26948 27016 27014
refl 26950
law 27018
subst 26956 26948 22487 27017 27019
+ 26930 26941
s 27021
+ 26932 26944
s 27023
= 27024 193
= 1 26952
* 26951 1
* 11417 1
* 11130 1
+ 27028 27029
= 27027 27030
+ 26901 5
* 27032 1
* 26901 1
+ 27034 59
= 27033 27035
all 27036
spec 80 11090 3769
spec 27037 1457 27038
spec 27031 26921 27039
refl 26949
law 27041
subst 27026 26949 27021 27040 27042
refl 27022
law 27044
subst 27025 27021 26949 27043 27045
addS 26930 26941
law 27047
subst 26947 27022 26950 27046 27048
subst 26947 26950 26926 27020 27049
+ 26932 193
= 26939 27051
= 1 26944
= 26944 1
* 168 21398
* 525 26920
* 27055 27056
* 608 26912
* 1 27058
= 27059 26937
* 261 26911
= 1 27061
= 27061 1
* 261 430
* 238 22183
= 27065 249
refl 27064
law 27067
subst 27066 430 525 3769 27068
+ 26582 17088
+ 8846 27070
+ 5 27071
= 1 27065
= 27065 1
+ 5 8846
* 25117 27075
* 24524 24978
= 27077 1
+ 27075 27070
+ 24978 1
+ 17 26291
= 27080 27081
spec 24297 8846 24298
spec 27082 27070 27083
* 51 27075
* 112 27075
+ 27085 27086
* 51 24978
* 127 24978
+ 27088 27089
= 27090 1
+ 27075 27086
+ 24978 27089
= 27093 27080
= 27089 1
+ 17088 26582
+ 1 12129
= 26263 27097
spec 15 17088 3769
spec 27098 26582 27099
* 112 8846
+ 148 27101
* 127 8847
+ 146 27103
= 27104 1
+ 17088 27101
+ 12129 27103
= 27107 26263
= 27103 1
* 5 1313
* 17 8844
= 27111 70
refl 27110
law 27113
subst 27112 1313 8847 25348 27114
* 17088 17
* 12129 1
* 17 3507
= 27117 27118
spec 17619 112 17620
spec 27119 17 27120
* 148 17
* 146 112
= 27123 3547
refl 27122
law 27125
subst 27124 148 17088 25680 27126
= 1 27123
* 146 1
* 127 70
= 27129 27130
spec 17581 5 17582
spec 27131 17 27132
subst 27128 27122 27101 27133 27126
subst 27109 27122 27116 27127 27134
subst 27109 27116 27110 27121 27135
subst 27109 27110 26582 27115 27136
refl 27106
law 27138
subst 27108 27101 26582 27137 27139
+ 1 27103
= 27104 27141
refl 27102
law 27143
subst 27142 148 17088 25680 27144
subst 27105 27106 27096 27140 27145
* 127 25
+ 146 3507
= 27147 27148
spec 5521 5 5522
spec 27149 8846 27150
subst 27095 27102 27096 27146 27151
subst 27095 27096 27070 27100 27152
refl 27092
law 27154
subst 27094 27086 27070 27153 27155
+ 1 27089
= 27090 27157
= 27088 1
* 51 8846
+ 357 27160
+ 9904 25725
= 27162 1
+ 5 27160
+ 17 25725
= 27165 25
spec 56 8846 3769
refl 27164
law 27168
subst 27166 27160 8846 27167 27169
+ 1 25725
= 27162 27171
refl 27161
law 27173
subst 27172 357 5 17939 27174
subst 27163 27164 27075 27170 27175
spec 25745 8846 25746
subst 27159 27161 27075 27176 27177
refl 27087
law 27179
subst 27158 27085 27075 27178 27180
subst 27091 27092 27079 27156 27181
spec 25840 27075 25841
subst 27078 27087 27079 27182 27183
subst 27078 27079 27072 27084 27184
* 25117 430
* 24524 22183
= 27187 25838
= 22183 1
* 26802 5
* 25117 17
= 27191 1
+ 357 69
+ 9904 1313
= 27194 1
+ 5 69
+ 17 1313
= 27197 25
refl 27196
law 27199
subst 27198 69 8846 20714 27200
= 27194 26607
refl 27193
law 27203
subst 27202 357 5 17939 27204
subst 27195 27196 27075 27201 27205
= 25819 25822
spec 16313 17 16314
spec 27207 5 27208
subst 27192 27193 27075 27206 27209
= 22183 11959
= 261 1
spec 22937 51 22938
= 1 25305
= 25305 1
= 25309 193
add0 17
law 27217
refl 26824
law 27219
subst 27216 14903 17 27218 27220
addS 17 0
law 27222
subst 27215 26824 168 27221 27223
refl 26820
law 27225
subst 27214 26820 168 27224 27226
subst 27212 26820 26802 27213 27227
refl 430
law 27229
subst 27211 168 26802 27228 27230
subst 27189 27190 27075 27210 27231
refl 27186
law 27233
subst 27188 430 27075 27232 27234
* 1 22183
= 27065 27236
subst 27237 261 25117 25320 27068
subst 27074 27186 27076 27235 27238
subst 27074 27076 27072 27185 27239
subst 27073 27064 27072 27240 27068
+ 5 17088
* 26802 27242
+ 17 12129
* 25117 27244
= 27245 1
+ 8846 26582
+ 27242 27247
+ 8847 26681
+ 27244 27249
= 27250 1
+ 17088 27247
+ 5 27252
+ 12129 27249
+ 17 27254
= 27255 25
= 27254 1
+ 8846 27096
+ 12129 26681
+ 8847 27259
= 27260 26291
refl 27258
law 27262
subst 27261 27096 27070 27100 27263
+ 12129 26291
+ 8847 26263
= 27265 27266
+ 3036 8
+ 3036 1
+ 5 27269
= 27268 27270
all 27271
spec 34 17088 3769
spec 27272 8846 27273
spec 27267 26582 27274
subst 27257 27258 27071 27264 27275
refl 27253
law 27277
subst 27256 27252 27071 27276 27278
+ 27244 1
+ 17 26263
= 27280 27281
spec 24297 17088 24298
spec 27282 27247 27283
subst 27251 27253 27072 27279 27284
* 51 27242
* 17 27242
+ 27286 27287
* 51 27244
* 112 27244
+ 27289 27290
= 27291 1
+ 27242 27287
+ 27244 27290
= 27294 27280
= 27290 1
+ 69 26717
* 112 12129
+ 1313 27298
= 27299 1
+ 8846 26717
+ 8847 27298
= 27302 26291
= 27298 1
* 8846 112
spec 20721 112 20722
* 1313 127
= 27307 9545
refl 26727
law 27309
subst 27308 69 8846 20714 27310
= 1 27307
spec 26625 112 26626
subst 27312 26727 26717 27313 27310
subst 27304 26727 27305 27311 27314
subst 27304 27305 26582 27306 27315
refl 27301
law 27317
subst 27303 26717 26582 27316 27318
+ 1 27298
= 27299 27320
refl 27297
law 27322
subst 27321 69 8846 20714 27323
subst 27300 27301 27247 27319 27324
* 112 25
+ 1313 1234
= 27326 27327
spec 25175 5 25176
spec 27328 17088 27329
subst 27296 27297 27247 27325 27330
refl 27293
law 27332
subst 27295 27287 27247 27331 27333
+ 1 27290
= 27291 27335
= 27289 1
+ 357 26387
* 51 12129
+ 9904 27339
= 27340 1
+ 5 26387
+ 17 27339
= 27343 25
spec 56 17088 3769
refl 27342
law 27346
subst 27344 26387 17088 27345 27347
+ 1 27339
= 27340 27349
refl 27338
law 27351
subst 27350 357 5 17939 27352
subst 27341 27342 27242 27348 27353
spec 25745 17088 25746
subst 27337 27338 27242 27354 27355
refl 27288
law 27357
subst 27336 27286 27242 27356 27358
subst 27292 27293 27248 27334 27359
spec 27207 27242 27208
subst 27246 27288 27248 27360 27361
subst 27246 27248 27072 27285 27362
* 26802 21398
* 25117 26911
= 27365 25819
= 26911 1
* 25117 5
* 24524 17
= 27369 1
+ 357 148
+ 9904 146
= 27372 1
+ 5 148
+ 17 146
= 27375 25
refl 27374
law 27377
subst 27376 148 17088 25680 27378
+ 1 146
= 27372 27380
refl 27371
law 27382
subst 27381 357 5 17939 27383
subst 27373 27374 27242 27379 27384
spec 25840 5 25841
subst 27370 27371 27242 27385 27386
= 26911 11959
refl 21398
law 27389
subst 27388 261 25117 25320 27390
subst 27367 27368 27242 27387 27391
refl 27364
law 27393
subst 27366 21398 27242 27392 27394
* 1 26911
= 27061 27396
refl 27055
law 27398
subst 27397 168 26802 27228 27399
subst 27063 27364 27243 27395 27400
subst 27063 27243 27072 27363 27401
subst 27063 27072 27064 27241 27402
subst 27063 27064 11089 27069 27403
subst 27062 27055 11089 27404 27399
* 11416 1
= 27406 26937
= 1 27058
= 27058 1
* 525 261
* 27410 11089
* 608 238
* 27412 11416
* 1 11416
= 27413 27414
spec 5562 261 5563
refl 27411
law 27417
subst 27415 27410 11089 27416 27418
= 1 27413
* 27412 1
* 608 249
= 27421 27422
spec 18053 261 18054
spec 27423 11089 27424
subst 27420 27411 27056 27425 27418
subst 27409 27411 26885 27419 27426
refl 27056
law 27428
subst 27408 27056 26885 27427 27429
refl 26886
law 27431
subst 27407 26885 27056 27430 27432
subst 27060 11089 27055 27405 27433
* 26911 1
* 11130 27435
* 27061 5560
= 27436 27437
* 22471 59
* 246 6393
= 27439 27440
all 27441
* 9818 59
* 1714 70
= 27443 27444
all 27445
all 27446
spec 1319 168 3769
spec 27447 525 27448
spec 27442 21398 27449
spec 27438 26920 27450
subst 27054 27057 26886 27434 27451
refl 26941
law 27453
subst 27053 26941 26886 27452 27454
refl 26935
law 27456
subst 27052 26886 26941 27455 27457
subst 26940 26943 26926 27050 27458
+ 26932 1
= 26933 27460
refl 26931
law 27462
subst 27461 26884 26887 3769 27463
subst 26934 26935 26926 27459 27464
+ 26913 1
* 11417 27466
+ 26932 27028
= 27467 27468
* 26901 8
+ 26902 27034
= 27470 27471
all 27472
spec 74 11090 3769
spec 27473 26921 27474
spec 27469 1 27475
subst 26929 26931 26926 27465 27476
mp 26927 26928 27477
intro 27478
mp 26919 26923 27479
intro 27480
mp 26910 3769 27481
intro 27482
gen 27483
mp 26890 26899 27484
intro 27485
dne 27486
mp 26883 3769 27487
intro 27488
gen 27489
mp 26785 26874 27490
intro 27491
dne 27492
mp 26782 3769 27493
intro 27494
gen 27495
mp 233 3769 27496
intro 27497
dne 27498
intro 27499
intro 27500
intro 27501
intro 27502
gen 27503
gen 27504
gen 27505
gen 27506
mp 1361 26772 27507
intro 27508
* 8844 69
= 27510 1
* 112 83
* 112 69
* 127 27513
= 27514 1
* 112 17836
* 146 148
= 1 27517
spec 27131 70 27132
refl 1315
law 27520
subst 27518 1315 27516 27519 27521
= 27514 3507
= 27513 1
* 17 148
= 1 27525
= 27525 1
= 27525 70
refl 17836
law 27529
subst 27528 70 11959 26340 27530
subst 27527 26715 26578 26736 27531
subst 27526 17836 26578 27532 27530
* 17 64
= 27101 1
* 1 69
= 27110 59
refl 27536
law 27538
subst 27537 69 8846 20714 27539
* 11959 5
spec 26334 5 26335
* 70 5
= 27122 11959
refl 27543
law 27545
subst 27544 70 11959 26340 27546
= 1 27122
spec 17618 5 26345
subst 27548 27543 27534 27549 27546
subst 27535 27543 27541 27547 27550
subst 27535 27541 27536 27542 27551
subst 27535 27536 26578 27540 27552
= 27513 1234
refl 83
law 27555
subst 27554 59 64 17882 27556
subst 27524 27534 26578 27553 27557
subst 27524 26578 17836 27533 27558
refl 27512
law 27560
subst 27523 83 17836 27559 27561
subst 27515 27516 1315 27522 27562
spec 25656 59 25657
subst 27511 27512 1315 27563 27564
gen 27565
gen 27566
gen 27567
gen 27568
mp 1320 27509 27569
intro 27570
spec 1302 1 3769
mp 1225 27572 3769
* 17 26229
s 27574
= 1741 27575
imp 27576 89
all 27577
imp 27578 89
s 59
* 6 27580
= 27581 1306
spec 27577 27580 3769
s 64
* 193 27584
* 1 1
* 1 27586
s 27587
= 27585 27588
subst 12565 5 193 3769 12567
* 6 5
s 27591
* 12549 27592
= 27593 1
+ 27586 27587
+ 27586 27595
+ 27586 27596
+ 1 27597
+ 1 27598
+ 1 27599
+ 51 27600
+ 51 27601
* 193 193
* 193 27603
s 27604
* 6 6
* 6 27606
s 27607
= 1 27608
= 27608 1
+ 27601 51
+ 1304 1305
+ 1304 27612
+ 1304 27613
+ 5 27614
+ 5 27615
+ 5 27616
+ 51 27617
+ 27618 51
= 27619 1
+ 27600 51
+ 51 27621
+ 27617 51
+ 51 27623
= 27624 356
= 27623 1
+ 51 27599
+ 1 27627
spec 25775 27599 25777
+ 27599 51
+ 1 27630
+ 27616 51
+ 5 27632
= 27633 8
= 27632 1
+ 51 27598
+ 1 27636
spec 25775 27598 25777
+ 27598 51
+ 1 27639
+ 27615 51
+ 5 27641
= 27642 8
= 27641 1
+ 51 27597
+ 1 27645
spec 25775 27597 25777
+ 27597 51
+ 1 27648
+ 27614 51
+ 5 27650
= 27651 8
= 27650 1
+ 51 27596
+ 27586 27654
+ 1304 356
+ 1304 1
+ 51 27657
= 27656 27658
+ 26229 8
+ 26229 1
+ 5 27661
= 27660 27662
all 27663
spec 34 27586 3769
spec 27664 51 27665
spec 27659 27596 27666
+ 27596 51
+ 27586 27668
+ 27613 51
+ 1304 27670
= 27671 27657
= 27670 1
+ 51 27595
+ 27586 27674
spec 27659 27595 27666
+ 27595 51
+ 27586 27677
+ 27612 51
+ 1304 27679
= 27680 27657
= 27679 1
+ 51 27587
+ 27586 27683
spec 27659 27587 27666
+ 27587 51
+ 27586 27686
+ 1305 51
+ 1304 27688
= 27689 27657
+ 1305 1
+ 1 1305
= 27691 27692
spec 15 27587 3769
spec 27693 51 27694
refl 27687
law 27696
subst 27690 27686 27683 27695 27697
+ 27612 1
+ 1304 27691
= 27699 27700
+ 26229 5
+ 27702 1
= 27703 27660
all 27704
spec 23 27586 3769
spec 27705 27587 27706
spec 27701 51 27707
subst 27682 27687 27684 27698 27708
subst 27682 27684 27674 27685 27709
refl 27678
law 27711
subst 27681 27677 27674 27710 27712
+ 27613 1
+ 1304 27699
= 27714 27715
spec 27705 27595 27706
spec 27716 51 27717
subst 27673 27678 27675 27713 27718
subst 27673 27675 27654 27676 27719
refl 27669
law 27721
subst 27672 27668 27654 27720 27722
+ 27614 1
+ 1304 27714
= 27724 27725
spec 27705 27596 27706
spec 27726 51 27727
subst 27653 27669 27655 27723 27728
subst 27653 27655 27645 27667 27729
refl 27649
law 27731
subst 27652 27648 27645 27730 27732
+ 27615 1
+ 5 27724
= 27734 27735
spec 22 27597 24338
spec 27736 51 27737
subst 27644 27649 27646 27733 27738
subst 27644 27646 27636 27647 27739
refl 27640
law 27741
subst 27643 27639 27636 27740 27742
+ 27616 1
+ 5 27734
= 27744 27745
spec 22 27598 24338
spec 27746 51 27747
subst 27635 27640 27637 27743 27748
subst 27635 27637 27627 27638 27749
refl 27631
law 27751
subst 27634 27630 27627 27750 27752
+ 27617 1
+ 5 27744
= 27754 27755
spec 22 27599 24338
spec 27756 51 27757
subst 27626 27631 27628 27753 27758
subst 27626 27628 27601 27629 27759
refl 27622
law 27761
subst 27625 27621 27601 27760 27762
+ 27618 1
+ 51 27754
= 27764 27765
spec 15961 27600 15962
spec 27766 51 27767
subst 27620 27622 27602 27763 27768
s 27601
= 1 27619
+ 27601 0
s 27772
+ 27618 0
s 27774
= 27775 193
add0 27601
law 27777
refl 27773
law 27779
subst 27776 27772 27601 27778 27780
addS 27601 0
law 27782
subst 27620 27773 27770 27781 27783
refl 27611
law 27785
subst 27771 27611 27770 27784 27786
= 27608 193
= 27607 1
+ 1 27586
+ 1 27790
+ 51 27791
* 356 27792
+ 5 1304
+ 5 27794
+ 51 27795
* 15957 27796
= 27797 1
+ 1 27596
+ 27792 27799
+ 5 27613
+ 27796 27801
= 27802 1
+ 27791 27799
+ 51 27804
+ 27795 27801
+ 51 27806
= 27807 356
= 27806 1
+ 27790 27799
+ 1 27810
+ 27794 27801
+ 5 27812
= 27813 8
= 27812 1
+ 27586 27799
+ 1 27816
+ 1304 27801
+ 5 27818
= 27819 8
+ 1304 8
+ 5 27657
= 27821 27822
spec 27664 1 27665
spec 27823 27596 27824
refl 27817
law 27826
subst 27820 27816 27598 27825 27827
+ 27794 1
= 27829 27822
spec 22 27586 24338
spec 27830 27799 27831
subst 27815 27817 27599 27828 27832
refl 27811
law 27834
subst 27814 27810 27599 27833 27835
+ 27795 1
+ 5 27829
= 27837 27838
spec 22 27790 24338
spec 27839 27799 27840
subst 27809 27811 27600 27836 27841
refl 27805
law 27843
subst 27808 27804 27600 27842 27844
+ 27796 1
+ 51 27837
= 27846 27847
spec 15961 27791 15962
spec 27848 27799 27849
subst 27803 27805 27601 27845 27850
* 51 27792
* 1 27792
+ 27852 27853
* 51 27796
* 5 27796
+ 27855 27856
= 27857 1
+ 27792 27853
+ 27796 27856
= 27860 27846
= 27856 1
* 1 27791
+ 52 27863
* 5 27795
+ 15131 27865
= 27866 1
+ 1 27863
+ 5 27865
= 27869 8
= 27865 1
* 1 27790
+ 27586 27872
* 5 27794
+ 1304 27874
= 27875 27657
* 5 8
+ 1304 59
= 27877 27878
spec 73 1 24437
spec 27879 27586 27880
refl 27873
law 27882
subst 27876 27872 27595 27881 27883
spec 27879 27790 27880
subst 27871 27873 27596 27884 27885
refl 27868
law 27887
subst 27870 27863 27596 27886 27888
+ 1 27865
= 27866 27890
refl 27864
law 27892
subst 27891 52 1 15134 27893
subst 27867 27868 27799 27889 27894
spec 24451 27791 24452
subst 27862 27864 27799 27895 27896
refl 27859
law 27898
subst 27861 27853 27799 27897 27899
+ 1 27856
= 27857 27901
= 27855 1
* 51 27791
+ 19247 27904
* 51 27795
+ 19247 27906
= 27907 1
+ 51 27904
+ 51 27906
= 27910 356
= 27906 1
* 51 27790
+ 55 27913
* 51 27794
+ 357 27915
= 27916 1
+ 1 27913
+ 5 27915
= 27919 8
= 27915 1
* 51 27586
+ 55 27922
* 51 1304
+ 357 27924
= 27925 1
+ 1 27922
+ 5 27924
= 27928 8
spec 56 27586 3769
refl 27927
law 27931
subst 27929 27922 27586 27930 27932
+ 1 27924
= 27925 27934
refl 27923
law 27936
subst 27935 55 1 18332 27937
subst 27926 27927 27790 27933 27938
spec 17768 1 17769
spec 17767 27586 27940
subst 27921 27923 27790 27939 27941
refl 27918
law 27943
subst 27920 27913 27790 27942 27944
+ 1 27915
= 27916 27946
refl 27914
law 27948
subst 27947 55 1 18332 27949
subst 27917 27918 27791 27945 27950
spec 17767 27790 27940
subst 27912 27914 27791 27951 27952
refl 27909
law 27954
subst 27911 27904 27791 27953 27955
+ 1 27906
= 27907 27957
refl 27905
law 27959
subst 27958 19247 51 19327 27960
subst 27908 27909 27792 27956 27961
spec 26405 27791 26406
subst 27903 27905 27792 27962 27963
refl 27854
law 27965
subst 27902 27852 27792 27964 27966
subst 27858 27859 27800 27900 27967
spec 16313 1 16314
spec 16312 27792 27969
subst 27798 27854 27800 27968 27970
subst 27798 27800 27601 27851 27971
* 356 27603
* 15957 27606
= 27974 16310
= 27606 1
* 356 356
* 15957 15957
= 27978 1
+ 356 27790
spec 15960 27790 26842
* 1 356
+ 26403 27982
* 51 15957
* 5 15957
+ 27984 27985
= 27986 1
+ 356 27982
+ 15957 27985
= 27989 15958
= 27985 1
+ 52 27586
+ 15131 1304
+ 1 1304
= 27993 27994
refl 27992
law 27996
subst 27995 52 1 15134 27997
spec 24451 1 24452
subst 27991 27992 27790 27998 27999
refl 27988
law 28001
subst 27990 27982 27790 28000 28002
+ 1 27985
= 27986 28004
= 27984 1
+ 19247 357
= 28007 1
+ 51 55
+ 51 357
= 28010 356
refl 28009
law 28012
subst 28011 55 1 18332 28013
+ 1 357
= 28007 28015
refl 26404
law 28017
subst 28016 19247 51 19327 28018
subst 28008 28009 356 28014 28019
spec 26405 1 26406
subst 28006 26404 356 28020 28021
refl 27983
law 28023
subst 28005 26403 356 28022 28024
subst 27987 27988 27980 28003 28025
spec 16312 356 27969
subst 27979 27983 27980 28026 28027
subst 27979 27980 27792 27981 28028
* 356 193
* 15957 6
= 28031 16310
refl 28030
law 28033
subst 28032 193 356 26863 28034
* 1 6
= 27606 28036
refl 27603
law 28038
subst 28037 193 356 26863 28039
subst 27976 28030 27977 28035 28040
subst 27976 27977 27792 28029 28041
refl 27973
law 28043
subst 27975 27603 27792 28042 28044
* 1 27606
= 27607 28046
refl 27604
law 28048
subst 28047 193 356 26863 28049
subst 27789 27973 27793 28045 28050
subst 27789 27793 27601 27972 28051
refl 27605
law 28053
subst 27788 27604 27601 28052 28054
subst 27610 27770 27611 27787 28055
subst 27610 27611 27602 27769 28056
subst 27609 27605 27602 28057 28054
+ 51 356
+ 51 27790
* 28059 28060
+ 51 15957
+ 51 27794
* 28062 28063
= 28064 1
+ 1 27799
+ 51 28066
+ 28060 28067
+ 5 27801
+ 51 28069
+ 28063 28070
= 28071 1
+ 27790 28067
+ 51 28073
+ 27794 28070
+ 51 28075
= 28076 356
= 28075 1
+ 27586 28067
+ 1 28079
+ 1304 28070
+ 5 28081
= 28082 8
= 28081 1
+ 27586 28066
+ 51 28085
+ 1304 28069
+ 51 28087
= 28088 356
= 28087 1
spec 27823 27799 27824
subst 28090 27817 27599 27828 28091
refl 28086
law 28093
subst 28089 28085 27599 28092 28094
spec 27659 28066 27666
subst 28084 28086 27627 28095 28096
refl 28080
law 28098
subst 28083 28079 27627 28097 28099
spec 27830 28067 27831
subst 28078 28080 27628 28100 28101
subst 28078 27628 27601 27629 28102
refl 28074
law 28104
subst 28077 28073 27601 28103 28105
+ 28063 1
+ 51 27829
= 28107 28108
spec 15961 27790 15962
spec 28109 28067 28110
subst 28072 28074 27602 28106 28111
* 51 28060
* 356 28060
+ 28113 28114
* 51 28063
* 15957 28063
+ 28116 28117
= 28118 1
+ 28060 28114
+ 28063 28117
= 28121 28107
= 28117 1
+ 1 27595
+ 28060 28124
+ 5 27612
+ 28063 28126
= 28127 1
+ 27790 28124
+ 51 28129
+ 27794 28126
+ 51 28131
= 28132 356
= 28131 1
+ 27586 28124
+ 1 28135
+ 1304 28126
+ 5 28137
= 28138 8
spec 27823 27595 27824
refl 28136
law 28141
subst 28139 28135 27799 28140 28142
spec 27830 28124 27831
subst 28134 28136 28066 28143 28144
refl 28130
law 28146
subst 28133 28129 28066 28145 28147
spec 28109 28124 28110
subst 28128 28130 28067 28148 28149
* 1 28060
+ 28113 28151
* 5 28063
+ 28116 28153
= 28154 1
+ 28060 28151
+ 28063 28153
= 28157 28107
= 28153 1
+ 52 27872
+ 15131 27874
= 28161 1
+ 1 27872
+ 5 27874
= 28164 8
refl 28163
law 28166
subst 28165 27872 27595 27881 28167
+ 1 27874
= 28161 28169
refl 28160
law 28171
subst 28170 52 1 15134 28172
subst 28162 28163 28124 28168 28173
spec 24451 27790 24452
subst 28159 28160 28124 28174 28175
refl 28156
law 28177
subst 28158 28151 28124 28176 28178
+ 1 28153
= 28154 28180
= 28116 1
+ 19247 27913
+ 19247 27915
= 28184 1
+ 51 27913
+ 51 27915
= 28187 356
refl 28186
law 28189
subst 28188 27913 27790 27942 28190
= 28184 27946
refl 28183
law 28193
subst 28192 19247 51 19327 28194
subst 28185 28186 28060 28191 28195
spec 26405 27790 26406
subst 28182 28183 28060 28196 28197
refl 28152
law 28199
subst 28181 28113 28060 28198 28200
subst 28155 28156 28125 28179 28201
spec 16312 28060 27969
subst 28123 28152 28125 28202 28203
subst 28123 28125 28067 28150 28204
refl 28120
law 28206
subst 28122 28114 28067 28205 28207
+ 1 28117
= 28118 28209
refl 28115
law 28211
subst 28210 28113 28060 28198 28212
subst 28119 28120 28068 28208 28213
* 28062 1
+ 55 16310
= 28215 28216
spec 16313 356 16314
spec 28217 28060 28218
subst 28065 28115 28068 28214 28219
subst 28065 28068 27602 28112 28220
* 193 1
s 28222
* 28059 28223
* 28062 27592
= 28225 28215
= 27592 1
+ 27790 51
+ 27794 51
= 28229 1
+ 51 27586
+ 1 28231
spec 25775 27586 25777
+ 27586 51
+ 1 28234
+ 1304 51
+ 5 28236
= 28237 8
= 27657 27994
spec 15 27586 3769
spec 28239 51 28240
refl 28235
law 28242
subst 28238 28234 28231 28241 28243
spec 27830 51 27831
subst 28230 28235 28232 28244 28245
subst 28230 28232 28060 28233 28246
s 27790
= 1 28229
+ 27790 0
s 28250
+ 27794 0
s 28252
= 28253 193
add0 27790
law 28255
refl 28251
law 28257
subst 28254 28250 27790 28256 28258
addS 27790 0
law 28260
subst 28230 28251 28248 28259 28261
refl 28228
law 28263
subst 28249 28228 28248 28262 28264
= 27592 193
= 27591 1
* 356 1
* 15957 5
= 28269 1
+ 55 27586
+ 357 1304
= 28272 27994
refl 28271
law 28274
subst 28273 55 1 18332 28275
spec 16312 1 27969
subst 28270 28271 27790 28276 28277
= 27591 64
refl 28222
law 28280
subst 28279 193 356 26863 28281
subst 28267 28268 27790 28278 28282
refl 28223
law 28284
subst 28266 28222 27790 28283 28285
subst 28227 28248 28228 28265 28286
subst 28227 28228 28060 28247 28287
refl 28224
law 28289
subst 28226 28223 28060 28288 28290
* 1 27592
= 27593 28292
s 193
= 12549 1
+ 356 51
+ 15957 51
= 28297 1
+ 51 19353
+ 51 26818
= 28300 356
refl 28299
law 28302
subst 28301 19353 356 26847 28303
spec 15960 51 26842
subst 28298 28299 28059 28304 28305
s 356
= 1 28297
+ 356 0
s 28309
+ 15957 0
s 28311
= 28312 193
add0 356
law 28314
refl 28310
law 28316
subst 28313 28309 356 28315 28317
addS 356 0
law 28319
subst 28298 28310 28307 28318 28320
refl 28296
law 28322
subst 28308 28296 28307 28321 28323
= 12549 193
refl 28294
law 28326
subst 28325 193 356 26863 28327
subst 28295 28307 28296 28324 28328
subst 28295 28296 28059 28306 28329
* 28294 28223
refl 28331
law 28332
subst 28293 28294 28059 28330 28333
subst 27594 28224 28061 28291 28334
subst 27594 28061 27602 28221 28335
subst 27594 27602 27605 28058 28336
subst 27589 193 5 27590 28337
mp 27582 27583 28338
intro 28339
mp 27579 3769 28340
intro 28341
gen 28342
mp 196 27573 28343
intro 28344
dne 28345
intro 28346
gen 28347
mp 1312 27571 28348
intro 28349
spec 20633 1 20634
mp 1225 28351 3769
mp 12960 28352 13002
intro 28353
mp 192 13014 28354
intro 28355
gen 28356
mp 1303 28350 28357
intro 28358
imp 316 89
all 28360
+ 1415 5
= 28362 17
imp 28363 89
all 28364
imp 28365 89
imp 28366 89
imp 340 28367
imp 28368 89
imp 28369 89
all 28370
imp 28371 89
* 193 5
spec 1289 28373 3769
spec 28372 17 28374
imp 348 89
all 28376
imp 28377 89
spec 28376 1 3769
= 28362 240
imp 28380 89
all 28381
imp 28382 89
imp 28383 89
imp 340 28384
imp 28385 89
imp 28386 348
* 1341 1
+ 28388 5
= 28389 525
imp 28390 89
all 28391
imp 28392 89
imp 28393 89
imp 10859 28394
imp 28395 89
imp 28396 10868
all 28397
= 309 608
imp 28399 89
all 28400
imp 28401 89
imp 28402 89
imp 298 28403
imp 28404 89
= 608 300
imp 28406 89
all 28407
imp 28408 89
imp 28409 89
imp 298 28410
imp 28411 89
imp 28405 28412
all 28413
all 28414
spec 1294 112 3769
spec 28415 17 28416
spec 28398 5 28417
spec 28387 1 28418
mp 316 28419 3769
mp 307 28379 28420
intro 28421
mp 28378 3769 28422
intro 28423
gen 28424
mp 28361 28375 28425
intro 28426
dne 28427
gen 28428
gen 28429
gen 28430
mp 1301 28359 28431
intro 28432
mp 298 3769 3769
intro 28434
intro 28435
mp 315 3769 28436
intro 28437
dne 28438
mp 298 3769 28439
mp 313 3769 3769
intro 28441
intro 28442
mp 315 3769 28443
intro 28444
dne 28445
spec 331 1 3769
+ 23822 17
= 28448 42
= 1415 328
spec 66 294 3769
spec 28450 1 28451
refl 309
law 28453
subst 28449 308 299 28452 28454
= 1 28448
subst 28456 309 127 3769 28454
subst 5483 309 300 28455 28457
mp 301 28447 28458
intro 28459
mp 333 3769 28460
intro 28461
gen 28462
mp 312 28446 28463
intro 28464
dne 28465
mp 304 28440 28466
intro 28467
intro 28468
gen 28469
gen 28470
gen 28471
gen 28472
mp 1295 28433 28473
intro 28474
= 279 168
imp 28476 89
all 28477
imp 28478 89
imp 28479 89
imp 278 28480
imp 28481 89
imp 28482 89
all 28483
imp 28484 89
imp 1288 28485
all 28486
= 7 168
imp 28488 89
all 28489
imp 28490 89
+ 1741 5
= 28492 0
imp 28493 89
all 28494
imp 28495 89
imp 28496 89
imp 28491 28497
imp 28498 89
imp 28499 89
all 28500
imp 28501 89
ind 1288
+ 58 0
= 28504 0
imp 28505 89
all 28506
imp 28507 89
imp 28508 89
imp 1216 28509
imp 28510 89
spec 28500 0 3769
mp 1216 3769 26787
* 193 0
+ 28514 0
= 28515 0
spec 28506 0 3769
* 6 0
+ 28518 0
= 28519 1
mul0 193
law 28521
add0 28514
law 28523
subst 28520 28514 0 28522 28524
mp 28516 28517 28525
intro 28526
mp 28508 28513 28527
intro 28528
mp 28511 28512 28529
intro 28530
mp 28502 28503 28531
+ 249 5
= 28533 261
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
imp 14697 28538
imp 28539 89
imp 28540 89
all 28541
imp 28542 89
mp 1282 3769 3769
intro 28544
intro 28545
mp 1284 3769 28546
intro 28547
dne 28548
+ 15252 5
= 28550 238
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
imp 392 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
= 6 261
imp 28561 89
= 12265 238
imp 28563 89
all 28564
imp 28565 89
+ 249 168
= 28567 261
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
imp 28566 28572
imp 28573 89
spec 28558 6 3769
imp 26817 89
imp 28576 13779
imp 10014 28577
spec 210 6 3769
spec 28578 261 28579
mp 23139 28580 3769
mp 28562 28581 3769
mp 28566 3769 28582
+ 266 6
= 28584 168
spec 28569 1 3769
+ 246 168
= 28587 1
s 279
+ 246 17
s 28590
= 28591 193
refl 28589
law 28593
subst 28592 279 17 3769 28594
addS 266 5
law 28596
subst 28588 28589 168 28595 28597
mp 28585 28586 28598
intro 28599
mp 28571 28583 28600
intro 28601
mp 28574 28575 28602
intro 28603
mp 28560 3769 28604
intro 28605
+ 249 0
= 28607 261
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 21773 28612
imp 28613 89
spec 28558 0 3769
spec 1216 112 3769
mp 21773 3769 28616
* 261 193
+ 28618 0
= 28619 168
spec 28609 193 3769
* 238 6
+ 28622 0
= 28623 1
+ 266 261
+ 246 238
= 28626 1
+ 64 1
+ 64 168
= 28628 28629
= 1 238
= 1 168
refl 6
law 28633
subst 28632 6 261 3769 28634
refl 261
law 28636
subst 28631 261 6 28635 28637
+ 58 6
refl 28639
law 28640
subst 28630 6 261 28638 28641
subst 28627 28584 168 28598 28642
mulS 261 1
law 28644
add0 28618
law 28646
subst 28624 28618 28625 28645 28647
subst 28624 28625 168 28643 28648
mp 28620 28621 28649
intro 28650
mp 28611 28617 28651
intro 28652
mp 28614 28615 28653
intro 28654
mp 28560 3769 28655
intro 28656
mp 28562 28606 28657
intro 28658
dne 28659
mp 28560 3769 28660
intro 28661
gen 28662
mp 1281 28549 28663
intro 28664
dne 28665
intro 28666
mp 278 3769 3769
intro 28668
intro 28669
mp 1284 3769 28670
intro 28671
dne 28672
mp 278 28667 28673
mp 28543 3769 28674
intro 28675
gen 28676
mp 1287 3769 28677
intro 28678
dne 28679
intro 28680
gen 28681
mp 28487 28532 28682
gen 28683
mp 1290 28475 28684
intro 28685
imp 13784 1264
imp 1225 28687
all 28688
imp 28689 1268
imp 28690 89
imp 28691 89
imp 1225 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 1276 28697
all 28698
imp 12933 1264
imp 1225 28700
all 28701
imp 28702 200
imp 28703 89
imp 28704 89
imp 1225 28705
imp 28706 89
imp 28707 89
all 28708
imp 28709 89
ind 1276
= 59 168
imp 28712 89
all 28713
imp 28714 89
imp 12933 28715
imp 1225 28716
all 28717
imp 102 89
imp 28718 28719
imp 28720 89
imp 28721 89
imp 1216 28722
imp 28723 89
spec 28708 193 3769
= 356 0
imp 28726 89
all 28727
imp 28728 89
spec 181 0 3769
imp 108 1225
imp 1221 28731
all 28732
spec 125 51 3769
spec 28733 1 28734
spec 28732 0 28735
mp 1225 28736 3769
mp 12933 28737 3769
mp 28729 28730 28738
intro 28739
dne 28740
intro 28741
intro 28742
gen 28743
mp 28718 3769 28744
mp 102 28745 23719
intro 28746
mp 28721 28513 28747
intro 28748
mp 28724 28725 28749
intro 28750
mp 28710 28711 28751
= 8 238
imp 28753 89
all 28754
imp 28755 89
imp 28756 1264
imp 1225 28757
all 28758
imp 1504 89
imp 28759 28760
imp 28761 89
imp 28762 89
imp 1225 28763
imp 28764 89
imp 28765 89
all 28766
imp 28767 89
* 5 168
= 356 28769
imp 28770 89
all 28771
imp 28772 89
* 17 261
= 59 28774
imp 28775 89
all 28776
imp 28777 89
imp 13784 28778
imp 1225 28779
all 28780
= 113 28769
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
imp 28781 28786
imp 28787 89
imp 28788 89
imp 28773 28789
imp 28790 89
spec 28766 28036 3769
= 356 168
imp 28793 89
all 28794
imp 28795 89
spec 1232 1 3769
spec 1231 6 28797
mp 1225 28798 3769
spec 1216 5 3769
mp 28796 28799 28800
mp 28773 3769 28801
imp 28632 89
= 70 112
imp 28804 89
all 28805
imp 28806 89
= 70 148
imp 28808 89
all 28809
imp 28810 89
imp 28807 28811
spec 1245 1 3769
spec 1244 5 28813
spec 28812 168 28814
imp 1328 1376
imp 1225 28816
spec 28817 1 3769
mp 1225 28818 3769
spec 1247 17 11567
spec 209 168 11565
mp 13784 28821 3769
mp 28803 28822 3769
mp 278 28820 28823
mp 1260 28819 28824
mp 1264 28815 28825
mp 28778 3769 28826
intro 28827
= 64 28769
spec 28776 5 3769
= 11959 28774
subst 4048 1 168 3769 4090
* 1 261
= 266 28833
spec 66 168 3769
spec 28834 5 28835
subst 28831 168 1 28832 28836
mp 28829 28830 28837
intro 28838
mp 28778 3769 28839
intro 28840
mp 28803 28828 28841
intro 28842
dne 28843
intro 28844
intro 28845
gen 28846
mp 28781 3769 28847
= 8 28769
imp 28849 89
all 28850
imp 28851 89
spec 22930 1 22931
spec 23879 28036 28853
mp 121 28854 3769
spec 1255 1 3769
spec 1254 6 28856
mp 28796 28857 28800
mp 28852 28855 28858
mp 28785 28848 28859
intro 28860
mp 28788 28802 28861
intro 28862
mp 28791 28792 28863
intro 28864
intro 28865
mp 121 3769 3769
intro 28867
intro 28868
mp 1269 3769 28869
intro 28870
dne 28871
mp 121 28866 28872
intro 28873
mp 1267 3769 3769
intro 28875
intro 28876
mp 1269 3769 28877
intro 28878
dne 28879
mp 1267 28874 28880
intro 28881
mp 1270 3769 3769
intro 28883
intro 28884
mp 1272 3769 28885
intro 28886
dne 28887
mp 1270 28882 28888
intro 28889
mp 1272 3769 23100
intro 28891
dne 28892
mp 1225 28890 28893
intro 28894
mp 1273 28895 3769
mp 28768 3769 28896
intro 28897
gen 28898
mp 1275 3769 28899
intro 28900
dne 28901
intro 28902
gen 28903
mp 28699 28752 28904
gen 28905
mp 1278 28686 28906
intro 28907
+ 24391 1
= 28909 69
imp 28910 89
all 28911
imp 28912 89
= 25 24391
imp 28914 89
all 28915
imp 28916 89
= 113 5502
imp 28918 89
all 28919
imp 28920 89
+ 5502 1
= 28922 5
imp 28923 89
all 28924
imp 28925 89
imp 28926 121
imp 28921 28927
spec 23880 15131 23881
spec 28928 59 28929
= 5 15131
imp 5768 121
spec 110 5 3769
spec 28932 15131 28933
= 1 24391
refl 15131
law 28936
subst 28935 15131 5 24409 28937
mp 28931 28934 28938
mp 28917 28930 28939
= 28922 148
imp 28941 89
all 28942
imp 28943 89
imp 1225 28944
imp 14433 28945
= 147 25172
imp 28947 89
all 28948
imp 28949 89
imp 108 28950
imp 14489 28951
all 28952
= 402 112
imp 28954 89
all 28955
imp 28956 89
+ 16262 1
= 28958 148
imp 28959 89
all 28960
imp 28961 89
imp 108 28962
imp 28957 28963
all 28964
all 28965
spec 157 5 3769
spec 28966 5 28967
spec 28953 51 28968
spec 28946 1 28969
mp 14873 28970 23133
mp 1225 28971 3769
mp 28913 28940 28972
intro 28973
gen 28974
gen 28975
mp 1256 28908 28976
intro 28977
+ 26820 1
= 28979 26818
imp 28980 89
all 28981
imp 28982 89
= 16382 18
imp 28984 89
all 28985
imp 28986 89
imp 28987 23877
all 28988
spec 166 5 3769
spec 28989 1 28990
spec 164 51 28991
= 169 26818
imp 28993 89
all 28994
imp 28995 89
= 28979 168
imp 28997 89
all 28998
imp 28999 89
+ 25305 1
= 29001 261
imp 29002 89
all 29003
imp 29004 89
= 29001 5
imp 29006 89
all 29007
imp 29008 89
imp 10014 29009
imp 29005 29010
+ 24546 1
= 29012 17
imp 29013 89
all 29014
imp 29015 89
= 29012 5
imp 29017 89
all 29018
imp 29019 89
imp 108 29020
imp 29016 29021
all 29022
spec 125 26818 3769
spec 29023 6 29024
spec 29011 19353 29025
= 26818 6
imp 26822 29009
spec 110 26818 3769
spec 29028 6 29029
subst 28632 6 15957 26835 28634
subst 26822 15957 6 29031 26819
mp 29027 29030 29032
mp 29000 29026 29033
= 7 26818
imp 29035 89
all 29036
imp 29037 89
= 372 168
imp 29039 89
all 29040
imp 29041 89
imp 186 10014
imp 29042 29043
spec 10023 193 10024
spec 29044 19353 29045
mp 173 29046 3769
= 193 19353
imp 26845 186
spec 110 193 3769
spec 29049 19353 29050
subst 26848 19353 356 26847 26861
subst 26845 356 19353 29052 26863
mp 29048 29051 29053
mp 29038 29047 29054
mp 28996 29034 29055
mp 28983 28992 29056
intro 29057
gen 29058
gen 29059
mp 1249 28978 29060
intro 29061
= 3507 1313
imp 29063 89
all 29064
imp 29065 89
* 112 64
= 29067 69
spec 29064 64 3769
* 127 8846
= 29070 1
* 1234 5
* 25172 17
= 29073 11959
refl 29072
law 29075
subst 29074 1234 17 3769 29076
= 1 29073
spec 17581 1 17582
spec 25207 5 29079
subst 29078 29072 29067 29080 29076
subst 29071 29072 69 29077 29081
mp 29068 29069 29082
intro 29083
mp 29066 3769 29084
intro 29085
gen 29086
mp 1237 3769 29087
intro 29088
dne 29089
intro 29090
gen 29091
gen 29092
gen 29093
mp 1246 29062 29094
intro 29095
+ 19247 1
= 29097 69
imp 29098 89
all 29099
imp 29100 89
= 356 19247
imp 29102 89
all 29103
imp 29104 89
= 29097 5
imp 29106 89
all 29107
imp 29108 89
imp 29109 1225
imp 29105 29110
spec 28733 19247 28734
spec 29111 59 29112
= 51 19247
= 51 1
imp 29115 1225
spec 110 51 3769
spec 29116 19247 29117
= 1 19247
refl 19247
law 29120
subst 29119 19247 51 19327 29121
mp 29114 29118 29122
mp 29105 29113 29123
= 29097 148
imp 29125 89
all 29126
imp 29127 89
imp 1225 29128
imp 1438 29129
= 23937 25172
imp 29131 89
all 29132
imp 29133 89
imp 108 29134
imp 1324 29135
all 29136
spec 23952 5 23953
spec 29137 51 29138
spec 29130 1 29139
mp 1221 29140 3769
mp 1225 29141 3769
mp 29101 29124 29142
intro 29143
intro 29144
gen 29145
gen 29146
mp 1233 29096 29147
intro 29148
imp 97 1216
spec 175 0 3769
spec 29150 1 29151
mp 97 29152 12966
gen 29153
mp 1217 29149 29154
intro 29155
= 51 441
imp 29157 89
all 29158
imp 29159 89
imp 29160 89
imp 439 29161
imp 29162 89
imp 19218 29163
imp 1197 29164
all 29165
all 29166
imp 29167 19237
imp 29168 89
imp 29169 89
imp 19211 29170
imp 29171 89
imp 29172 89
all 29173
imp 29174 89
spec 1210 51 3769
= 432 19280
imp 29177 89
all 29178
imp 29179 89
+ 19285 430
= 51 29181
imp 29182 89
all 29183
imp 29184 89
imp 29185 89
imp 29180 29186
imp 29187 89
imp 19276 29188
imp 1197 29189
all 29190
all 29191
imp 29192 19298
imp 29193 89
imp 29194 89
imp 19261 29195
imp 29196 89
spec 29173 51 3769
mp 29192 3769 19394
mp 19261 29199 19371
intro 29200
mp 29194 19372 29201
intro 29202
mp 29197 29198 29203
intro 29204
mp 29175 29176 29205
intro 29206
mp 1212 29156 29207
intro 29208
imp 204 89
spec 236 1 3769
spec 235 5 29211
mp 29210 29212 3769
mp 186 3769 29213
intro 29214
dne 29215
intro 29216
gen 29217
gen 29218
mp 1193 29209 29219
intro 29220
spec 20139 0 20182
mp 1046 29222 3769
mp 371 29223 3769
intro 29224
mp 1173 3769 3769
intro 29226
intro 29227
mp 1175 3769 29228
intro 29229
dne 29230
mp 1173 29225 29231
intro 29232
mp 1175 3769 20189
intro 29234
dne 29235
mp 1046 29233 29236
intro 29237
mp 1176 3769 3769
intro 29239
intro 29240
mp 1178 3769 29241
intro 29242
dne 29243
mp 1176 29238 29244
intro 29245
mp 1178 3769 11914
intro 29247
dne 29248
mp 371 29246 29249
intro 29250
mp 1179 29251 3769
mp 7223 3769 29252
intro 29253
gen 29254
mp 1181 3769 29255
intro 29256
dne 29257
mp 400 3769 29258
intro 29259
gen 29260
mp 1184 3769 29261
intro 29262
dne 29263
intro 29264
gen 29265
gen 29266
gen 29267
mp 1189 29221 29268
intro 29269
imp 7601 89
imp 7759 8099
imp 29272 89
imp 29273 89
imp 7661 29274
imp 29275 89
imp 29276 89
all 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
= 169 10178
imp 29283 89
all 29284
imp 29285 89
+ 10183 17
= 127 29287
imp 29288 89
all 29289
imp 29290 89
imp 29291 89
imp 29286 29292
imp 29293 89
= 651 10074
imp 29295 89
all 29296
imp 29297 89
+ 10079 18
= 127 29299
imp 29300 89
all 29301
imp 29302 89
imp 29303 89
imp 29298 29304
imp 29305 89
imp 29306 89
imp 7759 29307
imp 29308 89
imp 29309 89
imp 29294 29310
imp 29311 89
imp 29312 89
all 29313
imp 29314 89
imp 29315 89
all 29316
= 239 238
imp 29318 89
all 29319
imp 29320 89
spec 680 112 3769
spec 92 261 3769
mp 29321 29322 29323
= 240 8
imp 29325 89
imp 8097 29326
imp 29327 89
imp 29328 89
imp 7999 29329
imp 29330 89
imp 29331 89
all 29332
imp 29333 89
imp 29334 89
all 29335
imp 29336 89
= 525 8
imp 29338 89
imp 8300 29339
imp 29340 89
imp 29341 89
imp 8202 29342
imp 29343 89
imp 29344 89
all 29345
imp 29346 89
imp 29347 89
all 29348
imp 29349 89
imp 1885 7988
imp 29351 89
imp 29352 89
imp 371 29353
imp 29354 89
imp 29355 89
all 29356
imp 29357 89
imp 29358 89
all 29359
imp 29360 89
= 240 25
imp 29362 89
imp 8097 29363
imp 29364 89
imp 29365 89
imp 29361 29366
imp 29367 89
imp 29368 89
all 29369
imp 29370 89
spec 29348 5 3769
spec 29369 1 3769
= 240 364
imp 29374 89
all 29375
imp 29376 89
imp 29377 89
imp 362 29378
imp 29379 89
= 240 617
imp 29381 89
all 29382
imp 29383 89
imp 29384 89
imp 615 29385
imp 29386 89
= 407 660
imp 29388 89
all 29389
imp 29390 89
imp 29391 89
imp 658 29392
imp 29393 89
imp 29394 89
imp 7480 29395
imp 29396 89
imp 29397 89
imp 12680 29398
imp 29399 89
imp 29400 89
all 29401
imp 29402 89
imp 29403 89
all 29404
imp 29405 89
imp 7472 29406
all 29407
imp 29408 89
imp 29387 29409
imp 29410 89
imp 29411 89
imp 29380 29412
imp 29413 89
imp 29414 89
all 29415
imp 29416 89
spec 7659 112 3769
imp 820 11119
imp 29419 89
imp 29420 89
imp 11103 29421
imp 29422 89
imp 29423 89
all 29424
imp 29425 89
imp 29426 89
all 29427
imp 29428 89
imp 709 29429
all 29430
imp 29431 89
imp 29294 29432
imp 29433 89
imp 29434 89
imp 11042 29435
imp 29436 89
spec 29415 17 3769
mp 11042 3769 3769
mp 29294 3769 3769
imp 7480 11160
imp 29441 89
imp 29442 89
imp 11144 29443
imp 29444 89
imp 29445 89
all 29446
imp 29447 89
imp 29448 89
all 29449
imp 29450 89
imp 8125 29451
spec 29452 1 3769
imp 10010 186
imp 521 29454
spec 19182 525 19183
spec 29455 526 29456
mp 709 29457 3769
mp 10002 29458 10028
mp 3367 29453 29459
intro 29460
gen 29461
mp 29431 29440 29462
intro 29463
mp 29434 29439 29464
intro 29465
mp 29437 29438 29466
intro 29467
mp 29417 29418 29468
intro 29469
mp 7661 3769 29470
mp 7759 3769 3769
= 3598 10103
imp 29473 89
all 29474
imp 29475 89
+ 10108 525
= 240 29477
imp 29478 89
all 29479
imp 29480 89
imp 29481 89
imp 29476 29482
imp 29483 89
imp 10128 5483
imp 29484 29485
* 4448 240
s 29487
= 169 29488
imp 29489 89
all 29490
imp 29491 89
* 1 29488
+ 29493 17
= 525 29494
imp 29495 89
all 29496
imp 29497 89
imp 29498 89
imp 29492 29499
imp 29500 89
= 7 29488
imp 29502 89
all 29503
imp 29504 89
+ 29493 5
= 525 29506
imp 29507 89
all 29508
imp 29509 89
imp 29510 89
imp 29505 29511
imp 29512 89
imp 29513 104
imp 29501 29514
all 29515
spec 12673 241 12694
spec 29516 127 29517
spec 29486 8 29518
mp 10087 29519 3769
mp 29306 29520 3769
mp 8098 29472 29521
intro 29522
mp 29273 29471 29523
intro 29524
mp 29276 29373 29525
intro 29526
mp 29371 29372 29527
intro 29528
intro 29529
mp 29306 3769 3769
intro 29531
intro 29532
mp 29308 3769 29533
intro 29534
dne 29535
mp 29306 29530 29536
intro 29537
intro 29472
intro 29539
mp 29308 3769 29540
intro 29541
dne 29542
mp 7759 29538 29543
intro 29544
mp 29309 3769 3769
intro 29546
intro 29547
mp 29311 3769 29548
intro 29549
dne 29550
mp 29309 29545 29551
intro 29552
intro 29440
intro 29554
mp 29311 3769 29555
intro 29556
dne 29557
mp 29294 29553 29558
intro 29559
mp 29312 29560 3769
mp 29350 3769 29561
intro 29562
gen 29563
mp 29314 3769 29564
intro 29565
dne 29566
mp 29337 3769 29567
intro 29568
gen 29569
mp 29317 29324 29570
intro 29571
dne 29572
intro 29573
mp 681 3769 3769
intro 29575
intro 29576
mp 683 3769 29577
intro 29578
dne 29579
mp 681 29574 29580
intro 29581
mp 683 3769 10227
intro 29583
dne 29584
mp 388 29582 29585
intro 29586
mp 684 3769 3769
intro 29588
intro 29589
mp 686 3769 29590
intro 29591
dne 29592
mp 684 29587 29593
intro 29594
mp 686 3769 11914
intro 29596
dne 29597
mp 371 29595 29598
intro 29599
mp 687 29600 3769
mp 29282 3769 29601
intro 29602
gen 29603
mp 689 3769 29604
intro 29605
dne 29606
mp 29271 3769 29607
intro 29608
gen 29609
mp 692 3769 29610
intro 29611
dne 29612
intro 29613
gen 29614
gen 29615
gen 29616
gen 29617
mp 1034 29270 29618
intro 29619
+ 1415 17
= 29621 240
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
imp 327 29626
imp 29627 89
+ 23978 112
= 29629 525
imp 29630 89
all 29631
imp 29632 89
imp 29633 89
imp 11374 29634
imp 29635 89
+ 23978 5
= 29637 525
imp 29638 89
all 29639
imp 29640 89
imp 29641 89
imp 11434 29642
imp 29643 89
imp 29644 5768
imp 29636 29645
+ 23990 17
= 29647 608
imp 29648 89
all 29649
imp 29650 89
imp 29651 89
imp 11278 29652
imp 29653 89
= 7 11274
imp 29655 89
all 29656
imp 29657 89
+ 23990 5
= 29659 608
imp 29660 89
all 29661
imp 29662 89
imp 29663 89
imp 29658 29664
imp 29665 89
imp 29666 104
imp 29654 29667
all 29668
= 267 407
imp 29670 89
all 29671
imp 29672 89
imp 29673 89
imp 265 29674
imp 29675 89
= 279 407
imp 29677 89
all 29678
imp 29679 89
imp 29680 89
imp 278 29681
imp 29682 89
imp 29683 104
imp 29676 29684
all 29685
all 29686
spec 291 127 3769
spec 29687 293 29688
spec 29669 5 29689
spec 29646 1 29690
imp 11442 29644
+ 24012 5
= 29693 608
imp 29694 89
all 29695
imp 29696 89
imp 29697 89
imp 1462 29698
imp 29699 89
imp 1471 29700
all 29701
= 407 300
imp 29703 89
all 29704
imp 29705 89
imp 29706 89
imp 298 29707
imp 29708 89
= 309 407
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
imp 298 29714
imp 29715 89
imp 29709 29716
all 29717
all 29718
spec 320 127 3769
spec 29719 112 29720
spec 29702 17 29721
spec 29692 5 29722
mp 336 29723 3769
mp 29628 29691 29724
spec 29692 1 29722
mp 348 29726 3769
mp 28386 29725 29727
intro 29728
intro 29729
gen 29730
gen 29731
gen 29732
gen 29733
gen 29734
mp 355 29620 29735
intro 29736
mp 306 3769 28436
intro 29738
dne 29739
mp 298 3769 29740
spec 29623 1 3769
= 28448 1
subst 29743 300 127 23749 28455
mp 310 29742 29744
intro 29745
mp 29625 3769 29746
intro 29747
gen 29748
mp 303 23742 29749
intro 29750
dne 29751
mp 313 29741 29752
intro 29753
intro 29754
gen 29755
gen 29756
gen 29757
gen 29758
mp 321 29737 29759
intro 29760
imp 251 89
all 29762
= 247 28590
= 21427 8626
imp 29765 8620
spec 21435 17 21436
spec 29766 246 29767
+ 9818 127
= 29769 1
+ 15252 112
+ 9818 112
= 29771 29772
imp 1260 5768
imp 121 29774
spec 214 5 3769
spec 29775 1 29776
= 372 241
imp 29778 89
all 29779
imp 29780 89
+ 1714 112
= 29782 525
+ 15252 127
= 29784 525
imp 29785 204
imp 29783 29786
imp 13408 29787
+ 527 127
= 29789 608
+ 16832 240
= 29791 608
imp 29792 204
imp 29790 29793
imp 13511 29794
all 29795
= 3598 846
imp 29797 89
all 29798
imp 29799 89
+ 610 240
= 29801 407
+ 16463 17
= 29803 407
imp 29804 204
imp 29802 29805
imp 29800 29806
all 29807
all 29808
+ 979 112
= 29810 584
* 846 1
+ 29812 17
= 29813 584
imp 29814 204
imp 29811 29815
imp 14356 29816
all 29817
all 29818
all 29819
= 247 955
= 250 955
imp 29822 204
imp 29821 29823
imp 245 29824
all 29825
all 29826
all 29827
all 29828
spec 259 240 3769
spec 29829 127 29830
spec 29820 17 29831
spec 29809 112 29832
spec 29796 1 29833
spec 29788 5 29834
mp 29781 29835 3769
mp 251 29836 3769
mp 248 29837 3769
mp 108 29777 29838
= 29769 525
= 29771 525
imp 29841 1260
imp 29840 29842
imp 13997 29843
+ 527 240
= 29845 608
+ 16832 127
= 29847 608
imp 29848 204
imp 29846 29849
imp 14124 29850
all 29851
+ 610 525
= 29853 407
imp 29854 29805
imp 14254 29855
all 29856
all 29857
spec 29820 112 29831
spec 29858 17 29859
spec 29852 5 29860
spec 29844 1 29861
mp 245 29862 3769
mp 248 29863 3769
mp 251 29864 3769
mp 204 29839 29865
subst 12565 5 1 29866 12567
subst 4048 1 5 29867 4090
refl 28590
law 29869
subst 29773 5 1 29868 29870
= 1 29782
refl 250
law 29873
subst 29872 250 240 3769 29874
subst 8622 250 28590 29871 29875
subst 29770 240 28590 29876 3769
mp 29764 29768 29877
mp 7981 3769 29878
intro 29879
gen 29880
mp 29763 3769 29881
intro 29882
dne 29883
mp 37 3769 29884
intro 29885
gen 29886
mp 270 3769 29887
intro 29888
dne 29889
intro 29890
mp 283 3769 3769
intro 29892
intro 29893
mp 285 3769 29894
intro 29895
dne 29896
mp 283 29891 29897
intro 29898
mp 285 3769 28670
intro 29900
dne 29901
mp 278 29899 29902
intro 29903
mp 286 29904 3769
intro 29905
mp 271 3769 3769
intro 29907
intro 29908
mp 273 3769 29909
intro 29910
dne 29911
mp 271 29906 29912
intro 29913
mp 265 3769 3769
intro 29915
intro 29916
mp 273 3769 29917
intro 29918
dne 29919
mp 265 29914 29920
intro 29921
mp 274 29922 3769
intro 29923
intro 29924
gen 29925
gen 29926
gen 29927
gen 29928
mp 292 29761 29929
intro 29930
s 29769
+ 29932 1
= 29933 29769
imp 29934 89
all 29935
imp 29936 89
spec 181 247 3769
+ 29782 1
= 29939 29769
imp 29940 89
all 29941
imp 29942 89
= 29933 29782
imp 29944 89
all 29945
imp 29946 89
+ 10177 240
s 29948
+ 29949 1
+ 16219 127
= 29950 29951
imp 29952 89
all 29953
imp 29954 89
+ 29951 1
= 29956 5
imp 29957 89
all 29958
imp 29959 89
= 29950 5
imp 29961 89
all 29962
imp 29963 89
imp 29960 29964
imp 29955 29965
* 609 127
+ 29967 525
s 29968
+ 29969 1
= 29970 17
imp 29971 89
all 29972
imp 29973 89
= 29970 5
imp 29975 89
all 29976
imp 29977 89
imp 108 29978
imp 29974 29979
all 29980
s 247
spec 125 29982 3769
spec 29981 250 29983
spec 29966 247 29984
+ 9818 241
+ 29986 1
= 29987 29782
imp 29988 89
all 29989
imp 29990 89
= 29933 29986
imp 29992 89
all 29993
imp 29994 89
+ 10177 526
= 29950 29996
imp 29997 89
all 29998
imp 29999 89
+ 29996 1
= 30001 5
imp 30002 89
all 30003
imp 30004 89
imp 30005 29964
imp 30000 30006
spec 29981 28626 29983
spec 30007 250 30008
+ 9818 238
+ 30010 1
= 30011 29986
imp 30012 89
all 30013
imp 30014 89
= 29933 30010
imp 30016 89
all 30017
imp 30018 89
+ 10177 241
= 29950 30020
imp 30021 89
all 30022
imp 30023 89
+ 30020 1
= 30025 5
imp 30026 89
all 30027
imp 30028 89
imp 30029 29964
imp 30024 30030
+ 246 261
spec 29981 30032 29983
spec 30031 28626 30033
= 29982 30032
= 29932 1
imp 30036 29964
spec 110 29982 3769
spec 30037 30032 30038
= 1 30010
addS 246 112
law 30041
refl 30032
law 30043
subst 30040 30032 29982 30042 30044
mp 30035 30039 30045
mp 30019 30034 30046
+ 9818 1
= 30048 9818
imp 30049 89
all 30050
imp 30051 89
+ 10177 1
= 30053 10177
imp 30054 89
all 30055
imp 30056 89
+ 10177 5
= 30025 30058
imp 30059 89
all 30060
imp 30061 89
imp 13834 30062
imp 30057 30063
+ 29967 1
= 30065 29967
imp 30066 89
all 30067
imp 30068 89
+ 29967 17
+ 30070 1
+ 29967 5
= 30071 30072
imp 30073 89
all 30074
imp 30075 89
imp 108 30076
imp 30069 30077
all 30078
+ 12698 1
= 30080 112
imp 30081 89
all 30082
imp 30083 89
+ 12698 17
+ 30085 1
= 30086 135
imp 30087 89
all 30088
imp 30089 89
imp 108 30090
imp 30084 30091
all 30092
all 30093
spec 144 246 3769
spec 30094 246 30095
spec 30079 261 30096
spec 30064 238 30097
spec 92 246 3769
mp 30052 30098 30099
mp 245 30100 3769
mp 30015 30047 30101
mp 29995 30009 30102
+ 1714 1
= 30104 29782
imp 30105 89
all 30106
imp 30107 89
= 29987 1714
imp 30109 89
all 30110
imp 30111 89
= 30001 16219
imp 30113 89
all 30114
imp 30115 89
+ 16219 1
= 30117 5
imp 30118 89
all 30119
imp 30120 89
imp 30121 30005
imp 30116 30122
+ 29967 609
+ 30124 1
= 30125 17
imp 30126 89
all 30127
imp 30128 89
= 30125 5
imp 30130 89
all 30131
imp 30132 89
imp 108 30133
imp 30129 30134
all 30135
spec 125 28626 3769
spec 30136 249 30137
spec 30123 250 30138
* 241 168
+ 30140 1
= 30141 1714
imp 30142 89
all 30143
imp 30144 89
= 29987 30140
imp 30146 89
all 30147
imp 30148 89
* 526 261
= 30001 30150
imp 30151 89
all 30152
imp 30153 89
+ 30150 1
= 30155 5
imp 30156 89
all 30157
imp 30158 89
imp 30159 30005
imp 30154 30160
spec 30136 28622 30137
spec 30161 249 30162
= 28626 28622
= 29986 1
imp 30165 30005
spec 110 28626 3769
spec 30166 28622 30167
= 1 30140
mulS 238 5
law 30170
refl 28622
law 30172
subst 30169 28622 28626 30171 30173
mp 30164 30168 30174
mp 30149 30163 30175
= 30155 527
imp 30177 89
all 30178
imp 30179 89
imp 10014 30180
imp 5582 30181
+ 15255 1
= 30183 610
imp 30184 89
all 30185
imp 30186 89
imp 108 30187
imp 5586 30188
all 30189
+ 11730 1
= 30191 148
imp 30192 89
all 30193
imp 30194 89
imp 108 30195
imp 13577 30196
all 30197
all 30198
spec 157 238 3769
spec 30199 238 30200
spec 30190 6 30201
spec 30182 1 30202
mp 10176 30203 10210
mp 186 30204 3769
mp 30145 30176 30205
mp 30112 30139 30206
= 250 250
spec 30106 17 3769
mp 30208 30209 29874
intro 30210
mp 30108 30207 30211
mp 29991 30103 30212
mp 29947 29985 30213
= 250 247
= 29782 1
imp 30216 29960
spec 110 250 3769
spec 30217 247 30218
= 1 29769
refl 247
law 30221
subst 30220 247 240 3769 30222
subst 30216 240 247 30223 3769
mp 30215 30219 30224
mp 29943 30214 30225
mp 29937 29938 30226
intro 30227
mp 186 30228 29213
intro 30229
dne 30230
intro 30231
intro 30232
intro 30233
gen 30234
gen 30235
gen 30236
gen 30237
gen 30238
gen 30239
mp 260 29931 30240
intro 30241
imp 4048 89
spec 209 5 11565
imp 1268 1260
spec 206 5 3769
spec 30245 1 30246
mp 200 30247 3769
mp 204 30244 30248
spec 28932 1 28933
subst 4048 1 5 3769 4090
mp 104 30250 30251
mp 108 3769 30252
intro 30253
mp 30243 30249 30254
intro 30255
gen 30256
gen 30257
mp 237 30242 30258
intro 30259
imp 117 89
= 221 220
* 112 193
= 220 30263
imp 30264 13824
imp 1985 30265
= 30263 221
imp 30267 8742
imp 23877 30268
all 30269
spec 226 5 3769
spec 30270 17 30271
spec 30266 1 30272
imp 28760 1328
spec 206 17 3769
spec 30274 5 30275
mp 30261 30276 3769
mp 1339 30273 30277
* 112 6
= 1 30279
refl 220
law 30281
subst 30280 220 221 3769 30282
mp 30262 30278 30283
subst 12565 5 17 30284 12567
mp 37 3769 30285
intro 30286
= 30263 220
imp 30288 7981
imp 132 30289
* 127 193
= 30291 221
= 127 5
imp 30292 30293
imp 22927 30294
all 30295
spec 226 17 3769
spec 30296 5 30297
spec 30290 1 30298
mp 117 30299 3769
mp 222 30300 3769
mp 37 3769 30301
intro 30302
mp 30261 30287 30303
intro 30304
dne 30305
intro 30306
gen 30307
gen 30308
gen 30309
mp 230 30260 30310
intro 30311
= 28036 0
= 127 128
= 1 14967
refl 5575
law 30316
subst 30315 5575 112 5577 30317
subst 30314 0 1 13002 30318
subst 8686 113 17 3769 30319
intro 30320
= 28628 0
= 17870 0
imp 30323 191
spec 218 64 3769
spec 30324 1 30325
+ 8846 5
= 30327 1
= 1 28769
mulS 1 5
law 30330
refl 28036
law 30332
subst 30329 28036 28628 30331 30333
subst 30328 28036 0 3769 30334
mp 30322 30326 30335
mp 191 30321 30336
intro 30337
+ 30279 28036
+ 30279 0
= 30339 30340
+ 1 28769
= 30342 19153
= 28769 0
imp 30343 30344
+ 1 28774
= 30346 13
= 28774 5
imp 30347 30348
all 30349
spec 46 28036 3769
spec 30350 0 30351
spec 30345 30279 30352
* 127 168
+ 30354 28769
= 30355 1
* 113 6
* 5573 168
= 30358 1
* 17 6
* 112 168
= 30361 1
+ 30354 0
= 1 30363
add0 30279
law 30365
refl 30340
law 30367
subst 30364 30340 30279 30366 30368
= 1 30354
refl 30279
law 30371
subst 30370 30279 30360 3769 30372
subst 30362 30279 30340 30369 30373
* 1 168
= 30358 30375
refl 30357
law 30377
subst 30376 113 17 3769 30378
subst 30359 30360 30340 30374 30379
+ 17088 112
+ 64 30381
+ 1 30382
= 1 30358
* 8626 15957
+ 5 127
* 30386 26802
= 30387 1
+ 1 64
+ 30389 30381
+ 27075 1
+ 5 17870
= 30391 30392
spec 22 64 24338
spec 30393 30381 30394
* 1 15957
* 112 15957
+ 30396 30397
* 5 26802
* 127 26802
+ 30399 30400
= 30401 1
+ 30389 30397
+ 27075 30400
= 30404 30391
= 30400 1
+ 112 17088
spec 24764 17088 24765
+ 5502 148
+ 5504 146
= 30410 1
+ 112 148
+ 127 146
= 30413 128
refl 30412
law 30415
subst 30414 148 17088 25680 30416
= 30410 27380
refl 30409
law 30419
subst 30418 5502 112 5509 30420
subst 30411 30412 30407 30417 30421
spec 5515 5 5523
subst 30406 30409 30407 30422 30423
subst 30406 30407 30381 30408 30424
refl 30403
law 30426
subst 30405 30397 30381 30425 30427
+ 1 30400
= 30401 30429
= 30399 1
+ 52 64
+ 15131 8846
+ 1 8846
= 30433 30434
refl 30432
law 30436
subst 30435 52 1 15134 30437
spec 24451 5 24452
subst 30431 30432 30389 30438 30439
refl 30398
law 30441
subst 30430 30396 30389 30440 30442
subst 30402 30403 30390 30428 30443
* 30386 1
+ 59 3507
= 30445 30446
spec 79 112 24462
spec 30447 15957 30448
subst 30388 30398 30390 30444 30449
subst 30388 30390 30383 30395 30450
* 8626 6
* 30386 168
= 30453 30445
refl 30452
law 30455
subst 30454 6 15957 26835 30456
spec 24764 1 24765
subst 30376 113 8626 30458 30378
subst 30359 30452 30385 30457 30459
subst 30359 30385 30383 30451 30460
subst 30384 30357 30383 30461 30378
+ 30381 30389
+ 12129 127
+ 30464 27075
= 30465 1
+ 64 112
+ 1 30467
+ 17088 30468
+ 8846 127
+ 5 30470
+ 12129 30471
= 30472 1
+ 17088 30467
+ 1 30474
+ 12129 30470
+ 5 30476
= 30477 8
+ 12129 17870
+ 8846 26263
= 30479 30480
spec 27272 64 27273
spec 30481 112 30482
refl 30475
law 30484
subst 30478 30474 30382 30483 30485
spec 27272 1 27273
spec 26265 30467 30487
subst 30473 30475 30383 30486 30488
+ 112 30389
+ 17088 30490
+ 127 27075
+ 12129 30492
= 30493 26263
= 30492 1
+ 112 64
+ 1 30496
+ 127 8846
+ 5 30498
= 30499 8
spec 24764 64 24765
refl 30497
law 30502
subst 30500 30496 30467 30501 30503
spec 24785 64 24786
subst 30495 30497 30468 30504 30505
refl 30491
law 30507
subst 30494 30490 30468 30506 30508
+ 30464 1
+ 12129 128
= 30510 30511
+ 3036 5
+ 30513 1
= 30514 27268
all 30515
spec 23 17088 3769
spec 30516 112 30517
spec 30512 30389 30518
subst 30466 30491 30469 30509 30519
subst 30466 30469 30383 30489 30520
+ 30381 28036
+ 30464 28769
= 30523 30510
= 28769 1
= 28769 59
subst 30526 6 15957 26835 30333
subst 30525 30396 30389 30440 30527
refl 30522
law 30529
subst 30524 28036 30389 30528 30530
= 30355 30342
= 30354 1
= 30354 3507
subst 30534 6 15957 26835 30372
subst 30533 30397 30381 30425 30535
refl 30339
law 30537
subst 30532 30279 30381 30536 30538
subst 30356 30522 30463 30531 30539
subst 30356 30463 30383 30521 30540
subst 30356 30383 30357 30462 30541
subst 30356 30357 30340 30380 30542
mp 30341 30353 30543
mp 30313 30338 30544
mp 7981 3769 30545
intro 30546
gen 30547
mp 116 3769 30548
intro 30549
dne 30550
intro 30551
intro 30552
gen 30553
gen 30554
gen 30555
mp 227 30312 30556
intro 30557
+ 5 193
= 30559 0
= 193 0
imp 30560 30561
imp 217 30562
all 30563
= 19153 0
imp 30565 2538
ind 217
mp 30566 30567 18957
= 9 0
nz 8
law 30570
= 650 1
+ 17 6
= 1 30573
addS 5 1
law 30575
refl 30559
law 30577
subst 30574 30559 9 30576 30578
subst 30572 30559 0 3769 30579
mp 30569 30571 30580
intro 30581
dne 30582
intro 30583
intro 30584
gen 30585
mp 30564 30568 30586
gen 30587
mp 219 30558 30588
intro 30589
spec 12530 1 12531
mp 108 30591 3769
mp 187 30592 3769
mp 186 18963 30593
mp 204 30594 3769
mp 14868 18959 30595
intro 30596
dne 30597
intro 30598
intro 30599
gen 30600
gen 30601
mp 215 30590 30602
intro 30603
spec 1978 1 3769
= 13921 1
= 1 133
refl 135
law 30608
subst 30607 135 17 3769 30609
subst 8729 17 135 30610 9361
= 13921 128
+ 51 8626
+ 112 193
+ 127 6
= 1 30615
= 30615 1
+ 112 356
+ 127 15957
= 30619 1
+ 51 113
+ 51 5573
= 30622 356
refl 30621
law 30624
subst 30623 113 8626 30458 30625
+ 127 356
+ 51 128
= 30627 30628
spec 24776 51 24777
spec 30629 1 30630
subst 30620 30621 30613 30626 30631
= 30615 128
refl 30614
law 30634
subst 30633 193 356 26863 30635
subst 30617 30618 30613 30632 30636
subst 30616 30614 30613 30637 30635
+ 25117 1
+ 24524 5
= 30640 1
+ 24524 1
= 30642 30628
spec 15961 112 15962
spec 30643 1 30644
subst 30641 30621 30613 30626 30645
= 13921 13
refl 372
law 30648
subst 30647 261 25117 25320 30649
subst 30606 30639 30613 30646 30650
subst 30606 30613 30614 30638 30651
subst 30612 193 5 27590 30652
subst 30606 135 17 30611 30653
mp 1939 30605 30654
intro 30655
mp 1980 3769 30656
intro 30657
gen 30658
mp 196 13015 30659
intro 30660
dne 30661
mp 1942 3769 30662
intro 30663
= 112 113
= 1 5575
refl 14903
law 30667
subst 30666 14903 17 27218 30668
subst 30665 0 1 13002 30669
subst 5571 25 5 3769 30670
mp 37 3769 30671
intro 30672
dne 30673
mp 1942 3769 30674
intro 30675
mp 192 30664 30676
intro 30677
dne 30678
mp 1942 3769 30679
intro 30680
gen 30681
mp 107 3769 30682
intro 30683
dne 30684
intro 30685
intro 30686
gen 30687
gen 30688
mp 211 30604 30689
intro 30690
imp 1190 13725
all 30692
imp 206 30693
all 30694
imp 97 89
imp 30696 12933
all 30697
ind 206
mp 97 3769 12966
intro 30700
dne 30701
intro 30702
gen 30703
mp 30698 30699 30704
spec 175 1 3769
spec 174 17 30706
spec 30274 1 3769
= 239 6
imp 30709 89
all 30710
imp 30711 89
imp 1504 30712
spec 175 17 3769
spec 30713 1 30714
mp 121 30715 3769
subst 10020 193 5 27590 30716
mp 1942 3769 30717
intro 30718
mp 1268 30708 30719
mp 1260 30707 30720
subst 28756 193 5 27590 30721
mp 12857 3769 30722
intro 30723
gen 30724
mp 196 13015 30725
intro 30726
dne 30727
mp 13725 3769 30728
intro 30729
spec 97 6 3769
subst 13784 0 1 13002 30731
mp 13725 3769 30732
intro 30733
mp 192 30730 30734
intro 30735
dne 30736
intro 30737
gen 30738
intro 30739
gen 30740
mp 30695 30705 30741
mp 207 30691 30742
intro 30743
imp 30561 89
= 6 193
imp 30746 89
all 30747
imp 30748 89
imp 30745 30749
imp 198 30750
all 30751
imp 2538 89
= 0 193
imp 30754 89
all 30755
imp 30756 89
imp 30753 30757
ind 198
mp 2538 3769 12969
intro 30760
dne 30761
intro 30762
mp 30758 30759 30763
= 193 193
spec 30747 1 3769
refl 193
law 30767
mp 30765 30766 30768
intro 30769
intro 30770
intro 30771
gen 30772
mp 30752 30764 30773
mp 199 30744 30774
intro 30775
spec 110 1 3769
spec 109 5 30777
subst 12565 5 1 3769 12567
mp 4048 30778 30779
mp 204 18964 30780
mp 14868 18959 30781
intro 30782
intro 30783
gen 30784
gen 30785
mp 190 30776 30786
intro 30787
nz 1
law 30789
= 30559 14901
+ 1 6
= 30792 19153
= 6 0
imp 30793 30794
+ 1 168
= 30796 13
= 168 5
imp 30797 30798
all 30799
spec 46 193 3769
spec 30800 0 30801
spec 30795 5 30802
= 30573 1
= 1 14903
refl 14901
law 30806
subst 30805 14901 5 15126 30807
subst 26801 5 14901 30808 3769
+ 17 15957
= 30810 1
+ 17 356
= 30812 26811
spec 24619 51 24620
spec 30813 1 30814
subst 30811 15959 26798 26809 30815
= 30573 25
subst 30817 193 356 26863 30578
subst 30804 25774 26798 30816 30818
subst 30804 26798 7 26840 30819
subst 30804 7 14901 30809 30820
mp 30791 30803 30821
mp 30561 30790 30822
mp 89 3769 30823
intro 30824
gen 30825
mp 179 3769 30826
intro 30827
dne 30828
intro 30829
gen 30830
mp 182 30788 30831
intro 30832
spec 29040 1 3769
+ 261 5
= 30835 193
= 1 135
refl 25
law 30838
subst 30837 25 5 3769 30839
subst 12565 5 25 30840 12567
= 30835 1
+ 51 42
s 25
= 1 11383
= 11383 1
+ 42 51
+ 5 112
+ 30848 51
= 30849 1
+ 1 26802
spec 25775 17 25777
+ 1 26820
+ 5 25305
= 30854 8
refl 30853
law 30856
subst 30855 26820 26802 27213 30857
+ 30848 1
= 30859 24617
spec 22 17 24338
spec 30860 51 30861
subst 30850 30853 30851 30858 30862
subst 30850 30851 30843 30852 30863
s 42
= 1 30849
+ 42 0
s 30867
+ 30848 0
s 30869
= 30870 193
add0 42
law 30872
refl 30868
law 30874
subst 30871 30867 42 30873 30875
addS 42 0
law 30877
subst 30850 30868 30865 30876 30878
refl 30847
law 30880
subst 30866 30847 30865 30879 30881
= 11383 193
spec 22937 1 22938
refl 30844
law 30885
subst 30883 25 42 30884 30886
subst 30846 30865 30847 30882 30887
subst 30846 30847 30843 30864 30888
subst 30845 30844 30843 30889 30886
+ 25117 5
= 30891 1
+ 51 135
= 30893 356
refl 26811
law 30895
subst 30894 25 42 30884 30896
= 30639 30621
spec 15961 17 15962
spec 30898 1 30899
subst 30892 26811 30843 30897 30900
= 30835 13
refl 169
law 30903
subst 30902 168 26802 27228 30904
subst 30842 26810 30843 30901 30905
subst 30842 30843 30844 30890 30906
subst 30836 25 5 30841 30907
mp 170 30834 30908
intro 30909
mp 29042 3769 30910
intro 30911
gen 30912
mp 107 3769 30913
intro 30914
dne 30915
intro 30916
gen 30917
gen 30918
mp 176 30833 30919
intro 30920
spec 130 1 3769
+ 113 5
= 30923 18
= 16382 113
= 5573 112
imp 30925 30926
= 22633 8
= 22632 5
imp 30928 30929
all 30930
spec 40 113 3769
spec 30931 17 30932
spec 30927 5 30933
+ 5573 17
= 30935 1
+ 1 30848
+ 133 5
= 1 30938
= 30938 1
+ 17 127
+ 30941 5
= 30942 1
+ 5 8626
spec 32 112 24635
+ 17 5573
= 30946 25
refl 24617
law 30948
subst 30947 113 8626 30458 30949
+ 30941 1
+ 17 128
= 30951 30952
spec 24297 112 24298
spec 30953 1 30954
subst 30943 24617 30944 30950 30955
subst 30943 30944 30937 30945 30956
= 30938 13
spec 24764 5 24765
refl 159
law 30960
subst 30958 135 30848 30959 30961
subst 30940 30859 30937 30957 30962
subst 30939 159 30937 30963 30961
+ 8626 5
+ 30386 17
= 30966 1
+ 1 135
+ 5 133
= 30969 8
refl 30968
law 30971
subst 30970 135 30848 30959 30972
+ 30386 1
= 30974 24784
spec 22 112 24338
spec 30975 5 30976
subst 30967 30968 30937 30973 30977
= 30935 42
refl 30923
law 30980
subst 30979 113 8626 30458 30981
subst 30936 30965 30937 30978 30982
subst 30936 30937 159 30964 30983
subst 30936 159 18 3769 30984
mp 30924 30934 30985
mp 114 30922 30986
intro 30987
mp 132 3769 30988
intro 30989
gen 30990
mp 162 3769 30991
intro 30992
dne 30993
intro 30994
gen 30995
gen 30996
gen 30997
mp 167 30921 30998
intro 30999
+ 17585 1
= 31001 146
imp 31002 89
all 31003
imp 31004 89
+ 17587 1
= 31006 17585
imp 31007 89
all 31008
imp 31009 89
+ 17088 3507
+ 17585 31011
= 31012 146
spec 31008 31011 3769
+ 12129 64
+ 17587 31015
= 31016 3547
= 1 24195
refl 1420
law 31019
subst 31018 1420 127 3769 31020
subst 5482 127 1420 31021 7002
* 24195 5
+ 12129 31023
+ 17587 31024
* 24195 1
= 31025 31026
= 1 5573
subst 31028 113 17 3769 5707
subst 8729 17 113 31029 9361
= 31025 1
+ 17088 3036
+ 9567 31032
+ 64 31033
* 1420 113
* 24195 5573
= 1 31036
= 31036 1
+ 5 240
* 31039 8626
+ 17 525
* 31041 30386
= 31042 1
+ 64 17088
+ 9567 3036
+ 31044 31045
+ 8846 12129
+ 2199 12052
+ 31047 31048
= 31049 1
+ 17088 31045
+ 64 31051
+ 12129 31048
+ 8846 31053
= 31054 17870
+ 12129 24269
+ 2199 26263
= 31056 31057
spec 27272 9567 27273
spec 31058 3036 31059
refl 31052
law 31061
subst 31055 31051 31033 31060 31062
+ 31047 1
= 31064 30480
spec 18795 17088 18796
spec 31065 31045 31066
subst 31050 31052 31034 31063 31067
* 5 8626
* 240 8626
+ 31069 31070
* 17 30386
* 525 30386
+ 31072 31073
= 31074 1
+ 31044 31070
+ 31047 31073
= 31077 31064
= 31073 1
+ 5518 17585
+ 17652 17587
= 31081 1
+ 9567 17585
+ 2199 17587
= 31084 24269
refl 31083
law 31086
subst 31085 17585 3036 17590 31087
+ 1 17587
= 31081 31089
refl 31080
law 31091
subst 31090 5518 9567 17656 31092
subst 31082 31083 31045 31088 31093
* 525 8
+ 17652 16278
= 31095 31096
spec 17730 1 17731
spec 31097 112 31098
subst 31079 31080 31045 31094 31099
refl 31076
law 31101
subst 31078 31070 31045 31100 31102
+ 1 31073
= 31074 31104
= 31072 1
+ 59 17088
+ 69 12129
= 31108 27097
refl 31107
law 31110
subst 31109 59 64 17882 31111
spec 72 112 18316
subst 31106 31107 31044 31112 31113
refl 31071
law 31115
subst 31105 31069 31044 31114 31116
subst 31075 31076 31046 31103 31117
* 31041 1
+ 70 16278
= 31119 31120
spec 17916 240 17917
spec 31121 8626 31122
subst 31043 31071 31046 31118 31123
subst 31043 31046 31034 31068 31124
* 31039 113
* 31041 5573
= 31127 31119
refl 31126
law 31129
subst 31128 113 8626 30458 31130
* 1 5573
= 31036 31132
spec 16041 5 16042
refl 31035
law 31135
subst 31133 1420 31039 31134 31136
subst 31038 31126 31040 31131 31137
subst 31038 31040 31034 31125 31138
subst 31037 31035 31034 31139 31136
+ 9567 17088
+ 64 31141
+ 3036 31142
+ 2199 12129
+ 8846 31144
+ 12052 31145
= 31146 1
+ 3036 31141
+ 64 31148
+ 12052 31144
+ 8846 31150
= 31151 17870
= 31150 1
+ 3036 17088
+ 9567 31154
+ 12052 12129
+ 2199 31156
= 31157 24269
+ 12052 1
+ 1 12052
= 31159 31160
spec 15 3036 3769
spec 31161 17088 31162
refl 31155
law 31164
subst 31158 31154 31032 31163 31165
+ 12052 24269
+ 2199 31159
= 31167 31168
+ 12079 8
+ 12079 1
+ 5 31171
= 31170 31172
all 31173
spec 34 3036 3769
spec 31174 9567 31175
spec 31169 17088 31176
subst 31153 31155 31033 31166 31177
refl 31149
law 31179
subst 31152 31148 31033 31178 31180
+ 12052 17870
+ 8846 31159
= 31182 31183
spec 31174 64 31175
spec 31184 31141 31185
subst 31147 31149 31034 31181 31186
* 1420 1
+ 17088 31188
+ 3036 31189
+ 12052 31024
= 31191 31159
= 31024 1
+ 64 9567
+ 17088 31194
+ 8846 2199
+ 12129 31196
= 31197 1
+ 17088 9567
+ 64 31199
+ 12129 2199
+ 8846 31201
= 31202 17870
spec 27098 9567 27099
refl 31200
law 31205
subst 31203 31199 31141 31204 31206
spec 30481 9567 30482
subst 31198 31200 31142 31207 31208
= 31024 26263
= 31023 1
* 31039 1
* 31041 5
= 31213 1
+ 59 5518
+ 69 17652
= 31216 1
+ 64 5518
+ 8846 17652
= 31219 17870
refl 31218
law 31221
subst 31220 5518 9567 17656 31222
= 31216 18330
refl 31215
law 31225
subst 31224 59 64 17882 31226
subst 31217 31218 31194 31223 31227
spec 31121 1 31122
subst 31214 31215 31194 31228 31229
= 31023 64
refl 31188
law 31232
subst 31231 1420 31039 31134 31233
subst 31211 31212 31194 31230 31234
refl 31189
law 31236
subst 31210 31188 31194 31235 31237
subst 31193 31195 31142 31209 31238
refl 31190
law 31240
subst 31192 31189 31142 31239 31241
+ 1 31024
= 31025 31243
+ 17585 31189
refl 31245
law 31246
subst 31244 17585 3036 17590 31247
subst 31031 31190 31143 31242 31248
subst 31031 31143 31034 31187 31249
subst 31031 31034 31035 31140 31250
subst 31027 113 17 31030 31251
subst 31017 1420 127 31022 31252
mp 31013 31014 31253
intro 31254
mp 31010 3769 31255
intro 31256
gen 31257
mp 116 3769 31258
intro 31259
dne 31260
mp 31005 3769 31261
intro 31262
gen 31263
mp 131 3769 31264
intro 31265
dne 31266
intro 31267
intro 31268
gen 31269
gen 31270
gen 31271
gen 31272
mp 158 31000 31273
intro 31274
+ 1861 1
= 31276 133
imp 31277 89
all 31278
imp 31279 89
+ 13410 1
= 31281 1861
imp 31282 89
all 31283
imp 31284 89
+ 1861 8
= 31286 133
spec 31283 8 3769
+ 13410 18
= 31289 8626
+ 24195 1
= 31289 31291
= 31289 1
+ 112 240
+ 5 31294
+ 1 31295
+ 1420 113
+ 24195 5573
= 1 31298
= 31298 1
+ 31039 8626
+ 31041 30386
= 31302 1
+ 1 31294
+ 5 31304
spec 32 31294 24635
+ 240 8626
+ 5 31307
+ 525 30386
+ 17 31309
= 31310 25
= 31309 1
+ 1 1861
+ 5 13410
= 31314 8
spec 16041 112 16042
refl 31313
law 31317
subst 31315 1861 31294 31316 31318
+ 525 8
+ 5 853
= 31320 31321
spec 15929 1 15930
spec 31322 112 31323
subst 31312 31313 31304 31319 31324
refl 31308
law 31326
subst 31311 31307 31304 31325 31327
+ 31041 1
+ 17 853
= 31329 31330
spec 24297 240 24298
spec 31331 8626 31332
subst 31303 31308 31305 31328 31333
subst 31303 31305 31296 31306 31334
+ 31039 113
+ 31041 5573
= 31337 31329
refl 31336
law 31339
subst 31338 113 8626 30458 31340
+ 1 5573
= 31298 31342
refl 31297
law 31344
subst 31343 1420 31039 31134 31345
subst 31300 31336 31301 31341 31346
subst 31300 31301 31296 31335 31347
subst 31299 31297 31296 31348 31345
+ 31294 13
+ 127 525
+ 31351 24347
= 31352 1
+ 1 31039
+ 112 31354
+ 5 31041
+ 127 31356
= 31357 1
+ 112 31039
+ 1 31359
+ 127 31041
+ 5 31361
= 31362 8
+ 127 25
= 31364 30952
spec 24776 5 24777
spec 31365 240 31366
refl 31360
law 31368
subst 31363 31359 31295 31367 31369
spec 24785 31039 24786
subst 31358 31360 31296 31370 31371
+ 240 13
+ 112 31373
+ 525 24347
+ 127 31375
= 31376 128
= 31375 1
+ 1 1420
+ 5 24195
= 31380 8
refl 31379
law 31382
subst 31381 1420 31039 31134 31383
spec 31322 5 31323
subst 31378 31379 31354 31384 31385
refl 31374
law 31387
subst 31377 31373 31354 31386 31388
+ 31351 1
+ 127 853
= 31390 31391
+ 1420 1
= 31393 24773
all 31394
spec 23 112 3769
spec 31395 240 31396
spec 31392 13 31397
subst 31353 31374 31355 31389 31398
subst 31353 31355 31296 31372 31399
+ 31294 8
+ 31351 18
= 31402 31390
refl 31401
law 31404
subst 31403 8 13 24577 31405
+ 1 18
= 31289 31407
refl 31286
law 31409
subst 31408 1861 31294 31316 31410
subst 31293 31401 31350 31406 31411
subst 31293 31350 31296 31400 31412
subst 31293 31296 31297 31349 31413
subst 31292 113 17 31030 31414
subst 31290 1420 127 31022 31415
mp 31287 31288 31416
intro 31417
mp 31285 3769 31418
intro 31419
gen 31420
mp 116 3769 31421
intro 31422
dne 31423
mp 31280 3769 31424
intro 31425
gen 31426
mp 131 3769 31427
intro 31428
dne 31429
intro 31430
intro 31431
gen 31432
gen 31433
gen 31434
gen 31435
mp 145 31275 31436
intro 31437
= 16383 17
spec 28955 8 3769
+ 240 18
= 31441 1
= 31441 13
= 1 22632
subst 31444 5573 112 3769 22761
subst 8628 112 5573 31445 8726
+ 1 30386
+ 22632 5
= 1 31448
= 31448 1
+ 22934 5
= 31451 1
+ 5 21427
spec 32 127 24635
+ 17 1420
= 31455 25
spec 18775 1 18776
refl 24784
law 31458
subst 31456 128 21427 31457 31459
+ 22934 1
+ 17 402
= 31461 31462
spec 24297 127 24298
spec 31463 1 31464
subst 31452 24784 31453 31460 31465
subst 31452 31453 31447 31454 31466
= 31448 13
spec 18775 5 18776
refl 16382
law 31470
subst 31468 5573 30386 31469 31471
subst 31450 30974 31447 31467 31472
subst 31449 16382 31447 31473 31471
+ 127 13
+ 240 24347
= 31476 1
+ 5 22632
= 31478 8
refl 31342
law 31480
subst 31479 5573 30386 31469 31481
all 31322
spec 34 127 3769
spec 31483 1 31484
spec 24775 5 31485
subst 31477 31342 31447 31482 31486
= 31441 402
refl 16383
law 31489
subst 31488 8 13 24577 31490
subst 31442 31475 31447 31487 31491
subst 31442 31447 16382 31474 31492
subst 31443 5573 112 31446 31493
subst 31442 113 17 31030 31494
mp 31439 31440 31495
intro 31496
mp 28957 3769 31497
intro 31498
gen 31499
mp 116 3769 31500
intro 31501
dne 31502
mp 23877 3769 31503
intro 31504
gen 31505
mp 116 3769 31506
intro 31507
dne 31508
intro 31509
intro 31510
gen 31511
gen 31512
gen 31513
mp 126 31438 31514
intro 31515
= 14901 1
spec 106 0 3769
= 14903 1
subst 31519 5 1 3769 15126
mp 31517 31518 31520
intro 31521
intro 31522
gen 31523
gen 31524
mp 111 31516 31525
intro 31526
= 19353 193
spec 100 51 3769
= 1 6
subst 31530 193 356 26863 30768
subst 26849 356 193 31531 26847
mp 31528 31529 31532
intro 31533
gen 31534
mp 103 31527 31535
intro 31536
spec 95 1 3769
spec 3 1 3769
mp 3 31538 31539
intro 31540
gen 31541
mp 98 31537 31542
intro 31543
= 19153 1
spec 90 0 3769
mp 31545 31546 26853
intro 31547
gen 31548
mp 93 31544 31549
intro 31550
* 69 193
* 17 221
= 31552 31553
imp 84 31554
all 31555
* 1 0
* 5 31557
= 2590 31558
ind 84
* 69 0
= 31561 1
* 5 0
* 17 0
= 31564 70
= 1 31563
mul0 1
law 31567
refl 31557
law 31569
subst 31566 31557 0 31568 31570
refl 31563
law 31572
subst 31565 0 31557 31571 31573
= 1 31564
mul0 5
law 31576
subst 31575 31563 0 31577 31573
subst 12960 31563 31558 31574 31578
mul0 59
law 31580
subst 31562 0 31558 31579 31581
mp 31559 31560 31582
* 1313 6
= 31584 1
+ 82 69
* 1313 5
+ 31587 1313
= 31588 1
+ 83 69
+ 27513 1313
= 31591 1
+ 59 5
* 17 31593
+ 69 17
* 112 31595
= 31596 1234
= 1 30360
mulS 5 1
law 31599
refl 221
law 31601
subst 31598 221 31593 31600 31602
refl 31594
law 31604
subst 31597 31593 221 31603 31605
= 1 31596
+ 69 1
* 112 31608
+ 27513 1234
= 31609 31610
spec 25175 59 25176
spec 31611 5 31612
subst 31607 31594 31590 31613 31605
subst 31592 31594 31553 31606 31614
= 31588 26607
refl 31586
law 31617
subst 31616 82 83 3769 31618
subst 31589 31590 31553 31615 31619
mulS 69 1
law 31621
subst 31585 31586 31553 31620 31622
intro 31623
gen 31624
mp 31556 31583 31625
gen 31626
gen 31627
mp 87 31551 31628
intro 31629
* 8623 5
= 31631 1
* 1 18
* 5 8623
= 31634 1
+ 11959 64
+ 17088 8846
= 31637 1
+ 70 64
+ 148 8846
+ 148 1
= 31640 31641
spec 66 1 3769
spec 65 5 31643
refl 31639
law 31645
subst 31642 64 59 31644 31646
= 31637 30434
spec 65 17 31643
refl 31636
law 31650
subst 31648 11959 70 31649 31651
subst 31638 31639 77 31647 31652
* 5 113
+ 17088 59
= 31654 31655
spec 73 17 24437
spec 31656 5 31657
subst 31635 31636 77 31653 31658
* 8623 1
* 1 8623
= 31660 31661
spec 66 18 3769
spec 31662 1 31663
subst 31632 31633 77 31659 31664
gen 31665
gen 31666
gen 31667
mp 81 31630 31668
intro 31669
* 17 30559
+ 69 220
= 31671 31672
imp 72 31673
all 31674
* 5 19153
+ 59 31563
= 31676 31677
ind 72
* 17 14901
= 31680 1
+ 59 0
+ 69 0
= 31683 31608
refl 31682
law 31685
subst 31684 0 31563 31578 31686
= 1 31683
add0 59
law 31689
subst 31688 31682 59 31690 31686
subst 7224 31682 31677 31687 31691
= 31680 70
refl 31676
law 31694
subst 31693 19153 1 26853 31695
subst 31681 59 31677 31692 31696
mp 31678 31679 31697
* 112 30573
= 31699 1
* 17 9
* 112 650
= 31702 1
+ 68 17
* 112 18
+ 31705 112
= 31706 1
+ 71 17
+ 1313 148
+ 31709 112
= 31710 1
+ 70 17
+ 69 31712
+ 148 112
+ 1313 31714
+ 1313 1
= 31715 31716
mulS 17 1
law 31718
subst 30280 220 31712 31719 30282
refl 31713
law 31721
subst 31717 31712 220 31720 31722
+ 31709 1
+ 1313 31641
= 31724 31725
+ 8844 5
+ 31727 1
+ 8844 8
= 31728 31729
all 31730
spec 23 69 3769
spec 31731 70 31732
spec 31726 17 31733
subst 31711 31713 31672 31723 31734
= 31706 8626
refl 31704
law 31737
subst 31736 68 71 3769 31738
subst 31707 31708 31672 31735 31739
mulS 17 8
law 31741
subst 31703 31704 31672 31740 31742
= 31699 1234
refl 31671
law 31745
subst 31744 30559 9 30576 31746
subst 31700 31701 31672 31743 31747
intro 31748
gen 31749
mp 31675 31698 31750
gen 31751
gen 31752
mp 75 31670 31753
intro 31754
= 221 28373
imp 65 31756
all 31757
= 31557 48
ind 65
= 31563 1
* 0 5
= 1 31762
refl 48
law 31764
subst 31763 48 0 7225 31765
subst 31761 0 48 31766 31568
mp 31759 31760 31767
= 30360 1
= 31595 1
+ 64 5
= 1 22320
spec 62 1 3769
spec 61 5 31773
refl 28373
law 31775
subst 31772 28373 31771 31774 31776
= 31595 42
refl 31593
law 31779
subst 31778 59 64 3769 31780
subst 31770 31771 28373 31777 31781
subst 31769 31593 28373 31782 31600
intro 31783
gen 31784
mp 31758 31768 31785
gen 31786
mp 67 31755 31787
intro 31788
* 6 193
+ 221 193
= 31790 31791
imp 61 31792
all 31793
+ 31557 0
= 28514 31795
ind 61
= 28518 1
+ 31563 0
= 1 31799
add0 31557
law 31801
refl 31795
law 31803
subst 31800 31795 31557 31802 31804
subst 12960 31557 31795 31805 31571
subst 31798 0 31795 31806 28522
mp 31796 31797 31807
* 168 6
= 31809 1
+ 430 168
= 31811 1
+ 60 6
+ 69 5
+ 31814 168
= 31815 1
+ 60 5
s 31817
+ 31814 17
s 31819
= 31820 1
+ 31593 1
s 31822
+ 31595 5
s 31824
= 31825 1
+ 31593 193
+ 31595 6
= 31828 30792
refl 31827
law 31830
subst 31829 31593 221 31603 31831
= 1 31828
addS 31593 1
law 31834
subst 31833 31827 31823 31835 31831
subst 31826 31827 31791 31832 31836
= 31820 193
+ 31814 1
+ 31608 5
= 31839 31840
+ 1403 1
+ 31716 5
= 31842 31843
all 31844
spec 29 59 3769
spec 31845 1 31846
spec 31841 5 31847
refl 31818
law 31849
subst 31838 31817 31822 31848 31850
subst 31821 31823 31791 31837 31851
addS 60 5
law 31853
subst 31816 31818 31791 31852 31854
= 31811 30796
subst 31856 58 60 3769 28641
subst 31812 31813 31791 31855 31857
mulS 6 1
law 31859
subst 31810 28639 31791 31858 31860
intro 31861
gen 31862
mp 31794 31808 31863
gen 31864
mp 63 31789 31865
intro 31866
* 51 193
= 31868 193
imp 56 31869
all 31870
= 19078 0
ind 56
mp 31872 31873 19161
* 51 6
= 31875 1
+ 55 51
+ 357 51
= 31878 1
+ 55 0
s 31880
+ 357 0
s 31882
= 31883 1
s 55
= 358 193
refl 31885
law 31887
subst 31886 55 1 3769 31888
= 31883 193
add0 55
law 31891
refl 31881
law 31893
subst 31890 31880 55 31892 31894
subst 31884 31885 193 31889 31895
addS 55 0
law 31897
subst 31879 31881 193 31896 31898
mulS 51 1
law 31900
subst 31876 31877 193 31899 31901
intro 31902
gen 31903
mp 31871 31874 31904
mp 57 31867 31905
intro 31906
= 15131 1
+ 31557 1
+ 31563 5
= 31910 1
= 31910 13
refl 31909
law 31913
subst 31912 31557 0 31568 31914
subst 31911 2 1 31539 31915
mulS 1 0
law 31917
subst 31908 31909 1 31916 31918
gen 31919
mp 54 31907 31920
intro 31921
* 0 193
= 31923 0
imp 49 31924
all 31925
* 0 0
= 31927 0
ind 49
mul0 0
law 31930
mp 31928 31929 31931
* 0 6
= 31933 1
+ 48 0
+ 31762 0
= 31936 1
add0 48
law 31938
subst 31937 48 0 3769 31939
mulS 0 1
law 31941
subst 31934 31935 0 31940 31942
intro 31943
gen 31944
mp 31926 31932 31945
mp 50 31922 31946
intro 31947
= 113 25
imp 31949 7981
= 128 8
imp 31951 30293
all 31952
spec 40 17 3769
spec 31953 5 31954
spec 31950 1 31955
= 135 1
= 30848 1
spec 14 5 26846
subst 31958 13 8 31959 3769
subst 31957 42 8 31960 30884
mp 36 31956 31961
intro 31962
gen 31963
gen 31964
gen 31965
mp 47 31948 31966
intro 31967
+ 17 193
= 31969 30559
imp 31970 37
imp 38 31971
all 31972
= 14901 19153
imp 31974 104
ind 38
subst 31519 19153 1 26853 3769
subst 5768 14901 1 31977 30808
intro 31978
mp 31975 31976 31979
= 30844 9
inj 25 8
law 31982
+ 112 6
= 31984 1
subst 31985 30559 9 30576 3769
= 1 31984
addS 17 1
law 31988
refl 31969
law 31990
subst 31987 31969 30844 31989 31991
subst 30846 31969 9 31986 31992
mp 31981 31983 31993
mp 36 3769 31994
intro 31995
intro 31996
gen 31997
mp 31973 31980 31998
gen 31999
gen 32000
mp 41 31968 32001
intro 32002
+ 112 18
= 32004 1
+ 8623 5
= 32006 1
+ 24347 1
+ 17 112
+ 32009 1
= 32010 25036
spec 24297 17 24298
spec 32011 1 32012
= 32006 13
spec 22937 5 22938
refl 19
law 32016
subst 32014 18 24347 32015 32017
subst 32007 32008 31 32013 32018
= 1 32006
+ 8623 1
= 32021 25035
spec 16385 5 16386
spec 32022 1 32023
subst 32020 19 20 32024 32017
subst 32005 19 31 32019 32025
gen 32026
gen 32027
gen 32028
mp 35 32003 32029
intro 32030
+ 17 13
+ 135 17
= 1 32033
spec 16385 1 16386
spec 24296 5 32035
refl 26
law 32037
subst 32034 26 32032 32036 32038
= 32004 113
refl 20
law 32041
subst 32040 8 13 24577 32042
subst 32005 32032 26 32039 32043
subst 32007 20 26 32044 32024
gen 32045
gen 32046
gen 32047
mp 30 32031 32048
intro 32049
+ 18 193
+ 17 30559
= 32051 32052
imp 21 32053
all 32054
+ 8 0
+ 5 19153
= 32056 32057
ind 21
+ 18 0
= 32060 1
= 18 25
= 1 14901
refl 19153
law 32064
subst 32063 19153 1 26853 32065
subst 32062 1 19153 32066 6009
add0 8
law 32068
subst 32061 8 32057 32067 32069
mp 32058 32059 32070
+ 8623 6
= 32072 1
s 19
s 32006
= 32075 1
s 20
s 32004
= 32078 1
+ 17 9
+ 112 650
= 32081 113
refl 32080
law 32083
subst 32082 9 30559 30579 32084
= 1 32081
addS 17 8
law 32087
subst 32086 32080 32077 32088 32084
subst 32079 32080 32052 32085 32089
= 32075 193
refl 32074
law 32092
subst 32091 19 20 3769 32093
subst 32076 32077 32052 32090 32094
addS 18 1
law 32096
subst 32073 32074 32052 32095 32097
intro 32098
gen 32099
mp 32055 32071 32100
gen 32101
gen 32102
mp 24 32050 32103
intro 32104
= 30559 26793
imp 14 32106
all 32107
= 19153 2
ind 14
= 1 19753
subst 32111 2 1 31539 19803
subst 31517 1 2 32112 26853
mp 32109 32110 32113
s 13
= 1 26796
spec 11 1 3769
spec 10 5 32117
subst 32116 26793 32115 32118 26865
= 650 193
refl 9
law 32121
subst 32120 8 13 3769 32122
subst 30572 32115 26793 32119 32123
subst 30804 9 26793 32124 30576
intro 32125
gen 32126
mp 32108 32114 32127
gen 32128
mp 16 32105 32129
intro 32130
+ 6 193
s 30559
= 32132 32133
imp 10 32134
all 32135
+ 193 0
= 32137 26850
ind 10
+ 6 0
= 32140 1
subst 30746 1 19153 32066 30768
add0 193
law 32143
subst 32141 193 26850 32142 32144
mp 32138 32139 32145
+ 168 6
= 32147 1
s 7
s 26799
= 32150 1
s 9
s 650
= 32153 193
refl 32152
law 32155
subst 32154 9 30559 30579 32156
= 32150 193
refl 32149
law 32159
subst 32158 7 9 3769 32160
subst 32151 32152 32133 32157 32161
addS 6 1
law 32163
subst 32148 32149 32133 32162 32164
intro 32165
gen 32166
mp 32136 32146 32167
gen 32168
mp 12 32131 32169
intro 32170
+ 0 193
= 32172 193
imp 3 32173
all 32174
= 19152 0
ind 3
mp 32176 32177 14803
+ 0 6
= 32179 1
s 2
s 19753
= 32182 193
refl 32181
law 32184
subst 32183 2 1 3769 32185
addS 0 1
law 32187
subst 32180 32181 193 32186 32188
intro 32189
gen 32190
mp 32175 32178 32191
mp 4 32171 32192"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 3 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n3)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ n0)) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ n0)) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ n0)) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n0)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n8) → False)) → False) → (n11 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n11) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n4 + (n1 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = n5) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n5 + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n5 + n10) = n1) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n3)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ (Nat.succ n0)) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ n0))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ n0)) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n0))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n8)) → (n11 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n11) = n14))))))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * n1)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * n1))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n12)))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n3 = (n4 + (n1 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n1) + n10) = n5)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n5 + n10) = n1)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n5 + n10) = n1) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ (n7 = (n8 * n9)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))))) :=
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
