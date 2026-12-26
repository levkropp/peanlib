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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 2
v n5
= 11 12
imp 13 6
all 14
imp 15 6
= 11 4
imp 17 6
all 18
imp 19 6
z
s 21
= 2 22
imp 20 23
imp 16 24
all 25
+ 22 2
* 22 10
s 28
= 27 29
imp 30 6
all 31
imp 32 6
v n2
* 2 29
+ 35 21
= 34 36
imp 37 6
all 38
imp 39 6
imp 40 6
imp 33 41
imp 42 6
s 34
+ 44 2
v n7
= 45 46
imp 47 6
all 48
imp 49 6
s 10
+ 51 2
* 44 0
s 53
= 52 54
imp 55 6
all 56
imp 57 6
* 2 54
+ 59 10
= 4 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 58 65
imp 66 6
v n9
= 11 68
imp 69 6
all 70
imp 71 6
= 11 0
imp 73 6
all 74
imp 75 6
imp 76 23
imp 72 77
all 78
s 51
+ 80 2
s 44
* 82 0
s 83
= 81 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 51
= 4 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 79 97
imp 79 6
= 52 84
imp 100 6
all 101
imp 102 6
+ 89 10
= 4 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 103 109
imp 110 6
imp 99 111
imp 112 6
imp 98 113
imp 114 6
imp 67 115
imp 50 116
all 117
all 118
s 4
+ 120 2
s 12
* 122 10
s 123
= 121 124
imp 125 6
all 126
imp 127 6
* 2 124
+ 129 4
= 34 130
imp 131 6
all 132
imp 133 6
imp 134 6
imp 128 135
imp 136 6
imp 137 6
imp 119 138
imp 139 6
imp 140 6
imp 43 141
imp 142 6
imp 143 6
all 144
imp 145 6
imp 146 6
all 147
imp 148 6
v n8
= 45 150
imp 151 6
all 152
imp 153 6
imp 154 116
all 155
all 156
v n6
s 158
* 159 10
s 160
= 3 161
imp 162 6
all 163
imp 164 6
* 2 161
+ 166 0
= 34 167
imp 168 6
all 169
imp 170 6
imp 171 6
imp 165 172
imp 173 6
imp 174 6
imp 157 175
imp 176 6
imp 177 6
imp 43 178
imp 179 6
imp 180 6
all 181
imp 182 6
imp 183 6
all 184
imp 185 6
= 45 10
imp 187 6
all 188
imp 189 6
imp 186 190
imp 149 191
imp 26 192
imp 9 193
all 194
all 195
all 196
all 197
imp 16 77
all 199
= 3 124
imp 201 6
all 202
imp 203 6
+ 129 0
= 34 205
imp 206 6
all 207
imp 208 6
imp 209 6
imp 204 210
imp 211 6
imp 212 6
imp 119 213
imp 214 6
imp 215 6
imp 43 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
= 45 158
imp 225 6
all 226
imp 227 6
imp 228 116
all 229
all 230
* 120 10
s 232
= 3 233
imp 234 6
all 235
imp 236 6
* 2 233
+ 238 0
= 34 239
imp 240 6
all 241
imp 242 6
imp 243 6
imp 237 244
imp 245 6
imp 246 6
imp 231 247
imp 248 6
imp 249 6
imp 43 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
= 34 10
imp 258 259
imp 224 260
imp 200 261
imp 26 262
all 263
all 264
all 265
all 266
= 27 12
imp 268 6
all 269
imp 270 6
s 22
+ 272 2
= 273 29
imp 274 6
all 275
imp 276 6
+ 35 22
= 34 278
imp 279 6
all 280
imp 281 6
imp 282 6
imp 277 283
imp 284 6
v n12
* 10 286
s 287
+ 288 2
= 289 84
imp 290 6
all 291
imp 292 6
+ 89 287
= 4 294
imp 295 6
all 296
imp 297 6
imp 298 6
imp 293 299
imp 300 6
imp 67 301
imp 228 302
all 303
all 304
imp 305 247
imp 306 6
imp 307 6
imp 285 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
v n10
* 317 10
+ 34 318
* 317 2
+ 22 320
= 319 321
imp 322 6
all 323
imp 324 6
imp 325 6
all 326
imp 327 6
imp 328 6
imp 316 329
imp 330 6
imp 331 6
all 332
imp 333 6
* 158 2
= 335 10
imp 336 6
all 337
imp 338 6
imp 334 339
imp 339 334
imp 341 6
imp 340 342
imp 343 6
all 344
imp 345 6
imp 271 346
imp 347 6
= 121 12
imp 349 6
all 350
imp 351 6
= 3 12
imp 353 6
all 354
imp 355 6
* 10 317
s 357
+ 358 2
= 359 84
imp 360 6
all 361
imp 362 6
+ 89 357
= 4 364
imp 365 6
all 366
imp 367 6
imp 368 6
imp 363 369
imp 370 6
imp 67 371
imp 154 372
all 373
all 374
= 121 161
imp 376 6
all 377
imp 378 6
+ 166 4
= 34 380
imp 381 6
all 382
imp 383 6
imp 384 6
imp 379 385
imp 386 6
imp 387 6
imp 375 388
imp 389 6
imp 390 6
imp 285 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 6
all 397
imp 398 6
imp 50 372
all 400
all 401
imp 402 213
imp 403 6
imp 404 6
imp 285 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
* 150 10
+ 0 414
* 150 2
+ 34 416
= 415 417
imp 418 6
all 419
imp 420 6
imp 421 6
all 422
imp 423 6
= 0 34
imp 424 425
imp 413 426
imp 399 427
imp 356 428
imp 352 429
imp 348 430
all 431
all 432
all 433
all 434
all 435
all 436
all 437
= 45 0
imp 439 6
all 440
imp 441 6
* 44 4
s 443
= 52 444
imp 445 6
all 446
imp 447 6
* 2 444
+ 449 10
= 12 450
imp 451 6
all 452
imp 453 6
imp 454 6
imp 448 455
imp 456 6
= 52 0
imp 458 6
all 459
imp 460 6
imp 457 461
imp 442 462
all 463
all 464
= 45 4
imp 466 6
all 467
imp 468 6
* 1 12
s 470
= 52 471
imp 472 6
all 473
imp 474 6
* 2 471
+ 476 10
= 158 477
imp 478 6
all 479
imp 480 6
imp 481 6
imp 475 482
imp 483 6
* 44 12
s 485
= 52 486
imp 487 6
all 488
imp 489 6
* 2 486
+ 491 10
= 158 492
imp 493 6
all 494
imp 495 6
imp 496 6
imp 490 497
imp 498 6
imp 499 259
imp 484 500
imp 469 501
imp 9 502
all 503
all 504
all 505
= 52 34
imp 507 6
all 508
imp 509 6
* 51 4
s 511
= 45 512
imp 513 6
all 514
imp 515 6
* 2 512
+ 517 34
= 12 518
imp 519 6
all 520
imp 521 6
imp 522 6
imp 516 523
imp 524 6
imp 525 6
imp 461 526
imp 527 6
imp 528 6
all 529
imp 530 6
imp 510 531
all 532
imp 506 533
imp 465 534
all 535
all 536
all 537
= 27 4
imp 539 6
all 540
imp 541 6
imp 157 388
imp 543 6
imp 544 6
imp 43 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 27 34
imp 554 6
all 555
imp 556 6
* 10 68
s 558
+ 559 2
= 560 84
imp 561 6
all 562
imp 563 6
+ 89 558
= 4 565
imp 566 6
all 567
imp 568 6
imp 569 6
imp 564 570
imp 571 6
imp 67 572
imp 228 573
all 574
all 575
imp 576 247
imp 577 6
imp 578 6
imp 285 579
imp 580 6
imp 581 6
all 582
imp 583 6
imp 584 6
all 585
imp 586 6
* 46 10
+ 34 588
* 46 2
+ 22 590
= 589 591
imp 592 6
all 593
imp 594 6
imp 595 6
all 596
imp 597 6
imp 598 6
imp 587 599
imp 600 6
imp 601 6
all 602
imp 603 6
* 0 2
= 605 10
imp 606 6
all 607
imp 608 6
imp 604 609
imp 609 604
imp 611 6
imp 610 612
imp 613 6
all 614
imp 615 6
imp 557 616
imp 617 6
= 52 4
imp 619 6
all 620
imp 621 6
= 11 34
imp 623 6
all 624
imp 625 6
imp 626 23
imp 16 627
all 628
+ 4 590
= 589 630
imp 631 6
all 632
imp 633 6
imp 634 6
all 635
imp 636 6
imp 637 6
imp 587 638
imp 639 6
imp 640 6
imp 469 641
imp 642 6
imp 643 6
all 644
imp 645 6
imp 646 6
all 647
imp 648 6
imp 629 649
imp 622 650
imp 618 651
imp 553 652
imp 542 653
all 654
all 655
all 656
all 657
imp 538 658
imp 438 659
imp 267 660
imp 198 661"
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
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 127 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 188 123
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 127
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 136 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 127
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 183 127
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 142 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 212
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 127 17
* 363 59
* 163 70
= 364 365
all 366
all 367
all 368
all 369
= 231 142
imp 371 89
all 372
imp 373 89
= 8 142
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 127
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 183 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 127
imp 428 89
all 429
imp 430 89
imp 219 431
imp 244 432
all 433
= 7 127
imp 435 89
all 436
imp 437 89
* 6 142
s 439
* 440 1
* 298 142
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 184 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 127
imp 505 89
all 506
imp 507 89
= 59 142
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 184 379
imp 523 89
all 524
imp 525 89
v n6
* 183 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 127 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 215 394
all 573
all 574
s 142
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 127
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 219
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 184 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 142
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 142
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 119
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 119
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 143 5
imp 647 89
all 648
imp 649 89
* 183 142
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 127 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 127
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 184 527
imp 695 89
all 696
imp 697 89
* 183 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
* 183 705
s 732
= 7 733
imp 734 89
all 735
imp 736 89
v n9
* 1 733
+ 739 5
= 738 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 737 745
imp 746 89
imp 747 543
imp 526 748
all 749
all 750
= 184 127
imp 752 89
all 753
imp 754 89
= 379 658
imp 756 89
all 757
imp 758 89
imp 759 89
imp 656 760
imp 761 89
imp 762 543
imp 755 763
imp 751 764
all 765
all 766
all 767
all 768
all 769
all 770
all 771
s 51
+ 773 1
* 51 5
s 775
= 774 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 51
= 17 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
= 184 705
imp 790 89
all 791
imp 792 89
v n11
* 5 794
s 795
+ 796 1
s 183
* 798 127
s 799
= 797 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 795
= 142 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
imp 340 813
imp 793 814
all 815
all 816
s 527
* 818 5
s 819
= 577 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 142
= 17 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
imp 833 89
imp 817 834
imp 835 89
imp 836 89
imp 789 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
= 534 0
= 1 5
imp 846 847
= 231 705
imp 849 89
all 850
imp 851 89
= 7 705
imp 853 89
all 854
imp 855 89
* 705 1
+ 857 5
= 858 17
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
imp 852 865
imp 866 89
imp 848 867
imp 868 89
= 59 738
imp 870 89
all 871
imp 872 89
= 1 51
imp 283 874
imp 873 875
all 876
= 231 776
imp 878 89
all 879
imp 880 89
+ 781 0
= 17 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
v n13
= 59 890
imp 891 89
all 892
imp 893 89
imp 431 874
imp 894 895
all 896
s 6
+ 898 1
= 899 800
imp 900 89
all 901
imp 902 89
+ 805 6
= 142 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 897 911
imp 897 89
= 7 800
imp 914 89
all 915
imp 916 89
+ 805 5
= 142 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 917 923
imp 924 89
imp 913 925
imp 926 89
imp 912 927
imp 928 89
imp 340 929
imp 526 930
all 931
all 932
+ 578 1
* 298 5
s 935
= 934 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 379
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 933 950
imp 951 89
imp 952 89
imp 889 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
= 680 527
imp 962 89
all 963
imp 964 89
imp 965 89
imp 961 966
imp 967 89
imp 968 89
imp 877 969
imp 970 89
imp 971 89
imp 869 972
imp 973 89
imp 974 89
imp 845 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 394 986
all 987
* 5 890
s 989
+ 990 1
= 991 800
imp 992 89
all 993
imp 994 89
+ 805 989
= 142 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 340 1003
imp 793 1004
all 1005
all 1006
imp 1007 834
imp 1008 89
imp 1009 89
imp 789 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
= 738 0
imp 1019 847
v n10
= 231 1021
imp 1022 89
all 1023
imp 1024 89
= 7 1021
imp 1026 89
all 1027
imp 1028 89
* 1021 1
+ 1030 5
= 1031 17
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1025 1038
imp 1039 89
imp 1020 1040
imp 1041 89
= 59 794
imp 1043 89
all 1044
imp 1045 89
imp 1046 875
all 1047
v n15
= 59 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 895
all 1054
imp 1055 911
imp 1055 89
imp 1057 925
imp 1058 89
imp 1056 1059
imp 1060 89
imp 340 1061
imp 526 1062
all 1063
all 1064
imp 1065 950
imp 1066 89
imp 1067 89
imp 889 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 680 705
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1076 1081
imp 1082 89
imp 1083 89
imp 1048 1084
imp 1085 89
imp 1086 89
imp 1042 1087
imp 1088 89
imp 1089 89
imp 1018 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 340 1098
imp 526 1099
all 1100
all 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 988 1108
all 1109
all 1110
all 1111
all 1112
= 184 0
imp 1114 89
all 1115
imp 1116 89
* 5 379
s 1118
+ 1119 1
= 1120 800
imp 1121 89
all 1122
imp 1123 89
+ 805 1118
= 142 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 340 1132
imp 1117 1133
all 1134
all 1135
imp 789 89
imp 1136 1137
imp 1138 89
imp 1139 89
imp 789 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
all 1148
* 5 534
s 1150
+ 1151 1
= 1152 800
imp 1153 89
all 1154
imp 1155 89
+ 805 1150
= 142 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
imp 340 1164
imp 698 1165
all 1166
all 1167
imp 694 89
imp 1168 1169
imp 1170 89
imp 1171 89
imp 789 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 184 818
imp 1181 89
all 1182
imp 1183 89
imp 1184 1165
all 1185
all 1186
* 127 379
s 1188
+ 1189 1
s 576
* 1191 5
s 1192
= 1190 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 1188
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1187 1207
imp 1208 89
imp 1209 89
imp 789 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1180 1218
all 1219
all 1220
all 1221
imp 1180 89
all 1223
imp 1224 89
all 1225
all 1226
+ 69 1
= 1228 127
imp 1229 89
imp 438 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 244 1238
all 1239
all 1240
= 17 0
= 1 127
imp 1242 1243
+ 253 5
= 1245 142
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 438 1250
imp 1251 89
imp 508 1252
imp 1253 89
imp 1244 1254
imp 1255 89
imp 1232 1256
all 1257
all 1258
all 1259
all 1260
= 5 0
= 1 17
imp 1262 1263
+ 70 5
= 1265 127
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 394 1270
imp 1271 89
imp 240 1272
imp 1273 89
imp 1264 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
all 1279
all 1280
imp 431 875
all 1282
imp 283 895
all 1284
imp 1283 1285
all 1286
all 1287
= 8 0
imp 1289 89
all 1290
imp 1291 89
imp 1292 206
all 1293
= 253 18
imp 1295 89
all 1296
imp 1297 89
= 253 5
imp 1299 89
all 1300
imp 1301 89
imp 1298 1302
imp 257 1303
all 1304
all 1305
all 1306
imp 1298 257
imp 1302 1308
all 1309
all 1310
all 1311
+ 17 163
+ 0 253
= 1313 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
= 70 5
imp 1322 89
all 1323
imp 1324 89
imp 1321 1325
all 1326
all 1327
* 379 5
+ 142 1329
* 379 1
+ 127 1331
= 1330 1332
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
+ 127 1329
+ 17 1331
= 1340 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 1330 1341
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1348 1355
imp 1339 1356
all 1357
all 1358
all 1359
all 1360
* 142 5
+ 127 1362
* 142 1
+ 17 1364
= 1363 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
+ 17 1362
+ 127 1364
= 1373 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1372 1381
all 1382
all 1383
all 1384
= 1364 127
imp 1386 89
all 1387
imp 1388 89
imp 1372 1348
imp 1389 1390
all 1391
all 1392
all 1393
all 1394
imp 1325 1321
all 1396
all 1397
imp 512 874
imp 431 1399
all 1400
imp 283 1399
all 1402
imp 1401 1403
imp 1372 1404
all 1405
all 1406
all 1407
imp 1242 1262
= 7 142
imp 1410 89
all 1411
imp 1412 89
+ 363 1
= 1414 142
imp 1415 89
imp 1413 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 508 1421
imp 1422 89
imp 1409 1423
imp 1424 89
imp 1232 1425
all 1426
all 1427
all 1428
all 1429
imp 1262 206
imp 240 1235
imp 1432 89
imp 1431 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
all 1438
all 1439
= 680 379
imp 1441 89
all 1442
imp 1443 89
* 142 127
+ 1445 17
= 1446 379
imp 1447 89
imp 1444 1448
imp 1449 89
= 7 379
imp 1451 89
all 1452
imp 1453 89
+ 1362 1
= 1455 379
imp 1456 89
imp 1454 1457
imp 1458 89
= 127 5
= 17 1
imp 1461 89
imp 1460 1462
imp 1463 89
imp 1459 1464
imp 1450 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
imp 1256 1232
imp 1425 1473
imp 508 1474
all 1475
all 1476
all 1477
all 1478
imp 1256 1229
imp 1425 1480
all 1481
all 1482
all 1483
all 1484
+ 142 253
= 1313 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1276 1493
all 1494
all 1495
all 1496
* 5 527
s 1498
+ 1499 1
= 1500 800
imp 1501 89
all 1502
imp 1503 89
+ 805 1498
= 142 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 340 1512
imp 1117 1513
all 1514
all 1515
= 680 776
imp 1517 89
all 1518
imp 1519 89
+ 781 127
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 1516 1529
imp 1530 89
imp 1531 89
imp 789 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 874
all 1541
all 1542
= 680 1193
imp 1544 89
all 1545
imp 1546 89
+ 1198 127
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 1187 1556
imp 1557 89
imp 1558 89
imp 789 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
= 184 534
imp 1568 89
all 1569
imp 1570 89
* 5 705
s 1572
+ 1573 1
= 1574 800
imp 1575 89
all 1576
imp 1577 89
+ 805 1572
= 142 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 340 1586
imp 1571 1587
all 1588
all 1589
* 578 5
s 1591
= 680 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 127
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1590 1606
imp 1607 89
imp 1608 89
imp 789 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
* 1 127
= 5 1618
imp 1619 89
imp 1617 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1567 1625
all 1626
all 1627
all 1628
= 577 1592
imp 1630 89
all 1631
imp 1632 89
+ 1597 142
= 17 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 1641 89
imp 1590 1642
imp 1643 89
imp 1644 89
imp 789 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1617 119
imp 1653 1654
all 1655
all 1656
all 1657
all 1658
* 5 738
s 1660
+ 1661 1
= 1662 800
imp 1663 89
all 1664
imp 1665 89
+ 805 1660
= 142 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1666 1672
imp 1673 89
imp 340 1674
imp 698 1675
all 1676
all 1677
imp 1678 1169
imp 1679 89
imp 1680 89
imp 789 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
+ 705 527
= 184 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 1675
all 1695
all 1696
* 379 127
s 1698
+ 1699 1
+ 527 142
s 1701
* 1702 5
s 1703
= 1700 1704
imp 1705 89
all 1706
imp 1707 89
* 1 1704
+ 1709 1698
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1708 1715
imp 1716 89
imp 1717 89
imp 1697 1718
imp 1719 89
imp 1720 89
imp 789 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1689 1729
all 1730
all 1731
imp 1180 1732
all 1733
all 1734
all 1735
imp 207 123
imp 1325 1737
all 1738
all 1739
= 48 5
imp 1741 89
all 1742
imp 1743 89
imp 1744 206
all 1745
imp 283 119
imp 1325 1747
all 1748
all 1749
= 59 51
imp 1751 89
all 1752
imp 1753 89
imp 1754 874
all 1755
* 127 142
+ 1757 69
+ 51 70
= 1758 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 1283
all 1767
all 1768
all 1769
imp 793 1675
all 1771
all 1772
= 680 820
imp 1774 89
all 1775
imp 1776 89
+ 825 127
= 17 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1777 1783
imp 1784 89
imp 1785 89
imp 1773 1786
imp 1787 89
imp 1788 89
imp 789 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
* 534 5
+ 17 1798
* 534 1
+ 51 1800
= 1799 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1797 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 698 1587
all 1815
all 1816
imp 1817 1169
imp 1818 89
imp 1819 89
imp 789 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
= 59 527
imp 1829 89
all 1830
imp 1831 89
imp 1832 875
all 1833
imp 1828 1834
imp 390 1835
imp 1814 1836
all 1837
all 1838
all 1839
all 1840
all 1841
imp 1832 895
all 1843
imp 1844 911
imp 1844 89
imp 1846 925
imp 1847 89
imp 1845 1848
imp 1849 89
imp 340 1850
imp 1117 1851
all 1852
all 1853
imp 889 89
imp 1854 1855
imp 1856 89
imp 1857 89
imp 889 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
all 1866
= 59 705
imp 1868 89
all 1869
imp 1870 89
imp 1871 895
all 1872
imp 1873 911
imp 1873 89
imp 1875 925
imp 1876 89
imp 1874 1877
imp 1878 89
imp 340 1879
imp 698 1880
all 1881
all 1882
imp 1883 1169
imp 1884 89
imp 1885 89
imp 889 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 512 895
all 1895
imp 1896 89
imp 1184 1880
all 1898
all 1899
imp 1900 1556
imp 1901 89
imp 1902 89
imp 889 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1897 1911
imp 1894 1912
all 1913
all 1914
all 1915
s 298
+ 1917 1
= 1918 1193
imp 1919 89
all 1920
imp 1921 89
+ 1198 298
= 17 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 1930 89
imp 1900 1931
imp 1932 89
imp 1933 89
imp 889 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1896 1942
imp 1894 1943
all 1944
all 1945
all 1946
imp 1894 89
all 1948
imp 1949 89
all 1950
all 1951
= 680 142
imp 1953 89
all 1954
imp 1955 89
imp 383 1399
all 1957
imp 873 895
all 1959
imp 1960 911
imp 1960 89
imp 1962 925
imp 1963 89
imp 1961 1964
imp 1965 89
imp 340 1966
imp 1571 1967
all 1968
all 1969
imp 1970 1642
imp 1971 89
imp 1972 89
imp 889 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 793 1967
all 1982
all 1983
imp 1984 1786
imp 1985 89
imp 1986 89
imp 889 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 201
imp 1981 1996
imp 1958 1997
imp 1956 1998
all 1999
all 2000
all 2001
all 2002
imp 383 895
all 2004
imp 1970 1606
imp 2006 89
imp 2007 89
imp 889 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 698 1967
all 2017
all 2018
imp 2019 1169
imp 2020 89
imp 2021 89
imp 889 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 37
imp 2016 2031
imp 2005 2032
imp 1958 2033
all 2034
all 2035
all 2036
all 2037
= 231 379
imp 2039 89
all 2040
imp 2041 89
v n12
* 5 2043
s 2044
+ 2045 1
= 2046 800
imp 2047 89
all 2048
imp 2049 89
+ 805 2044
= 142 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 340 2058
imp 698 2059
all 2060
all 2061
imp 2062 1169
imp 2063 89
imp 2064 89
imp 789 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
* 1021 5
+ 17 2074
+ 51 1030
= 2075 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2073 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
* 527 1
= 2090 5
imp 2091 89
all 2092
imp 2093 89
imp 2089 2094
imp 2094 2089
imp 2096 89
imp 2095 2097
imp 2098 89
all 2099
imp 2100 89
imp 2042 2101
imp 2102 89
= 577 379
imp 2104 89
all 2105
imp 2106 89
* 5 1021
s 2108
+ 2109 1
= 2110 800
imp 2111 89
all 2112
imp 2113 89
+ 805 2108
= 142 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 340 2122
imp 793 2123
all 2124
all 2125
imp 2126 834
imp 2127 89
imp 2128 89
imp 789 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 1571 2123
all 2138
all 2139
imp 2140 1606
imp 2141 89
imp 2142 89
imp 789 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
* 705 5
+ 127 2152
+ 17 857
= 2153 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 127 17
imp 2161 2162
imp 2151 2163
imp 2137 2164
imp 1444 2165
imp 2107 2166
imp 2103 2167
all 2168
all 2169
all 2170
all 2171
all 2172
all 2173
all 2174
imp 762 438
imp 755 2176
all 2177
all 2178
= 184 142
imp 2180 89
all 2181
imp 2182 89
= 7 399
imp 2184 89
all 2185
imp 2186 89
* 1 399
+ 2188 5
= 527 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
= 7 396
imp 2197 89
all 2198
imp 2199 89
* 1 396
+ 2201 5
= 527 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 37
imp 2196 2210
imp 2183 2211
imp 1956 2212
all 2213
all 2214
all 2215
= 184 440
imp 2217 89
all 2218
imp 2219 89
* 1 440
+ 2221 17
= 379 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
imp 2229 89
imp 438 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 394 2235
all 2236
imp 2216 2237
imp 2179 2238
all 2239
all 2240
all 2241
imp 2242 1999
imp 2175 2243
imp 2038 2244
imp 2003 2245
all 2246
all 2247
all 2248
all 2249
imp 2242 2239
imp 2175 2251
imp 2038 2252
imp 2003 2253
all 2254
all 2255
all 2256
imp 2242 2168
imp 2175 2258
imp 2038 2259
imp 2003 2260
all 2261
all 2262
all 2263
all 2264
all 2265
all 2266
all 2267
imp 2242 2034
imp 2175 2269
imp 2038 2270
imp 2003 2271
all 2272
all 2273
all 2274
all 2275
imp 1984 834
imp 2277 89
imp 2278 89
imp 889 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 1689 1809
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 1302
imp 1302 2292
imp 2294 89
imp 2293 2295
imp 2296 89
all 2297
imp 2298 89
imp 240 2299
imp 2300 89
imp 383 875
all 2302
+ 142 1800
= 1799 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 1689 2312
imp 2313 89
imp 2314 89
imp 2183 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2303 2323
imp 1413 2324
imp 2301 2325
imp 2287 2326
imp 374 2327
imp 2242 2328
imp 2175 2329
imp 2038 2330
imp 2003 2331
all 2332
all 2333
all 2334
all 2335
= 184 738
imp 2337 89
all 2338
imp 2339 89
= 59 1021
imp 2341 89
all 2342
imp 2343 89
imp 2344 895
all 2345
imp 2346 911
imp 2346 89
imp 2348 925
imp 2349 89
imp 2347 2350
imp 2351 89
imp 340 2352
imp 2340 2353
all 2354
all 2355
s 534
* 2357 5
s 2358
= 934 2359
imp 2360 89
all 2361
imp 2362 89
* 1 2359
+ 2364 379
= 17 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2363 2370
imp 2371 89
imp 2372 89
imp 2356 2373
imp 2374 89
imp 2375 89
imp 889 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 698 2123
all 2385
all 2386
imp 2387 1169
imp 2388 89
imp 2389 89
imp 789 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
+ 17 2152
+ 51 857
= 2399 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2398 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 1364 5
imp 2414 89
all 2415
imp 2416 89
imp 2413 2417
imp 2417 2413
imp 2419 89
imp 2418 2420
imp 2421 89
all 2422
imp 2423 89
imp 508 2424
imp 2425 89
+ 142 857
= 2399 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2398 2435
imp 2436 89
imp 2437 89
imp 526 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 1834 2446
imp 1454 2447
imp 2426 2448
imp 2384 2449
imp 2042 2450
imp 2242 2451
imp 2175 2452
imp 2038 2453
imp 2003 2454
= 231 527
imp 2456 89
all 2457
imp 2458 89
= 184 1021
imp 2460 89
all 2461
imp 2462 89
imp 1046 895
all 2464
imp 2465 911
imp 2465 89
imp 2467 925
imp 2468 89
imp 2466 2469
imp 2470 89
imp 340 2471
imp 2463 2472
all 2473
all 2474
s 705
* 2476 5
s 2477
= 577 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 142
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 89
imp 2475 2492
imp 2493 89
imp 2494 89
imp 889 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 698 814
all 2504
all 2505
imp 2506 1169
imp 2507 89
imp 2508 89
imp 789 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
* 738 5
+ 17 2518
* 738 1
+ 51 2520
= 2519 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2517 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 1302
imp 1302 2534
imp 2536 89
imp 2535 2537
imp 2538 89
all 2539
imp 2540 89
imp 240 2541
imp 2542 89
= 7 527
imp 2544 89
all 2545
imp 2546 89
= 59 534
imp 2548 89
all 2549
imp 2550 89
imp 2551 875
all 2552
+ 142 2520
= 2519 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2517 2562
imp 2563 89
imp 2564 89
imp 2183 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2553 2573
imp 2547 2574
imp 2543 2575
imp 2503 2576
imp 2459 2577
imp 2242 2578
imp 2175 2579
imp 2038 2580
imp 2003 2581
all 2582
= 231 534
imp 2584 89
all 2585
imp 2586 89
= 184 794
imp 2588 89
all 2589
imp 2590 89
= 59 2043
imp 2592 89
all 2593
imp 2594 89
imp 2595 895
all 2596
imp 2597 911
imp 2597 89
imp 2599 925
imp 2600 89
imp 2598 2601
imp 2602 89
imp 340 2603
imp 2591 2604
all 2605
all 2606
s 738
* 2608 5
s 2609
= 577 2610
imp 2611 89
all 2612
imp 2613 89
* 1 2610
+ 2615 142
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
imp 2623 89
imp 2607 2624
imp 2625 89
imp 2626 89
imp 889 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 1689 2084
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 1302
imp 1302 2640
imp 2642 89
imp 2641 2643
imp 2644 89
all 2645
imp 2646 89
imp 240 2647
imp 2648 89
= 7 534
imp 2650 89
all 2651
imp 2652 89
imp 1871 875
all 2654
+ 142 1030
= 2075 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 1689 2664
imp 2665 89
imp 2666 89
imp 2183 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2655 2675
imp 2653 2676
imp 2649 2677
imp 2635 2678
imp 2587 2679
imp 2242 2680
imp 2175 2681
imp 2038 2682
imp 2003 2683
all 2684
all 2685
hyp
spec 2335 127 2687
spec 2686 17 2688
spec 2583 5 2689
spec 2455 1 2690
mp 2003 2691 2687
mp 2038 2692 2687
mp 2175 2693 2687
mp 2242 2694 2687
gen 2695
gen 2696
gen 2697
gen 2698
intro 2699
intro 2700
intro 2701
intro 2702
intro 2703
imp 698 1099
all 2705
all 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 438 986
all 2713
imp 793 2059
all 2715
all 2716
imp 2717 834
imp 2718 89
imp 2719 89
imp 789 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 705 0
imp 2729 847
= 231 738
imp 2731 89
all 2732
imp 2733 89
= 7 738
imp 2735 89
all 2736
imp 2737 89
+ 2520 5
= 2739 17
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2738 2744
imp 2745 89
imp 2734 2746
imp 2747 89
imp 2730 2748
imp 2749 89
imp 2344 875
all 2751
v n14
= 59 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 895
all 2758
imp 2759 911
imp 2759 89
imp 2761 925
imp 2762 89
imp 2760 2763
imp 2764 89
imp 340 2765
imp 526 2766
all 2767
all 2768
imp 2769 950
imp 2770 89
imp 2771 89
imp 889 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
= 680 534
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2780 2785
imp 2786 89
imp 2787 89
imp 2752 2788
imp 2789 89
imp 2790 89
imp 2750 2791
imp 2792 89
imp 2793 89
imp 2728 2794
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
imp 394 2805
all 2806
* 5 2753
s 2808
+ 2809 1
= 2810 800
imp 2811 89
all 2812
imp 2813 89
+ 805 2808
= 142 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
imp 340 2822
imp 793 2823
all 2824
all 2825
imp 2826 834
imp 2827 89
imp 2828 89
imp 789 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
= 1021 0
imp 2838 847
= 231 794
imp 2840 89
all 2841
imp 2842 89
= 7 794
imp 2844 89
all 2845
imp 2846 89
* 794 1
+ 2848 5
= 2849 17
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
imp 2843 2856
imp 2857 89
imp 2839 2858
imp 2859 89
imp 2595 875
all 2861
v n16
= 59 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 895
all 2868
imp 2869 911
imp 2869 89
imp 2871 925
imp 2872 89
imp 2870 2873
imp 2874 89
imp 340 2875
imp 526 2876
all 2877
all 2878
imp 2879 950
imp 2880 89
imp 2881 89
imp 889 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
= 680 738
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2890 2895
imp 2896 89
imp 2897 89
imp 2862 2898
imp 2899 89
imp 2900 89
imp 2860 2901
imp 2902 89
imp 2903 89
imp 2837 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 340 2912
imp 526 2913
all 2914
all 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2807 2922
imp 1076 966
imp 2924 89
imp 2925 89
imp 1048 2926
imp 2927 89
imp 2928 89
imp 1042 2929
imp 2930 89
imp 2931 89
imp 1018 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 394 2943
all 2944
* 5 1049
s 2946
+ 2947 1
= 2948 800
imp 2949 89
all 2950
imp 2951 89
+ 805 2946
= 142 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 340 2960
imp 793 2961
all 2962
all 2963
imp 2964 834
imp 2965 89
imp 2966 89
imp 789 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
= 794 0
imp 2976 847
= 231 2043
imp 2978 89
all 2979
imp 2980 89
= 7 2043
imp 2982 89
all 2983
imp 2984 89
* 2043 1
+ 2986 5
= 2987 17
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
imp 2981 2994
imp 2995 89
imp 2977 2996
imp 2997 89
imp 894 875
all 2999
v n17
= 59 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 895
all 3006
imp 3007 911
imp 3007 89
imp 3009 925
imp 3010 89
imp 3008 3011
imp 3012 89
imp 340 3013
imp 526 3014
all 3015
all 3016
imp 3017 950
imp 3018 89
imp 3019 89
imp 889 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 1081
imp 3029 89
imp 3030 89
imp 3000 3031
imp 3032 89
imp 3033 89
imp 2998 3034
imp 3035 89
imp 3036 89
imp 2975 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 340 3045
imp 526 3046
all 3047
all 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 2945 3055
all 3056
imp 2890 966
imp 3058 89
imp 3059 89
imp 2862 3060
imp 3061 89
imp 3062 89
imp 2860 3063
imp 3064 89
imp 3065 89
imp 845 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 394 3077
all 3078
= 2043 0
imp 3080 847
= 231 890
imp 3082 89
all 3083
imp 3084 89
= 7 890
imp 3086 89
all 3087
imp 3088 89
* 890 1
+ 3090 5
= 3091 17
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
imp 3085 3098
imp 3099 89
imp 3081 3100
imp 3101 89
imp 2757 875
all 3103
v n18
= 59 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 895
all 3110
imp 3111 911
imp 3111 89
imp 3113 925
imp 3114 89
imp 3112 3115
imp 3116 89
imp 340 3117
imp 526 3118
all 3119
all 3120
imp 3121 950
imp 3122 89
imp 3123 89
imp 889 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 1081
imp 3133 89
imp 3134 89
imp 3104 3135
imp 3136 89
imp 3137 89
imp 3102 3138
imp 3139 89
imp 3140 89
imp 1018 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 340 3149
imp 526 3150
all 3151
all 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3079 3159
all 3160
all 3161
spec 1112 127 2687
spec 3162 17 3163
spec 3057 5 3164
spec 2923 5 3165
imp 1689 89
all 3167
imp 2398 89
all 3169
imp 3170 89
spec 1226 127 2687
spec 3171 1 3172
imp 2340 2059
all 3174
all 3175
= 577 2359
imp 3177 89
all 3178
imp 3179 89
+ 2364 142
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
imp 3188 89
imp 3176 3189
imp 3190 89
imp 3191 89
imp 789 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 2794
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
= 527 0
imp 3212 847
+ 1800 5
= 3214 17
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 2653 3219
imp 3220 89
imp 2587 3221
imp 3222 89
imp 3213 3223
imp 3224 89
imp 3225 89
all 3226
spec 1280 1 2687
spec 1279 379 3228
imp 2463 1004
all 3230
all 3231
imp 3232 2492
imp 3233 89
imp 3234 89
imp 789 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 1090
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 698 930
all 3255
all 3256
imp 3257 1169
imp 3258 89
imp 3259 89
imp 889 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 698 2766
all 3271
all 3272
imp 3273 1169
imp 3274 89
imp 3275 89
imp 889 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
spec 1951 527 2687
spec 3287 1 3288
imp 2591 2823
all 3290
all 3291
imp 3292 2624
imp 3293 89
imp 3294 89
imp 789 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 2904
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
spec 3312 1 2687
+ 818 1
= 3316 2359
imp 3317 89
all 3318
imp 3319 89
+ 2364 527
= 17 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 3328 89
imp 3176 3329
imp 3330 89
imp 3331 89
imp 789 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 2729 1243
= 2739 142
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 2738 3346
imp 3347 89
imp 2734 3348
imp 3349 89
imp 3341 3350
imp 3351 89
= 577 936
imp 3353 89
all 3354
imp 3355 89
+ 941 142
= 17 3357
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 3356 3362
imp 3363 89
imp 3364 89
imp 2769 3365
imp 3366 89
imp 3367 89
imp 889 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 1571 89
imp 3376 3377
imp 3378 89
imp 3379 89
imp 2752 3380
imp 3381 89
imp 3382 89
imp 3352 3383
imp 3384 89
imp 3385 89
imp 3340 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
spec 3249 17 2687
= 934 820
imp 3393 89
all 3394
imp 3395 89
+ 825 379
= 17 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3396 3402
imp 3403 89
imp 3404 89
imp 817 3405
imp 3406 89
imp 3407 89
imp 789 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
= 5 17
imp 846 3417
+ 857 17
= 3419 127
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 793 3424
imp 3425 89
imp 852 3426
imp 3427 89
imp 3418 3428
imp 3429 89
imp 2547 89
imp 3268 3431
imp 3432 89
imp 3433 89
imp 1960 3434
imp 3435 89
imp 3436 89
imp 3430 3437
imp 3438 89
imp 3439 89
imp 3416 3440
imp 3441 89
spec 3389 5 2687
mp 3416 2687 2687
mp 3430 2687 2687
mp 1960 2687 2687
mp 3268 2687 2687
= 184 2043
imp 3448 89
all 3449
imp 3450 89
imp 3451 930
all 3452
all 3453
+ 2476 1
s 1021
* 3456 5
s 3457
= 3455 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 705
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 3471 89
imp 3454 3472
imp 3473 89
imp 3474 89
imp 889 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 2344 1399
all 3484
imp 1571 2766
all 3486
all 3487
imp 3488 1642
imp 3489 89
imp 3490 89
imp 889 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
= 184 890
imp 3500 89
all 3501
imp 3502 89
imp 3503 2766
all 3504
all 3505
s 794
* 3507 5
s 3508
= 680 3509
imp 3510 89
all 3511
imp 3512 89
* 1 3509
+ 3514 127
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3513 3520
imp 3521 89
imp 3522 89
imp 3506 3523
imp 3524 89
imp 3525 89
imp 889 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 201
imp 3499 3535
imp 3485 3536
imp 2894 3537
imp 2242 3538
imp 2175 3539
imp 2038 3540
imp 2003 3541
= 577 1021
imp 3543 89
all 3544
imp 3545 89
imp 383 874
imp 1046 3547
all 3548
imp 793 1062
all 3550
all 3551
imp 3552 834
imp 3553 89
imp 3554 89
imp 889 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 184 2753
imp 3564 89
all 3565
imp 3566 89
imp 3567 1062
all 3568
all 3569
s 2043
* 3571 5
s 3572
= 680 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 127
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3570 3587
imp 3588 89
imp 3589 89
imp 889 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 201
imp 3563 3599
imp 3549 3600
imp 3546 3601
imp 2242 3602
imp 2175 3603
imp 2038 3604
imp 2003 3605
all 3606
= 680 794
imp 3608 89
all 3609
imp 3610 89
imp 2595 1399
all 3612
imp 1571 2876
all 3614
all 3615
imp 3616 1642
imp 3617 89
imp 3618 89
imp 889 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
= 184 1049
imp 3628 89
all 3629
imp 3630 89
imp 3631 2876
all 3632
all 3633
s 890
* 3635 5
s 3636
= 680 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 127
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
imp 3650 89
imp 3634 3651
imp 3652 89
imp 3653 89
imp 889 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 201
imp 3627 3663
imp 3613 3664
imp 3611 3665
imp 2242 3666
imp 2175 3667
imp 2038 3668
imp 2003 3669
all 3670
all 3671
spec 2249 534 2687
spec 3672 5 3673
spec 3607 1 3674
spec 3542 379 3675
mp 2003 3676 2687
mp 2038 3677 2687
mp 2175 3678 2687
mp 2242 3679 2687
mp 3427 2687 2687
intro 3681
intro 3682
mp 3429 2687 3683
intro 3684
dne 3685
mp 852 3686 2687
mp 793 2687 2687
intro 3688
intro 3689
mp 3425 3687 3690
intro 3691
dne 3692
mp 793 3680 3693
mp 1960 3694 2687
mp 3268 3695 2687
mp 3483 3696 2687
mp 2547 3447 3697
intro 3698
mp 3433 3446 3699
intro 3700
mp 3436 3445 3701
intro 3702
mp 3439 3444 3703
intro 3704
mp 3442 3443 3705
intro 3706
mp 3391 3392 3707
intro 3708
mp 3251 3315 3709
intro 3710
mp 3314 2687 3711
intro 3712
gen 3713
mp 3270 3289 3714
intro 3715
dne 3716
intro 3717
imp 1871 874
imp 283 3719
all 3720
spec 1287 1 2687
spec 1286 527 3722
imp 431 3719
all 3724
+ 142 2518
+ 17 2520
= 3726 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 873 874
imp 512 3735
all 3736
imp 283 3735
all 3738
imp 3737 3739
imp 3734 3740
+ 127 2074
+ 17 1030
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 2344 874
imp 431 3751
all 3752
imp 283 3751
all 3754
imp 3753 3755
imp 3750 3756
all 3757
spec 1407 527 2687
spec 3758 5 3759
spec 3741 1 3760
+ 127 857
= 2399 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
+ 127 2518
= 3770 3727
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
+ 127 2520
= 2519 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3777 3785
+ 127 1030
= 2075 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3750 3794
all 3795
spec 1384 527 2687
spec 3796 1 3797
spec 3786 5 3798
imp 846 1263
= 858 127
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 856 3805
imp 3806 89
imp 852 3807
imp 3808 89
imp 3800 3809
imp 3810 89
imp 3811 2561
imp 1262 1243
= 1265 142
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
imp 394 3818
imp 3819 89
imp 240 3820
imp 3821 89
imp 3813 3822
imp 3823 89
+ 379 253
= 1313 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3824 3832
all 3833
spec 1496 5 2687
spec 3834 527 3835
spec 3812 1 3836
mp 3225 3837 2687
mp 3769 3799 3838
mp 2161 3761 3839
imp 877 3739
spec 1287 527 2687
spec 3841 5 3842
imp 2140 1642
imp 3844 89
imp 3845 89
imp 789 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
= 128 379
imp 3855 89
all 3856
imp 3857 89
imp 2463 814
all 3859
all 3860
= 680 2478
imp 3862 89
all 3863
imp 3864 89
+ 2483 127
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3865 3871
imp 3872 89
imp 3873 89
imp 3861 3874
imp 3875 89
imp 3876 89
imp 789 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 2529
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 2591 2059
all 3891
all 3892
= 680 2610
imp 3894 89
all 3895
imp 3896 89
+ 2615 127
= 17 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
imp 3897 3903
imp 3904 89
imp 3905 89
imp 3893 3906
imp 3907 89
imp 3908 89
imp 789 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 2084
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
= 143 527
imp 3923 89
all 3924
imp 3925 89
imp 817 1786
imp 3927 89
imp 3928 89
imp 789 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 877
imp 3926 3938
imp 3922 3939
imp 3451 1004
all 3941
all 3942
= 680 3458
imp 3944 89
all 3945
imp 3946 89
+ 3463 127
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3947 3953
imp 3954 89
imp 3955 89
imp 3943 3956
imp 3957 89
imp 3958 89
imp 789 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
* 794 5
+ 17 3968
+ 51 2848
= 3969 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3967 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
= 25 534
imp 3984 89
all 3985
imp 3986 89
imp 2073 2752
imp 3987 3988
imp 3983 3989
all 3990
imp 2826 1786
imp 3992 89
imp 3993 89
imp 789 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
* 2043 5
+ 17 4003
+ 51 2986
= 4004 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
imp 4002 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 698 1004
all 4019
all 4020
imp 4021 1169
imp 4022 89
imp 4023 89
imp 789 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 1048
imp 390 4033
imp 4018 4034
all 4035
all 4036
* 890 5
+ 17 4038
+ 51 3090
= 4039 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 1797 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 1828 2862
imp 390 4054
imp 4053 4055
all 4056
all 4057
all 4058
spec 1841 527 2687
spec 4059 379 4060
spec 4037 142 4061
spec 3991 17 4062
spec 3940 5 4063
= 1331 379
imp 4065 89
all 4066
imp 4067 89
imp 3890 4068
imp 4068 3890
imp 4070 89
imp 4069 4071
mp 2100 2687 2687
intro 4073
intro 4074
mp 2102 2687 4075
intro 4076
dne 4077
spec 2099 142 4078
mp 4070 2687 2687
intro 4080
intro 4081
mp 4072 4079 4082
intro 4083
dne 4084
spec 92 142 2687
mp 4068 4085 4086
mp 3890 4064 4087
= 128 298
imp 4089 89
all 4090
imp 4091 89
= 143 576
imp 4093 89
all 4094
imp 4095 89
= 577 5
imp 4097 89
all 4098
imp 4099 89
imp 4100 650
imp 4096 4101
+ 379 1
= 4103 17
imp 4104 89
all 4105
imp 4106 89
= 4103 5
imp 4108 89
all 4109
imp 4110 89
imp 123 4111
imp 4107 4112
all 4113
spec 140 17 2687
spec 4114 183 4115
spec 4102 142 4116
spec 117 17 2687
mp 4092 4117 4118
mp 1444 4119 2687
mp 3858 4088 4120
mp 3854 4121 2687
mp 1873 3843 4122
mp 3725 3840 4123
mp 3721 3723 4124
mp 2655 3718 4125
mp 3254 2687 4126
intro 4127
gen 4128
mp 3227 3229 4129
intro 4130
dne 4131
mp 3211 2687 4132
intro 4133
gen 4134
mp 3168 3173 4135
intro 4136
dne 4137
intro 4138
gen 4139
mp 2714 3166 4140
+ 379 857
= 2399 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 2398 4150
imp 4151 89
imp 4152 89
imp 526 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
+ 527 2520
= 2519 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 2517 4170
imp 4171 89
imp 4172 89
imp 698 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 793 2604
all 4182
all 4183
imp 4184 1786
imp 4185 89
imp 4186 89
imp 889 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 3270 89
spec 1951 379 2687
spec 4198 17 4199
+ 534 1030
= 2075 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 2073 4209
imp 4210 89
imp 4211 89
imp 1571 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
* 6 127
s 4221
= 184 4222
imp 4223 89
all 4224
imp 4225 89
* 1 4222
+ 4227 17
= 142 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4226 4233
imp 4234 89
imp 4235 89
imp 2547 4236
imp 4237 89
imp 4238 89
all 4239
imp 2653 2230
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 2547 4245
imp 793 2211
imp 1080 4247
all 4248
all 4249
all 4250
imp 762 2653
imp 1571 4252
all 4253
all 4254
imp 2209 438
imp 755 4256
all 4257
all 4258
* 298 527
s 4260
= 7 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 5
= 534 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
imp 543 37
imp 4274 4275
imp 2183 4276
imp 1956 4277
all 4278
all 4279
all 4280
* 6 379
s 4282
= 184 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 17
= 527 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
imp 4296 89
imp 438 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 394 4302
all 4303
imp 4281 4304
imp 4259 4305
imp 2242 4306
imp 2175 4307
imp 2038 4308
imp 2003 4309
= 534 658
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 656 4315
imp 4316 89
imp 4317 438
imp 755 4318
all 4319
all 4320
= 705 2189
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 2187 4326
imp 4327 89
= 705 2202
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 2200 4333
imp 4334 89
imp 4335 37
imp 4328 4336
imp 2183 4337
imp 1956 4338
all 4339
all 4340
all 4341
= 534 2222
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 2220 4347
imp 4348 89
imp 4349 89
imp 438 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 394 4355
all 4356
imp 4342 4357
imp 4321 4358
imp 2242 4359
imp 2175 4360
imp 2038 4361
imp 2003 4362
all 4363
spec 2256 17 2687
spec 4364 5 4365
spec 4310 142 4366
mp 2003 4367 2687
mp 2038 4368 2687
mp 2175 4369 2687
mp 2242 4370 2687
imp 2340 2961
all 4372
all 4373
imp 4374 3189
imp 4375 89
imp 4376 89
imp 789 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
= 680 1021
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 3028 4390
imp 4391 89
imp 4392 89
imp 3000 4393
imp 4394 89
imp 4395 89
imp 2998 4396
imp 4397 89
imp 4398 89
imp 4385 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 2196 4407
imp 1080 4408
* 5 2863
s 4410
+ 4411 1
= 4412 800
imp 4413 89
all 4414
imp 4415 89
+ 805 4410
= 142 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
imp 340 4424
imp 793 4425
all 4426
all 4427
imp 4428 834
imp 4429 89
imp 4430 89
imp 789 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 3611 89
imp 3132 4440
imp 4441 89
imp 4442 89
imp 3104 4443
imp 4444 89
imp 4445 89
imp 3102 4446
imp 4447 89
imp 4448 89
imp 4439 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 543 4457
imp 2340 4458
all 4459
spec 4460 5 2687
spec 4409 1 4461
mp 1571 4462 2687
mp 762 4463 2687
intro 2687
mp 2894 2687 2687
intro 4466
intro 4467
mp 2896 2687 4468
intro 4469
dne 4470
mp 2894 4465 4471
intro 4472
mp 2890 2687 2687
intro 4474
intro 4475
mp 2896 2687 4476
intro 4477
dne 4478
mp 2890 4473 4479
intro 4480
mp 2897 2687 2687
intro 4482
intro 4483
mp 2899 2687 4484
intro 4485
dne 4486
mp 2897 4481 4487
intro 4488
mp 2862 2687 2687
intro 4490
intro 4491
mp 2899 2687 4492
intro 4493
dne 4494
mp 2862 4489 4495
intro 4496
mp 2900 2687 2687
intro 4498
intro 4499
mp 2902 2687 4500
intro 4501
dne 4502
mp 2900 4497 4503
intro 4504
mp 2860 2687 2687
intro 4506
intro 4507
mp 2902 2687 4508
intro 4509
dne 4510
mp 2860 4505 4511
intro 4512
mp 2903 2687 2687
intro 4514
intro 4515
mp 2905 2687 4516
intro 4517
dne 4518
mp 2903 4513 4519
intro 4520
mp 2837 2687 2687
intro 4522
intro 4523
mp 2905 2687 4524
intro 4525
dne 4526
mp 2837 4521 4527
intro 4528
mp 2906 4529 2687
mp 2894 2687 4530
intro 4531
gen 4532
mp 2908 2687 4533
intro 4534
dne 4535
mp 793 2687 4536
intro 4537
gen 4538
mp 2911 4464 4539
intro 4540
dne 4541
intro 4542
intro 4543
gen 4544
gen 4545
mp 4255 4371 4546
= 577 738
imp 4548 89
all 4549
imp 4550 89
* 576 527
s 4552
= 7 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 5
= 534 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 2463 4425
all 4567
all 4568
imp 4569 2492
imp 4570 89
imp 4571 89
imp 789 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 4449
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4566 4588
imp 4551 4589
* 5 3001
s 4591
+ 4592 1
= 4593 800
imp 4594 89
all 4595
imp 4596 89
+ 805 4591
= 142 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 340 4605
imp 793 4606
all 4607
all 4608
imp 4609 834
imp 4610 89
imp 4611 89
imp 789 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
= 890 0
imp 4621 847
= 231 2753
imp 4623 89
all 4624
imp 4625 89
= 7 2753
imp 4627 89
all 4628
imp 4629 89
* 2753 1
+ 4631 5
= 4632 17
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4630 4637
imp 4638 89
imp 4626 4639
imp 4640 89
imp 4622 4641
imp 4642 89
imp 1053 875
all 4644
v n19
= 59 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 895
all 4651
imp 4652 911
imp 4652 89
imp 4654 925
imp 4655 89
imp 4653 4656
imp 4657 89
imp 340 4658
imp 526 4659
all 4660
all 4661
imp 4662 950
imp 4663 89
imp 4664 89
imp 889 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
= 680 2043
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4673 4678
imp 4679 89
imp 4680 89
imp 4645 4681
imp 4682 89
imp 4683 89
imp 4643 4684
imp 4685 89
imp 4686 89
imp 4620 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 714 4695
imp 2463 4696
all 4697
spec 4698 17 2687
spec 4590 1 4699
mp 1080 4700 2687
mp 2196 4701 2687
= 142 127
imp 2463 4606
all 4704
all 4705
imp 4706 2492
imp 4707 89
imp 4708 89
imp 789 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
+ 2357 1
= 4718 936
imp 4719 89
all 4720
imp 4721 89
+ 941 534
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
imp 4730 89
imp 4662 4731
imp 4732 89
imp 4733 89
imp 889 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
= 934 2043
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4742 4747
imp 4748 89
imp 4749 89
imp 4645 4750
imp 4751 89
imp 4752 89
imp 4643 4753
imp 4754 89
imp 4755 89
imp 4717 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
* 576 534
s 4764
= 680 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 127
= 705 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
= 934 794
imp 4779 89
all 4780
imp 4781 89
* 578 705
s 4783
= 7 4784
imp 4785 89
all 4786
imp 4787 89
* 1 4784
+ 4789 5
= 738 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4788 4795
imp 4796 89
* 5 3105
s 4798
+ 4799 1
= 4800 800
imp 4801 89
all 4802
imp 4803 89
+ 805 4798
= 142 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 340 4812
imp 2591 4813
all 4814
all 4815
imp 4816 2624
imp 4817 89
imp 4818 89
imp 789 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
= 2753 0
imp 4828 847
= 231 1049
imp 4830 89
all 4831
imp 4832 89
= 7 1049
imp 4834 89
all 4835
imp 4836 89
* 1049 1
+ 4838 5
= 4839 17
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4837 4844
imp 4845 89
imp 4833 4846
imp 4847 89
imp 4829 4848
imp 4849 89
imp 2867 875
all 4851
v n20
= 59 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 895
all 4858
imp 4859 911
imp 4859 89
imp 4861 925
imp 4862 89
imp 4860 4863
imp 4864 89
imp 340 4865
imp 526 4866
all 4867
all 4868
imp 4869 950
imp 4870 89
imp 4871 89
imp 889 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
= 680 890
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4880 4885
imp 4886 89
imp 4887 89
imp 4852 4888
imp 4889 89
imp 4890 89
imp 4850 4891
imp 4892 89
imp 4893 89
imp 4827 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4797 4902
imp 4782 4903
* 183 738
s 4905
= 7 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 5
= 1021 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
* 5 4646
s 4920
+ 4921 1
= 4922 800
imp 4923 89
all 4924
imp 4925 89
+ 805 4920
= 142 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4926 4932
imp 4933 89
imp 340 4934
imp 793 4935
all 4936
all 4937
imp 4938 834
imp 4939 89
imp 4940 89
imp 789 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
= 1049 0
imp 4950 847
= 231 2863
imp 4952 89
all 4953
imp 4954 89
= 7 2863
imp 4956 89
all 4957
imp 4958 89
* 2863 1
+ 4960 5
= 4961 17
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
imp 4955 4968
imp 4969 89
imp 4951 4970
imp 4971 89
imp 3005 875
all 4973
v n21
= 59 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 895
all 4980
imp 4981 911
imp 4981 89
imp 4983 925
imp 4984 89
imp 4982 4985
imp 4986 89
imp 340 4987
imp 526 4988
all 4989
all 4990
imp 4991 950
imp 4992 89
imp 4993 89
imp 889 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
= 680 2753
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5002 5007
imp 5008 89
imp 5009 89
imp 4974 5010
imp 5011 89
imp 5012 89
imp 4972 5013
imp 5014 89
imp 5015 89
imp 4949 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 4919 5024
imp 3451 5025
all 5026
spec 5027 127 2687
spec 4904 17 5028
mp 3546 5029 2687
mp 4778 5030 2687
= 379 142
= 527 379
* 1049 5
+ 379 5034
+ 127 4838
= 5035 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 2591 4606
all 5044
all 5045
= 3316 2610
imp 5047 89
all 5048
imp 5049 89
+ 2615 527
= 17 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5050 5056
imp 5057 89
imp 5058 89
imp 5046 5059
imp 5060 89
imp 5061 89
imp 789 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
= 3316 2043
imp 5071 89
all 5072
imp 5073 89
= 4718 2043
imp 5075 89
all 5076
imp 5077 89
imp 698 4935
all 5079
all 5080
imp 5081 1169
imp 5082 89
imp 5083 89
imp 789 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
* 3001 5
+ 17 5093
* 3001 1
+ 51 5095
= 5094 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5092 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
= 3090 5
imp 5110 89
all 5111
imp 5112 89
imp 5109 5113
imp 5113 5109
imp 5115 89
imp 5114 5116
imp 5117 89
all 5118
imp 5119 89
imp 2981 5120
imp 5121 89
* 5 4853
s 5123
+ 5124 1
= 5125 800
imp 5126 89
all 5127
imp 5128 89
+ 805 5123
= 142 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5129 5135
imp 5136 89
imp 340 5137
imp 698 5138
all 5139
all 5140
imp 5141 1169
imp 5142 89
imp 5143 89
imp 789 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
* 3105 5
+ 17 5153
* 3105 1
+ 51 5155
= 5154 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5152 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 4631 5
imp 5170 89
all 5171
imp 5172 89
imp 5169 5173
imp 5173 5169
imp 5175 89
imp 5174 5176
imp 5177 89
all 5178
imp 5179 89
imp 3085 5180
imp 5181 89
= 3455 890
imp 5183 89
all 5184
imp 5185 89
= 4718 890
imp 5187 89
all 5188
imp 5189 89
imp 3451 4813
all 5191
all 5192
= 4718 3458
imp 5194 89
all 5195
imp 5196 89
+ 3463 534
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5197 5203
imp 5204 89
imp 5205 89
imp 5193 5206
imp 5207 89
imp 5208 89
imp 789 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 4816 3906
imp 5218 89
imp 5219 89
imp 789 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
* 2863 5
+ 527 5229
+ 17 4960
= 5230 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
= 534 527
imp 5238 5239
imp 5228 5240
imp 5217 5241
imp 5190 5242
imp 5186 5243
imp 5182 5244
imp 2242 5245
imp 2175 5246
imp 2038 5247
imp 2003 5248
* 5 4975
s 5250
+ 5251 1
= 5252 800
imp 5253 89
all 5254
imp 5255 89
+ 805 5250
= 142 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5256 5262
imp 5263 89
imp 340 5264
imp 698 5265
all 5266
all 5267
imp 5268 1169
imp 5269 89
imp 5270 89
imp 789 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
* 4646 5
+ 17 5280
* 4646 1
+ 51 5282
= 5281 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5279 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
= 4838 5
imp 5297 89
all 5298
imp 5299 89
imp 5296 5300
imp 5300 5296
imp 5302 89
imp 5301 5303
imp 5304 89
all 5305
imp 5306 89
imp 4626 5307
imp 5308 89
+ 2608 1
= 5310 2753
imp 5311 89
all 5312
imp 5313 89
= 3455 2753
imp 5315 89
all 5316
imp 5317 89
imp 3503 4935
all 5319
all 5320
= 577 3509
imp 5322 89
all 5323
imp 5324 89
+ 3514 142
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5325 5331
imp 5332 89
imp 5333 89
imp 5321 5334
imp 5335 89
imp 5336 89
imp 789 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 3451 4935
all 5346
all 5347
imp 5348 3956
imp 5349 89
imp 5350 89
imp 789 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
+ 127 5093
+ 17 5095
= 5360 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
= 705 534
imp 5368 5369
imp 5359 5370
imp 5345 5371
imp 5318 5372
imp 5314 5373
imp 5309 5374
imp 2242 5375
imp 2175 5376
imp 2038 5377
imp 2003 5378
all 5379
v n22
* 5 5381
s 5382
+ 5383 1
= 5384 800
imp 5385 89
all 5386
imp 5387 89
+ 805 5382
= 142 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5388 5394
imp 5395 89
imp 340 5396
imp 698 5397
all 5398
all 5399
imp 5400 1169
imp 5401 89
imp 5402 89
imp 789 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
* 4853 5
+ 17 5412
* 4853 1
+ 51 5414
= 5413 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5411 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
= 4960 5
imp 5429 89
all 5430
imp 5431 89
imp 5428 5432
imp 5432 5428
imp 5434 89
imp 5433 5435
imp 5436 89
all 5437
imp 5438 89
imp 4833 5439
imp 5440 89
+ 3456 1
= 5442 1049
imp 5443 89
all 5444
imp 5445 89
= 680 1049
imp 5447 89
all 5448
imp 5449 89
imp 3567 5138
all 5451
all 5452
= 577 3573
imp 5454 89
all 5455
imp 5456 89
+ 3578 142
= 17 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5457 5463
imp 5464 89
imp 5465 89
imp 5453 5466
imp 5467 89
imp 5468 89
imp 789 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 1571 5138
all 5478
all 5479
imp 5480 1606
imp 5481 89
imp 5482 89
imp 789 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
+ 127 5153
+ 17 5155
= 5492 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
= 738 17
imp 5500 5501
imp 5491 5502
imp 5477 5503
imp 5450 5504
imp 5446 5505
imp 5441 5506
imp 2242 5507
imp 2175 5508
imp 2038 5509
imp 2003 5510
all 5511
all 5512
v n23
* 5 5514
s 5515
+ 5516 1
= 5517 800
imp 5518 89
all 5519
imp 5520 89
+ 805 5515
= 142 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
imp 340 5529
imp 698 5530
all 5531
all 5532
imp 5533 1169
imp 5534 89
imp 5535 89
imp 789 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
* 4975 5
+ 17 5545
* 4975 1
+ 51 5547
= 5546 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5544 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
= 5095 5
imp 5562 89
all 5563
imp 5564 89
imp 5561 5565
imp 5565 5561
imp 5567 89
imp 5566 5568
imp 5569 89
all 5570
imp 5571 89
imp 4955 5572
imp 5573 89
= 577 2863
imp 5575 89
all 5576
imp 5577 89
= 680 2863
imp 5579 89
all 5580
imp 5581 89
imp 793 5265
all 5583
all 5584
imp 5585 834
imp 5586 89
imp 5587 89
imp 789 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 1571 5265
all 5597
all 5598
imp 5599 1606
imp 5600 89
imp 5601 89
imp 789 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
+ 127 5280
+ 17 5282
= 5611 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 2162
imp 5610 5620
imp 5596 5621
imp 5582 5622
imp 5578 5623
imp 5574 5624
imp 2242 5625
imp 2175 5626
imp 2038 5627
imp 2003 5628
all 5629
all 5630
all 5631
v n24
* 5 5633
s 5634
+ 5635 1
= 5636 800
imp 5637 89
all 5638
imp 5639 89
+ 805 5634
= 142 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 340 5648
imp 698 5649
all 5650
all 5651
imp 5652 1169
imp 5653 89
imp 5654 89
imp 789 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
* 5381 5
+ 17 5664
* 5381 1
+ 51 5666
= 5665 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5663 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 2094
imp 2094 5680
imp 5682 89
imp 5681 5683
imp 5684 89
all 5685
imp 5686 89
imp 2042 5687
imp 5688 89
imp 793 5397
all 5690
all 5691
imp 5692 834
imp 5693 89
imp 5694 89
imp 789 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 1571 5397
all 5704
all 5705
imp 5706 1606
imp 5707 89
imp 5708 89
imp 789 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
+ 127 5412
+ 17 5414
= 5718 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 2162
imp 5717 5727
imp 5703 5728
imp 1444 5729
imp 2107 5730
imp 5689 5731
imp 2242 5732
imp 2175 5733
imp 2038 5734
imp 2003 5735
all 5736
all 5737
all 5738
all 5739
* 5514 5
+ 17 5741
* 5514 1
+ 51 5743
= 5742 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 2073 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 2094
imp 2094 5757
imp 5759 89
imp 5758 5760
imp 5761 89
all 5762
imp 5763 89
imp 2042 5764
imp 5765 89
+ 127 5545
+ 17 5547
= 5767 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 2162
imp 2151 5776
imp 2137 5777
imp 1444 5778
imp 2107 5779
imp 5766 5780
imp 2242 5781
imp 2175 5782
imp 2038 5783
imp 2003 5784
all 5785
all 5786
all 5787
all 5788
all 5789
spec 2267 890 2687
spec 5790 2043 5791
spec 5740 794 5792
spec 5632 527 5793
spec 5513 379 5794
spec 5380 127 5795
spec 5249 5 5796
mp 2003 5797 2687
mp 2038 5798 2687
mp 2175 5799 2687
mp 2242 5800 2687
mp 5122 5801 2687
mp 5078 5802 2687
mp 5074 5803 2687
mp 5070 5804 2687
mp 4717 5805 2687
+ 142 5034
= 5807 5036
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
+ 142 4838
= 5035 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
+ 379 4960
= 5230 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
+ 379 5229
= 5831 5231
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 5238
imp 5830 5839
+ 534 5093
+ 127 5095
= 5841 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
= 5841 5361
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5368 5856
imp 5849 5857
all 5858
+ 142 5153
+ 127 5155
= 5860 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
= 5860 5493
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5500 5875
imp 5868 5876
all 5877
all 5878
spec 1360 890 2687
spec 5879 127 5880
spec 5859 17 5881
spec 5840 5 5882
+ 379 4838
= 5807 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
+ 17 5229
= 5892 5823
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5838 5899
= 5094 5842
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5368 5907
all 5908
spec 1384 890 2687
spec 5909 17 5910
spec 5900 127 5911
= 17 127
imp 4621 5913
+ 4631 127
= 5915 142
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5006 5920
imp 5921 89
imp 4626 5922
imp 5923 89
imp 5914 5924
imp 5925 89
= 1 142
imp 4828 5927
= 4839 379
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 4837 5933
imp 5934 89
imp 4833 5935
imp 5936 89
imp 5928 5937
imp 5938 89
+ 527 4960
= 5892 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5939 5947
= 1 379
imp 1262 5949
= 1265 527
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 394 5955
imp 5956 89
imp 240 5957
imp 5958 89
imp 5950 5959
imp 5960 89
+ 534 253
= 1313 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5961 5969
all 5970
spec 1496 127 2687
spec 5971 890 5972
spec 5948 17 5973
mp 5926 5974 2687
mp 5891 5912 5975
mp 5822 5883 5976
+ 142 4960
= 5892 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 1571 4659
all 5986
all 5987
= 4718 1592
imp 5989 89
all 5990
imp 5991 89
+ 1597 534
= 17 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5992 5998
imp 5999 89
imp 6000 89
imp 5988 6001
imp 6002 89
imp 6003 89
imp 889 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 1053 1399
all 6013
imp 2867 3547
all 6015
imp 793 4866
all 6017
all 6018
imp 6019 1786
imp 6020 89
imp 6021 89
imp 889 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 698 4866
all 6031
all 6032
imp 6033 1169
imp 6034 89
imp 6035 89
imp 889 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 1460
imp 6030 6045
imp 2869 6046
imp 6016 6047
imp 2242 6048
imp 2175 6049
imp 2038 6050
imp 2003 6051
imp 1832 874
imp 3005 6053
all 6054
imp 2340 4988
all 6056
all 6057
= 680 2359
imp 6059 89
all 6060
imp 6061 89
+ 2364 127
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6070 89
imp 6058 6071
imp 6072 89
imp 6073 89
imp 889 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 698 4988
all 6083
all 6084
imp 6085 1169
imp 6086 89
imp 6087 89
imp 889 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
= 142 5
imp 6096 6097
imp 6082 6098
imp 3007 6099
imp 6055 6100
imp 2242 6101
imp 2175 6102
imp 2038 6103
imp 2003 6104
all 6105
imp 3109 1399
all 6107
= 59 5381
imp 6109 89
all 6110
imp 6111 89
imp 6112 895
all 6113
imp 6114 911
imp 6114 89
imp 6116 925
imp 6117 89
imp 6115 6118
imp 6119 89
imp 340 6120
imp 1571 6121
all 6122
all 6123
imp 6124 1606
imp 6125 89
imp 6126 89
imp 889 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 698 6121
all 6136
all 6137
imp 6138 1169
imp 6139 89
imp 6140 89
imp 889 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 37
imp 6135 6150
imp 3111 6151
imp 6108 6152
imp 2242 6153
imp 2175 6154
imp 2038 6155
imp 2003 6156
all 6157
all 6158
spec 2275 890 2687
spec 6159 17 6160
spec 6106 1 6161
spec 6052 142 6162
mp 2003 6163 2687
mp 2038 6164 2687
mp 2175 6165 2687
mp 2242 6166 2687
mp 6014 6167 2687
mp 4645 6168 2687
mp 6012 6169 2687
mp 4742 6170 2687
refl 17
law 6172
subst 1243 17 1 6171 6173
imp 4828 1263
= 4839 127
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 4837 6180
imp 6181 89
imp 4833 6182
imp 6183 89
imp 6175 6184
imp 6185 89
imp 6186 5985
spec 3834 890 3835
spec 6187 1 6188
mp 4643 6189 2687
subst 5985 1 17 6174 6190
mp 5814 5977 6191
mp 5043 5806 6192
intro 6193
mp 4746 2687 2687
intro 6195
intro 6196
mp 4748 2687 6197
intro 6198
dne 6199
mp 4746 6194 6200
intro 6201
mp 4742 2687 2687
intro 6203
intro 6204
mp 4748 2687 6205
intro 6206
dne 6207
mp 4742 6202 6208
intro 6209
mp 4749 2687 2687
intro 6211
intro 6212
mp 4751 2687 6213
intro 6214
dne 6215
mp 4749 6210 6216
intro 6217
mp 4645 2687 2687
intro 6219
intro 6220
mp 4751 2687 6221
intro 6222
dne 6223
mp 4645 6218 6224
intro 6225
mp 4752 2687 2687
intro 6227
intro 6228
mp 4754 2687 6229
intro 6230
dne 6231
mp 4752 6226 6232
intro 6233
mp 4643 2687 2687
intro 6235
intro 6236
mp 4754 2687 6237
intro 6238
dne 6239
mp 4643 6234 6240
intro 6241
mp 4755 2687 2687
intro 6243
intro 6244
mp 4757 2687 6245
intro 6246
dne 6247
mp 4755 6242 6248
intro 6249
mp 4717 2687 2687
intro 6251
intro 6252
mp 4757 2687 6253
intro 6254
dne 6255
mp 4717 6250 6256
intro 6257
mp 4758 6258 2687
mp 5033 2687 6259
intro 6260
gen 6261
mp 4760 2687 6262
intro 6263
dne 6264
mp 5032 2687 6265
intro 6266
gen 6267
mp 4763 5031 6268
intro 6269
dne 6270
intro 6271
mp 4389 2687 2687
intro 6273
intro 6274
mp 4391 2687 6275
intro 6276
dne 6277
mp 4389 6272 6278
intro 6279
mp 3028 2687 2687
intro 6281
intro 6282
mp 4391 2687 6283
intro 6284
dne 6285
mp 3028 6280 6286
intro 6287
mp 4392 2687 2687
intro 6289
intro 6290
mp 4394 2687 6291
intro 6292
dne 6293
mp 4392 6288 6294
intro 6295
mp 3000 2687 2687
intro 6297
intro 6298
mp 4394 2687 6299
intro 6300
dne 6301
mp 3000 6296 6302
intro 6303
mp 4395 2687 2687
intro 6305
intro 6306
mp 4397 2687 6307
intro 6308
dne 6309
mp 4395 6304 6310
intro 6311
mp 2998 2687 2687
intro 6313
intro 6314
mp 4397 2687 6315
intro 6316
dne 6317
mp 2998 6312 6318
intro 6319
mp 4398 2687 2687
intro 6321
intro 6322
mp 4400 2687 6323
intro 6324
dne 6325
mp 4398 6320 6326
intro 6327
mp 4385 2687 2687
intro 6329
intro 6330
mp 4400 2687 6331
intro 6332
dne 6333
mp 4385 6328 6334
intro 6335
mp 4401 6336 2687
mp 4703 2687 6337
intro 6338
gen 6339
mp 4403 2687 6340
intro 6341
dne 6342
mp 2162 2687 6343
intro 6344
gen 6345
mp 4406 4702 6346
intro 6347
dne 6348
intro 6349
intro 6350
intro 6351
intro 6352
gen 6353
gen 6354
gen 6355
mp 4251 4547 6356
spec 4246 1 6357
= 4718 2610
imp 6359 89
all 6360
imp 6361 89
+ 2615 534
= 17 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6362 6368
imp 6369 89
imp 6370 89
imp 2607 6371
imp 6372 89
imp 6373 89
imp 889 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 1871 3547
all 6383
= 577 534
imp 6385 89
all 6386
imp 6387 89
= 934 705
imp 6389 89
all 6390
imp 6391 89
imp 873 6053
all 6393
imp 2340 930
all 6395
all 6396
imp 6397 3189
imp 6398 89
imp 6399 89
imp 889 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 3454 3956
imp 6409 89
imp 6410 89
imp 889 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 201
imp 6408 6420
imp 6394 6421
imp 6392 6422
imp 2242 6423
imp 2175 6424
imp 2038 6425
imp 2003 6426
= 3316 738
imp 6428 89
all 6429
imp 6430 89
imp 2551 874
imp 2344 6432
all 6433
imp 2463 2766
all 6435
all 6436
imp 6437 2492
imp 6438 89
imp 6439 89
imp 889 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 3535
imp 6434 6449
imp 6431 6450
imp 2242 6451
imp 2175 6452
imp 2038 6453
imp 2003 6454
all 6455
imp 1046 1399
all 6457
imp 1571 1062
all 6459
all 6460
imp 6461 1642
imp 6462 89
imp 6463 89
imp 889 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 3599
imp 6458 6473
imp 4389 6474
imp 2242 6475
imp 2175 6476
imp 2038 6477
imp 2003 6478
all 6479
all 6480
spec 2249 527 2687
spec 6481 127 6482
spec 6456 1 6483
spec 6427 142 6484
mp 2003 6485 2687
mp 2038 6486 2687
mp 2175 6487 2687
mp 2242 6488 2687
mp 6388 6489 2687
mp 6384 6490 2687
mp 4195 6491 2687
mp 6382 6492 2687
mp 1454 6358 6493
+ 705 2848
= 3969 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 4032 6503
imp 6504 89
imp 6505 89
imp 793 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 1571 1004
all 6515
all 6516
imp 6517 1642
imp 6518 89
imp 6519 89
imp 789 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
= 3316 936
imp 6529 89
all 6530
imp 6531 89
+ 941 527
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 1065 6541
imp 6542 89
imp 6543 89
imp 889 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 577 705
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6552 6557
imp 6558 89
imp 6559 89
imp 1048 6560
imp 6561 89
imp 6562 89
imp 1042 6563
imp 6564 89
imp 6565 89
imp 6528 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 762 2912
imp 1571 6574
imp 2975 4399
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 2209 6583
imp 793 6584
all 6585
spec 6586 1 2687
spec 6575 5 6587
mp 2547 6588 2687
mp 4235 6589 2687
imp 698 2823
all 6591
all 6592
imp 6593 1169
imp 6594 89
imp 6595 89
imp 789 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
+ 738 2986
= 4004 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6604 6613
imp 6614 89
imp 6615 89
imp 2340 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 698 2961
all 6625
all 6626
imp 6627 1169
imp 6628 89
imp 6629 89
imp 789 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
+ 1021 3090
= 4039 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6638 6647
imp 6648 89
imp 6649 89
imp 2463 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 4002 6613
imp 6659 89
imp 6660 89
imp 4551 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
spec 6656 17 2687
+ 127 3968
= 6668 6495
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6528 6676
imp 6677 89
imp 6678 89
imp 1080 6679
imp 6680 89
spec 6664 5 2687
mp 1080 2687 2687
mp 6528 2687 2687
+ 142 4003
+ 17 2986
= 6685 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 2591 1062
all 6694
all 6695
imp 6696 5059
imp 6697 89
imp 6698 89
imp 889 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 1046 3719
all 6708
imp 2595 3735
all 6710
imp 698 2876
all 6712
all 6713
imp 6714 1169
imp 6715 89
imp 6716 89
imp 889 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 3451 2876
all 6726
all 6727
imp 6728 3956
imp 6729 89
imp 6730 89
imp 889 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
= 5 534
imp 6739 6740
imp 6725 6741
imp 6711 6742
imp 2597 6743
imp 2242 6744
imp 2175 6745
imp 2038 6746
imp 2003 6747
imp 894 1399
all 6749
imp 1571 3014
all 6751
all 6752
imp 6753 1606
imp 6754 89
imp 6755 89
imp 889 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 698 3014
all 6765
all 6766
imp 6767 1169
imp 6768 89
imp 6769 89
imp 889 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 37
imp 6764 6779
imp 897 6780
imp 6750 6781
imp 2242 6782
imp 2175 6783
imp 2038 6784
imp 2003 6785
all 6786
imp 2757 1399
all 6788
imp 1571 3118
all 6790
all 6791
imp 6792 1606
imp 6793 89
imp 6794 89
imp 889 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 698 3118
all 6804
all 6805
imp 6806 1169
imp 6807 89
imp 6808 89
imp 889 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 37
imp 6803 6818
imp 2759 6819
imp 6789 6820
imp 2242 6821
imp 2175 6822
imp 2038 6823
imp 2003 6824
all 6825
all 6826
spec 2275 738 2687
spec 6827 1 6828
spec 6787 527 6829
spec 6748 127 6830
mp 2003 6831 2687
mp 2038 6832 2687
mp 2175 6833 2687
mp 2242 6834 2687
mp 1048 6835 2687
mp 6709 6836 2687
mp 6552 6837 2687
mp 6707 6838 2687
+ 127 2848
= 3969 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
+ 127 4003
= 6848 6686
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
+ 127 2986
= 4004 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6855 6863
+ 127 4038
+ 17 3090
= 6865 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
+ 127 3090
= 4039 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6873 6881
all 6882
spec 1384 738 2687
spec 6883 1 6884
spec 6864 5 6885
imp 2838 1263
= 2849 127
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 2847 6892
imp 6893 89
imp 2843 6894
imp 6895 89
imp 6887 6896
imp 6897 89
+ 142 2986
= 4004 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6898 6906
spec 3834 738 3835
spec 6907 1 6908
mp 1042 6909 2687
mp 6847 6886 6910
subst 6693 1 527 6839 6911
mp 6675 6684 6912
intro 6913
mp 6678 6683 6914
intro 6915
mp 6681 6682 6916
intro 6917
mp 6666 6667 6918
intro 6919
intro 6920
mp 6556 2687 2687
intro 6922
intro 6923
mp 6558 2687 6924
intro 6925
dne 6926
mp 6556 6921 6927
intro 6928
mp 6552 2687 2687
intro 6930
intro 6931
mp 6558 2687 6932
intro 6933
dne 6934
mp 6552 6929 6935
intro 6936
mp 6559 2687 2687
intro 6938
intro 6939
mp 6561 2687 6940
intro 6941
dne 6942
mp 6559 6937 6943
intro 6944
mp 1048 2687 2687
intro 6946
intro 6947
mp 6561 2687 6948
intro 6949
dne 6950
mp 1048 6945 6951
intro 6952
mp 6562 2687 2687
intro 6954
intro 6955
mp 6564 2687 6956
intro 6957
dne 6958
mp 6562 6953 6959
intro 6960
mp 1042 2687 2687
intro 6962
intro 6963
mp 6564 2687 6964
intro 6965
dne 6966
mp 1042 6961 6967
intro 6968
mp 6565 2687 2687
intro 6970
intro 6971
mp 6567 2687 6972
intro 6973
dne 6974
mp 6565 6969 6975
intro 6976
intro 6684
intro 6978
mp 6567 2687 6979
intro 6980
dne 6981
mp 6528 6977 6982
intro 6983
mp 6568 6984 2687
mp 6658 2687 6985
intro 6986
gen 6987
mp 6570 2687 6988
intro 6989
dne 6990
mp 6624 2687 6991
intro 6992
gen 6993
mp 6573 6590 6994
intro 6995
dne 6996
intro 6997
mp 4235 2687 2687
intro 6999
intro 7000
mp 4237 2687 7001
intro 7002
dne 7003
mp 4235 6998 7004
intro 7005
mp 2547 2687 2687
intro 7007
intro 7008
mp 4237 2687 7009
intro 7010
dne 7011
mp 2547 7006 7012
intro 7013
mp 4238 7014 2687
mp 6514 2687 7015
intro 7016
gen 7017
mp 4240 6494 7018
intro 7019
dne 7020
mp 4220 2687 7021
intro 7022
gen 7023
mp 4197 4200 7024
intro 7025
dne 7026
mp 4181 2687 7027
intro 7028
gen 7029
mp 2709 2687 7030
intro 7031
dne 7032
mp 4161 2687 7033
intro 7034
gen 7035
mp 2712 4141 7036
intro 7037
dne 7038
intro 7039
intro 7040
intro 7041
intro 7042
intro 7043
intro 7044
intro 7045
intro 7046
intro 7047
gen 7048
gen 7049
gen 7050
gen 7051
mp 2336 2704 7052
intro 7053
imp 1832 3547
all 7055
imp 1832 1399
all 7057
imp 793 2353
all 7059
all 7060
imp 7061 1786
imp 7062 89
imp 7063 89
imp 889 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 1571 2353
all 7073
all 7074
imp 7075 1606
imp 7076 89
imp 7077 89
imp 889 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 2162
imp 7072 7087
imp 7058 7088
imp 7056 7089
imp 2551 6053
all 7091
imp 2551 895
all 7093
imp 2340 2472
all 7095
all 7096
imp 7097 6071
imp 7098 89
imp 7099 89
imp 889 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 698 2472
all 7109
all 7110
imp 7111 1169
imp 7112 89
imp 7113 89
imp 889 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 6097
imp 7108 7123
imp 7094 7124
imp 7092 7125
all 7126
imp 1871 1399
all 7128
imp 1571 2604
all 7130
all 7131
imp 7132 1606
imp 7133 89
imp 7134 89
imp 889 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 698 2604
all 7144
all 7145
imp 7146 1169
imp 7147 89
imp 7148 89
imp 889 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 37
imp 7143 7158
imp 1873 7159
imp 7129 7160
all 7161
all 7162
spec 2037 127 2687
spec 7163 17 7164
spec 7127 5 7165
spec 7090 1 7166
intro 7167
intro 7168
intro 7169
intro 7170
gen 7171
gen 7172
gen 7173
gen 7174
mp 2276 7054 7175
intro 7176
imp 4032 3978
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
= 1800 5
imp 7183 89
all 7184
imp 7185 89
imp 7182 7186
imp 7186 7182
imp 7188 89
imp 7187 7189
imp 7190 89
all 7191
imp 7192 89
imp 2459 7193
imp 7194 89
= 934 527
imp 7196 89
all 7197
imp 7198 89
= 577 527
imp 7200 89
all 7201
imp 7202 89
imp 2340 814
all 7204
all 7205
imp 7206 2373
imp 7207 89
imp 7208 89
imp 789 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 3734 4703
imp 3937 7218
imp 7217 7219
imp 7203 7220
imp 7199 7221
imp 7195 7222
imp 6604 4013
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
= 857 5
imp 7229 89
all 7230
imp 7231 89
imp 7228 7232
imp 7232 7228
imp 7234 89
imp 7233 7235
imp 7236 89
all 7237
imp 7238 89
imp 2587 7239
imp 7240 89
= 3316 534
imp 7242 89
all 7243
imp 7244 89
= 934 534
imp 7246 89
all 7247
imp 7248 89
imp 2463 2059
all 7250
all 7251
imp 7252 2492
imp 7253 89
imp 7254 89
imp 789 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 3176 6071
imp 7264 89
imp 7265 89
imp 789 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 3750 5032
imp 7274 7275
imp 7263 7276
imp 7249 7277
imp 7245 7278
imp 7241 7279
all 7280
imp 6638 4048
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
= 2520 5
imp 7287 89
all 7288
imp 7289 89
imp 7286 7290
imp 7290 7286
imp 7292 89
imp 7291 7293
imp 7294 89
all 7295
imp 7296 89
imp 852 7297
imp 7298 89
= 4718 705
imp 7300 89
all 7301
imp 7302 89
imp 2591 1004
all 7304
all 7305
imp 7306 2624
imp 7307 89
imp 7308 89
imp 789 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 6517 1606
imp 7318 89
imp 7319 89
imp 789 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
+ 17 2848
= 6668 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
= 527 17
imp 7336 7337
imp 7328 7338
imp 7317 7339
imp 1080 7340
imp 7303 7341
imp 7299 7342
all 7343
all 7344
imp 698 4425
all 7346
all 7347
imp 7348 1169
imp 7349 89
imp 7350 89
imp 789 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
* 2753 5
+ 17 7360
+ 51 4631
= 7361 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7359 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
= 1030 5
imp 7376 89
all 7377
imp 7378 89
imp 7375 7379
imp 7379 7375
imp 7381 89
imp 7380 7382
imp 7383 89
all 7384
imp 7385 89
imp 2734 7386
imp 7387 89
imp 1571 2823
all 7389
all 7390
imp 7391 1606
imp 7392 89
imp 7393 89
imp 789 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
imp 6855 2162
imp 7402 7403
imp 2837 7404
imp 2894 7405
imp 4551 7406
imp 7388 7407
all 7408
all 7409
all 7410
imp 698 4606
all 7412
all 7413
imp 7414 1169
imp 7415 89
imp 7416 89
imp 789 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
+ 17 5034
+ 51 4838
= 7426 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7425 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 2094
imp 2094 7440
imp 7442 89
imp 7441 7443
imp 7444 89
all 7445
imp 7446 89
imp 2042 7447
imp 7448 89
imp 1571 2961
all 7450
all 7451
imp 7452 1606
imp 7453 89
imp 7454 89
imp 789 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 6873 2162
imp 7463 7464
imp 2975 7465
imp 1444 7466
imp 2107 7467
imp 7449 7468
all 7469
all 7470
all 7471
all 7472
+ 51 4960
= 5892 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 2073 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 2094
imp 2094 7487
imp 7489 89
imp 7488 7490
imp 7491 89
all 7492
imp 7493 89
imp 2042 7494
imp 7495 89
+ 127 7360
+ 17 4631
= 7497 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 2162
imp 2151 7506
imp 2137 7507
imp 1444 7508
imp 2107 7509
imp 7496 7510
all 7511
all 7512
all 7513
all 7514
all 7515
spec 2174 527 2687
spec 7516 379 7517
spec 7473 142 7518
spec 7411 127 7519
spec 7345 17 7520
spec 7281 5 7521
spec 7223 1 7522
intro 7523
intro 7524
intro 7525
intro 7526
gen 7527
gen 7528
gen 7529
gen 7530
gen 7531
gen 7532
gen 7533
mp 2268 7177 7534
intro 7535
all 4359
spec 2241 17 2687
spec 7537 5 7538
spec 4306 1 7539
intro 7540
intro 7541
intro 7542
intro 7543
gen 7544
gen 7545
gen 7546
mp 2257 7536 7547
intro 7548
imp 7061 3405
imp 7550 89
imp 7551 89
imp 889 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 2356 6071
imp 7561 89
imp 7562 89
imp 889 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
= 680 5
imp 7572 89
all 7573
imp 7574 89
imp 7571 7575
imp 7560 7576
imp 7056 7577
imp 2107 7578
imp 7097 3189
imp 7580 89
imp 7581 89
imp 889 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 2475 3874
imp 7591 89
imp 7592 89
imp 889 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 201
imp 7590 7602
imp 7092 7603
imp 7199 7604
all 7605
imp 7132 1642
imp 7607 89
imp 7608 89
imp 889 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 2607 3906
imp 7618 89
imp 7619 89
imp 889 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 201
imp 7617 7629
imp 7129 7630
imp 2784 7631
all 7632
all 7633
spec 2002 127 2687
spec 7634 17 7635
spec 7606 5 7636
spec 7579 1 7637
intro 7638
intro 7639
intro 7640
intro 7641
gen 7642
gen 7643
gen 7644
gen 7645
mp 2250 7549 7646
intro 7647
imp 1911 89
all 7649
imp 7650 89
imp 1950 7651
all 7652
imp 7094 911
imp 7094 89
imp 7655 925
imp 7656 89
imp 7654 7657
imp 7658 89
imp 340 7659
imp 1117 7660
all 7661
all 7662
imp 7663 1529
imp 7664 89
imp 7665 89
imp 889 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
ind 1950
spec 7675 0 2687
spec 1866 1 2687
mp 1866 7679 7680
intro 7681
mp 7677 7678 7682
= 184 2357
imp 7684 89
all 7685
imp 7686 89
imp 7687 1967
all 7688
all 7689
s 578
* 7691 5
s 7692
= 680 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 127
= 17 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
imp 7706 89
imp 7690 7707
imp 7708 89
imp 7709 89
imp 889 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
spec 7719 1 2687
imp 1958 89
imp 7723 7718
imp 2016 7724
imp 698 2353
all 7726
all 7727
imp 7728 1169
imp 7729 89
imp 7730 89
imp 889 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 1184 2353
all 7740
all 7741
imp 7742 1556
imp 7743 89
imp 7744 89
imp 889 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 1846 7753
imp 7739 7754
all 7755
spec 1915 17 2687
spec 7756 5 7757
spec 7725 1 7758
mp 1894 7759 2687
mp 1897 7760 2687
mp 1911 7722 7761
intro 7762
mp 7721 2687 7763
intro 7764
spec 7719 208 2687
= 1918 7693
imp 7767 89
all 7768
imp 7769 89
+ 7698 298
= 17 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7770 7776
imp 7777 89
imp 7778 89
imp 7690 7779
imp 7780 89
imp 7781 89
imp 889 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 1958 7790
imp 2016 7791
imp 7742 1931
imp 7793 89
imp 7794 89
imp 889 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 1844 7803
imp 7739 7804
all 7805
spec 1946 17 2687
spec 7806 5 7807
spec 7792 1 7808
mp 1894 7809 2687
mp 1896 7810 2687
mp 1942 7766 7811
intro 7812
mp 7721 2687 7813
intro 7814
mp 1897 7765 7815
intro 7816
dne 7817
mp 7721 2687 7818
intro 7819
gen 7820
mp 1949 2687 7821
intro 7822
dne 7823
intro 7824
gen 7825
mp 7653 7683 7826
gen 7827
mp 1952 7648 7828
intro 7829
+ 1191 1
= 7831 7693
imp 7832 89
all 7833
imp 7834 89
+ 7698 576
= 17 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 7843 89
imp 7690 7844
imp 7845 89
imp 7846 89
imp 889 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
= 184 2476
imp 7856 89
all 7857
imp 7858 89
imp 7859 2353
all 7860
all 7861
+ 7691 1
s 818
* 7864 5
s 7865
= 7863 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 578
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
imp 7879 89
imp 7862 7880
imp 7881 89
imp 7882 89
imp 889 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 2209 340
imp 7859 7892
all 7893
all 7894
imp 7895 89
imp 7879 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
s 2357
* 7904 5
s 7905
= 680 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 127
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
= 184 2608
imp 7920 89
all 7921
imp 7922 89
imp 543 340
imp 7923 7924
all 7925
all 7926
imp 7927 89
imp 7919 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
= 738 707
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 704 7941
imp 7942 89
imp 7943 340
imp 698 7944
all 7945
all 7946
imp 7947 89
imp 694 7948
imp 7949 89
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
all 7956
all 7957
spec 730 5 2687
spec 7958 1 7959
spec 728 298 7960
spec 7936 183 7961
imp 7923 2472
all 7963
all 7964
+ 7864 1
= 7966 7906
imp 7967 89
all 7968
imp 7969 89
+ 7911 818
= 17 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7970 7976
imp 7977 89
imp 7978 89
imp 7965 7979
imp 7980 89
imp 7981 89
imp 889 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
= 184 3456
imp 7991 89
all 7992
imp 7993 89
imp 7994 2604
all 7995
all 7996
+ 7904 1
s 2476
* 7999 5
s 8000
= 7998 8001
imp 8002 89
all 8003
imp 8004 89
* 1 8001
+ 8006 2357
= 17 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8005 8012
imp 8013 89
imp 8014 89
imp 7997 8015
imp 8016 89
imp 8017 89
imp 889 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 1871 6432
all 8027
imp 8028 7879
imp 8028 89
= 934 7866
imp 8031 89
all 8032
imp 8033 89
+ 7871 379
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 8030 8042
imp 8043 89
imp 8029 8044
imp 8045 89
= 127 882
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 881 8051
imp 8052 89
= 379 333
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 322 8058
imp 8059 89
= 379 904
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 903 8065
imp 8066 89
imp 2465 8067
= 379 918
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 917 8073
imp 8074 89
imp 2467 8075
imp 8076 89
imp 8068 8077
imp 8078 89
imp 8060 8079
imp 7923 8080
all 8081
all 8082
= 127 7971
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 7970 8088
imp 8089 89
imp 8090 89
imp 8083 8091
imp 8092 89
imp 8093 89
imp 8053 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
spec 8024 5 2687
spec 8097 1 2687
* 51 127
s 8102
= 231 8103
imp 8104 89
all 8105
imp 8106 89
* 1 8103
+ 8108 0
= 142 8109
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 8107 8114
imp 8115 89
= 231 818
imp 8117 89
all 8118
imp 8119 89
= 231 2357
imp 8121 89
all 8122
imp 8123 89
* 51 142
s 8125
= 7 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 5
= 379 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
* 51 17
s 8140
= 7 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 5
= 127 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
imp 8139 8154
imp 8124 8155
spec 7894 0 2687
spec 8156 0 8157
spec 235 379 2687
mp 8120 8158 8159
mp 8116 8160 2687
mp 889 2687 8161
imp 6740 89
* 798 379
s 8164
= 899 8165
imp 8166 89
all 8167
imp 8168 89
* 1 8165
+ 8170 6
= 527 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
+ 798 1
= 8179 2476
imp 8180 89
all 8181
imp 8182 89
= 1918 2608
imp 8184 89
all 8185
imp 8186 89
* 1917 527
s 8188
= 7 8189
imp 8190 89
all 8191
imp 8192 89
* 1 8189
+ 8194 5
= 534 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8193 8200
imp 8201 89
* 1917 142
s 8203
= 7 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 5
= 379 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
imp 8202 8217
imp 8187 8218
imp 714 2209
imp 7994 8220
all 8221
spec 8222 6 2687
spec 8219 208 8223
= 1918 6
imp 8225 89
all 8226
imp 8227 89
imp 7575 8228
spec 190 6 2687
spec 8229 534 8230
mp 793 8231 2687
mp 8183 8224 8232
imp 2346 8178
= 7 8165
imp 8235 89
all 8236
imp 8237 89
+ 8170 5
= 527 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8238 8244
imp 8245 89
imp 2348 8246
imp 8247 89
imp 8234 8248
= 899 8189
imp 8250 89
all 8251
imp 8252 89
+ 8194 6
= 534 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8253 8259
imp 8260 89
imp 6458 8261
imp 6458 89
imp 8263 8202
imp 8264 89
imp 8262 8265
imp 8266 89
imp 4274 8267
imp 2894 8268
* 798 534
s 8270
= 899 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 6
= 705 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
imp 2597 8284
= 7 8271
imp 8286 89
all 8287
imp 8288 89
+ 8276 5
= 705 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 2599 8297
imp 8298 89
imp 8285 8299
imp 8300 89
imp 714 8301
imp 2463 8302
all 8303
spec 8304 5 2687
spec 8269 1 8305
mp 793 8306 2687
all 8222
= 184 3507
imp 8309 89
all 8310
imp 8311 89
imp 8312 748
all 8313
all 8314
= 680 2608
imp 8316 89
all 8317
imp 8318 89
imp 639 4274
imp 8319 8320
imp 8315 8321
= 184 3571
imp 8323 89
all 8324
imp 8325 89
imp 4919 714
imp 8326 8327
all 8328
all 8329
imp 2209 714
imp 7994 8331
imp 8330 8332
all 8333
* 183 1021
s 8335
= 7 8336
imp 8337 89
all 8338
imp 8339 89
* 1 8336
+ 8341 5
= 794 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8340 8347
imp 8348 89
imp 8349 747
imp 526 8350
all 8351
all 8352
imp 543 747
imp 755 8354
imp 8353 8355
all 8356
all 8357
* 183 794
s 8359
= 7 8360
imp 8361 89
all 8362
imp 8363 89
* 1 8360
+ 8365 5
= 2043 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
= 1021 536
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 533 8378
imp 8379 89
imp 8373 8380
imp 526 8381
all 8382
all 8383
= 705 658
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 656 8389
imp 8390 89
imp 8391 4919
imp 755 8392
imp 8384 8393
all 8394
all 8395
all 8396
* 183 2043
s 8398
= 7 8399
imp 8400 89
all 8401
imp 8402 89
* 1 8399
+ 8404 5
= 890 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8403 8410
imp 8411 89
imp 8412 543
imp 526 8413
all 8414
all 8415
imp 762 8349
imp 755 8417
imp 8416 8418
all 8419
all 8420
all 8421
all 8422
= 2753 740
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 737 8428
imp 8429 89
imp 8430 543
imp 526 8431
all 8432
all 8433
= 2043 536
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 533 8439
imp 8440 89
imp 762 8441
imp 755 8442
imp 8434 8443
all 8444
all 8445
all 8446
all 8447
all 8448
spec 771 379 2687
spec 8449 142 8450
spec 8423 127 8451
spec 8397 17 8452
spec 8358 2357 8453
spec 8334 5 8454
spec 8322 1 8455
mp 8308 8456 2687
mp 7859 8457 2687
mp 340 8458 2687
mp 2209 8307 8459
mp 8234 2687 2687
intro 8461
intro 8462
mp 8249 8460 8463
intro 8464
dne 8465
mp 2346 8466 2687
mp 8178 8233 8467
intro 8468
mp 2347 2687 8469
spec 8219 1 8223
mp 8183 8471 8232
mp 8247 2687 2687
intro 8473
intro 8474
mp 8249 8460 8475
intro 8476
dne 8477
mp 2348 8478 2687
mp 8246 8472 8479
intro 8480
mp 2349 8470 8481
intro 8482
intro 8483
= 25 705
imp 8485 89
all 8486
imp 8487 89
imp 1462 7575
imp 136 8489
spec 225 5 2687
spec 8490 534 8491
= 680 6
imp 8493 89
all 8494
imp 8495 89
imp 8496 136
spec 267 5 2687
spec 8497 534 8498
mp 7859 8499 2687
mp 8488 8492 8500
mp 8163 8501 2687
mp 793 8484 8502
mp 2352 2687 8503
intro 8504
* 898 142
s 8506
= 8179 8507
imp 8508 89
all 8509
imp 8510 89
* 1 8507
+ 8512 183
= 379 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8511 8518
imp 8519 89
imp 1048 8520
imp 1048 89
= 184 8507
imp 8523 89
all 8524
imp 8525 89
+ 8512 17
= 379 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8526 8532
imp 8533 89
imp 8522 8534
imp 8535 89
imp 8521 8536
imp 8537 89
refl 5
law 8539
subst 1263 5 534 2687 8540
imp 1046 3751
all 8542
s 2608
* 8544 142
s 8545
= 899 8546
imp 8547 89
all 8548
imp 8549 89
* 1 8546
+ 8551 6
= 379 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8550 8557
imp 8558 89
imp 8543 8559
imp 8543 89
= 7 8546
imp 8562 89
all 8563
imp 8564 89
+ 8551 5
= 379 8566
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8565 8571
imp 8572 89
imp 8561 8573
imp 8574 89
imp 8560 8575
imp 8576 89
* 2476 127
s 8578
= 7 8579
imp 8580 89
all 8581
imp 8582 89
* 1 8579
+ 8584 5
= 142 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
= 4718 8579
imp 8593 89
all 8594
imp 8595 89
+ 8584 534
= 142 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8596 8602
imp 8603 89
* 2608 142
s 8605
= 3455 8606
imp 8607 89
all 8608
imp 8609 89
* 1 8606
+ 8611 705
= 379 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8610 8617
imp 8618 89
= 7 8606
imp 8620 89
all 8621
imp 8622 89
+ 8611 5
= 379 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
= 534 1
imp 8631 8632
imp 8619 8633
* 3456 379
s 8635
= 184 8636
imp 8637 89
all 8638
imp 8639 89
* 1 8636
+ 8641 17
= 527 8642
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
imp 8640 8647
imp 8648 89
= 7 8636
imp 8650 89
all 8651
imp 8652 89
+ 8641 5
= 527 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8653 8659
imp 8660 89
imp 8661 119
imp 8649 8662
all 8663
= 184 4261
imp 8665 89
all 8666
imp 8667 89
+ 4266 17
= 534 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8668 8674
imp 8675 89
imp 4274 119
imp 8676 8677
all 8678
all 8679
= 705 477
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 475 8685
imp 8686 89
= 705 632
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 631 8692
imp 8693 89
imp 8694 119
imp 8687 8695
all 8696
all 8697
all 8698
spec 645 127 2687
spec 8699 17 8700
spec 8680 534 8701
spec 8664 527 8702
spec 8634 1 8703
* 2476 379
s 8705
= 4718 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 534
= 527 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
= 3455 2476
imp 8720 89
all 8721
imp 8722 89
= 5310 2608
imp 8724 89
all 8725
imp 8726 89
* 2608 527
s 8728
= 7 8729
imp 8730 89
all 8731
imp 8732 89
* 1 8729
+ 8734 5
= 534 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8733 8740
imp 8741 89
imp 8742 8631
imp 8727 8743
spec 8222 534 2687
spec 8744 527 8745
spec 107 2357 2687
mp 8723 8746 8747
mp 8719 8748 2687
mp 8604 8704 8749
subst 2229 5 534 2687 2687
mp 8592 8750 8751
subst 8577 527 1 8752 2687
subst 8538 534 5 8541 8753
mp 2352 2687 8754
intro 8755
mp 8163 8505 8756
intro 8757
dne 8758
intro 8759
intro 8760
gen 8761
gen 8762
mp 7862 2687 8763
mp 7879 8764 2687
intro 8765
mp 7882 8162 8766
intro 8767
mp 7885 8101 8768
intro 8769
mp 8099 8100 8770
intro 8771
intro 8772
mp 8029 2687 4465
mp 8028 2687 2687
intro 8775
dne 8776
intro 8777
mp 8043 8774 8778
intro 8779
mp 8046 8773 8780
intro 8781
mp 7895 2687 2687
intro 8783
intro 8784
mp 7897 2687 8785
intro 8786
dne 8787
mp 7895 8782 8788
intro 8789
mp 7879 2687 2687
intro 8791
intro 8792
mp 7897 2687 8793
intro 8794
dne 8795
mp 7879 8790 8796
intro 8797
mp 7898 8798 2687
mp 8026 2687 8799
intro 8800
gen 8801
mp 7900 2687 8802
intro 8803
dne 8804
mp 7990 2687 8805
intro 8806
gen 8807
mp 7903 7962 8808
intro 8809
dne 8810
intro 8811
mp 694 2687 2687
intro 8813
intro 8814
mp 1884 2687 8815
intro 8816
dne 8817
mp 694 8812 8818
intro 8819
mp 1883 2687 2687
intro 8821
intro 8822
mp 1884 2687 8823
intro 8824
dne 8825
mp 1883 8820 8826
intro 8827
mp 1885 2687 2687
intro 8829
intro 8830
mp 1887 2687 8831
intro 8832
dne 8833
mp 1885 8828 8834
intro 8835
mp 889 2687 2687
intro 8837
intro 8838
mp 1887 2687 8839
intro 8840
dne 8841
mp 889 8836 8842
intro 8843
mp 1888 8844 2687
mp 7891 2687 8845
intro 8846
gen 8847
mp 1890 2687 8848
intro 8849
dne 8850
mp 7855 2687 8851
intro 8852
gen 8853
mp 1893 2687 8854
intro 8855
dne 8856
intro 8857
intro 8858
gen 8859
gen 8860
gen 8861
mp 1947 7830 8862
intro 8863
= 577 7693
imp 8865 89
all 8866
imp 8867 89
+ 7698 142
= 17 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 8876 89
imp 7690 8877
imp 8878 89
imp 8879 89
imp 889 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8042 89
imp 7862 8889
imp 8890 89
imp 8891 89
imp 889 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8042 7896
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
spec 7936 17 7961
= 3316 7906
imp 8909 89
all 8910
imp 8911 89
+ 7911 527
= 17 8913
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
imp 8912 8918
imp 8919 89
imp 8920 89
imp 7965 8921
imp 8922 89
imp 8923 89
imp 889 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
= 4718 8001
imp 8933 89
all 8934
imp 8935 89
+ 8006 534
= 17 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8936 8942
imp 8943 89
imp 8944 89
imp 7997 8945
imp 8946 89
imp 8947 89
imp 889 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
= 127 8913
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8912 8961
imp 8962 89
imp 8963 89
imp 8083 8964
imp 8965 89
imp 8966 89
imp 8053 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
spec 8954 5 2687
spec 8970 1 2687
mp 8042 8764 2687
intro 8975
mp 8891 8162 8976
intro 8977
mp 8894 8974 8978
intro 8979
mp 8972 8973 8980
intro 8981
intro 8982
mp 8029 2687 8778
mp 8043 8984 4465
intro 8985
mp 8046 8983 8986
intro 8987
mp 8901 2687 8785
intro 8989
dne 8990
mp 7895 8988 8991
intro 8992
mp 8042 2687 2687
intro 8994
intro 8995
mp 8901 2687 8996
intro 8997
dne 8998
mp 8042 8993 8999
intro 9000
mp 8902 9001 2687
mp 8956 2687 9002
intro 9003
gen 9004
mp 8904 2687 9005
intro 9006
dne 9007
mp 8932 2687 9008
intro 9009
gen 9010
mp 8907 8908 9011
intro 9012
dne 9013
intro 9014
mp 694 9015 8818
intro 9016
mp 1883 9017 8826
intro 9018
mp 1885 9019 8834
intro 9020
mp 889 9021 8842
intro 9022
mp 1888 9023 2687
mp 8900 2687 9024
intro 9025
gen 9026
mp 1890 2687 9027
intro 9028
dne 9029
mp 8888 2687 9030
intro 9031
gen 9032
mp 1893 2687 9033
intro 9034
dne 9035
intro 9036
intro 9037
gen 9038
gen 9039
gen 9040
mp 1916 8864 9041
intro 9042
= 0 882
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 881 9048
imp 9049 89
= 0 333
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 322 9055
imp 9056 89
= 0 904
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 903 9062
imp 9063 89
imp 2005 9064
imp 2005 89
= 0 918
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 917 9071
imp 9072 89
imp 9066 9073
imp 9074 89
imp 9065 9075
imp 9076 89
imp 9057 9077
imp 1117 9078
all 9079
all 9080
imp 9050 89
imp 9081 9082
imp 9083 89
imp 9084 89
imp 9050 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
spec 1864 0 2687
* 51 0
s 9092
= 231 9093
imp 9094 89
all 9095
imp 9096 89
* 1 9093
+ 9098 0
= 0 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9097 9104
imp 9105 89
* 183 0
s 9107
= 7 9108
imp 9109 89
all 9110
imp 9111 89
* 1 9108
+ 9113 5
= 0 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9112 9119
imp 9120 89
* 798 0
s 9122
= 899 9123
imp 9124 89
all 9125
imp 9126 89
* 1 9123
+ 9128 6
= 0 9129
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
imp 9127 9134
imp 9135 89
imp 1896 9136
= 7 9123
imp 9138 89
all 9139
imp 9140 89
+ 9128 5
= 0 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9141 9147
imp 9148 89
imp 1897 9149
imp 9150 89
imp 9137 9151
imp 9152 89
imp 9121 9153
imp 1117 9154
all 9155
all 9156
imp 9106 89
imp 9157 9158
imp 9159 89
imp 9160 89
imp 9106 9161
imp 9162 89
spec 9088 0 2687
+ 51 0
= 9165 9093
spec 9095 0 2687
= 9165 1
= 1 9093
= 9093 208
mul0 51
law 9171
refl 9093
law 9173
subst 9170 9092 0 9172 9174
subst 9169 9093 51 9175 9174
add0 51
law 9177
subst 9168 51 9093 9176 9178
mp 9166 9167 9179
intro 9180
mp 9097 2687 9181
* 0 9093
+ 9183 0
= 0 9184
spec 9101 0 2687
= 1 9184
= 9184 1
+ 0 0
add0 0
law 9190
+ 1 0
= 9184 9192
= 9183 1
* 0 51
spec 49 51 2687
= 9183 48
refl 9183
law 9198
subst 9197 9093 51 9175 9199
subst 9194 9195 0 9196 9200
refl 9184
law 9202
subst 9193 9183 0 9201 9203
subst 9188 9189 0 9191 9204
subst 9187 9184 0 9205 9203
mp 9185 9186 9206
intro 9207
mp 9103 9182 9208
intro 9209
mp 9106 2687 9210
= 184 17
imp 9212 89
all 9213
imp 9214 89
spec 196 5 2687
= 2 17
imp 9217 89
all 9218
imp 9219 89
= 680 0
imp 9221 89
all 9222
imp 9223 89
imp 112 7575
imp 9224 9225
= 577 17
imp 9227 89
all 9228
imp 9229 89
imp 123 4100
imp 9230 9231
all 9232
spec 140 6 2687
spec 9233 0 9234
spec 9226 5 9235
mp 1117 9236 2687
spec 112 5 2687
mp 9220 9237 9238
mp 9215 9216 9239
intro 9240
dne 9241
intro 9242
intro 9243
gen 9244
gen 9245
mp 9157 2687 9246
mp 9106 9247 9210
intro 9248
mp 9160 9211 9249
intro 9250
mp 9163 9164 9251
intro 9252
mp 9090 9091 9253
intro 9254
gen 9255
mp 1867 9043 9256
intro 9257
imp 2340 2123
all 9259
all 9260
imp 9261 6071
imp 9262 89
imp 9263 89
imp 789 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 9272 2408
imp 9273 89
imp 9274 89
all 9275
imp 1571 814
all 9277
all 9278
imp 9279 1606
imp 9280 89
imp 9281 89
imp 789 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 2073 89
all 9293
imp 9294 89
spec 1226 379 2687
spec 9295 5 9296
imp 873 3547
all 9298
imp 383 3735
all 9300
imp 283 6053
all 9302
imp 1834 9303
spec 1287 127 2687
spec 9304 534 9305
* 379 17
+ 9307 2518
= 9308 2521
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
* 527 127
+ 9316 69
= 9317 1759
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 1834
spec 1769 1 2687
spec 1768 127 9326
spec 9325 534 9327
= 1 1362
refl 253
law 9330
subst 9329 253 5 2687 9331
subst 2083 5 253 9332 2687
mp 9315 9328 9333
mp 9301 9306 9334
intro 9335
imp 3861 2492
imp 9337 89
imp 9338 89
imp 789 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
s 9316
+ 9348 1
= 9349 2478
imp 9350 89
all 9351
imp 9352 89
+ 2483 9316
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9353 9359
imp 9360 89
imp 9361 89
imp 3861 9362
imp 9363 89
imp 9364 89
imp 789 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
* 534 142
s 9374
+ 9375 1
= 9376 2610
imp 9377 89
all 9378
imp 9379 89
+ 2615 9374
= 17 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9380 9386
imp 9387 89
imp 9388 89
imp 3893 9389
imp 9390 89
imp 9391 89
imp 789 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
= 1362 1
imp 3917 9401
imp 9400 9402
= 577 3458
imp 9404 89
all 9405
imp 9406 89
+ 3463 142
= 17 9408
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 9407 9413
imp 9414 89
imp 9415 89
imp 3943 9416
imp 9417 89
imp 9418 89
imp 789 9419
imp 9420 89
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 3967 119
imp 9427 9428
all 9429
imp 7391 1642
imp 9431 89
imp 9432 89
imp 789 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 7402 119
imp 9441 9442
all 9443
all 9444
spec 1658 527 2687
spec 9445 379 9446
spec 9430 253 9447
spec 9403 5 9448
imp 526 2059
all 9450
all 9451
= 9376 936
imp 9453 89
all 9454
imp 9455 89
+ 941 9374
= 17 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9456 9462
imp 9463 89
imp 9464 89
imp 9452 9465
imp 9466 89
imp 9467 89
imp 789 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 2717 1786
imp 9477 89
imp 9478 89
imp 789 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
+ 1021 705
= 184 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 2059
all 9493
all 9494
* 534 127
s 9496
+ 9497 1
s 1690
* 9499 5
s 9500
= 9498 9501
imp 9502 89
all 9503
imp 9504 89
* 1 9501
+ 9506 9496
= 17 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9505 9512
imp 9513 89
imp 9514 89
imp 9495 9515
imp 9516 89
imp 9517 89
imp 789 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9487 9526
+ 794 527
= 184 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 1004
all 9533
all 9534
* 705 127
s 9536
+ 9537 1
+ 738 142
s 9539
* 9540 5
s 9541
= 9538 9542
imp 9543 89
all 9544
imp 9545 89
* 1 9542
+ 9547 9536
= 17 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9546 9553
imp 9554 89
imp 9555 89
imp 9535 9556
imp 9557 89
imp 9558 89
imp 789 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 4032 9567
all 9568
imp 7206 3329
imp 9570 89
imp 9571 89
imp 789 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 7252 3874
imp 9581 89
imp 9582 89
imp 789 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
+ 2043 527
= 184 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 2823
all 9597
all 9598
+ 1021 142
s 9600
* 9601 5
s 9602
= 1700 9603
imp 9604 89
all 9605
imp 9606 89
* 1 9603
+ 9608 1698
= 17 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9607 9614
imp 9615 89
imp 9616 89
imp 9599 9617
imp 9618 89
imp 9619 89
imp 789 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 6604 9628
all 9629
all 9630
imp 9591 9631
imp 1694 2961
all 9633
all 9634
imp 9635 1718
imp 9636 89
imp 9637 89
imp 789 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 6638 9646
all 9647
all 9648
imp 4032 9649
all 9650
spec 1735 527 2687
spec 9651 142 9652
spec 9632 127 9653
mp 9580 9654 2687
spec 9569 17 9655
spec 9527 1 9656
mp 9290 9657 2687
subst 9476 148 379 2687 9658
mp 9373 9449 9659
mp 9347 9660 2687
mp 1299 9336 9661
mp 9299 2687 9662
intro 9663
gen 9664
mp 9292 9297 9665
intro 9666
dne 9667
intro 9668
mp 2407 2687 2687
intro 9670
intro 9671
mp 9273 2687 9672
intro 9673
dne 9674
mp 2407 9669 9675
intro 9676
mp 9272 2687 2687
intro 9678
intro 9679
mp 9273 2687 9680
intro 9681
dne 9682
mp 9272 9677 9683
intro 9684
mp 9274 9685 2687
mp 7129 2687 9686
intro 9687
gen 9688
mp 9276 2687 9689
intro 9690
dne 9691
mp 7094 2687 9692
intro 9693
gen 9694
mp 389 2687 9695
intro 9696
dne 9697
intro 9698
intro 9699
intro 9700
gen 9701
gen 9702
gen 9703
gen 9704
gen 9705
mp 1842 9258 9706
intro 9707
spec 1755 1 2687
+ 51 69
+ 0 70
= 9710 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
spec 1327 1 2687
spec 1326 51 9719
* 142 379
+ 9721 69
= 9722 9711
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
+ 9721 70
= 9710 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
+ 51 163
* 379 527
+ 9739 253
= 9738 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
+ 9739 163
+ 17 253
= 9748 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
= 9738 9749
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9756 9763
imp 9747 9764
+ 51 1362
= 9766 1374
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
= 9766 1365
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 1372 9780
imp 9773 9781
all 9782
* 17 127
spec 1360 1 2687
spec 1359 51 9785
spec 9783 9784 9786
spec 9765 0 9787
= 9722 1759
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
= 1313 9740
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9756 9802
spec 1384 1 2687
spec 1383 9784 9804
spec 9803 51 9805
+ 9721 163
+ 51 253
= 9807 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
= 70 127
imp 9816 89
all 9817
imp 9818 89
+ 9739 1362
= 9820 1365
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 9756
imp 9819 9828
= 253 142
imp 9830 89
all 9831
imp 9832 89
imp 1348 1372
imp 9833 9834
all 9835
spec 1394 1 2687
spec 1393 5 9837
spec 9836 9784 9838
spec 9829 51 9839
mp 283 9840 2687
mp 9815 9841 2687
mp 9795 9806 9842
mp 9737 9788 9843
= 59 1757
imp 9845 89
all 9846
imp 9847 89
spec 1397 1 2687
spec 1396 9784 9849
= 70 142
imp 9851 89
all 9852
imp 9853 89
= 70 1362
imp 9855 89
all 9856
imp 9857 89
imp 9854 9858
spec 264 1 2687
spec 263 17 9860
spec 9859 127 9861
mp 431 9862 2687
mp 9848 9850 9863
mp 9729 9844 9864
mp 9718 9720 9865
mp 1754 9709 9866
intro 9867
intro 9868
gen 9869
intro 9870
gen 9871
gen 9872
gen 9873
mp 1770 9708 9874
intro 9875
spec 1749 1 2687
spec 1748 51 9877
mp 1754 9878 2687
spec 97 1 2687
mp 97 9879 9880
intro 9881
gen 9882
mp 1756 9876 9883
intro 9884
imp 1262 89
imp 279 1461
imp 136 9887
spec 229 5 2687
spec 9888 1 9889
imp 207 136
imp 1302 9891
spec 1739 5 2687
spec 9892 1 9893
mp 1325 9894 2687
mp 207 9895 2687
mp 123 9890 9896
spec 1739 1 2687
spec 1738 5 9898
mp 283 9899 2687
mp 9886 9900 2687
mp 219 9897 9901
mp 119 2687 9902
intro 9903
subst 1263 5 0 2687 8540
subst 119 0 5 9905 2687
intro 9906
= 48 17
imp 9908 89
all 9909
imp 9910 89
spec 1745 5 2687
subst 431 1 0 2687 2687
mp 9911 9912 9913
mp 1262 9907 9914
refl 1
law 9916
subst 847 1 5 9915 9917
mp 119 2687 9918
intro 9919
mp 207 9904 9920
intro 9921
dne 9922
mp 119 2687 9923
intro 9924
subst 847 1 0 2687 9917
subst 1461 0 1 9926 2687
intro 9927
spec 1745 1 2687
subst 283 5 0 2687 2687
mp 1744 9929 9930
mp 206 9928 9931
mp 119 2687 9932
intro 9933
mp 9886 9925 9934
intro 9935
dne 9936
intro 9937
intro 9938
gen 9939
gen 9940
mp 1750 9885 9941
intro 9942
spec 49 1 2687
* 0 5
= 1 9945
refl 48
law 9947
subst 9946 48 5 2687 9948
subst 1461 48 0 9944 9949
mp 1262 2687 9950
intro 9951
gen 9952
mp 1743 2687 9953
intro 9954
dne 9955
intro 9956
gen 9957
mp 1746 9943 9958
intro 9959
+ 163 1
= 9961 17
imp 9962 89
all 9963
imp 9964 89
= 128 163
imp 9966 89
all 9967
imp 9968 89
= 143 161
imp 9970 89
all 9971
imp 9972 89
= 162 5
imp 9974 89
all 9975
imp 9976 89
imp 9977 650
imp 9973 9978
spec 4114 70 4115
spec 9979 5 9980
= 143 1362
imp 9982 89
all 9983
imp 9984 89
imp 244 9985
spec 274 17 2687
spec 9986 1 9987
= 0 1
imp 9989 89
imp 9990 244
imp 112 9991
spec 225 0 2687
spec 9992 1 9993
spec 112 1 2687
mp 112 9994 9995
refl 0
law 9997
subst 206 0 1 2687 9998
mp 206 2687 9999
intro 10000
mp 9990 9996 10001
mp 244 9988 10002
mp 9969 9981 10003
= 163 1
imp 10005 9977
spec 125 70 2687
spec 10006 5 10007
mp 1322 10008 2687
mp 9965 10004 10009
intro 10010
* 17 0
mul0 17
law 10013
= 163 253
refl 70
law 10016
subst 10015 1 0 2687 10017
subst 10005 10012 0 10014 10018
= 1 163
subst 10020 70 5 2687 10017
subst 1461 70 0 10019 10021
mp 1262 2687 10022
intro 10023
mp 207 10011 10024
mp 132 2687 10025
intro 10026
gen 10027
mp 1324 2687 10028
intro 10029
dne 10030
intro 10031
intro 10032
gen 10033
gen 10034
mp 1740 9960 10035
intro 10036
imp 1184 1675
all 10038
all 10039
imp 10040 1556
imp 10041 89
imp 10042 89
imp 789 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
+ 705 818
= 184 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 1675
all 10057
all 10058
+ 527 576
s 10060
* 10061 5
s 10062
= 1700 10063
imp 10064 89
all 10065
imp 10066 89
* 1 10063
+ 10068 1698
= 17 10069
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
imp 10067 10074
imp 10075 89
imp 10076 89
imp 10059 10077
imp 10078 89
imp 10079 89
imp 789 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10051 10088
all 10089
imp 1731 10090
all 10091
imp 1117 1587
all 10093
all 10094
imp 10095 1529
imp 10096 89
imp 10097 89
imp 789 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
+ 534 0
= 184 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 1587
all 10112
all 10113
s 1445
+ 10115 1
+ 379 0
s 10117
* 10118 5
s 10119
= 10116 10120
imp 10121 89
all 10122
imp 10123 89
* 1 10120
+ 10125 1445
= 17 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10124 10131
imp 10132 89
imp 10133 89
imp 10114 10134
imp 10135 89
imp 10136 89
imp 789 10137
imp 10138 89
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10106 10145
all 10146
ind 1731
+ 705 0
= 184 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 1675
all 10154
all 10155
+ 527 0
s 10157
* 10158 5
s 10159
= 680 10160
imp 10161 89
all 10162
imp 10163 89
* 1 10160
+ 10165 127
= 17 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10164 10171
imp 10172 89
imp 10173 89
imp 10156 10174
imp 10175 89
imp 10176 89
imp 789 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
= 1 69
= 70 17
imp 1117 1675
all 10188
all 10189
imp 10190 1529
imp 10191 89
imp 10192 89
imp 789 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 874
spec 1542 127 2687
spec 10202 1 10203
mp 10106 10204 2687
subst 847 1 51 10205 9917
spec 53 5 2687
subst 10187 51 1 10206 10207
refl 59
law 10209
subst 10186 59 5 10208 10210
imp 526 1675
all 10212
all 10213
imp 10214 950
imp 10215 89
imp 10216 89
imp 789 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
+ 17 0
+ 127 0
= 1 10227
add0 17
law 10229
refl 10226
law 10231
subst 10228 10226 17 10230 10232
subst 10225 17 10226 10233 2687
subst 10185 5 59 10211 10234
intro 10235
gen 10236
mp 10147 10148 10237
* 1 379
= 5 10239
imp 10240 89
imp 2151 10241
imp 10242 89
imp 10243 89
all 10244
imp 7687 2123
all 10246
all 10247
imp 10248 7707
imp 10249 89
imp 10250 89
imp 789 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
* 1 527
= 5 10260
imp 10261 89
imp 3937 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10259 10267
imp 1184 814
all 10269
all 10270
imp 10271 1556
imp 10272 89
imp 10273 89
imp 789 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 1571 2059
all 10283
all 10284
imp 10285 1606
imp 10286 89
imp 10287 89
imp 789 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
* 1 534
= 5 10297
imp 10298 89
imp 10296 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10282 10304
all 10305
spec 1628 142 2687
spec 10306 5 10307
spec 10268 1 10308
mp 10051 10309 2687
+ 738 2357
= 184 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 2123
all 10316
all 10317
* 527 142
s 10319
+ 10320 1
+ 534 578
s 10322
* 10323 5
s 10324
= 10321 10325
imp 10326 89
all 10327
imp 10328 89
* 1 10325
+ 10330 10319
= 17 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10329 10336
imp 10337 89
imp 10338 89
imp 10318 10339
imp 10340 89
imp 10341 89
imp 789 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
+ 1021 2476
= 184 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 814
all 10356
all 10357
s 10052
* 10359 5
s 10360
= 680 10361
imp 10362 89
all 10363
imp 10364 89
* 1 10361
+ 10366 127
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10365 10372
imp 10373 89
imp 10374 89
imp 10358 10375
imp 10376 89
imp 10377 89
imp 789 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
* 253 379
* 1362 527
= 10388 1
* 127 10239
* 142 1498
= 10391 1364
subst 1263 5 10239 2687 8540
refl 10390
law 10394
subst 10392 10239 5 10393 10395
* 1 1188
= 1 10391
= 10391 1
* 1618 379
* 5 142
* 10401 1
* 5 1364
= 10402 10403
spec 86 1 2687
spec 85 127 10405
spec 10404 379 10406
= 10388 10260
* 1 142
= 1364 10409
spec 66 127 2687
spec 10410 1 10411
refl 10387
law 10413
subst 10408 253 1618 10412 10414
= 1 10388
* 1362 1
* 142 59
= 10417 10418
* 1329 1
* 379 59
= 10420 10421
all 10422
spec 86 127 2687
spec 10423 1 10424
spec 10419 379 10425
subst 10416 10387 10390 10426 10414
subst 10399 10387 10400 10415 10427
subst 10399 10400 10397 10407 10428
subst 10398 10390 10397 10429 10395
subst 10389 10400 10397 10407 10415
subst 10389 10397 10390 10430 10431
subst 10389 10390 163 10396 10432
imp 526 814
all 10434
all 10435
* 9374 738
s 10437
+ 10438 1
= 10439 936
imp 10440 89
all 10441
imp 10442 89
+ 941 10437
= 17 10444
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 10443 10449
imp 10450 89
imp 10451 89
imp 10436 10452
imp 10453 89
imp 10454 89
imp 789 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
s 148
+ 142 183
+ 379 127
s 10466
= 10467 1
+ 17 142
+ 51 10469
+ 379 298
= 1 10471
= 10471 1
+ 51 17
+ 142 10474
+ 51 127
+ 379 10476
= 10477 1
+ 51 148
+ 51 10466
= 10480 231
+ 1 379
= 4103 10482
spec 15 142 2687
spec 10483 17 10484
refl 10479
law 10486
subst 10481 148 10469 10485 10487
+ 379 231
+ 51 4103
= 10489 10490
+ 527 8
+ 527 1
+ 5 10493
= 10492 10494
all 10495
spec 34 142 2687
spec 10496 51 10497
spec 10491 17 10498
subst 10478 10479 10470 10488 10499
= 10471 4103
= 298 1
+ 17 51
+ 1 127
= 128 10504
spec 15 17 2687
spec 10505 51 10506
+ 127 51
= 1 10508
= 10508 1
s 10226
s 10227
= 10512 208
refl 10511
law 10514
subst 10513 10226 17 10230 10515
addS 17 0
law 10517
subst 10510 10511 183 10516 10518
refl 10503
law 10520
subst 10509 10503 183 10519 10521
subst 10502 10503 10474 10507 10522
refl 10465
law 10524
subst 10501 183 10474 10523 10525
subst 10473 10475 10470 10500 10526
subst 10472 10465 10470 10527 10525
+ 10469 51
+ 127 379
+ 10530 51
= 10531 1
+ 51 142
+ 17 10533
+ 127 231
+ 51 128
= 10535 10536
+ 142 8
+ 5 143
= 10538 10539
all 10540
spec 34 17 2687
spec 10541 51 10542
spec 10537 142 10543
+ 142 51
+ 17 10545
+ 379 51
+ 127 10547
= 10548 128
spec 10483 51 10484
refl 10546
law 10551
subst 10549 10545 10533 10550 10552
+ 10530 1
+ 127 4103
= 10554 10555
+ 142 5
+ 10557 1
= 10558 10538
all 10559
spec 23 17 2687
spec 10560 142 10561
spec 10556 51 10562
subst 10532 10546 10534 10553 10563
subst 10532 10534 10470 10544 10564
s 10469
= 1 10531
+ 10469 0
s 10568
+ 10530 0
s 10570
= 10571 208
add0 10469
law 10573
refl 10569
law 10575
subst 10572 10568 10469 10574 10576
addS 10469 0
law 10578
subst 10532 10569 10566 10577 10579
refl 10529
law 10581
subst 10567 10529 10566 10580 10582
= 10467 208
refl 10464
law 10585
subst 10584 148 10469 10485 10586
subst 10468 10566 10529 10583 10587
subst 10468 10529 10470 10565 10588
subst 10468 10470 10465 10528 10589
+ 738 534
= 184 10591
imp 10592 89
all 10593
imp 10594 89
imp 10595 2123
all 10596
all 10597
+ 534 379
s 10599
* 10600 5
s 10601
= 9349 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 9316
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
imp 10615 89
imp 10598 10616
imp 10617 89
imp 10618 89
imp 789 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 9492 814
all 10628
all 10629
= 680 9501
imp 10631 89
all 10632
imp 10633 89
+ 9506 127
= 17 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10634 10640
imp 10641 89
imp 10642 89
imp 10630 10643
imp 10644 89
imp 10645 89
imp 789 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
s 9488
= 184 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 814
all 10660
all 10661
* 127 738
s 10663
+ 10664 1
s 9499
* 10666 5
s 10667
= 10665 10668
imp 10669 89
all 10670
imp 10671 89
* 1 10668
+ 10673 10663
= 17 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10672 10679
imp 10680 89
imp 10681 89
imp 10662 10682
imp 10683 89
imp 10684 89
imp 789 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10654 10693
imp 1184 2059
all 10695
all 10696
* 127 1021
s 10698
+ 10699 1
= 10700 1193
imp 10701 89
all 10702
imp 10703 89
+ 1198 10698
= 17 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10704 10710
imp 10711 89
imp 10712 89
imp 10697 10713
imp 10714 89
imp 10715 89
imp 789 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 2073 10724
all 10725
spec 1221 379 2687
spec 10726 148 10727
spec 10694 253 10728
imp 10630 9515
imp 10730 89
imp 10731 89
imp 789 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 3937 10740
spec 10741 1 2687
mp 2151 10742 2687
mp 10627 10729 10743
subst 10463 10464 10465 10590 10744
subst 10386 10387 163 10433 10745
intro 10746
mp 10240 2687 2687
intro 10748
intro 10749
mp 10242 2687 10750
intro 10751
dne 10752
mp 10240 10747 10753
intro 10754
mp 2151 2687 2687
intro 10756
intro 10757
mp 10242 2687 10758
intro 10759
dne 10760
mp 2151 10755 10761
intro 10762
mp 10243 10763 2687
mp 10350 2687 10764
intro 10765
gen 10766
mp 10245 10310 10767
intro 10768
dne 10769
intro 10770
gen 10771
intro 10772
gen 10773
mp 10092 10238 10774
intro 10775
gen 10776
gen 10777
gen 10778
mp 1736 10037 10779
intro 10780
imp 7687 1587
all 10782
all 10783
imp 10784 8877
imp 10785 89
imp 10786 89
imp 789 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10784 7707
imp 10796 89
imp 10797 89
imp 789 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 119
imp 10795 10807
all 10808
all 10809
imp 1657 10810
all 10811
imp 1117 1165
all 10813
all 10814
= 577 776
imp 10816 89
all 10817
imp 10818 89
+ 781 142
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
imp 10827 89
imp 10815 10828
imp 10829 89
imp 10830 89
imp 789 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10815 1529
imp 10840 89
imp 10841 89
imp 789 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 10850 119
imp 10839 10851
all 10852
all 10853
ind 1657
imp 10106 874
spec 1542 17 2687
spec 10856 1 10857
mp 10850 10858 2687
subst 847 1 51 10859 9917
spec 10856 5 10857
mp 10839 10861 2687
subst 1461 51 1 10860 10862
intro 10863
intro 10864
gen 10865
gen 10866
mp 10854 10855 10867
= 17 10409
imp 10869 89
imp 1797 10870
imp 10871 89
imp 10872 89
all 10873
imp 7859 1675
all 10875
all 10876
= 680 7866
imp 10878 89
all 10879
imp 10880 89
+ 7871 127
= 17 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10881 10887
imp 10888 89
imp 10889 89
imp 10877 10890
imp 10891 89
imp 10892 89
imp 789 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 9272 10241
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10901 10906
imp 1184 2123
all 10908
all 10909
imp 10910 1556
imp 10911 89
imp 10912 89
imp 789 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 9290 10262
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10921 10926
all 10927
spec 1628 127 2687
spec 10928 17 10929
spec 10907 5 10930
mp 10795 10931 2687
= 17 10239
imp 10933 89
imp 9272 10934
imp 10935 89
imp 10936 89
all 10937
= 577 7866
imp 10939 89
all 10940
imp 10941 89
+ 7871 142
= 17 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
imp 10950 89
imp 10877 10951
imp 10952 89
imp 10953 89
imp 789 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 7923 2123
all 10963
all 10964
imp 7919 89
imp 10965 10966
imp 10967 89
imp 10968 89
imp 789 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 3885 10262
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10977 10982
spec 10306 127 10307
spec 10983 5 10984
mp 10962 10985 2687
= 142 1
* 17 527
= 10988 1
mp 10933 2687 2687
intro 10990
intro 10991
mp 10935 2687 10992
intro 10993
dne 10994
subst 1243 17 10239 10995 6173
= 10988 10260
imp 9261 3189
imp 10998 89
imp 10999 89
imp 789 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
= 934 2478
imp 11009 89
all 11010
imp 11011 89
+ 2483 379
= 17 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 89
imp 3861 11021
imp 11022 89
imp 11023 89
imp 789 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 3885 1461
imp 11032 11033
imp 3893 2624
imp 11035 89
imp 11036 89
imp 789 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 3917 119
imp 11045 11046
all 11047
spec 11048 5 2687
spec 11034 1 11049
= 127 1118
imp 11051 89
imp 11008 11052
mp 11008 2687 2687
intro 11054
intro 11055
mp 11053 2687 11056
intro 11057
dne 11058
mp 11008 11050 11059
mp 10935 2687 9680
intro 11061
dne 11062
mp 9272 11060 11063
refl 1118
law 11065
subst 10997 5 1 11064 11066
subst 10989 10239 17 10996 11067
mp 11051 2687 2687
intro 11069
intro 11070
mp 11053 2687 11071
intro 11072
dne 11073
subst 10987 1118 17 11068 11074
mp 2162 2687 11075
intro 11076
gen 11077
mp 10938 10986 11078
intro 11079
dne 11080
mp 37 2687 11081
intro 11082
gen 11083
mp 10874 10932 11084
intro 11085
dne 11086
intro 11087
intro 11088
gen 11089
gen 11090
intro 11091
gen 11092
mp 10812 10868 11093
gen 11094
mp 1659 10781 11095
intro 11096
imp 10874 89
= 127 10239
imp 11099 89
imp 9272 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
* 578 17
s 11106
= 7 11107
imp 11108 89
all 11109
imp 11110 89
* 1 11107
+ 11112 5
= 127 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
imp 11120 89
all 11121
imp 8060 89
all 11123
imp 11124 89
all 11125
spec 350 5 2687
spec 11126 1 11127
spec 348 127 11128
= 142 10260
imp 11130 89
imp 3885 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
spec 11134 1 2687
= 142 782
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 780 11142
imp 11143 89
= 527 333
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 322 11149
imp 11150 89
= 527 1667
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 1666 11156
imp 11157 89
imp 11151 11158
imp 793 11159
all 11160
all 11161
= 184 820
imp 11163 89
all 11164
imp 11165 89
+ 825 17
= 142 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11166 11172
imp 11173 89
imp 11174 89
imp 11162 11175
imp 11176 89
imp 11177 89
imp 11144 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
spec 9270 17 2687
= 774 8141
imp 11185 89
all 11186
imp 11187 89
+ 8146 51
= 127 11189
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
imp 11188 11194
imp 11195 89
* 798 142
s 11197
= 1574 11198
imp 11199 89
all 11200
imp 11201 89
* 1 11198
+ 11203 1572
= 379 11204
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
imp 11202 11209
imp 11210 89
imp 762 11211
imp 1571 11212
all 11213
all 11214
imp 11215 11121
imp 11216 89
imp 11217 89
imp 11196 11218
imp 11219 89
spec 11181 5 2687
mp 11196 2687 2687
= 680 2476
imp 11223 89
all 11224
imp 11225 89
* 1917 379
s 11227
= 1662 11228
imp 11229 89
all 11230
imp 11231 89
* 1 11228
+ 11233 1660
= 527 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11232 11239
imp 11240 89
imp 2196 11241
imp 11226 11242
* 798 527
s 11244
= 2110 11245
imp 11246 89
all 11247
imp 11248 89
* 1 11245
+ 11250 2108
= 534 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11249 11256
imp 11257 89
imp 543 11258
imp 7923 11259
all 11260
spec 11261 5 2687
spec 11243 1 11262
+ 534 1
= 11264 2357
imp 11265 89
all 11266
imp 11267 89
+ 705 1
= 11269 5
imp 11270 89
all 11271
imp 11272 89
imp 11273 7575
imp 1080 11274
spec 9233 527 9234
spec 11275 818 11276
mp 1571 11277 2687
spec 117 527 2687
mp 11268 11278 11279
mp 7687 11263 11280
mp 762 11281 2687
intro 11282
intro 11283
gen 11284
gen 11285
mp 11215 2687 11286
mp 11120 11287 2687
intro 11288
mp 11217 11222 11289
intro 11290
mp 11220 11221 11291
intro 11292
mp 11183 11184 11293
intro 11294
mp 9272 2687 11295
* 7691 17
s 11297
= 1500 11298
imp 11299 89
all 11300
imp 11301 89
* 1 11298
+ 11303 1498
= 127 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11302 11309
imp 11310 89
= 577 11298
imp 11312 89
all 11313
imp 11314 89
+ 11303 142
= 127 11316
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 11315 11321
imp 11322 89
* 7864 127
s 11324
= 934 11325
imp 11326 89
all 11327
imp 11328 89
* 1 11325
+ 11330 379
= 142 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11329 11336
imp 11337 89
= 7 11325
imp 11339 89
all 11340
imp 11341 89
+ 11330 5
= 142 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11342 11348
imp 11349 89
imp 11350 10987
imp 11338 11351
* 7904 142
s 11353
= 184 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 17
= 379 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
= 7 11354
imp 11368 89
all 11369
imp 11370 89
+ 11359 5
= 379 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
imp 11379 119
imp 11367 11380
all 11381
= 184 399
imp 11383 89
all 11384
imp 11385 89
+ 2188 17
= 527 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
imp 11386 11392
imp 11393 89
imp 2196 119
imp 11394 11395
all 11396
all 11397
= 534 477
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 475 11403
imp 11404 89
= 534 632
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 631 11410
imp 11411 89
imp 11412 119
imp 11405 11413
all 11414
all 11415
all 11416
spec 645 17 2687
spec 11417 5 11418
spec 11398 576 11419
spec 11382 127 11420
spec 11352 10239 11421
mp 11323 11422 2687
= 934 578
imp 11424 89
all 11425
imp 11426 89
= 3316 818
imp 11428 89
all 11429
imp 11430 89
* 818 127
s 11432
= 7 11433
imp 11434 89
all 11435
imp 11436 89
* 1 11433
+ 11438 5
= 142 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11437 11444
imp 11445 89
= 1152 11325
imp 11447 89
all 11448
imp 11449 89
+ 11330 1150
= 142 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
imp 11446 11458
imp 11431 11459
imp 7687 11212
all 11461
spec 11462 142 2687
spec 11460 1 11463
spec 107 576 2687
mp 11427 11464 11465
mp 11120 11466 2687
mp 11311 11423 11467
mp 11099 11296 11468
intro 11469
mp 11102 11137 11470
intro 11471
mp 11136 2687 11472
intro 11473
gen 11474
mp 11122 11129 11475
intro 11476
dne 11477
intro 11478
mp 1555 2687 2687
intro 11480
intro 11481
mp 1557 2687 11482
intro 11483
dne 11484
mp 1555 11479 11485
intro 11486
mp 1187 2687 2687
intro 11488
intro 11489
mp 1557 2687 11490
intro 11491
dne 11492
mp 1187 11487 11493
intro 11494
mp 1558 2687 2687
intro 11496
intro 11497
mp 1560 2687 11498
intro 11499
dne 11500
mp 1558 11495 11501
intro 11502
mp 789 2687 2687
intro 11504
intro 11505
mp 1560 2687 11506
intro 11507
dne 11508
mp 789 11503 11509
intro 11510
mp 1561 11511 2687
mp 11105 2687 11512
intro 11513
gen 11514
mp 1563 2687 11515
intro 11516
dne 11517
mp 11098 2687 11518
intro 11519
gen 11520
mp 1566 2687 11521
intro 11522
dne 11523
intro 11524
gen 11525
gen 11526
gen 11527
mp 1629 11097 11528
intro 11529
= 5 51
= 17 51
= 577 8141
imp 11533 89
all 11534
imp 11535 89
+ 8146 142
= 127 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11536 11542
imp 11543 89
= 127 1
imp 8154 11545
imp 11544 11546
= 184 8103
imp 11548 89
all 11549
imp 11550 89
+ 8108 17
= 142 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
= 7 8103
imp 11560 89
all 11561
imp 11562 89
+ 8108 5
= 142 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 11563 11569
imp 11570 89
imp 11571 119
imp 11559 11572
all 11573
= 527 477
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 475 11579
imp 11580 89
= 527 632
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 631 11586
imp 11587 89
imp 11588 119
imp 11581 11589
all 11590
all 11591
all 11592
spec 645 5 2687
spec 11593 1 11594
spec 643 0 11595
spec 11574 17 11596
spec 11547 51 11597
mp 1528 11598 2687
mp 789 11599 2687
intro 11600
mp 1528 2687 2687
intro 11602
intro 11603
mp 1530 2687 11604
intro 11605
dne 11606
mp 1528 11601 11607
intro 11608
mp 1516 2687 2687
intro 11610
intro 11611
mp 1530 2687 11612
intro 11613
dne 11614
mp 1516 11609 11615
intro 11616
mp 1531 2687 2687
intro 11618
intro 11619
mp 1533 2687 11620
intro 11621
dne 11622
mp 1531 11617 11623
intro 11624
mp 1533 2687 11506
intro 11626
dne 11627
mp 789 11625 11628
intro 11629
mp 1534 11630 2687
mp 11532 2687 11631
intro 11632
gen 11633
mp 1536 2687 11634
intro 11635
dne 11636
mp 11531 2687 11637
intro 11638
gen 11639
mp 1539 2687 11640
intro 11641
dne 11642
intro 11643
gen 11644
gen 11645
mp 1543 11530 11646
intro 11647
imp 1242 206
= 9961 142
imp 11650 89
imp 1413 11651
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
imp 508 11656
imp 11657 89
imp 11649 11658
imp 11659 89
imp 11660 89
all 11661
= 1228 379
imp 11663 89
imp 438 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 240 11669
imp 11670 89
imp 1431 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
spec 1439 17 2687
spec 11676 5 11677
+ 379 1364
= 1363 11679
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
spec 11684 1 2687
+ 5 70
+ 127 10012
= 11688 11689
spec 1488 0 2687
= 1313 1
+ 163 17
= 11693 1
* 127 0
+ 142 11695
= 1 11696
= 11696 1
add0 127
law 11699
= 11696 143
refl 11689
law 11702
subst 11701 10012 0 10014 11703
subst 11698 10227 127 11700 11704
subst 11697 11689 127 11705 11703
= 5 127
imp 1242 11707
+ 253 17
= 11709 142
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 755 11714
imp 11715 89
imp 508 11716
imp 11717 89
imp 11708 11718
imp 11719 89
= 127 0
imp 11721 1262
= 162 379
imp 11723 89
imp 1454 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 374 11729
imp 11730 89
imp 11722 11731
imp 11732 89
imp 11721 5927
+ 1364 5
= 11735 379
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 1413 11740
imp 11741 89
imp 374 11742
imp 11743 89
imp 11734 11744
imp 11745 89
imp 11746 11650
imp 11733 11747
= 142 0
imp 11749 1262
+ 9307 1
= 11751 527
imp 11752 89
imp 2547 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 2042 11758
imp 11759 89
imp 11750 11760
imp 11761 89
imp 11749 5949
+ 1331 5
= 11764 527
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 1454 11769
imp 11770 89
imp 2042 11771
imp 11772 89
imp 11763 11773
imp 11774 89
imp 11775 1456
imp 11762 11776
all 11777
= 1414 534
imp 11779 89
imp 1413 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 508 11785
imp 11786 89
imp 1409 11787
imp 11788 89
= 1 527
imp 1242 11790
= 1245 534
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 438 11796
imp 11797 89
imp 508 11798
imp 11799 89
imp 11791 11800
imp 11801 89
= 1228 527
imp 11802 11803
imp 11789 11804
all 11805
all 11806
spec 1484 127 2687
spec 11807 17 11808
spec 11778 1 11809
spec 11748 5 11810
mp 11660 11811 2687
mp 11720 11812 2687
subst 11694 127 11689 11706 11813
* 1 17
+ 11815 5
= 1 11693
= 11693 42
= 253 1618
spec 66 17 2687
spec 11819 1 11820
refl 1265
law 11822
subst 11818 70 11815 11821 11823
subst 11817 1265 11816 11824 11823
+ 5 11815
= 25 42
spec 15 5 2687
spec 11827 11815 11828
= 1313 25
refl 11688
law 11831
subst 11830 70 11815 11821 11832
subst 11692 11826 11816 11829 11833
subst 11692 11816 1265 11825 11834
subst 11692 1265 11689 11814 11835
mp 11690 11691 11836
intro 11837
mp 1490 11687 11838
intro 11839
mp 11686 2687 11840
intro 11841
gen 11842
mp 11662 11678 11843
intro 11844
dne 11845
intro 11846
gen 11847
gen 11848
gen 11849
mp 1497 11648 11850
intro 11851
imp 1242 89
imp 11721 1242
+ 1445 1
= 11855 379
imp 11856 89
imp 1454 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 374 11862
imp 11863 89
imp 11854 11864
imp 11865 89
imp 11746 1418
imp 11866 11867
imp 374 11868
imp 11775 1459
imp 11762 11870
imp 2042 11871
all 11872
imp 11803 89
imp 438 11874
imp 11875 89
imp 11802 11876
imp 11789 11877
imp 508 11878
all 11879
all 11880
spec 1478 127 2687
spec 11881 17 11882
spec 11873 5 11883
spec 11869 1 11884
= 0 17
imp 11886 89
= 2 127
imp 11888 89
all 11889
imp 11890 89
spec 9992 17 9993
spec 112 17 2687
mp 11891 11892 11893
subst 206 0 17 2687 9998
mp 1242 2687 11895
intro 11896
mp 11887 11894 11897
mp 508 11885 11898
mp 1425 11899 2687
mp 1256 11900 2687
mp 1229 2687 2687
intro 11902
intro 11903
mp 1231 11901 11904
intro 11905
dne 11906
mp 1229 2687 11907
intro 11908
= 460 1
mp 1244 2687 2687
intro 11911
intro 11912
mp 1255 2687 11913
intro 11914
dne 11915
mp 1242 11916 2687
spec 3 1 2687
= 460 13
= 363 1
spec 49 5 2687
= 363 11815
refl 69
law 11923
subst 11922 17 0 2687 11924
subst 11920 9945 0 11921 11925
refl 1228
law 11927
subst 11919 69 0 11926 11928
subst 11910 2 1 11918 11929
subst 11910 1 127 11917 11930
mp 1229 2687 11931
intro 11932
mp 11853 11909 11933
intro 11934
dne 11935
intro 11936
intro 11937
gen 11938
gen 11939
gen 11940
gen 11941
mp 1485 11852 11942
intro 11943
mp 1422 2687 2687
intro 11945
intro 11946
mp 1424 2687 11947
intro 11948
dne 11949
mp 508 11950 2687
= 460 142
imp 11952 89
imp 2183 11953
imp 11954 89
+ 1364 17
= 11956 379
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 2183 11961
imp 11962 89
imp 1444 11958
imp 11964 89
* 379 142
+ 11966 1
= 11967 527
imp 11968 89
imp 2547 11969
imp 11970 89
imp 3417 89
imp 11545 11972
+ 1445 5
= 11974 379
imp 11975 89
imp 526 11976
imp 11977 89
+ 11966 17
= 11979 527
imp 11980 89
imp 965 11981
imp 11982 89
+ 1329 1
= 11984 527
imp 11985 89
imp 2547 11986
imp 11987 89
imp 6097 1462
imp 11989 89
imp 11988 11990
imp 11983 11991
* 527 379
+ 11993 127
= 11994 534
imp 11995 89
imp 6388 11996
imp 11997 89
* 527 5
+ 11999 1
= 12000 534
imp 12001 89
imp 2653 12002
imp 12003 89
= 379 5
imp 11545 89
imp 12005 12006
imp 12007 89
imp 12004 12008
imp 11998 12009
all 12010
* 534 527
+ 12012 17
= 12013 705
imp 12014 89
imp 1080 12015
imp 12016 89
+ 1798 1
= 12018 705
imp 12019 89
imp 856 12020
imp 12021 89
= 527 5
imp 12023 1462
imp 12024 89
imp 12022 12025
imp 12017 12026
all 12027
all 12028
+ 9536 17
= 12030 738
imp 12031 89
imp 2894 12032
imp 12033 89
+ 2152 1
= 12035 738
imp 12036 89
imp 2738 12037
imp 12038 89
imp 12039 1464
imp 12034 12040
all 12041
all 12042
all 12043
= 1446 1021
imp 12045 89
imp 1444 12046
imp 12047 89
= 1455 1021
imp 12049 89
imp 1454 12050
imp 12051 89
imp 12052 1464
imp 12048 12053
all 12054
all 12055
all 12056
all 12057
spec 1471 379 2687
spec 12058 142 12059
spec 12044 127 12060
spec 12029 5 12061
spec 12011 1 12062
spec 11992 17 12063
mp 11978 12064 2687
mp 11965 12065 2687
mp 3417 2687 2687
intro 12067
intro 12068
mp 11973 12066 12069
intro 12070
dne 12071
subst 11971 5 17 12072 2687
intro 12073
mp 1444 2687 2687
mp 11957 12075 2687
intro 12076
mp 11965 12074 12077
mp 1450 2687 12078
intro 12079
gen 12080
mp 11959 2687 12081
intro 12082
dne 12083
intro 12084
mp 11960 2687 2687
intro 12086
intro 12087
mp 11962 2687 12088
intro 12089
dne 12090
mp 11960 12085 12091
intro 12092
mp 2183 2687 2687
intro 12094
intro 12095
mp 11962 2687 12096
intro 12097
dne 12098
mp 2183 12093 12099
intro 12100
= 5 142
imp 11721 12102
imp 374 11963
imp 12104 89
imp 12103 12105
mp 12104 2687 2687
intro 12107
intro 12108
mp 12106 2687 12109
intro 12110
dne 12111
mp 374 12112 2687
mp 11963 12101 12113
intro 12114
mp 1415 2687 2687
intro 12116
intro 12117
mp 1417 2687 12118
intro 12119
dne 12120
mp 1415 12115 12121
intro 12122
mp 1413 2687 2687
intro 12124
intro 12125
mp 1417 2687 12126
intro 12127
dne 12128
mp 1413 12123 12129
intro 12130
mp 1418 12131 2687
mp 11955 2687 12132
intro 12133
gen 12134
mp 1420 11951 12135
intro 12136
dne 12137
intro 12138
intro 12139
intro 12140
gen 12141
gen 12142
gen 12143
gen 12144
mp 1479 11944 12145
intro 12146
= 379 208
imp 12148 89
all 12149
spec 352 142 2687
= 231 298
imp 12152 89
all 12153
imp 12154 89
= 231 576
imp 12156 89
all 12157
imp 12158 89
imp 4100 244
imp 12159 12160
imp 123 244
imp 240 12162
all 12163
spec 140 51 2687
spec 12164 183 12165
spec 12161 142 12166
imp 112 235
spec 190 0 2687
spec 12168 17 12169
mp 11891 12170 11893
mp 12155 12167 12171
intro 12075
intro 12173
mp 1449 2687 12174
intro 12175
dne 12176
mp 1444 12172 12177
mp 2042 12151 12178
= 142 17
imp 1460 89
imp 12180 12181
imp 12182 89
= 577 6
imp 12184 89
all 12185
imp 12186 89
* 208 142
+ 12188 127
= 12189 527
imp 12190 89
imp 12187 12191
imp 12192 89
* 208 17
+ 12194 5
= 12195 527
imp 12196 89
imp 188 12197
imp 12198 89
= 4103 127
imp 12200 89
all 12201
imp 12202 89
= 10493 5
imp 12204 89
all 12205
imp 12206 89
= 8 527
imp 12208 89
all 12209
imp 12210 89
= 379 1
imp 12211 12212
imp 12207 12213
spec 229 142 2687
spec 12214 17 12215
= 680 183
imp 12217 89
all 12218
imp 12219 89
+ 4221 17
= 12221 534
+ 58 142
= 12223 534
imp 12224 378
imp 12222 12225
imp 12220 12226
= 577 298
imp 12228 89
all 12229
imp 12230 89
* 183 5
+ 12232 127
= 12233 705
* 183 1
+ 12235 379
= 12236 705
imp 12237 219
imp 12234 12238
imp 12231 12239
all 12240
= 934 576
imp 12242 89
all 12243
imp 12244 89
+ 935 142
= 12246 738
= 602 738
imp 12248 219
imp 12247 12249
imp 12245 12250
all 12251
all 12252
= 584 1021
= 587 1021
imp 12255 219
imp 12254 12256
imp 582 12257
all 12258
all 12259
all 12260
= 584 794
= 587 794
imp 12263 219
imp 12262 12264
imp 582 12265
all 12266
all 12267
all 12268
all 12269
spec 596 527 2687
spec 12270 1 12271
spec 12261 5 12272
spec 12253 127 12273
spec 12241 17 12274
spec 12227 142 12275
mp 188 12276 2687
mp 12196 12277 2687
mp 12190 12278 2687
mp 12203 12216 12279
= 934 183
imp 12281 89
all 12282
imp 12283 89
+ 4282 142
= 12285 534
+ 58 17
= 12287 534
imp 12288 12211
imp 12286 12289
imp 12284 12290
= 3316 298
imp 12292 89
all 12293
imp 12294 89
+ 12232 379
= 12296 705
+ 12235 127
= 12298 705
imp 12299 219
imp 12297 12300
imp 12295 12301
all 12302
= 4718 576
imp 12304 89
all 12305
imp 12306 89
+ 935 527
= 12308 738
imp 12309 12249
imp 12307 12310
all 12311
all 12312
spec 12261 127 12272
spec 12313 5 12314
spec 12303 142 12315
spec 12291 17 12316
mp 12187 12317 2687
mp 12190 12318 2687
mp 12196 12319 2687
mp 3858 12280 12320
mp 12180 2687 12321
+ 12188 5
= 12189 12323
+ 1 142
= 12325 42
imp 12326 12180
= 10482 13
imp 12328 12005
all 12329
spec 46 127 2687
spec 12330 5 12331
spec 12327 12188 12332
= 12285 1
= 12221 12287
refl 142
law 12336
subst 5949 142 17 12321 12337
refl 12195
law 12339
subst 12335 17 142 12338 12340
= 1 12221
subst 12342 12195 527 2687 12340
subst 8632 12195 12323 12341 12343
subst 12334 527 12323 12344 2687
mp 12324 12333 12345
mp 1460 12322 12346
intro 12347
intro 12348
mp 12196 2687 2687
intro 12350
intro 12351
mp 12198 2687 12352
intro 12353
dne 12354
mp 12196 12349 12355
intro 12356
mp 188 2687 2687
intro 12358
intro 12359
mp 12198 2687 12360
intro 12361
dne 12362
mp 188 12357 12363
intro 12364
+ 1618 17
= 12366 534
imp 12367 89
imp 7575 12368
imp 12369 89
subst 12370 379 208 2687 2687
mp 12199 12365 12371
intro 12372
mp 12190 2687 2687
intro 12374
intro 12375
mp 12192 2687 12376
intro 12377
dne 12378
mp 12190 12373 12379
intro 12380
mp 12187 2687 2687
intro 12382
intro 12383
mp 12192 2687 12384
intro 12385
dne 12386
mp 12187 12381 12387
intro 12388
= 934 5
imp 12390 89
all 12391
imp 12392 89
+ 10239 142
= 12394 534
imp 12395 89
imp 12393 12396
imp 12397 89
subst 12398 379 208 2687 2687
mp 12193 12389 12399
mp 12183 2687 12400
intro 12401
gen 12402
mp 12150 12179 12403
intro 12404
dne 12405
intro 12406
intro 12407
gen 12408
gen 12409
gen 12410
gen 12411
gen 12412
gen 12413
mp 1472 12147 12414
intro 12415
= 1228 142
imp 12417 89
imp 438 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 244 12426
spec 1240 5 2687
spec 12427 1 12428
mp 244 12429 10002
imp 11662 89
imp 11721 206
imp 1459 89
all 12433
imp 12434 89
imp 374 12435
imp 12436 89
imp 12432 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
spec 12440 5 2687
imp 1418 11866
imp 1459 11762
all 12445
imp 11876 11789
all 12447
all 12448
spec 1429 127 2687
spec 12449 17 12450
spec 12446 5 12451
spec 12444 1 12452
mp 1232 12453 2687
mp 1425 12443 12454
intro 12455
mp 12442 2687 12456
intro 12457
gen 12458
mp 1234 2687 12459
intro 12460
dne 12461
mp 12431 2687 12462
intro 12463
gen 12464
mp 1237 12430 12465
intro 12466
dne 12467
mp 1438 2687 12468
intro 12469
= 0 0
imp 206 12471
* 5 0
+ 12473 1
= 12474 17
imp 12475 89
imp 394 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 244 12481
imp 12482 89
imp 12472 12483
imp 12484 89
spec 1436 0 2687
intro 9998
mp 12472 2687 12487
imp 244 9990
spec 204 0 2687
spec 12489 1 12490
mp 244 12491 2687
mp 9989 12492 9926
intro 12493
dne 12494
intro 12495
mp 12482 12488 12496
intro 12497
mp 12485 12486 12498
intro 12499
mp 1438 2687 12500
intro 12501
mp 207 12470 12502
intro 12503
dne 12504
gen 12505
gen 12506
mp 1440 12416 12507
intro 12508
spec 12489 17 12490
= 231 183
imp 12511 89
all 12512
imp 12513 89
imp 201 244
imp 12514 12515
spec 12164 208 12165
spec 12516 17 12517
spec 12168 1 12169
mp 112 12519 9995
mp 235 12518 12520
mp 438 2687 2687
intro 12522
intro 12523
mp 1231 2687 12524
intro 12525
dne 12526
mp 438 12521 12527
mp 508 12510 12528
subst 1243 17 0 2687 6173
mp 11886 12529 12530
intro 12531
dne 12532
intro 12533
mp 1409 2687 12534
spec 1419 1 2687
mp 1232 12536 2687
intro 12537
intro 12538
mp 1422 12535 12539
intro 12540
intro 12541
gen 12542
gen 12543
gen 12544
gen 12545
mp 1430 12509 12546
intro 12547
imp 512 3547
spec 12549 1 2687
+ 142 69
= 12551 9711
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
spec 1326 17 9719
+ 127 69
= 12560 9711
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
+ 127 70
= 12551 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
+ 379 163
= 12576 1486
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
+ 142 163
= 12584 9749
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
= 12576 9749
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12591 12598
imp 12583 12599
+ 527 1362
= 12601 1374
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
= 12601 1365
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 1372 12615
imp 12608 12616
all 12617
spec 1359 17 9785
spec 12618 5 12619
spec 12600 0 12620
+ 142 70
= 12560 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12591 1493
spec 1383 5 9804
spec 12630 17 12631
+ 142 1331
= 1340 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
= 70 379
imp 12641 89
all 12642
imp 12643 89
+ 142 11999
+ 17 2090
= 12645 12646
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 12591
imp 12644 12654
= 253 527
imp 12656 89
all 12657
imp 12658 89
+ 127 1798
+ 17 1800
= 12660 12661
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 1372
imp 12659 12669
all 12670
spec 1393 127 9837
spec 12671 5 12672
spec 12655 17 12673
mp 512 12674 2687
+ 379 11999
= 12676 12646
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
+ 17 11999
+ 379 2090
= 12684 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
all 12690
imp 12691 89
imp 12683 12692
+ 127 1800
= 1799 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12668 12701
all 12702
spec 1384 127 2687
spec 12703 17 12704
spec 12693 5 12705
mp 1339 12706 2687
mp 12640 12675 12707
mp 12629 12632 12708
mp 12575 12621 12709
spec 1396 5 9849
mp 283 12711 2687
mp 12567 12710 12712
mp 12558 12559 12713
mp 431 12550 12714
mp 512 12715 2687
intro 12716
intro 12717
gen 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
mp 1408 12548 12724
intro 12725
+ 0 1364
= 1363 12727
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
+ 17 11695
= 12735 1314
imp 12736 89
all 12737
imp 12738 89
spec 12732 0 2687
+ 5 10012
= 12741 9711
spec 12737 1 2687
= 12735 1
+ 0 163
= 1 12745
= 12745 1
+ 0 11815
spec 3 11815 2687
= 12745 2
refl 9711
law 12751
subst 12750 70 11815 11821 12752
subst 12747 12748 11815 12749 12753
subst 12746 9711 11815 12754 12752
subst 10005 11815 9711 12755 11821
subst 1461 70 9711 12756 10021
+ 5 0
add0 5
law 12759
= 12735 25
refl 12741
law 12762
subst 12761 10012 0 10014 12763
subst 12744 12758 5 12760 12764
subst 12744 5 9711 12757 12765
mp 12742 12743 12766
intro 12767
mp 12739 12740 12768
intro 12769
mp 12734 2687 12770
intro 12771
gen 12772
mp 1324 2687 12773
intro 12774
dne 12775
intro 12776
gen 12777
gen 12778
mp 1398 12726 12779
intro 12780
+ 127 2090
= 12645 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
+ 379 1798
= 12790 2304
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
+ 527 2152
= 12798 4142
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
* 534 363
+ 379 12806
= 12807 2304
imp 12808 89
all 12809
imp 12810 89
spec 12803 69 2687
* 527 69
+ 142 12813
* 527 70
+ 127 12815
= 12814 12816
spec 12809 70 2687
= 12807 1
* 527 17
* 12820 5
+ 142 12821
* 9496 17
+ 379 12823
= 12824 1
+ 379 12820
= 12826 1
= 12645 1
* 12820 1
+ 127 12829
* 9496 5
+ 142 12831
= 12832 1
* 1 10988
+ 12834 127
* 534 163
+ 142 12836
= 1 12837
= 12837 1
+ 127 12834
= 143 12325
spec 15 127 2687
spec 12841 12834 12842
= 12837 143
= 12836 1
* 527 11815
* 5 127
* 534 12847
= 12848 1
* 1 12820
* 5 9496
= 12851 59
= 1800 10297
spec 66 527 2687
spec 12853 17 12854
refl 12850
law 12856
subst 12852 12820 10988 12855 12857
* 10260 17
* 1150 1
* 5 1800
= 12860 12861
spec 85 527 10405
spec 12862 17 12863
* 2090 17
* 1798 127
= 12866 1618
spec 12853 1 12854
refl 12865
law 12869
subst 12867 2090 10260 12868 12870
= 1 12866
* 1798 1
* 534 59
= 12873 12874
* 2152 1
* 705 59
= 12876 12877
all 12878
spec 86 527 2687
spec 12879 1 12880
spec 12875 17 12881
subst 12872 12865 12846 12882 12870
subst 12849 12865 12859 12871 12883
subst 12849 12859 12850 12864 12884
subst 12849 12850 12834 12858 12885
= 12836 1800
refl 12815
law 12888
subst 12887 70 11815 11821 12889
subst 12845 12846 12834 12886 12890
refl 12816
law 12892
subst 12844 12815 12834 12891 12893
subst 12839 12840 12835 12843 12894
subst 12838 12816 12835 12895 12893
= 12832 143
= 12831 1
* 10988 1
* 127 534
* 12900 5
= 12901 1
* 17 10260
* 127 1150
= 12904 1
* 11815 527
* 12847 1
* 5 253
= 12907 12908
spec 85 17 10405
spec 12909 527 12910
* 70 527
* 163 534
= 12913 10297
refl 12912
law 12915
subst 12914 70 11815 11821 12916
= 1 12913
* 163 1
* 127 59
= 12919 12920
all 10419
spec 86 17 2687
spec 12922 1 12923
spec 12921 527 12924
subst 12918 12912 12903 12925 12916
subst 12905 12912 12906 12917 12926
subst 12905 12906 12834 12911 12927
* 17 2090
* 127 1798
= 12930 253
refl 12929
law 12932
subst 12931 2090 10260 12868 12933
* 12900 1
* 127 1800
= 12935 12936
spec 12922 527 12923
spec 12937 1 12938
subst 12902 12929 12903 12934 12939
subst 12902 12903 12834 12928 12940
= 12831 64
refl 12829
law 12943
subst 12942 12820 10988 12855 12944
subst 12898 12899 12834 12941 12945
refl 12830
law 12947
subst 12897 12829 12834 12946 12948
subst 12833 12840 12835 12843 12949
subst 12833 12835 12816 12896 12950
+ 142 64
= 12645 12952
= 1 9496
refl 12820
law 12955
subst 12954 12820 379 2687 12956
refl 1332
law 12958
subst 12953 379 12820 12957 12959
subst 12828 12830 12816 12951 12960
subst 12827 1332 12816 12961 2687
+ 379 11815
= 12824 12963
refl 12822
law 12965
subst 12964 12820 379 2687 12966
subst 12825 1330 12816 12962 12967
* 5 10988
+ 12969 142
= 1 12824
+ 142 12969
spec 10483 12969 10484
= 12824 4103
= 12823 1
* 10988 5
* 12900 17
= 12977 1
* 17 1498
* 17 534
* 127 12980
= 12981 1
* 5 17
* 12983 527
* 9784 1
* 17 253
= 12985 12986
all 12921
spec 86 5 2687
spec 12988 17 12989
spec 12987 527 12990
* 69 527
* 363 534
= 12993 10297
spec 11819 5 11820
refl 12992
law 12996
subst 12994 69 12983 12995 12997
= 1 12993
* 363 1
* 127 70
= 13000 13001
spec 12922 5 12923
spec 13002 527 13003
subst 12999 12992 12979 13004 12997
subst 12982 12992 12984 12998 13005
subst 12982 12984 12969 12991 13006
* 17 11999
* 534 17
* 127 13009
= 13010 253
spec 12853 5 12854
refl 13008
law 13013
subst 13011 11999 1498 13012 13014
spec 12937 5 12938
subst 12978 13008 12979 13015 13016
subst 12978 12979 12969 13007 13017
= 12823 11815
refl 12821
law 13020
subst 13019 12820 10988 12855 13021
subst 12975 12976 12969 13018 13022
subst 12974 12821 12969 13023 12966
subst 12825 12972 12970 12973 13024
subst 12971 12822 12970 13025 12966
= 12807 4103
= 12806 1
* 527 12983
* 534 9784
= 13030 1
* 5 12820
* 17 9496
= 13033 70
refl 13032
law 13035
subst 13034 12820 10988 12855 13036
* 1498 17
* 12980 1
* 17 1800
= 13039 13040
spec 12988 527 12989
spec 13041 17 13042
* 11999 17
* 13009 127
= 13045 1618
refl 13044
law 13047
subst 13046 11999 1498 13012 13048
= 1 13045
* 13009 1
* 534 70
= 13051 13052
spec 12879 5 12880
spec 13053 17 13054
subst 13050 13044 13029 13055 13048
subst 13031 13044 13038 13049 13056
subst 13031 13038 13032 13043 13057
subst 13031 13032 12969 13037 13058
= 12806 1800
refl 12813
law 13061
subst 13060 69 12983 12995 13062
subst 13028 13029 12969 13059 13063
refl 12814
law 13065
subst 13027 12813 12969 13064 13066
subst 12819 12972 12970 12973 13067
subst 12819 12970 12822 13026 13068
subst 12819 12822 12816 12968 13069
mp 12817 12818 13070
intro 13071
mp 12811 12812 13072
intro 13073
mp 12805 2687 13074
intro 13075
gen 13076
mp 1335 2687 13077
intro 13078
dne 13079
mp 12797 2687 13080
intro 13081
gen 13082
mp 1338 2687 13083
intro 13084
dne 13085
mp 12789 2687 13086
intro 13087
gen 13088
mp 1388 2687 13089
intro 13090
dne 13091
intro 13092
intro 13093
gen 13094
gen 13095
gen 13096
gen 13097
mp 1395 12781 13098
intro 13099
= 12645 12685
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
spec 13105 1 2687
= 1365 1363
spec 12635 5 2687
+ 142 9307
= 1 13111
refl 1363
law 13113
subst 13112 1363 1365 2687 13114
mp 13109 13110 13115
intro 13116
mp 12637 13108 13117
intro 13118
mp 13107 2687 13119
intro 13120
gen 13121
mp 1368 2687 13122
intro 13123
dne 13124
mp 12640 2687 13125
intro 13126
gen 13127
mp 1371 2687 13128
intro 13129
dne 13130
intro 13131
gen 13132
gen 13133
gen 13134
mp 1385 13100 13135
intro 13136
= 12676 12782
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
+ 527 1798
= 13145 2304
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
+ 534 2152
= 13153 4142
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
+ 705 2518
= 13161 4162
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
* 705 148
+ 534 13169
= 13170 4142
imp 13171 89
all 13172
imp 13173 89
spec 13166 150 2687
* 534 150
+ 527 13176
* 534 25
+ 142 13178
= 13177 13179
spec 13172 25 2687
= 13170 1
+ 527 9496
+ 13183 1798
* 705 142
+ 534 13185
* 705 17
+ 13186 13187
= 13188 1
+ 379 13009
+ 13190 1798
+ 527 9536
+ 13192 13187
= 13193 1
+ 12790 13009
+ 527 13187
+ 13196 9536
= 13197 1
+ 2304 13009
+ 379 2152
+ 13200 9536
= 13201 1
+ 12980 142
+ 10297 13203
* 705 150
+ 379 13205
= 1 13206
= 13206 1
+ 10297 12980
+ 142 13209
* 127 705
+ 1572 13211
+ 379 13212
= 13213 1
+ 142 12980
+ 10297 13215
+ 379 13211
+ 1572 13217
+ 1572 1
= 13218 13219
spec 10483 12980 10484
refl 13216
law 13222
subst 13220 13215 13203 13221 13223
+ 379 13219
+ 1572 4103
= 13225 13226
spec 10496 10297 10497
spec 13227 12980 13228
subst 13214 13216 13204 13224 13229
= 13206 4103
= 13205 1
* 534 42
+ 5 127
* 705 13234
= 13235 1
+ 1800 13009
+ 2152 9536
= 13238 1
+ 10297 13009
+ 1572 9536
= 13241 13219
* 1 705
= 857 13243
spec 66 534 2687
spec 13244 17 13245
refl 13240
law 13247
subst 13242 13009 12980 13246 13248
+ 1 9536
= 13238 13250
spec 13244 1 13245
refl 13237
law 13253
subst 13251 1800 10297 13252 13254
subst 13239 13240 13209 13249 13255
* 705 8
+ 2152 857
= 13257 13258
* 738 8
+ 2518 2520
= 13260 13261
all 13262
spec 74 534 2687
spec 13263 1 13264
spec 13259 17 13265
subst 13236 13237 13209 13256 13266
= 13205 857
spec 10505 1 10506
refl 13178
law 13270
subst 13268 25 42 13269 13271
subst 13232 13233 13209 13267 13272
refl 13179
law 13274
subst 13231 13178 13209 13273 13275
subst 13208 13210 13204 13230 13276
subst 13207 13179 13204 13277 13275
+ 10297 142
+ 13279 12980
+ 1572 379
+ 13281 13211
= 13282 1
+ 13281 1
= 13284 13226
* 17 738
+ 13286 5
+ 13287 1
+ 13286 8
= 13288 13289
all 13290
spec 23 10297 2687
spec 13291 142 13292
spec 13285 12980 13293
subst 13283 13216 13204 13224 13294
+ 13279 13009
+ 13281 9536
= 13297 13284
refl 13296
law 13299
subst 13298 13009 12980 13246 13300
= 13201 13250
= 13200 1
+ 142 10297
spec 10483 10297 10484
= 13200 4103
refl 2304
law 13307
subst 13306 1800 10297 13252 13308
subst 13303 13304 13279 13305 13309
refl 13199
law 13311
subst 13302 2304 13279 13310 13312
subst 13202 13296 13280 13301 13313
subst 13202 13280 13204 13295 13314
subst 13202 13204 13179 13278 13315
= 13197 13250
refl 13195
law 13318
subst 13317 12790 2304 2687 13319
subst 13198 13199 13179 13316 13320
+ 12980 379
+ 1150 13322
= 1 13197
+ 1150 379
+ 13325 12980
* 17 705
+ 13327 527
+ 13328 13211
= 13329 1
+ 379 12980
+ 1150 13331
+ 527 13211
+ 13327 13333
+ 13327 1
= 13334 13335
+ 1 527
= 10493 13337
spec 15 379 2687
spec 13338 12980 13339
refl 13332
law 13341
subst 13336 13331 13322 13340 13342
+ 13328 1
+ 13327 10493
= 13344 13345
+ 10663 5
+ 13347 1
+ 10663 8
= 13348 13349
all 13350
spec 23 1150 2687
spec 13351 379 13352
spec 13346 12980 13353
subst 13330 13332 13323 13343 13354
+ 13325 13009
+ 13328 9536
= 13357 13344
refl 13356
law 13359
subst 13358 13009 12980 13246 13360
= 13196 1
+ 379 1150
spec 13338 1150 13339
= 13196 10493
spec 13244 5 13245
refl 12790
law 13367
subst 13365 1798 1150 13366 13368
subst 13362 13363 13325 13364 13369
subst 13317 12790 13325 13370 13319
subst 13198 13356 13326 13361 13371
subst 13198 13326 13323 13355 13372
subst 13324 13195 13323 13373 13319
+ 13322 1150
+ 13211 527
+ 13376 13327
= 13377 1
+ 12980 13325
+ 13211 13335
+ 13211 1
+ 13327 13381
= 13380 13382
* 142 738
+ 13384 8
+ 13384 1
+ 5 13386
= 13385 13387
all 13388
spec 34 12980 2687
spec 13389 1150 13390
spec 13383 379 13391
+ 12980 13363
+ 527 13327
+ 13211 13394
= 13395 13381
refl 13393
law 13397
subst 13396 13363 13325 13364 13398
+ 13376 1
+ 13211 10493
= 13400 13401
+ 13384 5
+ 13403 1
= 13404 13385
all 13405
spec 23 12980 2687
spec 13406 379 13407
spec 13402 1150 13408
subst 13378 13393 13379 13399 13409
subst 13378 13379 13323 13392 13410
+ 13322 1798
+ 13376 13187
= 13413 13400
refl 13412
law 13415
subst 13414 1798 1150 13366 13416
+ 1 13187
= 13193 13418
= 13192 1
= 13192 10493
refl 13190
law 13422
subst 13421 13009 12980 13246 13423
subst 13420 13331 13322 13340 13424
refl 13191
law 13426
subst 13419 13190 13322 13425 13427
subst 13194 13412 13375 13417 13428
subst 13194 13375 13323 13411 13429
subst 13194 13323 13195 13374 13430
subst 13194 13195 13179 13321 13431
= 13188 13418
refl 13184
law 13434
subst 13433 13183 13190 2687 13435
subst 13189 13191 13179 13432 13436
+ 12900 527
+ 1150 13438
= 1 13188
+ 13438 1150
* 142 705
+ 13442 534
+ 13443 13327
= 13444 1
+ 1150 527
+ 12900 13446
+ 13442 13335
+ 13442 1
+ 13327 13449
= 13448 13450
* 379 738
+ 13452 8
+ 13452 1
+ 5 13454
= 13453 13455
all 13456
spec 34 12900 2687
spec 13457 1150 13458
spec 13451 527 13459
+ 527 1150
+ 12900 13461
+ 534 13327
+ 13442 13463
= 13464 13449
+ 1 534
= 11264 13466
spec 15 527 2687
spec 13467 1150 13468
refl 13462
law 13470
subst 13465 13461 13446 13469 13471
+ 13443 1
+ 13442 11264
= 13473 13474
+ 13452 5
+ 13476 1
= 13477 13453
all 13478
spec 23 12900 2687
spec 13479 527 13480
spec 13475 1150 13481
subst 13445 13462 13447 13472 13482
subst 13445 13447 13439 13460 13483
+ 13438 1798
+ 13443 13187
= 13486 13473
refl 13485
law 13488
subst 13487 1798 1150 13366 13489
= 13186 1
+ 527 12900
spec 13467 12900 13468
= 13186 11264
spec 13244 127 13245
refl 13183
law 13496
subst 13494 9496 12900 13495 13497
subst 13491 13492 13438 13493 13498
subst 13433 13183 13438 13499 13435
subst 13189 13485 13441 13490 13500
subst 13189 13441 13439 13484 13501
subst 13440 13184 13439 13502 13435
+ 1150 12900
+ 527 13504
+ 13327 13442
+ 534 13506
= 13507 1
+ 1150 13492
+ 534 13442
+ 13327 13510
= 13511 13335
refl 13509
law 13513
subst 13512 13492 13438 13493 13514
+ 534 13335
+ 13327 11264
= 13516 13517
+ 705 8
+ 5 11269
= 13519 13520
all 13521
spec 34 527 2687
spec 13522 1150 13523
spec 13518 12900 13524
subst 13508 13509 13439 13515 13525
= 13170 11264
= 13169 1
* 534 13234
* 705 10469
= 13530 1
+ 1798 9496
+ 13187 13185
= 13533 1
+ 1150 9496
+ 13327 13185
= 13536 13335
refl 13535
law 13538
subst 13537 9496 12900 13495 13539
+ 1 13185
= 13533 13541
refl 13532
law 13543
subst 13542 1798 1150 13366 13544
subst 13534 13535 13504 13540 13545
* 705 25
+ 13187 857
= 13547 13548
spec 13263 5 13264
spec 13549 127 13550
subst 13531 13532 13504 13546 13551
= 13169 857
spec 12841 5 12842
refl 13176
law 13555
subst 13553 150 13234 13554 13556
subst 13528 13529 13504 13552 13557
refl 13177
law 13559
subst 13527 13176 13504 13558 13560
subst 13182 13505 13439 13526 13561
subst 13182 13439 13184 13503 13562
subst 13182 13184 13179 13437 13563
mp 13180 13181 13564
intro 13565
mp 13174 13175 13566
intro 13567
mp 13168 2687 13568
intro 13569
gen 13570
mp 12793 2687 13571
intro 13572
dne 13573
mp 13160 2687 13574
intro 13575
gen 13576
mp 12796 2687 13577
intro 13578
dne 13579
mp 13152 2687 13580
intro 13581
gen 13582
mp 1335 2687 13583
intro 13584
dne 13585
mp 13144 2687 13586
intro 13587
gen 13588
mp 1338 2687 13589
intro 13590
dne 13591
intro 13592
intro 13593
gen 13594
gen 13595
gen 13596
gen 13597
mp 1361 13137 13598
intro 13599
+ 127 161
= 1364 13601
imp 13602 89
all 13603
imp 13604 89
= 1364 161
imp 13606 89
all 13607
imp 13608 89
= 1331 5
imp 13610 89
all 13611
imp 13612 89
= 1331 10557
imp 13614 89
all 13615
imp 13616 89
= 1331 142
imp 13618 89
all 13619
imp 13620 89
imp 13617 13621
imp 13613 13622
= 2090 18
imp 13624 89
all 13625
imp 13626 89
= 2090 17
imp 13628 89
all 13629
imp 13630 89
imp 13627 13631
imp 2094 13632
all 13633
spec 1311 127 2687
spec 13634 17 13635
spec 13623 163 13636
= 163 163
spec 13607 5 2687
refl 163
law 13640
mp 13638 13639 13641
intro 13642
mp 13609 13637 13643
= 253 1313
spec 13603 1 2687
= 1 13601
refl 1313
law 13648
subst 13647 1313 1314 2687 13649
+ 0 1362
= 1 13651
= 13651 1
+ 0 1618
spec 3 1618 2687
= 13651 2
refl 1314
law 13657
subst 13656 253 1618 10412 13658
subst 13653 13654 1618 13655 13659
subst 13652 1314 1618 13660 13658
subst 9401 1618 1314 13661 10412
subst 9401 1314 1313 13650 13662
mp 13645 13646 13663
intro 13664
mp 13605 13644 13665
mp 1389 2687 13666
intro 13667
gen 13668
mp 1317 2687 13669
intro 13670
dne 13671
mp 257 2687 13672
intro 13673
gen 13674
mp 1320 2687 13675
intro 13676
dne 13677
intro 13678
gen 13679
gen 13680
mp 1328 13600 13681
intro 13682
+ 5 17
= 253 13684
imp 13685 89
all 13686
imp 13687 89
= 1364 17
imp 13689 89
all 13690
imp 13691 89
= 1364 18
imp 13693 89
all 13694
imp 13695 89
imp 13696 2417
imp 13692 13697
= 1331 17
imp 13699 89
all 13700
imp 13701 89
= 1331 18
imp 13703 89
all 13704
imp 13705 89
imp 13706 13613
imp 13702 13707
all 13708
spec 1306 17 2687
spec 13709 1 13710
spec 13698 5 13711
mp 1302 13712 2687
spec 11827 1 11828
subst 2417 8 13 13714 2687
mp 13688 13713 13715
intro 13716
intro 13717
gen 13718
gen 13719
gen 13720
mp 1312 13683 13721
intro 13722
+ 127 17
= 1364 13724
imp 13725 89
all 13726
= 1331 127
imp 13728 89
all 13729
imp 13730 89
+ 142 127
+ 13732 1
= 13733 142
imp 13734 89
all 13735
imp 13736 89
spec 102 142 2687
subst 2094 0 17 12530 13738
intro 13739
= 128 0
imp 13741 89
all 13742
imp 13743 89
spec 1293 17 2687
+ 127 142
+ 13746 1
+ 0 142
= 13747 13748
imp 13749 89
all 13750
imp 13751 89
+ 0 5
= 10558 13753
imp 13754 89
all 13755
imp 13756 89
= 143 0
imp 13758 89
all 13759
imp 13760 89
imp 13757 13761
+ 490 1
= 13763 18
imp 13764 89
all 13765
imp 13766 89
imp 13767 4107
all 13768
spec 181 17 2687
spec 13769 0 13770
spec 13762 127 13771
= 13733 13748
imp 13773 89
all 13774
imp 13775 89
= 13747 13732
imp 13777 89
all 13778
imp 13779 89
+ 142 379
+ 13781 1
+ 379 142
= 13782 13783
imp 13784 89
all 13785
imp 13786 89
+ 13783 1
= 13788 5
imp 13789 89
all 13790
imp 13791 89
= 13782 5
imp 13793 89
all 13794
imp 13795 89
imp 13792 13796
imp 13787 13797
+ 0 127
+ 379 527
+ 13800 1
= 13801 17
imp 13802 89
all 13803
imp 13804 89
= 13801 5
imp 13806 89
all 13807
imp 13808 89
imp 123 13809
imp 13805 13810
all 13811
+ 17 127
spec 140 13813 2687
spec 13812 13724 13814
spec 13798 13799 13815
= 13813 13724
= 13746 1
imp 13818 13796
spec 125 13813 2687
spec 13819 13724 13820
= 1 13732
spec 12841 17 12842
refl 13724
law 13824
subst 13822 13724 13813 13823 13825
mp 13817 13821 13826
mp 13780 13816 13827
= 143 13748
imp 13829 89
all 13830
imp 13831 89
= 13788 379
imp 13833 89
all 13834
imp 13835 89
imp 4111 13792
imp 13836 13837
+ 527 379
+ 13839 1
= 13840 17
imp 13841 89
all 13842
imp 13843 89
= 13840 5
imp 13845 89
all 13846
imp 13847 89
imp 123 13848
imp 13844 13849
all 13850
spec 140 13724 2687
spec 13851 127 13852
spec 13838 13799 13853
mp 13737 13854 2687
= 127 13799
imp 10987 4111
spec 125 127 2687
spec 13857 13799 13858
= 1 13748
spec 3 127 2687
refl 13799
law 13862
subst 13860 13799 127 13861 13863
mp 13856 13859 13864
mp 13832 13855 13865
mp 13776 13828 13866
mp 13752 13772 13867
mp 13744 13745 13868
mp 1242 13740 13869
intro 13870
= 11984 142
imp 13872 89
all 13873
imp 13874 89
= 13733 1329
imp 13876 89
all 13877
imp 13878 89
= 13788 12820
imp 13880 89
all 13881
imp 13882 89
+ 12820 1
= 13884 5
imp 13885 89
all 13886
imp 13887 89
imp 13888 13792
imp 13883 13889
spec 13851 1364 13852
spec 13890 127 13891
= 13724 1364
= 13732 1
imp 13894 13792
spec 125 13724 2687
spec 13895 1364 13896
= 1 1329
refl 1364
law 13899
subst 13898 1364 13724 2687 13900
mp 13893 13897 13901
mp 13879 13892 13902
= 11751 142
imp 13904 89
all 13905
imp 13906 89
= 11984 9307
imp 13908 89
all 13909
imp 13910 89
= 13884 9316
imp 13912 89
all 13913
imp 13914 89
+ 9316 1
= 13916 5
imp 13917 89
all 13918
imp 13919 89
imp 13920 13888
imp 13915 13921
+ 9496 1
= 13923 17
imp 13924 89
all 13925
imp 13926 89
= 13923 5
imp 13928 89
all 13929
imp 13930 89
imp 123 13931
imp 13927 13932
all 13933
spec 140 1364 2687
spec 13934 1362 13935
spec 13922 127 13936
= 4103 379
imp 13938 89
all 13939
imp 13940 89
= 10493 527
imp 13942 89
all 13943
imp 13944 89
= 13884 11999
imp 13946 89
all 13947
imp 13948 89
imp 123 13949
imp 13945 13950
= 11264 534
imp 13952 89
all 13953
imp 13954 89
+ 13009 1
= 13956 1798
imp 13957 89
all 13958
imp 13959 89
imp 123 13960
imp 13955 13961
all 13962
= 11269 127
imp 13964 89
all 13965
imp 13966 89
+ 13187 1
= 13968 163
imp 13969 89
all 13970
imp 13971 89
imp 123 13972
imp 13967 13973
all 13974
all 13975
spec 172 142 2687
spec 13976 142 13977
spec 13963 1 13978
spec 13951 5 13979
spec 107 142 2687
mp 13941 13980 13981
imp 287 279
spec 221 5 2687
spec 13983 1 13984
mp 215 13985 2687
mp 219 13982 13986
mp 13911 13937 13987
= 1362 127
= 9307 1
imp 13990 13920
spec 125 1362 2687
spec 13991 127 13992
mp 13989 13993 2687
mp 13907 13988 13994
mp 13875 13903 13995
mp 13737 13871 13996
mp 13731 2687 13997
intro 13998
= 2090 142
imp 14000 89
all 14001
imp 14002 89
spec 14001 1 2687
= 12633 13732
+ 1 11999
= 14006 12325
= 11999 142
imp 14007 14008
+ 1 13009
= 14010 13
= 13009 5
imp 14011 14012
all 14013
spec 46 1331 2687
spec 14014 127 14015
spec 14009 142 14016
= 12676 1
+ 9307 1331
+ 9316 11999
= 14020 1
* 379 25
* 527 150
= 14023 1
= 14023 2090
refl 14022
law 14026
subst 14025 25 5 2687 14027
subst 14024 1329 13732 2687 14028
= 1 14023
* 527 128
+ 9316 2090
= 14031 14032
* 534 8
+ 1798 1800
= 14034 14035
all 14036
spec 74 379 2687
spec 14037 17 14038
spec 14033 1 14039
subst 14030 14022 14019 14040 14027
subst 14021 14022 13732 14029 14041
= 12676 14006
= 1 9316
refl 9307
law 14045
subst 14044 9307 142 2687 14046
refl 12633
law 14048
subst 14043 142 9307 14047 14049
subst 14018 14019 13732 14042 14050
mp 14005 14017 14051
mp 13728 14004 14052
intro 14053
mp 14003 2687 14054
intro 14055
gen 14056
mp 122 2687 14057
intro 14058
dne 14059
mp 13731 2687 14060
intro 14061
mp 215 13999 14062
intro 14063
dne 14064
mp 13731 2687 14065
intro 14066
gen 14067
mp 13727 2687 14068
intro 14069
dne 14070
mp 13692 2687 14071
intro 14072
gen 14073
mp 256 2687 14074
intro 14075
dne 14076
intro 14077
intro 14078
gen 14079
gen 14080
gen 14081
mp 1307 13723 14082
intro 14083
spec 229 1 2687
spec 228 0 14085
mp 1292 14086 2687
mp 112 14087 9995
intro 14088
gen 14089
mp 1294 14084 14090
intro 14091
spec 1895 1 2687
mp 431 14093 2687
mp 283 14094 2687
intro 14095
intro 14096
gen 14097
intro 14098
gen 14099
gen 14100
mp 1288 14092 14101
intro 14102
imp 1256 89
all 14104
imp 14105 89
imp 11746 89
all 14107
imp 14108 89
spec 14107 1 2687
imp 1418 11746
imp 1459 11775
all 14112
imp 11876 11802
all 14114
all 14115
spec 1260 127 2687
spec 14116 17 14117
spec 14113 5 14118
spec 14111 1 14119
mp 1232 14120 2687
mp 1256 14110 14121
intro 14122
mp 14109 2687 14123
intro 14124
gen 14125
mp 1234 2687 14126
intro 14127
dne 14128
mp 14106 2687 14129
intro 14130
gen 14131
mp 1237 12430 14132
intro 14133
dne 14134
mp 1279 2687 14135
intro 14136
= 5 5
imp 206 14138
+ 59 17
= 14140 17
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 201 14145
imp 14146 89
imp 244 14147
imp 14148 89
imp 14139 14149
imp 14150 89
spec 1277 5 2687
intro 8540
mp 14139 2687 14153
mp 14148 14154 12496
intro 14155
mp 14151 14152 14156
intro 14157
mp 1279 2687 14158
intro 14159
mp 207 14137 14160
intro 14161
dne 14162
gen 14163
gen 14164
mp 1281 14103 14165
intro 14166
mp 1244 2687 12534
mp 438 2687 12527
spec 1247 5 2687
mp 1231 2687 11904
intro 14171
dne 14172
mp 1229 14170 14173
intro 14174
mp 1249 14169 14175
intro 14176
intro 14177
mp 1253 14168 14178
intro 14179
intro 14180
gen 14181
gen 14182
gen 14183
gen 14184
mp 1261 14167 14185
intro 14186
spec 352 1 2687
mp 244 14188 2687
imp 11656 89
all 14190
imp 14191 89
imp 11669 89
all 14193
imp 14194 89
subst 1263 5 208 2687 8540
= 7 183
imp 14197 89
all 14198
imp 14199 89
+ 12235 5
= 14201 142
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14200 14206
imp 14207 89
imp 14208 89
all 14209
spec 315 1 2687
spec 314 17 14211
= 7 576
imp 14213 89
all 14214
imp 14215 89
+ 935 1
= 14217 379
imp 14218 89
imp 14216 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
= 7 578
imp 14228 89
all 14229
imp 14230 89
+ 583 1
= 14232 527
imp 14233 89
imp 14231 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
spec 14240 1 2687
imp 601 14203
imp 14244 89
spec 14222 5 2687
mp 601 2687 2687
mp 14202 14247 2687
intro 14248
mp 14245 14246 14249
intro 14250
mp 14224 14243 14251
intro 14252
mp 14242 2687 14253
intro 14254
gen 14255
mp 14204 2687 14256
intro 14257
dne 14258
intro 14259
mp 14205 2687 2687
intro 14261
intro 14262
mp 14207 2687 14263
intro 14264
dne 14265
mp 14205 14260 14266
intro 14267
mp 14200 2687 2687
intro 14269
intro 14270
mp 14207 2687 14271
intro 14272
dne 14273
mp 14200 14268 14274
intro 14275
mp 14208 14276 2687
mp 14227 2687 14277
intro 14278
gen 14279
mp 14210 14212 14280
intro 14281
dne 14282
subst 14195 208 5 14196 14283
mp 14192 2687 14284
intro 14285
gen 14286
mp 211 14189 14287
intro 14288
dne 14289
intro 14290
gen 14291
gen 14292
mp 1241 14187 14293
intro 14294
imp 1567 89
all 14296
imp 14297 89
imp 1225 14298
all 14299
imp 1540 89
all 14301
imp 14302 89
ind 1225
spec 14301 51 2687
spec 1148 1 2687
mp 1148 14305 14306
intro 14307
mp 14303 14304 14308
imp 10806 89
all 14310
imp 14311 89
spec 14310 11815 2687
* 127 527
s 14314
+ 14315 1
= 14316 7693
imp 14317 89
all 14318
imp 14319 89
+ 7698 14314
= 17 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 14328 89
imp 10784 14329
imp 14330 89
imp 14331 89
imp 789 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 1617 14340
s 12900
+ 14342 1
= 14343 1193
imp 14344 89
all 14345
imp 14346 89
+ 1198 12900
= 17 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
imp 14355 89
imp 10040 14356
imp 14357 89
imp 14358 89
imp 789 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 1689 14367
all 14368
spec 1221 17 2687
spec 14369 5 14370
spec 14341 1 14371
mp 1180 14372 2687
mp 1218 14313 14373
intro 14374
mp 14312 2687 14375
intro 14376
gen 14377
mp 1224 2687 14378
intro 14379
dne 14380
intro 14381
gen 14382
mp 14300 14309 14383
gen 14384
mp 1227 14295 14385
intro 14386
* 142 527
s 14388
+ 14389 1
= 14390 7693
imp 14391 89
all 14392
imp 14393 89
+ 7698 14388
= 17 14395
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 14394 14400
imp 14401 89
imp 14402 89
imp 10784 14403
imp 14404 89
imp 14405 89
imp 789 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
* 379 534
s 14415
+ 14416 1
= 14417 7866
imp 14418 89
all 14419
imp 14420 89
+ 7871 14415
= 17 14422
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 14421 14427
imp 14428 89
imp 14429 89
imp 10877 14430
imp 14431 89
imp 14432 89
imp 789 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14429 7896
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
all 14447
* 17 142
spec 7936 14449 7961
* 527 705
s 14451
+ 14452 1
= 14453 7906
imp 14454 89
all 14455
imp 14456 89
+ 7911 14451
= 17 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
imp 14465 89
imp 10965 14466
imp 14467 89
imp 14468 89
imp 789 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
imp 7994 814
all 14478
all 14479
* 534 738
s 14481
+ 14482 1
= 14483 8001
imp 14484 89
all 14485
imp 14486 89
+ 8006 14481
= 17 14488
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
imp 14487 14493
imp 14494 89
imp 14495 89
imp 14480 14496
imp 14497 89
imp 14498 89
imp 789 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
= 127 782
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 780 14512
imp 14513 89
= 379 2115
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 2114 14519
imp 14520 89
imp 8060 14521
imp 7923 14522
all 14523
all 14524
= 127 14458
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14457 14530
imp 14531 89
imp 14532 89
imp 14525 14533
imp 14534 89
imp 14535 89
imp 14514 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
spec 14505 5 2687
spec 14539 1 2687
= 774 8103
imp 14544 89
all 14545
imp 14546 89
+ 8108 51
= 142 14548
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 14547 14553
imp 14554 89
spec 8156 51 8157
mp 8120 14556 8159
mp 14555 14557 2687
mp 789 2687 14558
= 1662 8165
imp 14560 89
all 14561
imp 14562 89
+ 8170 1660
= 527 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
spec 8219 13243 8223
mp 8183 14572 8232
= 2110 8189
imp 14574 89
all 14575
imp 14576 89
+ 8194 2108
= 534 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 14577 14583
imp 14584 89
imp 4274 14585
imp 2894 14586
= 797 8271
imp 14588 89
all 14589
imp 14590 89
+ 8276 795
= 705 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 714 14599
imp 2463 14600
all 14601
spec 14602 5 2687
spec 14587 1 14603
mp 793 14604 2687
mp 2209 14605 8459
mp 14571 14573 14606
intro 14607
mp 793 14608 8502
mp 1674 2687 14609
intro 14610
* 17 1021
s 14612
+ 14613 1
= 14614 8507
imp 14615 89
all 14616
imp 14617 89
+ 8512 14612
= 379 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14618 14624
imp 14625 89
= 2110 8546
imp 14627 89
all 14628
imp 14629 89
+ 8551 2108
= 379 14631
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 14630 14636
imp 14637 89
subst 14638 527 1 8752 2687
subst 14626 534 5 8541 14639
mp 1674 2687 14640
intro 14641
mp 8163 14611 14642
intro 14643
dne 14644
intro 14645
intro 14646
gen 14647
gen 14648
mp 10877 2687 14649
mp 14429 14650 2687
intro 14651
mp 14432 14559 14652
intro 14653
mp 14435 14543 14654
intro 14655
mp 14541 14542 14656
intro 14657
intro 14658
mp 14442 2687 8785
intro 14660
dne 14661
mp 7895 14659 14662
intro 14663
mp 14429 2687 2687
intro 14665
intro 14666
mp 14442 2687 14667
intro 14668
dne 14669
mp 14429 14664 14670
intro 14671
mp 14443 14672 2687
mp 14507 2687 14673
intro 14674
gen 14675
mp 14445 2687 14676
intro 14677
dne 14678
mp 14477 2687 14679
intro 14680
gen 14681
mp 14448 14450 14682
intro 14683
dne 14684
intro 14685
mp 1170 2687 8815
intro 14687
dne 14688
mp 694 14686 14689
intro 14690
mp 1168 2687 2687
intro 14692
intro 14693
mp 1170 2687 14694
intro 14695
dne 14696
mp 1168 14691 14697
intro 14698
mp 1171 2687 2687
intro 14700
intro 14701
mp 1173 2687 14702
intro 14703
dne 14704
mp 1171 14699 14705
intro 14706
mp 1173 2687 11506
intro 14708
dne 14709
mp 789 14707 14710
intro 14711
mp 1174 14712 2687
mp 14441 2687 14713
intro 14714
gen 14715
mp 1176 2687 14716
intro 14717
dne 14718
mp 14414 2687 14719
intro 14720
gen 14721
mp 1179 2687 14722
intro 14723
dne 14724
intro 14725
gen 14726
gen 14727
gen 14728
mp 1222 14387 14729
intro 14730
= 51 782
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 780 14736
imp 14737 89
= 51 333
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 322 14743
imp 14744 89
s 10401
+ 14746 1
= 14747 800
imp 14748 89
all 14749
imp 14750 89
+ 805 10401
= 51 14752
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 14751 14757
imp 14758 89
imp 14745 14759
imp 1117 14760
all 14761
all 14762
imp 14738 89
imp 14763 14764
imp 14765 89
imp 14766 89
imp 14738 14767
imp 14768 89
imp 14769 89
all 14770
imp 14771 89
spec 1146 51 2687
* 51 51
s 14774
= 774 14775
imp 14776 89
all 14777
imp 14778 89
* 1 14775
+ 14780 51
= 51 14781
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
imp 14779 14786
imp 14787 89
* 183 51
s 14789
= 7 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 5
= 51 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
s 12847
+ 14804 1
* 798 51
s 14806
= 14805 14807
imp 14808 89
all 14809
imp 14810 89
* 1 14807
+ 14812 12847
= 51 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 14811 14818
imp 14819 89
imp 14803 14820
imp 1117 14821
all 14822
all 14823
imp 14788 89
imp 14824 14825
imp 14826 89
imp 14827 89
imp 14788 14828
imp 14829 89
spec 14770 51 2687
+ 773 0
= 14832 14775
spec 14777 0 2687
= 14832 1
+ 51 51
= 1 14775
= 14775 1
= 1 14836
= 14836 1
s 9165
= 14841 208
refl 14841
law 14843
subst 14842 9165 51 9178 14844
addS 51 0
law 14846
subst 14840 14841 773 14845 14847
refl 14836
law 14849
subst 14839 14836 773 14848 14850
= 14775 208
spec 56 51 2687
refl 14775
law 14854
subst 14852 14774 51 14853 14855
subst 14838 773 14836 14851 14856
subst 14837 14775 14836 14857 14855
+ 14836 0
add0 14836
law 14860
= 14832 9192
refl 14832
law 14863
subst 14862 773 14836 14851 14864
subst 14835 14859 14836 14861 14865
subst 14835 14836 14775 14858 14866
mp 14833 14834 14867
intro 14868
mp 14779 2687 14869
* 0 14775
+ 14871 51
= 51 14872
spec 14783 0 2687
= 1 14872
= 14872 1
+ 0 51
spec 3 51 2687
+ 1 51
= 14872 14879
= 14871 1
* 0 14836
spec 49 14836 2687
= 14871 48
refl 14871
law 14885
subst 14884 14775 14836 14857 14886
subst 14881 14882 0 14883 14887
refl 14872
law 14889
subst 14880 14871 0 14888 14890
subst 14876 14877 51 14878 14891
subst 14875 14872 51 14892 14890
mp 14873 14874 14893
intro 14894
mp 14785 14870 14895
intro 14896
mp 14788 2687 14897
mp 14824 2687 9246
mp 14788 14899 14897
intro 14900
mp 14827 14898 14901
intro 14902
mp 14830 14831 14903
intro 14904
mp 14772 14773 14905
intro 14906
gen 14907
mp 1149 14731 14908
intro 14909
imp 14200 986
all 14911
= 184 578
imp 14913 89
all 14914
imp 14915 89
imp 14916 1099
all 14917
all 14918
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14912 14925
imp 1109 14926
all 14927
= 7 0
imp 14929 89
all 14930
imp 14931 89
imp 526 2604
all 14933
all 14934
imp 14935 950
imp 14936 89
imp 14937 89
imp 889 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 1444 89
imp 14946 14947
imp 14948 89
imp 14949 89
imp 2655 14950
imp 14951 89
imp 14952 89
imp 3225 14953
imp 14954 89
imp 14955 89
imp 2137 14956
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
imp 14932 14967
all 14968
imp 340 2802
imp 1117 14970
all 14971
all 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
all 14977
imp 14978 89
imp 14969 14979
ind 1109
imp 9057 983
imp 1117 14982
all 14983
all 14984
imp 14985 89
all 14986
imp 14987 89
spec 14977 0 2687
imp 9121 14964
imp 1117 14990
all 14991
all 14992
spec 14986 0 2687
mp 14993 14994 9246
intro 14995
mp 14988 14989 14996
intro 14997
intro 14998
mp 14980 14981 14999
imp 302 2805
spec 15001 1 2687
= 25 183
imp 15003 89
all 15004
imp 15005 89
imp 136 201
imp 755 15007
= 680 17
imp 15009 89
all 15010
imp 15011 89
imp 123 7575
imp 15012 15013
all 15014
spec 140 208 2687
spec 15015 5 15016
spec 15008 6 15017
mp 394 15018 2687
spec 117 5 2687
mp 15006 15019 15020
mp 14200 15002 15021
intro 15022
gen 15023
mp 988 2687 15024
imp 1184 2913
all 15026
all 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 340 6583
imp 7687 15035
all 15036
all 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
imp 7263 2794
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
= 680 298
imp 15055 89
all 15056
imp 15057 89
imp 1098 89
all 15059
imp 15060 89
imp 14216 15061
spec 15062 17 2687
spec 107 183 2687
mp 15058 15063 15064
imp 340 4457
imp 7859 15066
all 15067
all 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
all 15073
imp 15074 89
imp 793 7924
all 15076
all 15077
imp 15078 89
imp 1785 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
all 15085
imp 2340 715
all 15087
all 15088
imp 15089 89
imp 6070 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 747 340
imp 698 15099
all 15100
all 15101
imp 15102 89
imp 694 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
all 15111
= 1021 707
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 704 15117
imp 15118 89
imp 15119 340
imp 698 15120
all 15121
all 15122
imp 15123 89
imp 694 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
all 15132
all 15133
spec 730 17 2687
spec 15134 5 15135
spec 15112 127 15136
spec 15098 1 15137
imp 340 4695
imp 7923 15139
all 15140
all 15141
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 793 4813
all 15149
all 15150
imp 15151 834
imp 15152 89
imp 15153 89
imp 789 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 4894
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 340 15170
imp 7994 15171
all 15172
all 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
imp 8060 4695
imp 7923 15181
all 15182
all 15183
imp 15184 89
all 15185
imp 15186 89
spec 15178 5 2687
spec 15185 1 2687
* 298 534
s 15190
= 7 15191
imp 15192 89
all 15193
imp 15194 89
* 1 15191
+ 15196 5
= 705 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15195 15202
imp 15203 89
imp 2340 4606
all 15205
all 15206
imp 15207 3189
imp 15208 89
imp 15209 89
imp 789 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 15218 4687
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 15204 15226
imp 2894 15227
imp 747 15170
imp 2463 15229
all 15230
spec 15231 5 2687
spec 15228 1 15232
mp 793 15233 2687
imp 747 2209
imp 2463 15235
all 15236
all 15237
imp 4919 543
imp 2591 15239
all 15240
all 15241
imp 639 15204
imp 2894 15243
imp 15242 15244
imp 8349 714
imp 3451 15246
all 15247
all 15248
imp 2209 747
imp 2463 15250
imp 15249 15251
all 15252
imp 8373 747
imp 526 15254
all 15255
all 15256
imp 543 4919
imp 755 15258
imp 15257 15259
all 15260
all 15261
imp 8412 8380
imp 526 15263
all 15264
all 15265
imp 8391 8349
imp 755 15267
imp 15266 15268
all 15269
all 15270
all 15271
* 183 890
s 15273
= 7 15274
imp 15275 89
all 15276
imp 15277 89
* 1 15274
+ 15279 5
= 2753 15280
imp 15281 89
all 15282
imp 15283 89
imp 15284 89
imp 15278 15285
imp 15286 89
imp 15287 543
imp 526 15288
all 15289
all 15290
imp 762 8373
imp 755 15292
imp 15291 15293
all 15294
all 15295
all 15296
all 15297
= 1049 740
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 737 15303
imp 15304 89
imp 15305 543
imp 526 15306
all 15307
all 15308
= 890 536
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 533 15314
imp 15315 89
imp 762 15316
imp 755 15317
imp 15309 15318
all 15319
all 15320
all 15321
all 15322
all 15323
spec 771 527 2687
spec 15324 379 15325
spec 15298 127 15326
spec 15272 17 15327
spec 15262 534 15328
spec 15253 5 15329
spec 15245 1 15330
mp 15238 15331 2687
mp 793 15332 2687
mp 340 15333 2687
mp 543 15234 15334
intro 15335
mp 793 15336 8502
mp 4457 2687 15337
intro 15338
imp 1571 4606
all 15340
all 15341
imp 15342 1642
imp 15343 89
imp 15344 89
imp 789 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 4662 6541
imp 15354 89
imp 15355 89
imp 889 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
= 577 2043
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 15364 15369
imp 15370 89
imp 15371 89
imp 4645 15372
imp 15373 89
imp 15374 89
imp 4643 15375
imp 15376 89
imp 15377 89
imp 15353 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 3631 4606
all 15387
all 15388
= 577 3637
imp 15390 89
all 15391
imp 15392 89
+ 3642 142
= 17 15394
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 15393 15399
imp 15400 89
imp 15401 89
imp 15389 15402
imp 15403 89
imp 15404 89
imp 789 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
imp 15413 4687
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
= 934 8579
imp 15422 89
all 15423
imp 15424 89
+ 8584 379
= 142 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15425 15431
imp 15432 89
= 3316 8606
imp 15434 89
all 15435
imp 15436 89
+ 8611 527
= 379 15438
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 15437 15443
imp 15444 89
imp 8631 12212
imp 15445 15446
spec 8664 142 8702
spec 15447 1 15448
mp 15433 15449 2687
mp 8592 15450 8751
subst 15421 142 1 15451 2687
subst 15386 534 5 8541 15452
mp 4457 2687 15453
intro 15454
mp 8163 15339 15455
intro 15456
dne 15457
intro 15458
intro 15459
gen 15460
gen 15461
mp 15069 15189 15462
intro 15463
mp 15187 15188 15464
intro 15465
intro 15466
mp 15078 2687 2687
intro 15468
intro 15469
mp 15080 2687 15470
intro 15471
dne 15472
mp 15078 15467 15473
intro 15474
mp 1785 2687 2687
intro 15476
intro 15477
mp 15080 2687 15478
intro 15479
dne 15480
mp 1785 15475 15481
intro 15482
mp 15081 15483 2687
mp 15180 2687 15484
intro 15485
gen 15486
mp 15083 2687 15487
intro 15488
dne 15489
mp 15148 2687 15490
intro 15491
gen 15492
mp 15086 15138 15493
intro 15494
dne 15495
mp 15075 2687 15496
intro 15497
gen 15498
mp 15054 15065 15499
intro 15500
dne 15501
mp 15044 2687 15502
intro 15503
gen 15504
mp 1104 2687 15505
intro 15506
dne 15507
mp 15034 2687 15508
intro 15509
gen 15510
mp 1107 15025 15511
intro 15512
dne 15513
intro 15514
intro 15515
gen 15516
mp 14928 15000 15517
gen 15518
gen 15519
gen 15520
mp 1113 14910 15521
intro 15522
imp 15204 89
all 15524
imp 747 89
all 15526
imp 15527 89
= 1021 333
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 322 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
all 15538
spec 350 527 2687
spec 15539 379 15540
spec 15528 5 15541
= 184 15191
imp 15543 89
all 15544
imp 15545 89
+ 15196 17
= 705 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15546 15552
imp 15553 89
* 576 705
s 15555
= 7 15556
imp 15557 89
all 15558
imp 15559 89
* 1 15556
+ 15561 5
= 738 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15560 15567
imp 15568 89
= 184 4553
imp 15570 89
all 15571
imp 15572 89
+ 4558 17
= 534 15574
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 15573 15579
imp 15580 89
imp 4566 119
imp 15581 15582
* 578 534
s 15584
= 184 15585
imp 15586 89
all 15587
imp 15588 89
* 1 15585
+ 15590 17
= 705 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
= 7 15585
imp 15599 89
all 15600
imp 15601 89
+ 15590 5
= 705 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15602 15608
imp 15609 89
imp 15610 119
imp 15598 15611
all 15612
* 298 705
s 15614
= 184 15615
imp 15616 89
all 15617
imp 15618 89
* 1 15615
+ 15620 17
= 738 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 15619 15626
imp 15627 89
= 7 15615
imp 15629 89
all 15630
imp 15631 89
+ 15620 5
= 738 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15632 15638
imp 15639 89
imp 15640 119
imp 15628 15641
all 15642
all 15643
= 1021 477
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 475 15649
imp 15650 89
= 1021 632
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
imp 631 15656
imp 15657 89
imp 15658 119
imp 15651 15659
all 15660
all 15661
all 15662
spec 645 379 2687
spec 15663 142 15664
spec 15644 17 15665
spec 15613 1 15666
spec 15583 5 15667
imp 15569 4566
imp 2107 15669
imp 698 8327
all 15671
spec 15672 17 2687
spec 15670 1 15673
mp 1956 15674 2687
mp 15204 15675 2687
mp 2196 15668 15676
mp 11394 15677 2687
subst 15569 1 5 15678 2687
mp 15554 2687 15679
intro 15680
gen 15681
mp 15525 15542 15682
intro 15683
dne 15684
intro 15685
intro 15686
intro 15687
gen 15688
gen 15689
gen 15690
gen 15691
gen 15692
gen 15693
gen 15694
mp 772 15523 15695
intro 15696
imp 378 283
imp 244 15698
all 15699
+ 379 17
+ 15701 1
= 15702 5
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 15700 15707
imp 15708 89
imp 15709 89
imp 244 15710
imp 15711 89
imp 15712 89
all 15713
+ 527 127
+ 15715 1
= 15716 5
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 286 15721
imp 15722 89
imp 15723 89
imp 244 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
spec 296 128 2687
spec 15729 5 15730
imp 1571 15099
all 15732
all 15733
imp 15734 89
imp 1641 15735
imp 15736 89
imp 15737 89
all 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 714 665
imp 698 15744
all 15745
all 15746
imp 15747 89
all 15748
= 8 379
imp 15750 89
all 15751
imp 15752 89
imp 15753 283
imp 244 15754
all 15755
imp 747 665
imp 1571 15757
all 15758
all 15759
imp 15760 89
all 15761
imp 15762 89
imp 12207 15763
imp 15756 15764
imp 244 15765
= 11264 5
imp 15767 89
all 15768
imp 15769 89
imp 4919 665
imp 526 15771
all 15772
all 15773
imp 15774 89
all 15775
imp 15776 89
imp 15770 15777
imp 286 15778
imp 244 15779
all 15780
= 794 536
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 533 15786
imp 15787 89
imp 15788 665
imp 526 15789
all 15790
all 15791
imp 15792 89
all 15793
imp 15794 89
imp 11273 15795
imp 286 15796
imp 244 15797
all 15798
all 15799
spec 678 142 2687
spec 15800 127 15801
spec 15781 17 15802
spec 15766 1 15803
mp 244 15804 2687
mp 15700 15805 2687
= 4103 15701
imp 15807 89
all 15808
imp 15809 89
= 10493 15715
imp 15811 89
all 15812
imp 15813 89
imp 15720 12207
imp 15814 15815
= 11264 17
imp 15817 89
all 15818
imp 15819 89
imp 123 15770
imp 15820 15821
all 15822
spec 140 142 2687
spec 15823 10557 15824
spec 15816 1 15825
= 10557 10557
spec 15808 5 2687
refl 10557
law 15829
mp 15827 15828 15830
intro 15831
mp 15810 15826 15832
mp 15706 15833 2687
mp 4111 15806 15834
imp 4919 340
imp 793 15836
all 15837
all 15838
imp 15839 89
imp 3404 15840
imp 15841 89
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
* 578 127
s 15849
= 577 15850
imp 15851 89
all 15852
imp 15853 89
* 1 15850
+ 15855 142
= 5 15856
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
imp 15854 15861
imp 15862 89
= 142 2202
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 2200 15868
imp 15869 89
= 127 2202
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 2200 15875
imp 15876 89
imp 15870 15877
imp 1571 15878
all 15879
all 15880
imp 15881 89
imp 15863 15882
imp 15883 89
imp 15884 89
all 15885
imp 15753 431
imp 244 15887
all 15888
imp 12211 512
imp 244 15890
all 15891
* 818 142
s 15893
= 184 15894
imp 15895 89
all 15896
imp 15897 89
* 1 15894
+ 15899 17
= 5 15900
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
imp 15898 15905
imp 15906 89
= 379 536
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 533 15912
imp 15913 89
imp 15914 550
imp 793 15915
all 15916
all 15917
imp 15918 89
imp 15907 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 279 15924
imp 15892 15925
imp 508 15926
imp 279 383
imp 244 15928
all 15929
= 5 11387
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 11386 15935
imp 15936 89
= 527 707
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 704 15942
imp 15943 89
= 127 707
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 704 15949
imp 15950 89
imp 15944 15951
imp 526 15952
all 15953
all 15954
imp 15955 89
imp 15937 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 378 15961
imp 15930 15962
imp 374 15963
all 15964
spec 566 1 2687
spec 565 5 15966
spec 15965 127 15967
spec 15927 17 15968
mp 240 15969 2687
mp 15889 15970 2687
= 15716 17
imp 15972 89
all 15973
imp 15974 89
= 128 15715
imp 15976 89
all 15977
imp 15978 89
+ 534 142
= 143 15980
imp 15981 89
all 15982
imp 15983 89
+ 15980 1
= 15985 5
imp 15986 89
all 15987
imp 15988 89
imp 15989 650
imp 15984 15990
spec 4114 15701 4115
spec 15991 5 15992
+ 17 379
= 15994 15701
spec 15977 379 2687
spec 10505 379 10506
mp 15995 15996 15997
intro 15998
mp 15979 15993 15999
mp 15975 16000 2687
mp 132 15971 16001
imp 8349 340
imp 2340 16003
all 16004
all 16005
imp 16006 89
imp 3328 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
spec 16013 1 2687
imp 747 15877
imp 1571 16017
all 16018
all 16019
imp 16020 89
imp 15863 16021
imp 16022 89
spec 15843 17 2687
mp 15863 2687 2687
= 379 4267
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 4265 16030
imp 16031 89
= 142 4267
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 4265 16037
imp 16038 89
imp 16032 16039
imp 1080 16040
= 379 707
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 704 16046
imp 16047 89
imp 15944 16048
imp 2340 16049
all 16050
spec 16051 5 2687
spec 16041 1 16052
mp 1571 16053 2687
* 298 738
s 16055
= 7 16056
imp 16057 89
all 16058
imp 16059 89
* 1 16056
+ 16061 5
= 1021 16062
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 16060 16067
imp 16068 89
imp 16069 16032
imp 1080 16070
imp 8349 15944
imp 2340 16072
all 16073
spec 16074 5 2687
spec 16071 1 16075
mp 1571 16076 2687
mp 747 16077 2687
mp 15870 16054 16078
intro 16079
intro 16080
gen 16081
gen 16082
mp 16020 16025 16083
intro 16084
mp 16023 16024 16085
intro 16086
mp 15845 16016 16087
intro 16088
intro 16089
mp 15881 2687 2687
intro 16091
intro 16092
mp 15883 2687 16093
intro 16094
dne 16095
mp 15881 16090 16096
intro 16097
intro 16025
intro 16099
mp 15883 2687 16100
intro 16101
dne 16102
mp 15863 16098 16103
intro 16104
mp 15884 16105 2687
mp 16015 2687 16106
intro 16107
gen 16108
mp 15886 16002 16109
intro 16110
dne 16111
mp 15848 2687 16112
intro 16113
gen 16114
mp 15749 15835 16115
intro 16116
dne 16117
intro 16118
mp 15706 2687 2687
intro 16120
intro 16121
mp 15708 2687 16122
intro 16123
dne 16124
mp 15706 16119 16125
intro 16126
mp 15700 2687 2687
intro 16128
intro 16129
mp 15708 2687 16130
intro 16131
dne 16132
mp 15700 16127 16133
intro 16134
mp 15709 2687 2687
intro 16136
intro 16137
mp 15711 2687 16138
intro 16139
dne 16140
mp 15709 16135 16141
intro 16142
mp 244 2687 2687
intro 16144
intro 16145
mp 15711 2687 16146
intro 16147
dne 16148
mp 244 16143 16149
intro 16150
mp 15712 16151 2687
mp 15743 2687 16152
intro 16153
gen 16154
mp 15714 15731 16155
intro 16156
dne 16157
gen 16158
gen 16159
gen 16160
gen 16161
mp 731 15697 16162
intro 16163
imp 714 15877
imp 2183 16165
all 16166
all 16167
imp 16168 89
all 16169
imp 16170 89
imp 279 16171
all 16172
= 25 17
imp 16174 89
all 16175
imp 16176 89
spec 16172 5 2687
spec 107 5 2687
mp 16177 16178 16179
intro 16180
= 184 576
imp 16182 89
all 16183
imp 16184 89
imp 16185 16165
all 16186
all 16187
imp 16188 89
all 16189
imp 16190 89
imp 438 16191
imp 16172 16192
all 16193
imp 1117 666
all 16195
all 16196
imp 16197 89
all 16198
imp 16199 89
imp 9220 16200
ind 16172
imp 2209 9057
imp 1117 16203
all 16204
all 16205
spec 16198 0 2687
mp 16206 16207 9246
intro 16208
intro 16209
mp 16201 16202 16210
mp 279 2687 2687
imp 747 550
imp 14916 16213
all 16214
all 16215
imp 16216 89
all 16217
imp 16218 89
imp 4274 89
all 16220
imp 714 89
all 16222
imp 16223 89
= 738 333
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
imp 322 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
all 16234
spec 350 379 2687
spec 16235 142 16236
spec 16224 5 16237
imp 4919 15951
imp 1184 16239
all 16240
all 16241
imp 16242 89
all 16243
imp 16244 89
* 576 379
s 16246
= 184 16247
imp 16248 89
all 16249
imp 16250 89
* 1 16247
+ 16252 17
= 5 16253
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 16251 16258
imp 16259 89
imp 16048 15951
imp 698 16261
all 16262
all 16263
imp 16264 89
imp 16260 16265
imp 16266 89
imp 16267 89
all 16268
imp 15753 1832
imp 244 16270
all 16271
* 578 527
s 16273
= 184 16274
imp 16275 89
all 16276
imp 16277 89
* 1 16274
+ 16279 17
= 5 16280
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
imp 16278 16285
imp 16286 89
= 527 740
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
imp 737 16292
imp 16293 89
= 127 740
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
imp 737 16299
imp 16300 89
imp 16294 16301
imp 1571 16302
all 16303
all 16304
imp 16305 89
imp 16287 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 15753 16311
imp 16272 16312
imp 2042 16313
imp 279 2551
imp 244 16315
all 16316
= 5 15547
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 15546 16322
imp 16323 89
= 534 4912
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 4910 16329
imp 16330 89
= 127 4912
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 4910 16336
imp 16337 89
imp 16331 16338
imp 526 16339
all 16340
all 16341
imp 16342 89
imp 16324 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 12211 16348
imp 16317 16349
imp 2459 16350
all 16351
= 705 536
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 533 16357
imp 16358 89
imp 16359 550
imp 526 16360
all 16361
all 16362
imp 16363 89
imp 522 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 279 16369
imp 515 16370
imp 508 16371
all 16372
all 16373
spec 566 5 2687
spec 16374 127 16375
spec 16352 17 16376
spec 16314 1 16377
mp 374 16378 2687
= 8 534
imp 16380 89
all 16381
imp 16382 89
imp 16383 1832
imp 244 16384
spec 16385 1 2687
mp 244 16386 2687
= 25 379
imp 16388 89
all 16389
imp 16390 89
imp 4111 123
imp 16391 16392
spec 140 1 2687
spec 139 127 16394
spec 16393 379 16395
mp 378 16396 2687
mp 3926 16397 2687
mp 12211 16387 16398
intro 16399
intro 16400
gen 16401
mp 386 16379 16402
= 11264 142
imp 16404 89
all 16405
imp 16406 89
imp 11273 123
imp 8488 16408
spec 139 527 16394
spec 16409 127 16410
= 7 4765
imp 16412 89
all 16413
imp 16414 89
+ 4770 5
= 705 16416
imp 16417 89
all 16418
imp 16419 89
imp 16420 89
imp 16415 16421
imp 16422 89
= 8 705
imp 16424 89
all 16425
imp 16426 89
imp 16423 16427
= 8 738
imp 16429 89
all 16430
imp 16431 89
imp 747 16432
all 16433
= 8 1021
imp 16435 89
all 16436
imp 16437 89
imp 15535 16438
all 16439
all 16440
spec 571 527 2687
spec 16441 379 16442
spec 16434 17 16443
spec 16428 1 16444
mp 4274 16445 2687
mp 16383 16411 16446
mp 16407 16447 2687
mp 378 16403 16448
imp 8349 16301
imp 7687 16450
all 16451
all 16452
imp 16453 89
all 16454
imp 16455 89
spec 16454 1 2687
= 5 379
imp 16458 89
= 527 15633
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 15632 16464
imp 16465 89
= 142 15633
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 15632 16471
imp 16472 89
imp 16466 16473
imp 2784 16474
= 379 4912
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 4910 16480
imp 16481 89
imp 16331 16482
imp 793 16483
all 16484
spec 16485 5 2687
spec 16475 1 16486
mp 698 16487 2687
* 298 1021
s 16489
= 7 16490
imp 16491 89
all 16492
imp 16493 89
* 1 16490
+ 16495 5
= 794 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16494 16501
imp 16502 89
imp 16503 16466
imp 2784 16504
imp 8373 16331
imp 793 16506
all 16507
spec 16508 5 2687
spec 16505 1 16509
mp 698 16510 2687
mp 4919 16511 2687
mp 16048 16488 16512
intro 16513
= 25 527
imp 16515 89
all 16516
imp 16517 89
spec 8490 379 8491
spec 8497 379 8498
mp 1184 16520 2687
mp 16518 16519 16521
mp 16459 16522 2687
mp 698 16514 16523
mp 15951 2687 16524
intro 16525
* 6 705
s 16527
= 184 16528
imp 16529 89
all 16530
imp 16531 89
* 1 16528
+ 16533 17
= 142 16534
imp 16535 89
all 16536
imp 16537 89
imp 16538 89
imp 16532 16539
imp 16540 89
subst 1263 5 379 2687 8540
* 818 738
s 16543
= 7 16544
imp 16545 89
all 16546
imp 16547 89
* 1 16544
+ 16549 5
= 1021 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 16548 16555
imp 16556 89
* 2357 705
s 16558
= 7 16559
imp 16560 89
all 16561
imp 16562 89
* 1 16559
+ 16564 5
= 142 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
imp 16563 16570
imp 16571 89
= 577 16544
imp 16573 89
all 16574
imp 16575 89
+ 16549 142
= 1021 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 16576 16582
imp 16583 89
* 2357 1021
s 16585
= 934 16586
imp 16587 89
all 16588
imp 16589 89
* 1 16586
+ 16591 379
= 794 16592
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 16590 16597
imp 16598 89
= 7 16586
imp 16600 89
all 16601
imp 16602 89
+ 16591 5
= 794 16604
imp 16605 89
all 16606
imp 16607 89
imp 16608 89
imp 16603 16609
imp 16610 89
imp 16611 10987
imp 16599 16612
* 2476 794
s 16614
= 184 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 17
= 2043 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
= 7 16615
imp 16629 89
all 16630
imp 16631 89
+ 16620 5
= 2043 16633
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 16632 16638
imp 16639 89
imp 16640 119
imp 16628 16641
all 16642
* 298 2043
s 16644
= 184 16645
imp 16646 89
all 16647
imp 16648 89
* 1 16645
+ 16650 17
= 890 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16649 16656
imp 16657 89
= 7 16645
imp 16659 89
all 16660
imp 16661 89
+ 16650 5
= 890 16663
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 16662 16668
imp 16669 89
imp 16670 119
imp 16658 16671
all 16672
all 16673
= 2753 477
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 475 16679
imp 16680 89
= 2753 632
imp 16682 89
all 16683
imp 16684 89
imp 16685 89
imp 631 16686
imp 16687 89
imp 16688 119
imp 16681 16689
all 16690
all 16691
all 16692
spec 645 738 2687
spec 16693 705 16694
spec 16674 379 16695
spec 16643 127 16696
spec 16613 1 16697
mp 16584 16698 2687
mp 16557 16699 2687
subst 16572 127 1 16700 2687
intro 16701
* 6 1021
s 16703
= 184 16704
imp 16705 89
all 16706
imp 16707 89
* 1 16704
+ 16709 17
= 794 16710
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 16708 16715
imp 16716 89
refl 379
law 16718
subst 11790 379 5 16542 16719
subst 16717 5 379 16720 2687
mp 16557 16702 16721
subst 16541 379 5 16542 16722
mp 15951 2687 16723
intro 16724
mp 16459 16526 16725
intro 16726
dne 16727
intro 16728
intro 16729
gen 16730
gen 16731
mp 16242 16457 16732
intro 16733
intro 16734
mp 16264 2687 2687
intro 16736
intro 16737
mp 16266 2687 16738
intro 16739
dne 16740
mp 16264 16735 16741
intro 16742
mp 16260 2687 2687
intro 16744
intro 16745
mp 16266 2687 16746
intro 16747
dne 16748
mp 16260 16743 16749
intro 16750
mp 16267 16751 2687
mp 16456 2687 16752
intro 16753
gen 16754
mp 16269 16449 16755
intro 16756
dne 16757
mp 16245 2687 16758
intro 16759
gen 16760
mp 16221 16238 16761
intro 16762
dne 16763
mp 16219 2687 16764
intro 16765
gen 16766
mp 16170 16212 16767
intro 16768
dne 16769
intro 16770
imp 201 123
imp 15006 16772
spec 139 208 16394
spec 16773 17 16774
spec 117 1 2687
mp 117 16775 16776
mp 438 16777 2687
mp 279 16771 16778
intro 16779
intro 16780
gen 16781
mp 16194 16211 16782
mp 16173 16181 16783
intro 16784
intro 16785
intro 16786
gen 16787
gen 16788
gen 16789
gen 16790
mp 679 16164 16791
intro 16792
+ 485 5
= 16794 379
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
imp 631 16799
imp 16800 89
+ 485 17
= 16802 379
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
imp 475 16807
imp 16808 89
= 680 16247
imp 16810 89
all 16811
imp 16812 89
* 16247 1
+ 16814 127
= 16815 527
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16813 16820
imp 16821 89
= 7 16247
imp 16823 89
all 16824
imp 16825 89
+ 16814 5
= 16827 527
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16826 16832
imp 16833 89
imp 16834 1461
imp 16822 16835
* 16274 1
+ 16837 17
= 16838 534
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 16278 16843
imp 16844 89
= 7 16274
imp 16846 89
all 16847
imp 16848 89
+ 16837 5
= 16850 534
imp 16851 89
all 16852
imp 16853 89
imp 16854 89
imp 16849 16855
imp 16856 89
imp 16857 119
imp 16845 16858
all 16859
= 602 705
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 601 16865
imp 16866 89
= 304 705
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 302 16872
imp 16873 89
imp 16874 119
imp 16867 16875
all 16876
all 16877
spec 621 142 2687
spec 16878 317 16879
spec 16860 5 16880
spec 16836 1 16881
+ 16252 5
= 527 16883
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16826 16888
imp 16889 89
imp 16890 16834
* 529 1
+ 16892 5
= 16893 534
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 533 16898
imp 16899 89
imp 543 16900
all 16901
= 705 333
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 322 16907
imp 16908 89
= 324 705
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 322 16914
imp 16915 89
imp 16909 16916
all 16917
all 16918
spec 626 142 2687
spec 16919 127 16920
spec 16902 17 16921
spec 16891 5 16922
mp 484 16923 2687
mp 16809 16882 16924
spec 16891 1 16922
mp 639 16926 2687
mp 16801 16925 16927
intro 16928
intro 16929
gen 16930
gen 16931
gen 16932
gen 16933
gen 16934
mp 646 16793 16935
intro 16936
mp 322 2687 2687
intro 16938
intro 16939
mp 339 2687 16940
intro 16941
dne 16942
mp 322 2687 16943
mp 337 2687 2687
intro 16945
intro 16946
mp 339 2687 16947
intro 16948
dne 16949
spec 16804 1 2687
* 443 5
+ 16952 17
= 16953 1
subst 5949 142 333 2687 12337
= 16953 42
= 485 476
spec 66 318 2687
spec 16957 1 16958
refl 324
law 16960
subst 16956 323 332 16959 16961
subst 16954 333 142 16955 16962
mp 325 16951 16963
intro 16964
mp 16806 2687 16965
intro 16966
gen 16967
mp 336 16950 16968
intro 16969
dne 16970
mp 328 16944 16971
intro 16972
intro 16973
gen 16974
gen 16975
gen 16976
gen 16977
mp 627 16937 16978
intro 16979
imp 588 89
all 16981
+ 583 17
= 584 16983
= 12325 10504
imp 16985 4703
spec 12330 17 12331
spec 16986 583 16987
+ 11106 142
= 16989 1
= 527 1
* 578 1
+ 16992 127
+ 11106 127
= 16993 16994
= 680 578
imp 16996 89
all 16997
imp 16998 89
= 577 818
imp 17000 89
all 17001
imp 17002 89
+ 1591 127
= 17004 527
+ 16992 142
= 17006 527
imp 17007 219
imp 17005 17008
imp 17003 17009
= 934 2357
imp 17011 89
all 17012
imp 17013 89
+ 819 142
= 17015 534
* 818 1
+ 17017 379
= 17018 534
imp 17019 219
imp 17016 17020
imp 17014 17021
all 17022
= 3316 2476
imp 17024 89
all 17025
imp 17026 89
+ 2358 379
= 17028 705
* 2357 1
+ 17030 17
= 17031 705
imp 17032 219
imp 17029 17033
imp 17027 17034
all 17035
all 17036
= 577 2608
imp 17038 89
all 17039
imp 17040 89
+ 2477 127
= 17042 738
* 2476 1
+ 17044 17
= 17045 738
imp 17046 219
imp 17043 17047
imp 17041 17048
all 17049
all 17050
all 17051
all 12261
spec 596 379 2687
spec 17053 142 17054
spec 17052 17 17055
spec 17037 127 17056
spec 17023 1 17057
spec 17010 5 17058
mp 16999 17059 2687
mp 588 17060 2687
mp 585 17061 2687
mp 123 9890 17062
= 934 818
imp 17064 89
all 17065
imp 17066 89
= 16989 527
= 16993 527
imp 17069 279
imp 17068 17070
imp 17067 17071
= 3316 2357
imp 17073 89
all 17074
imp 17075 89
+ 819 379
= 17077 534
+ 17017 142
= 17079 534
imp 17080 219
imp 17078 17081
imp 17076 17082
all 17083
= 4718 2476
imp 17085 89
all 17086
imp 17087 89
+ 2358 527
= 17089 705
imp 17090 17033
imp 17088 17091
all 17092
all 17093
spec 17052 127 17055
spec 17094 17 17095
spec 17084 5 17096
spec 17072 1 17097
mp 582 17098 2687
mp 585 17099 2687
mp 588 17100 2687
mp 219 17063 17101
subst 1263 5 1 17102 8540
subst 847 1 5 17103 9917
refl 16983
law 17105
subst 16995 5 1 17104 17106
= 1 17004
refl 587
law 17109
subst 17108 587 379 2687 17110
subst 16991 587 16983 17107 17111
subst 16990 379 16983 17112 2687
mp 16984 16988 17113
mp 2162 2687 17114
intro 17115
gen 17116
mp 16982 2687 17117
intro 17118
dne 17119
mp 37 2687 17120
intro 17121
gen 17122
mp 605 2687 17123
intro 17124
dne 17125
intro 17126
mp 613 2687 2687
intro 17128
intro 17129
mp 615 2687 17130
intro 17131
dne 17132
mp 613 17127 17133
intro 17134
mp 302 2687 2687
intro 17136
intro 17137
mp 615 2687 17138
intro 17139
dne 17140
mp 302 17135 17141
intro 17142
mp 616 17143 2687
intro 17144
mp 606 2687 2687
intro 17146
intro 17147
mp 608 2687 17148
intro 17149
dne 17150
mp 606 17145 17151
intro 17152
intro 14247
intro 17154
mp 608 2687 17155
intro 17156
dne 17157
mp 601 17153 17158
intro 17159
mp 609 17160 2687
intro 17161
intro 17162
gen 17163
gen 17164
gen 17165
gen 17166
mp 622 16980 17167
intro 17168
s 16989
+ 17170 1
= 17171 16989
imp 17172 89
all 17173
imp 17174 89
spec 196 584 2687
+ 17004 1
= 17177 16989
imp 17178 89
all 17179
imp 17180 89
= 17171 17004
imp 17182 89
all 17183
imp 17184 89
+ 11432 379
s 17186
+ 17187 1
* 818 17
+ 17189 142
= 17188 17190
imp 17191 89
all 17192
imp 17193 89
+ 17190 1
= 17195 5
imp 17196 89
all 17197
imp 17198 89
= 17188 5
imp 17200 89
all 17201
imp 17202 89
imp 17199 17203
imp 17194 17204
* 2357 142
+ 17206 527
s 17207
+ 17208 1
= 17209 17
imp 17210 89
all 17211
imp 17212 89
= 17209 5
imp 17214 89
all 17215
imp 17216 89
imp 123 17217
imp 17213 17218
all 17219
s 584
spec 140 17221 2687
spec 17220 587 17222
spec 17205 584 17223
+ 11106 578
+ 17225 1
= 17226 17004
imp 17227 89
all 17228
imp 17229 89
= 17171 17225
imp 17231 89
all 17232
imp 17233 89
+ 11432 818
= 17188 17235
imp 17236 89
all 17237
imp 17238 89
+ 17235 1
= 17240 5
imp 17241 89
all 17242
imp 17243 89
imp 17244 17203
imp 17239 17245
+ 583 576
spec 17220 17247 17222
spec 17246 587 17248
+ 11106 576
+ 17250 1
= 17251 17225
imp 17252 89
all 17253
imp 17254 89
= 17171 17250
imp 17256 89
all 17257
imp 17258 89
+ 11432 578
= 17188 17260
imp 17261 89
all 17262
imp 17263 89
+ 17260 1
= 17265 5
imp 17266 89
all 17267
imp 17268 89
imp 17269 17203
imp 17264 17270
+ 583 298
spec 17220 17272 17222
spec 17271 17247 17273
= 17221 17272
= 17170 1
imp 17276 17203
spec 125 17221 2687
spec 17277 17272 17278
= 1 17250
addS 583 127
law 17281
refl 17272
law 17283
subst 17280 17272 17221 17282 17284
mp 17275 17279 17285
mp 17259 17274 17286
+ 11106 1
= 17288 11106
imp 17289 89
all 17290
imp 17291 89
+ 11432 1
= 17293 11432
imp 17294 89
all 17295
imp 17296 89
+ 11432 5
= 17265 17298
imp 17299 89
all 17300
imp 17301 89
imp 12393 17302
imp 17297 17303
+ 17206 1
= 17305 17206
imp 17306 89
all 17307
imp 17308 89
+ 17206 17
+ 17310 1
+ 17206 5
= 17311 17312
imp 17313 89
all 17314
imp 17315 89
imp 123 17316
imp 17309 17317
all 17318
+ 8705 1
= 17320 127
imp 17321 89
all 17322
imp 17323 89
+ 8705 17
+ 17325 1
= 17326 150
imp 17327 89
all 17328
imp 17329 89
imp 123 17330
imp 17324 17331
all 17332
all 17333
spec 159 583 2687
spec 17334 583 17335
spec 17319 298 17336
spec 17304 576 17337
spec 107 583 2687
mp 17292 17338 17339
mp 582 17340 2687
mp 17255 17287 17341
mp 17234 17249 17342
+ 1591 1
= 17344 17004
imp 17345 89
all 17346
imp 17347 89
= 17226 1591
imp 17349 89
all 17350
imp 17351 89
= 17240 17189
imp 17353 89
all 17354
imp 17355 89
+ 17189 1
= 17357 5
imp 17358 89
all 17359
imp 17360 89
imp 17361 17244
imp 17356 17362
+ 17206 2357
+ 17364 1
= 17365 17
imp 17366 89
all 17367
imp 17368 89
= 17365 5
imp 17370 89
all 17371
imp 17372 89
imp 123 17373
imp 17369 17374
all 17375
spec 140 17247 2687
spec 17376 586 17377
spec 17363 587 17378
* 578 183
+ 17380 1
= 17381 1591
imp 17382 89
all 17383
imp 17384 89
= 17226 17380
imp 17386 89
all 17387
imp 17388 89
* 818 298
= 17240 17390
imp 17391 89
all 17392
imp 17393 89
+ 17390 1
= 17395 5
imp 17396 89
all 17397
imp 17398 89
imp 17399 17244
imp 17394 17400
* 576 6
spec 17376 17402 17377
spec 17401 586 17403
= 17247 17402
= 17225 1
imp 17406 17244
spec 125 17247 2687
spec 17407 17402 17408
= 1 17380
mulS 576 5
law 17411
refl 17402
law 17413
subst 17410 17402 17247 17412 17414
mp 17405 17409 17415
mp 17389 17404 17416
= 17395 819
imp 17418 89
all 17419
imp 17420 89
imp 7575 17421
imp 11431 17422
= 4718 2357
imp 17424 89
all 17425
imp 17426 89
* 2357 17
+ 17428 1
= 17429 2358
imp 17430 89
all 17431
imp 17432 89
imp 123 17433
imp 17427 17434
all 17435
= 3455 127
imp 17437 89
all 17438
imp 17439 89
* 2476 17
+ 17441 1
= 17442 163
imp 17443 89
all 17444
imp 17445 89
imp 123 17446
imp 17440 17447
all 17448
all 17449
spec 172 576 2687
spec 17450 576 17451
spec 17436 6 17452
spec 17423 1 17453
mp 11427 17454 11465
mp 201 17455 2687
mp 17385 17417 17456
mp 17352 17379 17457
= 587 587
spec 17346 17 2687
mp 17459 17460 17110
intro 17461
mp 17348 17458 17462
mp 17230 17343 17463
mp 17185 17224 17464
= 587 584
= 17004 1
imp 17467 17199
spec 125 587 2687
spec 17468 584 17469
= 1 16989
refl 584
law 17472
subst 17471 584 379 2687 17473
subst 17467 379 584 17474 2687
mp 17466 17470 17475
mp 17181 17465 17476
mp 17175 17176 17477
intro 17478
imp 219 89
spec 574 1 2687
spec 573 5 17481
mp 17480 17482 2687
mp 201 17479 17483
intro 17484
dne 17485
intro 17486
intro 17487
intro 17488
gen 17489
gen 17490
gen 17491
gen 17492
gen 17493
gen 17494
mp 597 17169 17495
intro 17496
imp 847 89
spec 225 1 2687
spec 224 5 17499
mp 219 17500 13986
imp 1461 136
spec 125 5 2687
spec 17502 1 17503
subst 847 1 5 2687 9917
mp 119 17504 17505
mp 123 2687 17506
intro 17507
mp 17498 17501 17508
intro 17509
gen 17510
gen 17511
mp 575 17497 17512
intro 17513
+ 5 332
= 17515 142
spec 16389 332 2687
* 5 443
+ 17 17518
= 17519 1
spec 11827 332 11828
subst 17520 333 142 16955 17521
mp 17516 17517 17522
intro 17523
mp 16391 2687 17524
intro 17525
gen 17526
mp 336 16950 17527
intro 17528
dne 17529
intro 17530
gen 17531
gen 17532
gen 17533
gen 17534
mp 572 17514 17535
intro 17536
* 4283 1
* 16247 17
s 17539
= 17538 17540
imp 17541 89
all 17542
imp 17543 89
imp 1413 17544
all 17545
imp 17546 89
all 17547
imp 219 383
imp 244 17549
all 17550
* 6 527
s 17552
* 17553 1
* 4261 17
s 17555
= 17554 17556
imp 17557 89
all 17558
imp 17559 89
imp 438 17560
all 17561
imp 17562 89
all 17563
imp 17564 89
imp 17551 17565
imp 374 17566
spec 457 17 2687
spec 17567 5 17568
mp 508 17569 2687
mp 515 17570 2687
+ 16252 127
= 5 17572
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 16813 17577
imp 17578 89
imp 714 15951
imp 698 17580
all 17581
all 17582
imp 17583 89
imp 17579 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
s 16952
* 442 379
+ 17591 17
* 17590 17592
+ 379 17593
= 17594 477
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 475 17599
imp 17600 89
* 16274 127
s 17602
* 16273 534
+ 17604 142
* 17603 17605
+ 534 17606
= 17607 536
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 533 17612
imp 17613 89
imp 543 17614
imp 526 17615
all 17616
all 17617
imp 17618 89
imp 17601 17619
imp 17620 89
s 323
* 317 142
+ 17623 5
* 17622 17624
+ 142 17625
spec 17587 17626 2687
= 25 442
imp 17628 89
all 17629
imp 17630 89
imp 136 8496
spec 190 5 2687
spec 17632 317 17633
= 143 442
imp 17635 89
all 17636
imp 17637 89
= 25 142
imp 17639 89
all 17640
imp 17641 89
imp 4111 136
imp 3858 17643
= 143 17
imp 17645 89
all 17646
imp 17647 89
imp 123 650
imp 17648 17649
all 17650
spec 140 5 2687
spec 17651 127 17652
spec 17644 317 17653
mp 17642 17654 2687
+ 8125 1
= 17656 442
imp 17657 89
all 17658
imp 17659 89
= 143 8125
imp 17661 89
all 17662
imp 17663 89
* 51 379
= 4103 17665
imp 17666 89
all 17667
imp 17668 89
+ 17665 1
= 17670 5
imp 17671 89
all 17672
imp 17673 89
imp 17674 4111
imp 17669 17675
= 10493 17
imp 17677 89
all 17678
imp 17679 89
imp 123 12207
imp 17680 17681
all 17682
spec 140 127 2687
spec 17683 8102 17684
spec 17676 317 17685
= 127 8102
spec 13857 8102 13858
= 1 8125
spec 56 127 2687
refl 8102
law 17691
subst 17689 8102 127 17690 17692
mp 17687 17688 17693
mp 17664 17686 17694
= 143 142
imp 17696 89
all 17697
imp 17698 89
= 17670 583
imp 17700 89
all 17701
imp 17702 89
imp 4111 17703
imp 12159 17704
= 231 578
imp 17706 89
all 17707
imp 17708 89
+ 8140 1
= 17710 1591
imp 17711 89
all 17712
imp 17713 89
imp 123 17714
imp 17709 17715
all 17716
= 17710 163
imp 17718 89
all 17719
imp 17720 89
imp 123 17721
imp 508 17722
all 17723
all 17724
spec 172 51 2687
spec 17725 183 17726
spec 17717 127 17727
spec 17705 127 17728
spec 235 17 2687
mp 12155 17729 17730
spec 107 127 2687
mp 17699 17731 17732
mp 17660 17695 17733
mp 17638 17655 17734
mp 17631 17634 17735
mp 475 2687 17736
* 1 17624
+ 17738 142
* 17739 318
+ 17740 5
= 17626 17741
spec 17596 17739 2687
s 485
* 17744 17592
+ 379 17745
* 1 17592
+ 17747 379
* 17748 443
+ 17749 17
= 17746 17750
s 16814
* 16246 527
+ 17753 5
* 17752 17754
+ 527 17755
* 1 17754
+ 17757 527
* 17758 16247
+ 17759 5
= 17756 17760
all 17761
s 16837
* 16273 17
+ 17764 5
* 17763 17765
+ 17 17766
* 1 17765
+ 17768 17
* 17769 16274
+ 17770 5
= 17767 17771
all 17772
all 17773
spec 470 317 2687
spec 17774 142 17775
spec 17762 5 17776
spec 17751 1 17777
mp 17742 17743 17778
intro 17779
mp 17598 17737 17780
intro 17781
mp 17601 2687 17782
= 16892 17606
imp 17784 89
all 17785
imp 17786 89
* 15191 1
= 17788 5
imp 17789 89
all 17790
imp 17791 89
+ 705 5
= 17793 15547
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 15546 17798
imp 17799 89
imp 17792 17800
imp 15554 17801
+ 17753 127
* 17540 17803
= 184 15556
imp 17805 89
all 17806
imp 17807 89
+ 15561 17
= 738 17809
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
imp 17808 17814
imp 17815 89
* 15556 1
= 17817 5
imp 17818 89
all 17819
imp 17820 89
+ 738 5
= 17822 17809
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
imp 17808 17827
imp 17828 89
imp 17821 17829
imp 17816 17830
all 17831
= 184 16056
imp 17833 89
all 17834
imp 17835 89
+ 16061 17
= 1021 17837
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
imp 17836 17842
imp 17843 89
* 16056 1
= 17845 5
imp 17846 89
all 17847
imp 17848 89
+ 1021 5
= 17850 17837
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
imp 17836 17855
imp 17856 89
imp 17849 17857
imp 17844 17858
all 17859
all 17860
= 794 477
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 475 17866
imp 17867 89
+ 794 5
= 17869 477
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
imp 475 17874
imp 17875 89
imp 489 17876
imp 17868 17877
all 17878
all 17879
all 17880
spec 503 527 2687
spec 17881 379 17882
spec 17861 5 17883
spec 17832 1 17884
spec 17802 17804 17885
mp 543 17886 2687
= 16892 17603
imp 17888 89
all 17889
imp 17890 89
* 818 534
s 17892
* 17893 142
s 17894
= 17788 17895
imp 17896 89
all 17897
imp 17898 89
* 17895 5
= 17788 17900
imp 17901 89
all 17902
imp 17903 89
imp 17899 17904
= 17817 17
imp 17906 89
all 17907
imp 17908 89
= 17817 69
imp 17910 89
all 17911
imp 17912 89
imp 17909 17913
all 17914
spec 264 4283 2687
spec 17915 17540 17916
spec 17905 17803 17917
* 6 534
s 17919
* 17920 1
= 17921 17895
imp 17922 89
all 17923
imp 17924 89
imp 2547 17925
spec 17926 5 2687
mp 526 17927 2687
mp 17891 17918 17928
mp 17787 17887 17929
intro 17930
intro 17931
gen 17932
gen 17933
mp 17618 17783 17934
intro 17935
mp 17621 17627 17936
intro 17937
mp 17589 2687 17938
intro 17939
gen 17940
mp 17548 17571 17941
intro 17942
dne 17943
intro 17944
intro 17945
intro 17946
gen 17947
gen 17948
gen 17949
gen 17950
mp 567 17537 17951
intro 17952
mp 475 2687 2687
intro 17954
intro 17955
mp 483 2687 17956
intro 17957
dne 17958
mp 475 2687 17959
mp 481 2687 2687
intro 17961
intro 17962
mp 483 2687 17963
intro 17964
dne 17965
+ 527 17
= 17967 17572
imp 17968 89
all 17969
imp 17970 89
= 16814 17
imp 17972 89
all 17973
+ 534 127
+ 16279 142
= 17975 17976
imp 17977 89
all 17978
imp 17979 89
* 8 16247
+ 17981 127
= 17967 17982
spec 17978 8 2687
* 18 16274
+ 17985 142
= 10504 17986
* 5 16247
+ 17988 127
= 1 534
refl 527
law 17991
subst 17990 527 17989 2687 17992
* 17 16274
+ 17994 142
+ 17995 1
= 17996 17986
* 16274 5
= 1 17998
refl 16814
law 18000
subst 17999 16814 17 2687 18001
subst 1243 17 16814 18002 6173
+ 17995 17998
= 18004 1
* 1 9721
* 5 9721
+ 1118 127
+ 18007 18008
+ 5 18009
+ 10239 18010
+ 18006 18011
+ 1 18012
= 1 17986
= 17986 1
+ 18007 1118
+ 5 18016
+ 10239 18017
+ 18006 18018
+ 1 18019
+ 18020 127
* 5 9739
* 17 9739
+ 18023 10988
+ 17 18024
+ 1498 18025
+ 18022 18026
+ 5 18027
+ 18028 142
= 18029 1
+ 18019 127
+ 1 18031
+ 18027 142
+ 5 18033
= 18034 8
= 18033 1
+ 18018 127
+ 18006 18037
+ 18026 142
+ 18022 18039
+ 18022 1
= 18040 18041
= 18039 1
+ 18017 127
+ 10239 18044
+ 18025 142
+ 1498 18046
+ 1498 1
= 18047 18048
= 18046 1
+ 18016 127
+ 5 18051
+ 18024 142
+ 17 18053
= 18054 25
+ 18024 1
+ 10988 1
+ 18023 18057
= 18056 18058
* 527 534
* 127 18060
+ 18061 5
+ 18062 1
+ 18061 8
= 18063 18064
all 18065
spec 23 18007 2687
spec 18066 1118 18067
spec 18059 127 18068
refl 18052
law 18070
subst 18055 18051 18009 18069 18071
+ 18025 1
+ 17 18056
= 18073 18074
+ 127 8
= 174 18076
all 18077
spec 23 5 2687
spec 18078 18016 18079
spec 18075 127 18080
subst 18050 18052 18010 18072 18081
refl 18045
law 18083
subst 18049 18044 18010 18082 18084
+ 18026 1
+ 1498 18073
= 18086 18087
+ 12980 5
+ 18089 1
+ 12980 8
= 18090 18091
all 18092
spec 23 10239 2687
spec 18093 18017 18094
spec 18088 127 18095
subst 18043 18045 18011 18085 18096
refl 18038
law 18098
subst 18042 18037 18011 18097 18099
+ 18027 1
+ 18022 18086
= 18101 18102
* 17 18060
+ 18104 5
+ 18105 1
+ 18104 8
= 18106 18107
all 18108
spec 23 18006 2687
spec 18109 18018 18110
spec 18103 127 18111
subst 18036 18038 18012 18100 18112
refl 18032
law 18114
subst 18035 18031 18012 18113 18115
+ 18028 1
+ 5 18101
= 18117 18118
spec 23 1 2687
spec 22 18019 18120
spec 18119 127 18121
subst 18030 18032 18013 18116 18122
= 17986 12325
= 17985 1
+ 9721 379
+ 51 18126
* 13 18127
+ 9739 527
+ 51 18129
* 13684 18130
= 18131 1
+ 18006 10239
+ 1 18133
+ 18134 18017
+ 18022 1498
+ 5 18136
+ 18137 18025
= 18138 1
+ 18133 18017
+ 1 18140
+ 18136 18025
+ 5 18142
= 18143 8
+ 18136 1
+ 18022 18048
= 18145 18146
spec 18109 10239 18110
spec 18147 18017 18148
refl 18141
law 18150
subst 18144 18140 18019 18149 18151
+ 18137 1
+ 5 18145
= 18153 18154
spec 22 18133 18120
spec 18155 18017 18156
subst 18139 18141 18020 18152 18157
* 1 18127
* 5 18127
+ 18159 18160
* 5 18130
* 17 18130
+ 18162 18163
= 18164 1
+ 18134 18160
+ 18137 18163
= 18167 18153
= 18163 1
* 5 51
* 5 18126
+ 18170 18171
* 17 51
* 17 18129
+ 18173 18174
= 18175 1
+ 5 18171
+ 17 18174
= 18178 25
+ 9739 1
* 17 18180
+ 18023 70
= 18181 18182
* 127 8
+ 163 253
= 18184 18185
all 18186
spec 74 5 2687
spec 18187 9721 18188
spec 18183 379 18189
refl 18177
law 18191
subst 18179 18171 18016 18190 18192
+ 1 18174
= 18175 18194
refl 18172
law 18196
subst 18195 18170 5 10207 18197
subst 18176 18177 18017 18193 18198
* 17 231
+ 18173 70
= 18200 18201
spec 18187 51 18188
spec 18202 18126 18203
subst 18169 18172 18017 18199 18204
refl 18166
law 18206
subst 18168 18160 18017 18205 18207
+ 1 18163
= 18164 18209
= 18162 1
* 1 18126
+ 52 18212
* 5 18129
+ 18170 18214
= 18215 1
+ 1 18212
+ 5 18214
= 18218 8
* 5 18180
+ 18022 59
= 18220 18221
spec 74 1 2687
spec 73 9721 18223
spec 18222 379 18224
refl 18217
law 18226
subst 18219 18212 18133 18225 18227
+ 1 18214
= 18215 18229
spec 53 1 2687
refl 18213
law 18232
subst 18230 52 1 18231 18233
subst 18216 18217 18134 18228 18234
* 5 231
+ 18170 59
= 18236 18237
spec 73 51 18223
spec 18238 18126 18239
subst 18211 18213 18134 18235 18240
refl 18161
law 18242
subst 18210 18159 18134 18241 18243
subst 18165 18166 18135 18208 18244
* 13684 1
+ 59 70
= 18246 18247
spec 80 1 2687
spec 79 5 18249
spec 18248 18127 18250
subst 18132 18161 18135 18245 18251
subst 18132 18135 18020 18158 18252
* 13 16247
* 13684 16274
= 18255 18246
= 16274 1
+ 18126 51
+ 18129 51
= 18259 1
+ 51 379
+ 9721 18261
+ 9739 231
+ 51 18180
= 18263 18264
+ 18060 8
+ 18060 1
+ 5 18267
= 18266 18268
all 18269
spec 34 9721 2687
spec 18270 51 18271
spec 18265 379 18272
+ 9721 10547
+ 527 51
+ 9739 18275
= 18276 18180
spec 13338 51 13339
refl 18274
law 18279
subst 18277 10547 18261 18278 18280
+ 18129 1
+ 9739 10493
= 18282 18283
+ 18060 5
+ 18285 1
= 18286 18266
all 18287
spec 23 9721 2687
spec 18288 379 18289
spec 18284 51 18290
subst 18260 18274 18262 18281 18291
subst 18260 18262 18127 18273 18292
s 18126
= 1 18259
+ 18126 0
s 18296
+ 18129 0
s 18298
= 18299 208
add0 18126
law 18301
refl 18297
law 18303
subst 18300 18296 18126 18302 18304
addS 18126 0
law 18306
subst 18260 18297 18294 18305 18307
refl 18258
law 18309
subst 18295 18258 18294 18308 18310
= 16274 208
= 16273 1
* 10533 379
* 18261 527
= 18315 1
+ 379 9721
spec 13338 9721 13339
+ 17665 9721
* 51 527
+ 18320 9739
+ 1 9739
= 18321 18322
spec 56 379 2687
refl 18319
law 18325
subst 18323 17665 379 18324 18326
* 18261 1
+ 55 1331
= 18328 18329
+ 51 5
* 18331 1
+ 55 59
= 18332 18333
all 18334
spec 80 51 2687
spec 18335 142 18336
spec 18330 379 18337
subst 18316 18319 18317 18327 18338
subst 18316 18317 18126 18318 18339
= 16273 10260
= 578 1
= 1 10547
= 10547 1
+ 142 0
s 18345
= 10118 208
add0 142
law 18348
refl 18346
law 18350
subst 18347 18345 142 18349 18351
addS 142 0
law 18353
subst 18344 18346 576 18352 18354
refl 10545
law 18356
subst 18343 10545 576 18355 18357
subst 18342 10545 10533 10550 18358
refl 16246
law 18360
subst 18341 576 10533 18359 18361
subst 18313 18314 18126 18340 18362
refl 16247
law 18364
subst 18312 16246 18126 18363 18365
subst 18257 18294 18258 18311 18366
subst 18257 18258 18127 18293 18367
refl 18254
law 18369
subst 18256 16247 18127 18368 18370
= 17985 16279
refl 17981
law 18373
subst 18372 8 13 13714 18374
subst 18125 18254 18128 18371 18375
subst 18125 18128 18020 18253 18376
refl 17982
law 18378
subst 18124 17981 18020 18377 18379
subst 18015 18021 18013 18123 18380
subst 18014 17982 18013 18381 18379
+ 18010 18134
+ 10988 142
+ 18023 18384
+ 17 18385
+ 18386 18137
= 18387 1
+ 10239 18009
+ 18006 18389
+ 1 18390
+ 5 18391
+ 1498 18385
+ 18022 18393
+ 5 18394
+ 17 18395
= 18396 1
+ 5 18390
+ 1 18398
+ 17 18394
+ 5 18400
= 18401 8
= 18400 1
+ 5 18389
+ 18006 18404
+ 17 18393
+ 18022 18406
= 18407 18041
+ 17 18048
+ 1498 25
= 18409 18410
+ 5 128
= 18076 18412
all 18413
spec 34 5 2687
spec 18414 10239 18415
spec 18411 18009 18416
refl 18405
law 18418
subst 18408 18404 18011 18417 18419
+ 17 18041
+ 18022 25
= 18421 18422
spec 18414 18006 18415
spec 18423 18389 18424
subst 18403 18405 18012 18420 18425
refl 18399
law 18427
subst 18402 18398 18012 18426 18428
spec 18414 1 18415
spec 32 18390 18430
subst 18397 18399 18013 18429 18431
+ 18009 18134
+ 5 18433
+ 18385 18137
+ 17 18435
= 18436 25
= 18435 1
+ 10239 18008
+ 18006 18439
+ 1 18440
+ 18007 18441
+ 1498 18384
+ 18022 18443
+ 5 18444
+ 18023 18445
= 18446 1
+ 18007 18440
+ 1 18448
+ 18023 18444
+ 5 18450
= 18451 8
= 18450 1
+ 18007 18439
+ 18006 18454
+ 18023 18443
+ 18022 18456
= 18457 18041
+ 18023 18048
+ 18023 1
+ 1498 18460
= 18459 18461
+ 18061 1
+ 5 18463
= 18064 18464
all 18465
spec 34 18007 2687
spec 18466 10239 18467
spec 18462 18008 18468
refl 18455
law 18470
subst 18458 18454 18389 18469 18471
+ 18023 18041
+ 18022 18460
= 18473 18474
spec 18466 18006 18467
spec 18475 18439 18476
subst 18453 18455 18390 18472 18477
refl 18449
law 18479
subst 18452 18448 18390 18478 18480
+ 18023 8
+ 5 18460
= 18482 18483
spec 18466 1 18467
spec 18484 18440 18485
subst 18447 18449 18391 18481 18486
+ 18008 18134
+ 18007 18488
+ 18384 18137
+ 18023 18490
= 18491 18460
= 18490 1
+ 10239 127
+ 18006 18494
+ 1 18495
+ 1118 18496
+ 1498 142
+ 18022 18498
+ 5 18499
+ 10988 18500
= 18501 1
+ 1118 18495
+ 1 18503
+ 10988 18499
+ 5 18505
= 18506 8
= 18505 1
+ 1118 18494
+ 18006 18509
+ 10988 18498
+ 18022 18511
= 18512 18041
+ 10988 18048
+ 1498 18057
= 18514 18515
+ 12900 8
+ 12900 1
+ 5 18518
= 18517 18519
all 18520
spec 34 1118 2687
spec 18521 10239 18522
spec 18516 127 18523
refl 18510
law 18525
subst 18513 18509 18439 18524 18526
+ 10988 18041
+ 18022 18057
= 18528 18529
spec 18521 18006 18522
spec 18530 18494 18531
subst 18508 18510 18440 18527 18532
refl 18504
law 18534
subst 18507 18503 18440 18533 18535
+ 10988 8
+ 5 18057
= 18537 18538
spec 18521 1 18522
spec 18539 18495 18540
subst 18502 18504 18441 18536 18541
+ 127 18134
+ 1118 18543
+ 142 18137
+ 10988 18545
= 18546 18057
= 18545 1
+ 127 18133
+ 1 18549
+ 142 18136
+ 5 18551
= 18552 8
= 18551 1
+ 127 10239
+ 18006 18555
+ 142 1498
+ 18022 18557
= 18558 18041
spec 12841 10239 12842
refl 18556
law 18561
subst 18559 18555 18494 18560 18562
+ 142 18041
+ 18022 143
= 18564 18565
+ 379 8
+ 5 4103
= 18567 18568
all 18569
spec 34 127 2687
spec 18570 18006 18571
spec 18566 10239 18572
subst 18554 18556 18495 18563 18573
refl 18550
law 18575
subst 18553 18549 18495 18574 18576
spec 18570 1 18571
spec 10540 18133 18578
subst 18548 18550 18496 18577 18579
refl 18544
law 18581
subst 18547 18543 18496 18580 18582
+ 18384 1
+ 10988 143
= 18584 18585
+ 12900 5
+ 18587 1
= 18588 18517
all 18589
spec 23 1118 2687
spec 18590 127 18591
spec 18586 18134 18592
subst 18493 18544 18497 18583 18593
subst 18493 18497 18441 18542 18594
refl 18489
law 18596
subst 18492 18488 18441 18595 18597
+ 18385 1
+ 18023 18584
= 18599 18600
spec 18066 18008 18067
spec 18601 18134 18602
subst 18438 18489 18442 18598 18603
subst 18438 18442 18391 18487 18604
refl 18434
law 18606
subst 18437 18433 18391 18605 18607
+ 18386 1
+ 17 18599
= 18609 18610
spec 18078 18009 18079
spec 18611 18134 18612
subst 18388 18434 18392 18608 18613
subst 18388 18392 18013 18432 18614
+ 18010 16814
+ 18386 17998
= 18617 18609
= 17998 1
* 18127 1
* 18130 5
= 18621 1
* 18126 1
+ 55 18623
* 18129 5
+ 775 18625
= 18626 1
+ 1 18623
+ 5 18625
= 18629 8
= 18625 1
* 9721 1
+ 18632 1331
* 9739 5
+ 18634 11999
= 18635 1
+ 18006 1331
+ 18022 11999
= 18638 18041
= 2090 10260
spec 66 379 2687
spec 18640 1 18641
refl 18637
law 18643
subst 18639 1331 10239 18642 18644
= 18635 14006
= 18634 1
* 142 10239
* 379 1498
= 18649 1
* 10409 379
* 1118 1
* 5 1331
= 18652 18653
spec 85 142 10405
spec 18654 379 18655
* 1364 379
* 1329 527
= 18658 10260
= 1331 10239
spec 66 142 2687
spec 18660 1 18661
refl 18657
law 18663
subst 18659 1364 10409 18662 18664
= 1 18658
* 11999 1
* 527 59
= 18667 18668
all 18669
spec 86 142 2687
spec 18670 1 18671
spec 10422 379 18672
subst 18666 18657 18648 18673 18664
subst 18650 18657 18651 18665 18674
subst 18650 18651 18006 18656 18675
* 142 1331
* 379 11999
= 18678 1331
refl 18677
law 18680
subst 18679 1331 10239 18642 18681
* 9739 1
* 379 2090
= 18683 18684
spec 18670 379 18671
spec 18685 1 18686
subst 18647 18677 18648 18682 18687
subst 18647 18648 18006 18676 18688
refl 18633
law 18690
subst 18646 18632 18006 18689 18691
subst 18636 18637 18133 18645 18692
* 18129 1
+ 18683 2090
= 18694 18695
* 18285 1
* 18060 1
+ 18698 59
= 18697 18699
all 18700
spec 80 9721 2687
spec 18701 379 18702
spec 18696 1 18703
subst 18631 18633 18133 18693 18704
refl 18628
law 18706
subst 18630 18623 18133 18705 18707
+ 1 18625
= 18626 18709
spec 56 1 2687
refl 18624
law 18712
subst 18710 55 1 18711 18713
subst 18627 18628 18134 18708 18714
* 18130 1
+ 55 18694
= 18716 18717
spec 18335 18126 18336
spec 18718 1 18719
subst 18622 18624 18134 18715 18720
= 17998 64
subst 18722 16247 18127 18368 18001
subst 18619 18620 18134 18721 18723
refl 18616
law 18725
subst 18618 16814 18134 18724 18726
+ 1 17998
= 18004 18728
= 17995 1
= 17995 12325
= 17994 1
= 17994 70
refl 17988
law 18734
subst 18733 16247 18127 18368 18735
subst 18732 18160 18017 18205 18736
refl 17989
law 18738
subst 18731 17988 18017 18737 18739
subst 18730 18044 18010 18082 18740
+ 17989 16814
refl 18742
law 18743
subst 18729 17989 18010 18741 18744
subst 18005 18616 18383 18727 18745
subst 18005 18383 18013 18615 18746
subst 18005 18013 17982 18382 18747
subst 17997 16814 17 18003 18748
subst 17987 17989 527 17993 18749
mp 17983 17984 18750
intro 18751
mp 17980 2687 18752
intro 18753
gen 18754
mp 17974 2687 18755
intro 18756
dne 18757
mp 17971 2687 18758
intro 18759
gen 18760
mp 480 17966 18761
intro 18762
dne 18763
mp 494 17960 18764
intro 18765
intro 18766
intro 18767
gen 18768
gen 18769
gen 18770
gen 18771
gen 18772
mp 504 17953 18773
intro 18774
* 681 1446
+ 127 18776
= 18777 1
* 1 12847
* 1 9784
* 127 127
* 17 18781
* 1 18782
+ 17 9784
+ 5 18784
+ 18783 18785
+ 18780 18786
+ 18779 18787
+ 64 18788
* 5 1446
+ 18790 127
* 18791 576
+ 18792 17
= 1 18793
= 18793 1
+ 18783 18784
+ 18780 18796
+ 18779 18797
+ 64 18798
+ 18799 5
* 5 14449
* 5 1757
* 142 142
* 127 18803
* 5 18804
+ 127 1757
+ 18805 18806
+ 18802 18807
+ 18801 18808
+ 12983 18809
+ 18810 17
= 18811 1
+ 18798 5
+ 64 18813
+ 18809 17
+ 12983 18815
+ 12983 1
= 18816 18817
= 18815 1
+ 18797 5
+ 18779 18820
+ 18808 17
+ 18801 18822
+ 18801 1
= 18823 18824
= 18822 1
+ 18796 5
+ 18780 18827
+ 18807 17
+ 18802 18829
+ 18802 1
= 18830 18831
= 18829 1
+ 18784 5
+ 18783 18834
+ 18806 17
+ 18805 18836
+ 18805 1
= 18837 18838
= 18836 1
+ 5 9784
+ 17 18841
+ 127 25
+ 17 128
= 18843 18844
spec 10541 5 10542
spec 18845 9784 18846
+ 9784 5
+ 17 18848
+ 1757 17
+ 127 18850
= 18851 128
+ 1757 1
+ 1 1757
= 18853 18854
spec 15 9784 2687
spec 18855 5 18856
refl 18849
law 18858
subst 18852 18848 18841 18857 18859
+ 18806 1
+ 127 18853
= 18861 18862
spec 10560 9784 10561
spec 18863 5 18864
subst 18840 18849 18842 18860 18865
subst 18840 18842 18785 18847 18866
refl 18835
law 18868
subst 18839 18834 18785 18867 18869
+ 18807 1
+ 18805 18861
= 18871 18872
* 379 379
* 142 18874
* 17 18875
+ 18876 5
+ 18877 1
+ 18876 8
= 18878 18879
all 18880
spec 23 18783 2687
spec 18881 18784 18882
spec 18873 5 18883
subst 18833 18835 18786 18870 18884
refl 18828
law 18886
subst 18832 18827 18786 18885 18887
+ 18808 1
+ 18802 18871
= 18889 18890
* 17 9721
+ 18892 5
+ 18893 1
+ 18892 8
= 18894 18895
all 18896
spec 23 18780 2687
spec 18897 18796 18898
spec 18891 5 18899
subst 18826 18828 18787 18888 18900
refl 18821
law 18902
subst 18825 18820 18787 18901 18903
+ 18809 1
+ 18801 18889
= 18905 18906
* 17 1188
+ 18908 5
+ 18909 1
+ 18908 8
= 18910 18911
all 18912
spec 23 18779 2687
spec 18913 18797 18914
spec 18907 5 18915
subst 18819 18821 18788 18904 18916
refl 18814
law 18918
subst 18818 18813 18788 18917 18919
+ 18810 1
+ 12983 18905
= 18921 18922
+ 18848 1
+ 9784 8
= 18924 18925
all 18926
spec 23 64 2687
spec 18927 18798 18928
spec 18923 5 18929
subst 18812 18814 18789 18920 18930
= 18793 42
= 18792 1
+ 18780 17
+ 64 18934
* 18935 10476
+ 18802 127
+ 12983 18937
* 18938 10533
= 18939 1
+ 64 18779
+ 18941 18797
+ 12983 18801
+ 18943 1
+ 12983 18824
= 18944 18945
spec 18927 18779 18928
spec 18946 18797 18947
* 64 10476
* 18934 10476
+ 18949 18950
* 12983 10533
* 18937 10533
+ 18952 18953
= 18954 1
+ 18941 18950
+ 18943 18953
= 18957 18944
= 18953 1
+ 18780 18783
+ 18960 18784
+ 18802 18805
+ 18962 1
+ 18802 18838
= 18963 18964
spec 18897 18783 18898
spec 18965 18784 18966
* 18780 10476
* 17 10476
+ 18968 18969
* 18802 10533
* 127 10533
+ 18971 18972
= 18973 1
+ 18960 18969
+ 18962 18972
= 18976 18963
= 18972 1
+ 18173 9784
* 127 51
+ 18980 1757
= 18981 18854
spec 53 17 2687
refl 18979
law 18984
subst 18982 18173 17 18983 18985
* 127 231
+ 18980 253
= 18987 18988
* 142 8
+ 1362 1364
= 18990 18991
all 18992
spec 74 17 2687
spec 18993 51 18994
spec 18989 127 18995
subst 18978 18979 18784 18986 18996
refl 18975
law 18998
subst 18977 18969 18784 18997 18999
+ 1 18972
= 18973 19001
= 18971 1
* 18780 51
* 18780 127
+ 19004 19005
* 18802 51
* 18802 142
+ 19007 19008
= 19009 1
+ 18780 19005
+ 18802 19008
= 19012 18831
= 19008 1
* 9784 127
* 1 19015
* 1757 142
* 5 19017
= 19018 59
* 1757 1
* 127 1364
= 19020 19021
spec 12922 127 12923
spec 19022 127 19023
refl 19016
law 19025
subst 19019 19015 18782 19024 19026
* 18802 1
* 5 19020
= 19028 19029
spec 85 9784 10405
spec 19030 127 19031
subst 19014 19016 18783 19027 19032
refl 19011
law 19034
subst 19013 19005 18783 19033 19035
+ 1 19008
= 19009 19037
spec 53 18780 2687
refl 19006
law 19040
subst 19038 19004 18780 19039 19041
subst 19010 19011 18960 19036 19042
* 18802 231
+ 19007 19028
= 19044 19045
* 18892 8
* 18892 5
* 18892 1
+ 19048 19049
= 19047 19050
all 19051
spec 74 18780 2687
spec 19052 51 19053
spec 19046 127 19054
subst 19003 19006 18960 19043 19055
refl 18970
law 19057
subst 19002 18968 18960 19056 19058
subst 18974 18975 18961 19000 19059
* 18937 1
+ 19028 253
= 19061 19062
* 18893 1
+ 19049 59
= 19064 19065
all 19066
spec 80 18780 2687
spec 19067 17 19068
spec 19063 10476 19069
subst 18959 18970 18961 19060 19070
subst 18959 18961 18797 18967 19071
refl 18956
law 19073
subst 18958 18950 18797 19072 19074
+ 1 18953
= 18954 19076
= 18952 1
* 64 51
* 64 127
+ 19079 19080
* 12983 51
* 12983 142
+ 19082 19083
= 19084 1
+ 64 19080
+ 12983 19083
= 19087 18817
* 12983 1
* 5 70
= 19089 19090
spec 85 5 10405
spec 19091 127 19092
refl 19086
law 19094
subst 19088 19080 18779 19093 19095
+ 1 19083
= 19084 19097
spec 53 64 2687
refl 19081
law 19100
subst 19098 19079 64 19099 19101
subst 19085 19086 18941 19096 19102
* 12983 231
+ 19082 19089
= 19104 19105
* 9784 8
* 9784 5
+ 19108 12985
= 19107 19109
all 19110
spec 74 64 2687
spec 19111 51 19112
spec 19106 127 19113
subst 19078 19081 18941 19103 19114
refl 18951
law 19116
subst 19077 18949 18941 19115 19117
subst 18955 18956 18942 19075 19118
* 18938 1
+ 19089 19061
= 19120 19121
* 18848 1
+ 12985 59
= 19123 19124
all 19125
spec 80 64 2687
spec 19126 18934 19127
spec 19122 10476 19128
subst 18940 18951 18942 19119 19129
subst 18940 18942 18799 18948 19130
* 18935 298
* 18938 576
= 19133 19120
= 576 1
spec 12841 51 12842
= 1 10545
= 10545 1
= 18346 208
refl 10512
law 19140
subst 19139 10227 127 11700 19141
addS 127 0
law 19143
subst 19138 10512 298 19142 19144
refl 10508
law 19146
subst 19137 10508 298 19145 19147
subst 19135 10508 10476 19136 19148
refl 19132
law 19150
subst 19134 298 10476 19149 19151
* 1 576
= 18792 19153
= 18791 1
+ 64 18780
+ 19156 17
+ 12983 18802
+ 19158 1
+ 12983 18831
= 19159 19160
spec 18927 18780 18928
spec 19161 17 19162
= 18791 10504
= 18790 1
* 1 18841
* 5 25
+ 12983 59
= 19167 19168
spec 73 5 18223
spec 19169 9784 19170
= 18790 59
= 1446 1
= 1446 42
spec 10410 17 10411
refl 460
law 19176
subst 19174 363 9784 19175 19177
subst 19173 18848 18841 18857 19178
refl 463
law 19180
subst 19172 460 18841 19179 19181
subst 19165 19166 19156 19171 19182
refl 464
law 19184
subst 19164 463 19156 19183 19185
subst 19155 19157 18935 19163 19186
refl 465
law 19188
subst 19154 464 18935 19187 19189
subst 18933 19132 18936 19152 19190
subst 18933 18936 18799 19131 19191
refl 466
law 19193
subst 18932 465 18799 19192 19194
subst 18795 18800 18789 18931 19195
subst 18794 466 18789 19196 19194
+ 18783 18841
+ 18780 19198
+ 18779 19199
+ 64 19200
+ 17 19201
+ 17 1757
+ 18805 19203
+ 18802 19204
+ 18801 19205
+ 12983 19206
+ 127 19207
= 19208 1
+ 17 19200
+ 64 19210
+ 127 19206
+ 12983 19212
= 19213 18817
= 19212 1
+ 17 19199
+ 18779 19216
+ 127 19205
+ 18801 19218
= 19219 18824
= 19218 1
+ 17 19198
+ 18780 19222
+ 127 19204
+ 18802 19224
= 19225 18831
= 19224 1
+ 18783 18842
+ 127 19203
+ 18805 19229
= 19230 18838
refl 19228
law 19232
subst 19231 18842 18785 18847 19233
+ 127 18838
+ 18805 128
= 19235 19236
spec 10541 18783 10542
spec 19237 18841 19238
subst 19227 19228 18786 19234 19239
refl 19223
law 19241
subst 19226 19222 18786 19240 19242
+ 127 18831
+ 18802 128
= 19244 19245
spec 10541 18780 10542
spec 19246 19198 19247
subst 19221 19223 18787 19243 19248
refl 19217
law 19250
subst 19220 19216 18787 19249 19251
+ 127 18824
+ 18801 128
= 19253 19254
spec 10541 18779 10542
spec 19255 19199 19256
subst 19215 19217 18788 19252 19257
refl 19211
law 19259
subst 19214 19210 18788 19258 19260
+ 127 18817
+ 12983 128
= 19262 19263
spec 10541 64 10542
spec 19264 19200 19265
subst 19209 19211 18789 19261 19266
= 18777 128
= 18776 1
+ 1 1618
+ 51 19270
* 19271 18841
+ 5 10401
+ 51 19273
* 19274 19203
= 19275 1
+ 18779 18960
+ 64 19277
+ 18841 19278
+ 18801 18962
+ 12983 19280
+ 19203 19281
= 19282 1
+ 18783 9784
+ 18780 19284
+ 18779 19285
+ 64 19286
+ 5 19287
+ 18805 1757
+ 18802 19289
+ 18801 19290
+ 12983 19291
+ 17 19292
= 19293 1
+ 5 19286
+ 64 19295
+ 17 19291
+ 12983 19297
= 19298 18817
= 19297 1
+ 5 19285
+ 18779 19301
+ 17 19290
+ 18801 19303
= 19304 18824
= 19303 1
+ 5 19284
+ 18780 19307
+ 17 19289
+ 18802 19309
= 19310 18831
+ 17 18838
+ 18805 25
= 19312 19313
spec 18414 18783 18415
spec 19314 9784 19315
refl 19308
law 19317
subst 19311 19307 19198 19316 19318
+ 17 18831
+ 18802 25
= 19320 19321
spec 18414 18780 18415
spec 19322 19284 19323
subst 19306 19308 19199 19319 19324
refl 19302
law 19326
subst 19305 19301 19199 19325 19327
+ 17 18824
+ 18801 25
= 19329 19330
spec 18414 18779 18415
spec 19331 19285 19332
subst 19300 19302 19200 19328 19333
refl 19296
law 19335
subst 19299 19295 19200 19334 19336
+ 17 18817
+ 12983 25
= 19338 19339
spec 18414 64 18415
spec 19340 19286 19341
subst 19294 19296 19201 19337 19342
+ 9784 19278
+ 5 19344
+ 1757 19281
+ 17 19346
= 19347 25
= 19346 1
+ 9784 19277
+ 64 19350
+ 1757 19280
+ 12983 19352
= 19353 18817
= 19352 1
+ 9784 18960
+ 18779 19356
+ 1757 18962
+ 18801 19358
= 19359 18824
= 19358 1
+ 9784 18783
+ 18780 19362
+ 1757 18805
+ 18802 19364
= 19365 18831
spec 18855 18783 18856
refl 19363
law 19368
subst 19366 19362 19284 19367 19369
+ 1757 18831
+ 18802 18853
= 19371 19372
+ 9721 8
+ 9721 1
+ 5 19375
= 19374 19376
all 19377
spec 34 9784 2687
spec 19378 18780 19379
spec 19373 18783 19380
subst 19361 19363 19285 19370 19381
refl 19357
law 19383
subst 19360 19356 19285 19382 19384
+ 1757 18824
+ 18801 18853
= 19386 19387
spec 19378 18779 19379
spec 19388 18960 19389
subst 19355 19357 19286 19385 19390
refl 19351
law 19392
subst 19354 19350 19286 19391 19393
+ 1757 18817
+ 12983 18853
= 19395 19396
spec 19378 64 19379
spec 19397 19277 19398
subst 19349 19351 19287 19394 19399
refl 19345
law 19401
subst 19348 19344 19287 19400 19402
+ 19203 1
+ 17 18853
= 19404 19405
spec 18078 9784 18079
spec 19406 19278 19407
subst 19283 19345 19288 19403 19408
subst 19283 19288 19201 19343 19409
* 51 18841
* 19270 18841
+ 19411 19412
* 51 19203
* 19273 19203
+ 19414 19415
= 19416 1
+ 18841 19412
+ 19203 19415
= 19419 19404
= 19415 1
+ 18779 18783
+ 19156 19422
+ 18801 18805
+ 19158 19424
= 19425 1
+ 18780 19422
+ 64 19427
+ 18802 19424
+ 12983 19429
= 19430 18817
+ 18802 18824
+ 18801 18831
= 19432 19433
+ 18892 1
+ 5 19435
= 18895 19436
all 19437
spec 34 18780 2687
spec 19438 18779 19439
spec 19434 18783 19440
refl 19428
law 19442
subst 19431 19427 19277 19441 19443
spec 19161 19422 19162
subst 19426 19428 19278 19444 19445
* 1618 18841
+ 19166 19447
* 5 19203
* 10401 19203
+ 19449 19450
= 19451 1
+ 19156 19447
+ 19158 19450
= 19454 19159
= 19450 1
* 1618 5
* 1618 9784
+ 19457 19458
* 10401 17
* 10401 1757
+ 19460 19461
= 19462 1
+ 18779 19458
+ 18801 19461
= 19465 18824
= 19461 1
* 127 9784
* 1 19468
* 142 1757
* 5 19470
= 19471 59
= 19470 1
* 363 127
* 1445 142
= 19475 10409
refl 19474
law 19477
subst 19476 363 9784 19175 19478
= 1 19475
* 1445 1
* 142 253
= 19481 19482
spec 10423 17 10424
spec 19483 127 19484
subst 19480 19474 19468 19485 19478
subst 19473 19474 19015 19479 19486
subst 19473 19015 18782 19024 19487
refl 19469
law 19489
subst 19472 19468 18782 19488 19490
spec 10404 9784 10406
subst 19467 19469 18783 19491 19492
refl 19464
law 19494
subst 19466 19458 18783 19493 19495
+ 1 19461
= 19462 19497
= 19460 1
* 1 163
* 5 161
= 19501 59
spec 10410 5 10411
refl 19500
law 19504
subst 19502 163 12847 19503 19505
spec 10404 5 10406
subst 19499 19500 18779 19506 19507
refl 19459
law 19509
subst 19498 19457 18779 19508 19510
subst 19463 19464 19422 19496 19511
* 10401 25
+ 19460 10402
= 19513 19514
* 17 379
* 19516 8
* 19516 5
* 19516 1
+ 19518 19519
= 19517 19520
all 19521
spec 74 1618 2687
spec 19522 5 19523
spec 19515 9784 19524
subst 19456 19459 19422 19512 19525
refl 19453
law 19527
subst 19455 19447 19422 19526 19528
+ 1 19450
= 19451 19530
refl 19448
law 19532
subst 19531 19166 19156 19171 19533
subst 19452 19453 19423 19529 19534
* 19273 1
+ 59 10402
= 19536 19537
spec 79 1618 18249
spec 19538 18841 19539
subst 19421 19448 19423 19535 19540
subst 19421 19423 19278 19446 19541
refl 19418
law 19543
subst 19420 19412 19278 19542 19544
+ 1 19415
= 19416 19546
= 19414 1
* 51 9784
+ 775 19549
* 51 1757
+ 8140 19551
= 19552 1
+ 5 19549
+ 17 19551
= 19555 25
spec 56 9784 2687
refl 19554
law 19558
subst 19556 19549 9784 19557 19559
+ 1 19551
= 19552 19561
spec 56 5 2687
refl 19550
law 19564
subst 19562 775 5 19563 19565
subst 19553 19554 18841 19560 19566
* 51 25
+ 8140 55
= 19568 19569
* 51 8
+ 775 55
= 19571 19572
all 19573
spec 74 51 2687
spec 19574 5 19575
spec 19570 9784 19576
subst 19548 19550 18841 19567 19577
refl 19413
law 19579
subst 19547 19411 18841 19578 19580
subst 19417 19418 19279 19545 19581
* 19274 1
+ 55 19536
= 19583 19584
spec 18335 19270 18336
spec 19585 18841 19586
subst 19276 19413 19279 19582 19587
subst 19276 19279 19201 19410 19588
* 19271 460
* 19274 1446
= 19591 19583
refl 19590
law 19593
subst 19592 460 18841 19179 19594
* 1 1446
= 18776 19596
= 681 1
+ 19270 51
+ 19273 51
= 19600 1
+ 51 1618
+ 1 19602
+ 5 231
+ 51 8
= 19604 19605
spec 34 1 2687
spec 33 51 19607
spec 19606 1618 19608
+ 1618 51
+ 1 19610
+ 10401 51
+ 5 19612
= 19613 8
+ 10401 1
+ 1 10401
= 19615 19616
spec 15 1618 2687
spec 19617 51 19618
refl 19611
law 19620
subst 19614 19610 19602 19619 19621
+ 19273 1
+ 5 19615
= 19623 19624
spec 22 1618 18120
spec 19625 51 19626
subst 19601 19611 19603 19622 19627
subst 19601 19603 19271 19609 19628
s 19270
= 1 19600
+ 19270 0
s 19632
+ 19273 0
s 19634
= 19635 208
add0 19270
law 19637
refl 19633
law 19639
subst 19636 19632 19270 19638 19640
addS 19270 0
law 19642
subst 19601 19633 19630 19641 19643
refl 19599
law 19645
subst 19631 19599 19630 19644 19646
= 681 208
= 583 1
* 10476 1
* 10533 5
= 19651 1
+ 55 253
+ 775 1362
= 19654 1
+ 1 253
+ 5 1362
= 19657 8
refl 19656
law 19659
subst 19658 253 1618 10412 19660
+ 1 1362
= 19654 19662
refl 19653
law 19664
subst 19663 55 1 18711 19665
subst 19655 19656 19270 19661 19666
* 10533 1
+ 55 1364
= 19668 19669
spec 18335 127 18336
spec 19670 1 19671
subst 19652 19653 19270 19667 19672
= 583 64
refl 303
law 19675
subst 19674 298 10476 19149 19676
subst 19649 19650 19270 19673 19677
refl 459
law 19679
subst 19648 303 19270 19678 19680
subst 19598 19630 19599 19647 19681
subst 19598 19599 19271 19629 19682
refl 461
law 19684
subst 19597 459 19271 19683 19685
subst 19269 19590 19272 19595 19686
subst 19269 19272 19201 19589 19687
refl 462
law 19689
subst 19268 461 19201 19688 19690
subst 18778 19202 18789 19267 19691
subst 18778 18789 466 19197 19692
gen 19693
gen 19694
gen 19695
gen 19696
mp 471 18775 19697
intro 19698
imp 438 17544
all 19700
imp 19701 89
all 19702
imp 19703 89
imp 219 19704
all 19705
spec 19705 1 2687
spec 107 1 2687
mp 107 19707 19708
intro 19709
imp 302 17544
all 19711
imp 19712 89
all 19713
imp 19714 89
imp 394 19715
imp 19705 19716
all 19717
imp 14932 449
all 19719
imp 19720 89
all 19721
imp 19722 89
imp 112 19723
ind 19705
* 4222 1
* 318 0
s 19727
= 19726 19728
imp 19729 89
all 19730
imp 19731 89
imp 14932 19732
all 19733
spec 19721 0 2687
spec 196 1 2687
imp 112 201
imp 1117 19737
spec 15015 0 15016
spec 19738 1 19739
mp 14932 19740 2687
mp 112 19741 9995
mp 195 19736 19742
intro 19743
dne 19744
intro 19745
gen 19746
mp 19734 19735 19747
intro 19748
intro 19749
mp 19724 19725 19750
spec 16773 5 16774
mp 117 19752 16776
mp 394 19753 2687
mp 219 2687 19754
* 16274 17
s 19756
= 17554 19757
imp 19758 89
all 19759
imp 19760 89
imp 14216 19761
all 19762
imp 19763 89
all 19764
imp 19765 89
* 399 5
= 19767 17752
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
= 128 127
imp 19774 89
all 19775
imp 19776 89
* 529 5
= 19778 17763
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 1413 19785
imp 17699 19786
imp 16272 19787
imp 2042 19788
imp 12211 2551
imp 244 19790
all 19791
* 700 5
s 17788
= 19793 19794
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 394 19801
imp 16391 19802
imp 19792 19803
imp 2459 19804
all 19805
imp 378 1871
imp 244 19807
all 19808
* 733 5
* 15615 1
s 19811
= 19810 19812
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
all 19817
imp 19818 89
imp 394 19819
imp 390 19820
imp 19809 19821
imp 2587 19822
all 19823
all 19824
spec 415 127 2687
spec 19825 17 19826
spec 19806 17 19827
spec 19789 5 19828
mp 374 19829 2687
mp 386 19830 2687
spec 107 17 2687
mp 19777 19831 19832
mp 755 19833 2687
* 17893 17
s 19835
= 17921 19836
imp 19837 89
all 19838
imp 19839 89
imp 14231 19840
all 19841
imp 19842 89
all 19843
imp 19844 89
= 7 818
imp 19846 89
all 19847
imp 19848 89
* 16528 1
* 16559 17
s 19851
= 19850 19852
imp 19853 89
all 19854
imp 19855 89
imp 19849 19856
all 19857
imp 19858 89
all 19859
imp 19860 89
* 142 19836
+ 19862 17
* 17893 19863
s 19864
= 17921 19865
imp 19866 89
all 19867
imp 19868 89
imp 14231 19869
all 19870
* 17 17752
+ 19872 1
spec 19859 19873 2687
* 733 1
= 19875 5
imp 19876 89
all 19877
imp 19878 89
s 17998
* 17603 19880
* 127 19880
+ 19882 5
* 16274 19883
s 19884
= 1 19865
* 17893 1
s 19887
* 142 19888
+ 19889 1
* 17893 19890
s 19891
* 17895 19888
= 19892 19893
* 16559 1
s 19895
* 5 19896
+ 19897 1
* 16559 19898
s 19899
* 16559 5
s 19901
* 19902 19896
= 19900 19903
all 19904
spec 426 16274 2687
spec 19905 127 19906
spec 19894 5 19907
refl 19885
law 19909
subst 19886 19885 19881 19908 19910
imp 5927 89
* 17895 19836
= 17921 19913
imp 19914 89
all 19915
imp 19916 89
* 16559 379
s 19918
= 19875 19919
imp 19920 89
all 19921
imp 19922 89
* 19919 5
= 19875 19924
imp 19925 89
all 19926
imp 19927 89
imp 19923 19928
= 17845 17
imp 19930 89
all 19931
imp 19932 89
= 17845 69
imp 19934 89
all 19935
imp 19936 89
imp 19933 19937
all 19938
* 208 527
s 19940
spec 264 19941 2687
spec 19939 17603 19942
spec 19929 19880 19943
= 19850 19919
imp 19945 89
all 19946
imp 19947 89
imp 2547 19948
spec 19949 1 2687
spec 224 142 17499
spec 267 1 2687
spec 266 142 19952
mp 14231 19953 2687
mp 15753 19951 19954
mp 19912 19955 2687
mp 1454 19950 19956
mp 17925 19944 19957
mp 19917 2687 19958
intro 19959
* 16559 127
s 19961
* 19919 19962
= 19850 19963
imp 19964 89
all 19965
imp 19966 89
subst 847 1 142 2687 9917
* 818 705
s 19969
* 19970 1
= 19971 5
imp 19972 89
all 19973
imp 19974 89
* 19880 17603
= 1 19913
* 17895 1
* 1 17895
= 19978 19979
spec 66 17603 2687
spec 19980 19880 19981
refl 19881
law 19983
subst 19977 19881 19976 19982 19984
* 15585 1
= 19986 19836
imp 19987 89
all 19988
imp 19989 89
= 19971 19962
imp 19991 89
all 19992
imp 19993 89
* 19962 5
= 19971 19995
imp 19996 89
all 19997
imp 19998 89
imp 19994 19999
* 2357 738
s 20001
* 20002 1
= 20003 17
imp 20004 89
all 20005
imp 20006 89
= 20003 69
imp 20008 89
all 20009
imp 20010 89
imp 20007 20011
all 20012
spec 264 4553 2687
spec 20013 19880 20014
spec 20000 17603 20015
* 4553 17
= 20017 19880
spec 19988 17 2687
mp 20018 20019 2687
intro 20020
mp 19990 20016 20021
subst 19975 19976 19881 19985 20022
subst 19967 142 1 19968 20023
mp 19917 2687 20024
intro 20025
mp 19912 19960 20026
intro 20027
dne 20028
subst 19879 19881 19885 19911 20029
intro 20030
gen 20031
mp 19871 19874 20032
intro 20033
mp 19861 2687 20034
intro 20035
gen 20036
mp 19770 2687 20037
intro 20038
dne 20039
mp 19845 2687 20040
intro 20041
gen 20042
mp 19773 19834 20043
intro 20044
dne 20045
mp 19766 2687 20046
intro 20047
gen 20048
mp 19703 19755 20049
intro 20050
dne 20051
intro 20052
intro 20053
gen 20054
mp 19718 19751 20055
mp 19706 19710 20056
intro 20057
intro 20058
gen 20059
gen 20060
mp 458 19699 20061
intro 20062
s 163
* 17 20064
+ 20065 5
* 127 20066
s 20067
= 20068 1
* 17 17
* 5 20070
* 1 20071
+ 11815 12983
+ 20072 20073
+ 51 20074
s 363
* 20076 20064
= 1 20077
= 20077 1
+ 51 12983
+ 51 11815
* 20080 20081
+ 51 9784
+ 51 12847
* 20083 20084
= 20085 1
+ 20072 12983
+ 20081 20087
* 5 18782
+ 20089 9784
+ 20084 20090
= 20091 1
+ 11815 20087
+ 51 20093
+ 12847 20090
+ 51 20095
= 20096 231
+ 20089 1
+ 12847 20098
+ 12847 1
+ 20089 20100
= 20099 20101
+ 14449 8
+ 14449 1
+ 5 20104
= 20103 20105
all 20106
spec 34 11815 2687
spec 20107 20072 20108
spec 20102 12983 20109
refl 20094
law 20111
subst 20097 20093 20074 20110 20112
+ 20084 1
+ 51 20100
= 20114 20115
+ 18331 1
= 20117 19605
all 20118
spec 23 51 2687
spec 20119 11815 20120
spec 20116 20087 20121
subst 20092 20094 20075 20113 20122
* 51 20081
* 12983 20081
+ 20124 20125
* 51 20084
* 9784 20084
+ 20127 20128
= 20129 1
+ 20081 20125
+ 20084 20128
= 20132 20114
= 20128 1
+ 12983 20072
+ 9784 1
+ 1 9784
= 20136 20137
spec 15 12983 2687
spec 20138 20072 20139
* 12983 11815
+ 19082 20141
* 9784 51
* 9784 12847
+ 20143 20144
= 20145 1
+ 12983 20141
+ 9784 20144
= 20148 20136
= 20144 1
* 1 20070
* 5 20151
* 5 18781
* 17 20153
= 20154 1
* 64 20070
spec 19091 20070 19092
* 59 20070
* 69 18781
* 1 18781
= 20159 20160
= 70 11815
spec 66 5 2687
spec 20162 1 20163
refl 20158
law 20165
subst 20161 59 64 20164 20166
= 1 20159
spec 12988 1 12989
spec 84 20070 20169
subst 20168 20158 20152 20170 20166
subst 20155 20158 20156 20167 20171
subst 20155 20156 20072 20157 20172
* 17 11815
* 5 20174
* 127 12847
* 17 20176
= 20177 70
= 20176 1
* 11815 17
spec 12909 17 12910
* 70 17
* 163 127
= 20183 1618
refl 20182
law 20185
subst 20184 70 11815 11821 20186
= 1 20183
spec 12921 17 12924
subst 20188 20182 20174 20189 20186
subst 20179 20182 20180 20187 20190
subst 20179 20180 20151 20181 20191
refl 20175
law 20193
subst 20178 20174 20151 20192 20194
spec 12987 11815 12990
subst 20150 20175 20152 20195 20196
subst 20150 20152 20072 20173 20197
refl 20147
law 20199
subst 20149 20141 20072 20198 20200
+ 1 20144
= 20145 20202
spec 53 12983 2687
refl 20142
law 20205
subst 20203 19082 12983 20204 20206
subst 20146 20147 20135 20201 20207
* 9784 231
+ 20143 12985
= 20209 20210
* 1757 8
* 1757 5
+ 20213 19020
= 20212 20214
all 20215
spec 74 12983 2687
spec 20216 51 20217
spec 20211 11815 20218
subst 20134 20142 20135 20208 20219
subst 20134 20135 20087 20140 20220
refl 20131
law 20222
subst 20133 20125 20087 20221 20223
+ 1 20128
= 20129 20225
= 20127 1
* 51 11815
+ 14774 20228
* 51 12847
+ 14774 20230
= 20231 1
+ 51 20228
+ 51 20230
= 20234 231
spec 56 11815 2687
refl 20233
law 20237
subst 20235 20228 11815 20236 20238
+ 1 20230
= 20231 20240
refl 20229
law 20242
subst 20241 14774 51 14853 20243
subst 20232 20233 20081 20239 20244
* 51 231
+ 14774 55
= 20246 20247
spec 19574 51 19575
spec 20248 11815 20249
subst 20227 20229 20081 20245 20250
refl 20126
law 20252
subst 20226 20124 20081 20251 20253
subst 20130 20131 20088 20224 20254
* 20083 1
+ 55 12985
= 20256 20257
spec 18335 12983 18336
spec 20258 20081 20259
subst 20086 20126 20088 20255 20260
subst 20086 20088 20075 20123 20261
* 20080 417
* 20083 20064
= 20264 20256
= 20064 1
+ 11815 51
+ 1 12847
= 20100 20268
spec 15 11815 2687
spec 20269 51 20270
s 11815
+ 12847 51
= 1 20273
= 20273 1
+ 11815 0
s 20276
+ 12847 0
s 20278
= 20279 208
add0 11815
law 20281
refl 20277
law 20283
subst 20280 20276 11815 20282 20284
addS 11815 0
law 20286
subst 20275 20277 20272 20285 20287
refl 20267
law 20289
subst 20274 20267 20272 20288 20290
= 20064 208
refl 417
law 20293
subst 20292 70 11815 11821 20294
subst 20266 20272 20267 20291 20295
subst 20266 20267 20081 20271 20296
refl 20263
law 20298
subst 20265 417 20081 20297 20299
* 1 20064
= 20077 20301
= 20076 1
+ 12983 51
spec 20138 51 20139
s 12983
+ 9784 51
= 1 20307
= 20307 1
+ 12983 0
s 20310
+ 9784 0
s 20312
= 20313 208
add0 12983
law 20315
refl 20311
law 20317
subst 20314 20310 12983 20316 20318
addS 12983 0
law 20320
subst 20309 20311 20306 20319 20321
refl 20304
law 20323
subst 20308 20304 20306 20322 20324
= 20076 208
refl 422
law 20327
subst 20326 69 12983 12995 20328
subst 20303 20306 20304 20325 20329
subst 20303 20304 20080 20305 20330
refl 423
law 20332
subst 20302 422 20080 20331 20333
subst 20079 20263 20082 20300 20334
subst 20079 20082 20075 20262 20335
subst 20078 423 20075 20336 20333
+ 20074 51
+ 12847 9784
+ 20089 20339
+ 20340 51
= 20341 1
+ 51 20073
+ 20072 20343
+ 20089 231
+ 51 20098
= 20345 20346
* 17 18804
+ 20348 8
+ 20348 1
+ 5 20350
= 20349 20351
all 20352
spec 34 20072 2687
spec 20353 51 20354
spec 20347 20073 20355
+ 20073 51
+ 20072 20357
+ 20339 51
+ 20089 20359
= 20360 20098
= 20359 1
+ 11815 20080
+ 12847 231
= 20364 20115
spec 20107 51 20108
spec 20365 12983 20366
+ 11815 20304
+ 12847 20307
= 20369 20100
refl 20368
law 20371
subst 20370 20304 20080 20305 20372
+ 20339 1
+ 12847 20136
= 20374 20375
+ 14449 5
+ 20377 1
= 20378 20103
all 20379
spec 23 11815 2687
spec 20380 12983 20381
spec 20376 51 20382
subst 20362 20368 20363 20373 20383
subst 20362 20363 20343 20367 20384
refl 20358
law 20386
subst 20361 20357 20343 20385 20387
+ 20340 1
+ 20089 20374
= 20389 20390
+ 20348 5
+ 20392 1
= 20393 20349
all 20394
spec 23 20072 2687
spec 20395 20073 20396
spec 20391 51 20397
subst 20342 20358 20344 20388 20398
subst 20342 20344 20075 20356 20399
s 20074
= 1 20341
+ 20074 0
s 20403
+ 20340 0
s 20405
= 20406 208
add0 20074
law 20408
refl 20404
law 20410
subst 20407 20403 20074 20409 20411
addS 20074 0
law 20413
subst 20342 20404 20401 20412 20414
refl 20338
law 20416
subst 20402 20338 20401 20415 20417
= 20068 208
= 20067 1
* 1 12983
+ 20421 5
+ 1 20422
* 17 20423
* 5 9784
+ 20425 17
+ 5 20426
* 127 20427
= 20428 1
* 17 20422
+ 70 20430
* 127 20426
+ 163 20432
= 20433 1
+ 11815 20430
+ 12847 20432
= 20436 20100
= 20432 1
* 17 20421
+ 20439 69
* 127 20425
+ 20441 363
= 20442 1
+ 20072 69
+ 20089 363
= 20445 20098
refl 20444
law 20447
subst 20446 69 12983 12995 20448
+ 1 363
= 20442 20450
= 20441 1
* 17 12983
* 1 20453
* 5 19468
= 20455 59
= 19468 1
* 12983 17
spec 12987 17 12990
* 69 17
= 19474 1618
refl 20460
law 20462
subst 20461 69 12983 12995 20463
= 1 19474
spec 13002 17 13003
subst 20465 20460 20453 20466 20463
subst 20457 20460 20458 20464 20467
subst 20457 20458 20071 20459 20468
refl 20454
law 20470
subst 20456 20453 20071 20469 20471
* 11815 12983
spec 12909 12983 12910
* 70 12983
* 163 9784
= 20476 18780
refl 20475
law 20478
subst 20477 70 11815 11821 20479
= 1 20476
spec 12921 12983 12924
subst 20481 20475 20439 20482 20479
subst 20452 20475 20473 20480 20483
subst 20452 20473 20454 20474 20484
subst 20452 20454 20072 20472 20485
refl 20440
law 20487
subst 20451 20439 20072 20486 20488
subst 20443 20444 20087 20449 20489
+ 20425 1
* 127 20491
+ 20441 253
= 20492 20493
spec 18993 20421 18994
spec 20494 5 20495
subst 20438 20440 20087 20490 20496
refl 20435
law 20498
subst 20437 20430 20087 20497 20499
+ 1 20432
= 20433 20501
refl 20431
law 20503
subst 20502 70 11815 11821 20504
subst 20434 20435 20093 20500 20505
spec 18993 1 18994
spec 18186 20422 20507
subst 20429 20431 20093 20506 20508
subst 20429 20093 20074 20110 20509
= 20067 253
= 20066 1
+ 20422 1
+ 20426 5
= 20514 1
+ 20421 13
+ 20425 8
+ 5 20491
= 20517 20518
* 17 1757
+ 20520 8
+ 20520 1
+ 5 20522
= 20521 20523
all 20524
spec 34 20421 2687
spec 20525 1 20526
spec 20519 5 20527
+ 20421 8
+ 20425 18
= 20530 20491
refl 20529
law 20532
subst 20531 8 13 13714 20533
+ 20426 1
+ 20425 25
= 20535 20536
+ 20520 5
+ 20538 1
= 20539 20521
all 20540
spec 23 20421 2687
spec 20541 5 20542
spec 20537 1 20543
subst 20515 20529 20516 20534 20544
subst 20515 20516 20423 20528 20545
= 20066 13
= 20065 1
* 5 20081
* 17 20084
= 20550 1
+ 5 20421
spec 11827 20421 11828
* 5 11815
+ 18170 20554
* 17 12847
+ 18173 20556
= 20557 1
+ 5 20554
+ 17 20556
= 20560 25
= 20556 1
* 64 17
spec 19091 17 19092
* 59 17
* 69 127
= 20566 1618
refl 20565
law 20568
subst 20567 59 64 20164 20569
= 1 20566
spec 84 17 20169
subst 20571 20565 20554 20572 20569
subst 20562 20565 20563 20570 20573
subst 20562 20563 20421 20564 20574
refl 20559
law 20576
subst 20561 20554 20421 20575 20577
+ 1 20556
= 20557 20579
refl 20555
law 20581
subst 20580 18170 5 10207 20582
subst 20558 20559 20552 20578 20583
spec 18202 11815 18203
subst 20551 20555 20552 20584 20585
subst 20551 20552 20422 20553 20586
= 20065 70
refl 418
law 20589
subst 20588 417 20081 20297 20590
subst 20548 20549 20422 20587 20591
refl 419
law 20593
subst 20547 418 20422 20592 20594
subst 20512 20513 20423 20546 20595
refl 420
law 20597
subst 20511 419 20423 20596 20598
subst 20420 20424 20074 20510 20599
refl 421
law 20601
subst 20419 420 20074 20600 20602
subst 20069 20401 20338 20418 20603
subst 20069 20338 20075 20400 20604
subst 20069 20075 423 20337 20605
gen 20606
gen 20607
gen 20608
mp 427 20063 20609
intro 20610
* 4261 5
* 4553 1
s 20613
= 20612 20614
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
= 58 379
imp 20622 89
all 20623
spec 16271 208 2687
spec 235 1 2687
mp 235 20625 20626
= 128 142
imp 20628 89
all 20629
imp 20630 89
imp 650 201
imp 2183 20632
spec 15015 17 15016
spec 20633 127 20634
+ 208 5
= 20636 17
spec 436 5 2687
+ 6 17
= 20639 1
+ 51 13
+ 183 5
= 1 20642
= 20642 1
+ 10474 5
= 20645 1
+ 51 18
= 20647 231
refl 19605
law 20649
subst 20648 8 13 13714 20650
+ 10474 1
+ 51 25
= 20652 20653
spec 20119 5 20120
spec 20654 1 20655
subst 20646 19605 20641 20651 20656
= 20642 13
= 183 1
+ 5 51
spec 11827 51 11828
= 1 10503
= 10503 1
s 12758
= 10511 208
refl 20664
law 20666
subst 20665 12758 5 12760 20667
addS 5 0
law 20669
subst 20663 20664 6 20668 20670
refl 20660
law 20672
subst 20662 20660 6 20671 20673
subst 20659 20660 18331 20661 20674
refl 7
law 20676
subst 20658 6 18331 20675 20677
subst 20644 20117 20641 20657 20678
subst 20643 7 20641 20679 20677
+ 231 5
spec 20119 1 20120
spec 20118 5 20682
= 20639 42
= 6 1
spec 15 1 2687
spec 14 51 20686
= 1 20660
= 20660 1
s 9192
= 20664 208
add0 1
law 20692
refl 20690
law 20694
subst 20691 9192 1 20693 20695
addS 1 0
law 20697
subst 20689 20690 208 20696 20698
refl 14879
law 20700
subst 20688 14879 208 20699 20701
subst 20685 14879 231 20687 20702
refl 20636
law 20704
subst 20684 208 231 20703 20705
subst 20640 20681 20641 20683 20706
subst 20640 20641 7 20680 20707
subst 20640 7 17 2687 20708
mp 20637 20638 20709
intro 20710
mp 438 20635 20711
mp 20631 20712 2687
mp 1413 20627 20713
* 4765 5
s 19986
= 20715 20716
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
* 4261 1
* 4260 4260
* 4260 20725
s 20726
= 20724 20727
imp 20728 89
all 20729
= 231 4260
imp 20731 89
all 20732
imp 20733 89
spec 361 395 2687
= 231 583
imp 20736 89
all 20737
imp 20738 89
imp 244 20739
imp 12159 20740
spec 251 183 2687
spec 20741 379 20742
mp 12155 20743 17730
mp 2459 20744 2687
mp 20734 20735 20745
* 4784 5
s 19971
= 20747 20748
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
* 576 17
* 576 4764
* 20756 20757
+ 20758 5
* 4765 20759
= 20760 20716
imp 20761 89
all 20762
imp 20763 89
* 298 4260
* 935 20765
+ 20766 1
spec 20753 20767 2687
* 4261 20767
* 4553 20766
s 20770
= 20769 20771
spec 20762 20766 2687
= 20760 1
* 4261 20766
+ 20775 20724
* 4765 20758
+ 20777 20715
= 20778 1
+ 20775 20727
* 4764 4764
* 4764 20781
s 20782
+ 20777 20783
= 20784 1
* 528 20766
s 20786
+ 20775 20787
* 15190 20758
s 20789
+ 20777 20790
= 20791 1
+ 4261 528
* 20793 20766
s 20794
+ 4765 15190
* 20796 20758
s 20797
* 1 20758
s 20799
= 20798 20800
= 1 15585
= 15585 1
+ 298 183
* 20804 527
s 20805
+ 576 298
* 20807 534
s 20808
= 20809 1
+ 4260 528
s 20811
= 1 20796
+ 4765 1
+ 4764 1
s 20815
= 20814 20816
spec 11 4260 2687
spec 20817 528 20818
refl 20793
law 20820
subst 20813 20793 20812 20819 20821
= 20809 208
* 20807 1
+ 586 303
= 20824 20825
+ 578 5
* 20827 1
+ 16992 59
= 20828 20829
all 20830
spec 80 298 2687
spec 20831 183 20832
spec 20826 527 20833
refl 20806
law 20835
subst 20823 20805 20811 20834 20836
subst 20810 20812 20793 20822 20837
s 10297
= 15585 20839
+ 298 17
s 20841
= 1 20807
addS 298 17
law 20844
refl 20804
law 20846
subst 20843 20804 20842 20845 20847
= 578 208
+ 576 127
= 1 20850
refl 20841
law 20852
subst 20851 20841 142 2687 20853
refl 576
law 20855
subst 20849 142 20841 20854 20856
subst 18342 20842 20804 20848 20857
refl 4553
law 20859
subst 20840 576 20804 20858 20860
subst 20803 20806 20793 20838 20861
subst 20802 4553 20793 20862 20860
refl 20795
law 20864
subst 20801 20793 4553 20863 20865
+ 20775 20786
s 20867
+ 20777 20789
s 20869
= 20870 208
= 1 20797
* 20796 1
* 4765 1
* 15190 1
+ 20874 20875
= 20873 20876
+ 4784 5
* 20878 1
* 4784 1
+ 20880 59
= 20879 20881
all 20882
spec 80 4261 2687
spec 20883 528 20884
spec 20877 20766 20885
refl 20794
law 20887
subst 20872 20794 20867 20886 20888
refl 20868
law 20890
subst 20871 20867 20794 20889 20891
addS 20775 20786
law 20893
subst 20792 20868 20795 20892 20894
subst 20792 20795 20771 20866 20895
+ 20777 208
= 20784 20897
= 1 20789
= 20789 1
* 183 935
* 527 20765
* 20901 20902
* 534 20757
* 1 20904
= 20905 20782
* 298 20756
= 1 20907
= 20907 1
* 298 12232
* 298 17
* 576 20911
= 20912 586
refl 20910
law 20914
subst 20913 12232 527 2687 20915
+ 20425 12847
+ 12983 20917
+ 5 20918
= 1 20912
= 20912 1
+ 5 12983
* 10476 20922
* 10533 18784
= 20924 1
+ 20922 20917
+ 18784 1
+ 17 20136
= 20927 20928
spec 18078 12983 18079
spec 20929 20917 20930
* 51 20922
* 127 20922
+ 20932 20933
* 51 18784
* 142 18784
+ 20935 20936
= 20937 1
+ 20922 20933
+ 18784 20936
= 20940 20927
= 20936 1
+ 12847 20425
+ 1 14449
= 20104 20944
spec 15 12847 2687
spec 20945 20425 20946
* 127 12983
+ 163 20948
* 142 9784
+ 161 20950
= 20951 1
+ 12847 20948
+ 14449 20950
= 20954 20104
= 20950 1
* 5 363
* 17 1445
= 20958 70
refl 20957
law 20960
subst 20959 363 9784 19175 20961
* 12847 17
* 14449 1
* 17 1364
= 20964 20965
spec 12988 127 12989
spec 20966 17 20967
* 163 17
* 161 127
= 20970 1618
refl 20969
law 20972
subst 20971 163 12847 19503 20973
= 1 20970
* 161 1
* 142 70
= 20976 20977
spec 10423 5 10424
spec 20978 17 20979
subst 20975 20969 20948 20980 20973
subst 20956 20969 20963 20974 20981
subst 20956 20963 20957 20968 20982
subst 20956 20957 20425 20962 20983
refl 20953
law 20985
subst 20955 20948 20425 20984 20986
+ 1 20950
= 20951 20988
refl 20949
law 20990
subst 20989 163 12847 19503 20991
subst 20952 20953 20943 20987 20992
* 142 25
+ 161 1364
= 20994 20995
* 379 8
+ 1329 1331
= 20997 20998
all 20999
spec 74 127 2687
spec 21000 5 21001
spec 20996 12983 21002
subst 20942 20949 20943 20993 21003
subst 20942 20943 20917 20947 21004
refl 20939
law 21006
subst 20941 20933 20917 21005 21007
+ 1 20936
= 20937 21009
= 20935 1
* 51 12983
+ 775 21012
+ 8140 19549
= 21014 1
+ 5 21012
+ 17 19549
= 21017 25
spec 56 12983 2687
refl 21016
law 21020
subst 21018 21012 12983 21019 21021
+ 1 19549
= 21014 21023
refl 21013
law 21025
subst 21024 775 5 19563 21026
subst 21015 21016 20922 21022 21027
spec 19570 12983 19576
subst 21011 21013 20922 21028 21029
refl 20934
law 21031
subst 21010 20932 20922 21030 21032
subst 20938 20939 20926 21008 21033
spec 19670 20922 19671
subst 20925 20934 20926 21034 21035
subst 20925 20926 20919 20931 21036
* 10476 12232
* 10533 20911
= 21039 19668
= 20911 1
* 10474 5
* 10476 17
= 21043 1
+ 775 69
+ 8140 363
= 21046 1
+ 5 69
+ 17 363
= 21049 25
refl 21048
law 21051
subst 21050 69 12983 12995 21052
= 21046 20450
refl 21045
law 21055
subst 21054 775 5 19563 21056
subst 21047 21048 20922 21053 21057
= 19650 19653
spec 18335 17 18336
spec 21059 5 21060
subst 21044 21045 20922 21058 21061
= 20911 11815
refl 12232
law 21064
subst 21063 183 10474 10523 21065
subst 21041 21042 20922 21062 21066
refl 21038
law 21068
subst 21040 12232 20922 21067 21069
* 1 20911
= 20912 21071
subst 21072 298 10476 19149 20915
subst 20921 21038 20923 21070 21073
subst 20921 20923 20919 21037 21074
subst 20920 20910 20919 21075 20915
+ 5 12847
* 10474 21077
+ 17 14449
* 10476 21079
= 21080 1
+ 12983 20425
+ 21077 21082
+ 9784 20520
+ 21079 21084
= 21085 1
+ 12847 21082
+ 5 21087
+ 14449 21084
+ 17 21089
= 21090 25
= 21089 1
+ 12983 20943
+ 14449 20520
+ 9784 21094
= 21095 20136
refl 21093
law 21097
subst 21096 20943 20917 20947 21098
+ 14449 20136
+ 9784 20104
= 21100 21101
+ 1188 8
+ 1188 1
+ 5 21104
= 21103 21105
all 21106
spec 34 12847 2687
spec 21107 12983 21108
spec 21102 20425 21109
subst 21092 21093 20918 21099 21110
refl 21088
law 21112
subst 21091 21087 20918 21111 21113
+ 21079 1
+ 17 20104
= 21115 21116
spec 18078 12847 18079
spec 21117 21082 21118
subst 21086 21088 20919 21114 21119
* 51 21077
* 17 21077
+ 21121 21122
* 51 21079
* 127 21079
+ 21124 21125
= 21126 1
+ 21077 21122
+ 21079 21125
= 21129 21115
= 21125 1
+ 69 20556
* 127 14449
+ 363 21133
= 21134 1
+ 12983 20556
+ 9784 21133
= 21137 20136
= 21133 1
* 12983 127
spec 12987 127 12990
* 363 142
= 21142 10409
refl 20566
law 21144
subst 21143 69 12983 12995 21145
= 1 21142
spec 13002 127 13003
subst 21147 20566 20556 21148 21145
subst 21139 20566 21140 21146 21149
subst 21139 21140 20425 21141 21150
refl 21136
law 21152
subst 21138 20556 20425 21151 21153
+ 1 21133
= 21134 21155
refl 21132
law 21157
subst 21156 69 12983 12995 21158
subst 21135 21136 21082 21154 21159
* 127 25
+ 363 253
= 21161 21162
spec 18993 5 18994
spec 21163 12847 21164
subst 21131 21132 21082 21160 21165
refl 21128
law 21167
subst 21130 21122 21082 21166 21168
+ 1 21125
= 21126 21170
= 21124 1
+ 775 20230
* 51 14449
+ 8140 21174
= 21175 1
+ 5 20230
+ 17 21174
= 21178 25
spec 56 12847 2687
refl 21177
law 21181
subst 21179 20230 12847 21180 21182
+ 1 21174
= 21175 21184
refl 21173
law 21186
subst 21185 775 5 19563 21187
subst 21176 21177 21077 21183 21188
spec 19570 12847 19576
subst 21172 21173 21077 21189 21190
refl 21123
law 21192
subst 21171 21121 21077 21191 21193
subst 21127 21128 21083 21169 21194
spec 21059 21077 21060
subst 21081 21123 21083 21195 21196
subst 21081 21083 20919 21120 21197
* 10474 935
* 10476 20756
= 21200 19650
= 20756 1
* 10476 5
* 10533 17
= 21204 1
+ 775 163
+ 8140 161
= 21207 1
+ 5 163
+ 17 161
= 21210 25
refl 21209
law 21212
subst 21211 163 12847 19503 21213
+ 1 161
= 21207 21215
refl 21206
law 21217
subst 21216 775 5 19563 21218
subst 21208 21209 21077 21214 21219
spec 19670 5 19671
subst 21205 21206 21077 21220 21221
= 20756 11815
refl 935
law 21224
subst 21223 298 10476 19149 21225
subst 21202 21203 21077 21222 21226
refl 21199
law 21228
subst 21201 935 21077 21227 21229
* 1 20756
= 20907 21231
refl 20901
law 21233
subst 21232 183 10474 10523 21234
subst 20909 21199 21078 21230 21235
subst 20909 21078 20919 21198 21236
subst 20909 20919 20910 21076 21237
subst 20909 20910 4260 20916 21238
subst 20908 20901 4260 21239 21234
* 4764 1
= 21241 20782
= 1 20904
= 20904 1
* 527 298
* 21245 4260
* 534 576
* 21247 4764
* 1 4764
= 21248 21249
spec 12853 298 12854
refl 21246
law 21252
subst 21250 21245 4260 21251 21253
= 1 21248
* 21247 1
* 534 586
= 21256 21257
spec 12879 298 12880
spec 21258 4260 21259
subst 21255 21246 20902 21260 21253
subst 21244 21246 20725 21254 21261
refl 20902
law 21263
subst 21243 20902 20725 21262 21264
refl 20726
law 21266
subst 21242 20725 20902 21265 21267
subst 20906 4260 20901 21240 21268
* 20756 1
* 15190 21270
* 20907 1800
= 21271 21272
* 15555 59
* 583 857
= 21274 21275
all 21276
* 11106 59
* 1591 70
= 21278 21279
all 21280
all 21281
spec 369 183 2687
spec 21282 527 21283
spec 21277 935 21284
spec 21273 20765 21285
subst 20900 20903 20726 21269 21286
refl 20786
law 21288
subst 20899 20786 20726 21287 21289
refl 20780
law 21291
subst 20898 20726 20786 21290 21292
subst 20785 20788 20771 20896 21293
+ 20777 1
= 20778 21295
refl 20776
law 21297
subst 21296 20724 20727 2687 21298
subst 20779 20780 20771 21294 21299
+ 20758 1
* 4765 21301
+ 20777 20874
= 21302 21303
* 4784 8
+ 20747 20880
= 21305 21306
all 21307
spec 74 4261 2687
spec 21308 20766 21309
spec 21304 1 21310
subst 20774 20776 20771 21300 21311
mp 20772 20773 21312
intro 21313
mp 20764 20768 21314
intro 21315
mp 20755 2687 21316
intro 21317
gen 21318
mp 20730 20746 21319
intro 21320
dne 21321
mp 20723 2687 21322
intro 21323
gen 21324
mp 20624 20714 21325
intro 21326
dne 21327
mp 20621 2687 21328
intro 21329
gen 21330
mp 393 2687 21331
intro 21332
dne 21333
intro 21334
intro 21335
intro 21336
intro 21337
gen 21338
gen 21339
gen 21340
gen 21341
mp 416 20611 21342
intro 21343
* 1445 69
= 21345 1
* 127 83
* 127 69
* 142 21348
= 21349 1
* 127 19090
* 161 163
= 1 21352
spec 20978 70 20979
refl 365
law 21355
subst 21353 365 21351 21354 21356
= 21349 1364
= 21348 1
* 17 163
= 1 21360
= 21360 1
= 21360 70
refl 19090
law 21364
subst 21363 70 11815 11821 21365
subst 21362 20554 20421 20575 21366
subst 21361 19090 20421 21367 21365
* 17 64
= 20948 1
* 1 69
= 20957 59
refl 21371
law 21373
subst 21372 69 12983 12995 21374
* 11815 5
spec 12909 5 12910
* 70 5
= 20969 11815
refl 21378
law 21380
subst 21379 70 11815 11821 21381
= 1 20969
spec 12921 5 12924
subst 21383 21378 21369 21384 21381
subst 21370 21378 21376 21382 21385
subst 21370 21376 21371 21377 21386
subst 21370 21371 20421 21375 21387
= 21348 253
refl 83
law 21390
subst 21389 59 64 20164 21391
subst 21359 21369 20421 21388 21392
subst 21359 20421 19090 21368 21393
refl 21347
law 21395
subst 21358 83 19090 21394 21396
subst 21350 21351 365 21357 21397
spec 19483 59 19484
subst 21346 21347 365 21398 21399
gen 21400
gen 21401
gen 21402
gen 21403
mp 370 21344 21404
intro 21405
* 17 20070
s 21407
= 12235 21408
imp 21409 89
all 21410
imp 21411 89
s 59
* 6 21413
= 21414 356
spec 21410 21413 2687
s 64
* 208 21417
* 1 1
* 1 21419
s 21420
= 21418 21421
* 6 5
s 21423
* 898 21424
= 21425 1
+ 21419 21420
+ 21419 21427
+ 21419 21428
+ 1 21429
+ 1 21430
+ 1 21431
+ 51 21432
+ 51 21433
* 208 208
* 208 21435
s 21436
* 6 6
* 6 21438
s 21439
= 1 21440
= 21440 1
+ 21433 51
+ 354 355
+ 354 21444
+ 354 21445
+ 5 21446
+ 5 21447
+ 5 21448
+ 51 21449
+ 21450 51
= 21451 1
+ 21432 51
+ 51 21453
+ 21449 51
+ 51 21455
= 21456 231
= 21455 1
+ 51 21431
+ 1 21459
spec 19606 21431 19608
+ 21431 51
+ 1 21462
+ 21448 51
+ 5 21464
= 21465 8
= 21464 1
+ 51 21430
+ 1 21468
spec 19606 21430 19608
+ 21430 51
+ 1 21471
+ 21447 51
+ 5 21473
= 21474 8
= 21473 1
+ 51 21429
+ 1 21477
spec 19606 21429 19608
+ 21429 51
+ 1 21480
+ 21446 51
+ 5 21482
= 21483 8
= 21482 1
+ 51 21428
+ 21419 21486
+ 354 231
+ 354 1
+ 51 21489
= 21488 21490
+ 20070 8
+ 20070 1
+ 5 21493
= 21492 21494
all 21495
spec 34 21419 2687
spec 21496 51 21497
spec 21491 21428 21498
+ 21428 51
+ 21419 21500
+ 21445 51
+ 354 21502
= 21503 21489
= 21502 1
+ 51 21427
+ 21419 21506
spec 21491 21427 21498
+ 21427 51
+ 21419 21509
+ 21444 51
+ 354 21511
= 21512 21489
= 21511 1
+ 51 21420
+ 21419 21515
spec 21491 21420 21498
+ 21420 51
+ 21419 21518
+ 355 51
+ 354 21520
= 21521 21489
+ 355 1
+ 1 355
= 21523 21524
spec 15 21420 2687
spec 21525 51 21526
refl 21519
law 21528
subst 21522 21518 21515 21527 21529
+ 21444 1
+ 354 21523
= 21531 21532
+ 20070 5
+ 21534 1
= 21535 21492
all 21536
spec 23 21419 2687
spec 21537 21420 21538
spec 21533 51 21539
subst 21514 21519 21516 21530 21540
subst 21514 21516 21506 21517 21541
refl 21510
law 21543
subst 21513 21509 21506 21542 21544
+ 21445 1
+ 354 21531
= 21546 21547
spec 21537 21427 21538
spec 21548 51 21549
subst 21505 21510 21507 21545 21550
subst 21505 21507 21486 21508 21551
refl 21501
law 21553
subst 21504 21500 21486 21552 21554
+ 21446 1
+ 354 21546
= 21556 21557
spec 21537 21428 21538
spec 21558 51 21559
subst 21485 21501 21487 21555 21560
subst 21485 21487 21477 21499 21561
refl 21481
law 21563
subst 21484 21480 21477 21562 21564
+ 21447 1
+ 5 21556
= 21566 21567
spec 22 21429 18120
spec 21568 51 21569
subst 21476 21481 21478 21565 21570
subst 21476 21478 21468 21479 21571
refl 21472
law 21573
subst 21475 21471 21468 21572 21574
+ 21448 1
+ 5 21566
= 21576 21577
spec 22 21430 18120
spec 21578 51 21579
subst 21467 21472 21469 21575 21580
subst 21467 21469 21459 21470 21581
refl 21463
law 21583
subst 21466 21462 21459 21582 21584
+ 21449 1
+ 5 21576
= 21586 21587
spec 22 21431 18120
spec 21588 51 21589
subst 21458 21463 21460 21585 21590
subst 21458 21460 21433 21461 21591
refl 21454
law 21593
subst 21457 21453 21433 21592 21594
+ 21450 1
+ 51 21586
= 21596 21597
spec 20119 21432 20120
spec 21598 51 21599
subst 21452 21454 21434 21595 21600
s 21433
= 1 21451
+ 21433 0
s 21604
+ 21450 0
s 21606
= 21607 208
add0 21433
law 21609
refl 21605
law 21611
subst 21608 21604 21433 21610 21612
addS 21433 0
law 21614
subst 21452 21605 21602 21613 21615
refl 21443
law 21617
subst 21603 21443 21602 21616 21618
= 21440 208
= 21439 1
+ 1 21419
+ 1 21622
+ 51 21623
* 231 21624
+ 5 354
+ 5 21626
+ 51 21627
* 18331 21628
= 21629 1
+ 1 21428
+ 21624 21631
+ 5 21445
+ 21628 21633
= 21634 1
+ 21623 21631
+ 51 21636
+ 21627 21633
+ 51 21638
= 21639 231
= 21638 1
+ 21622 21631
+ 1 21642
+ 21626 21633
+ 5 21644
= 21645 8
= 21644 1
+ 21419 21631
+ 1 21648
+ 354 21633
+ 5 21650
= 21651 8
+ 354 8
+ 5 21489
= 21653 21654
spec 21496 1 21497
spec 21655 21428 21656
refl 21649
law 21658
subst 21652 21648 21430 21657 21659
+ 21626 1
= 21661 21654
spec 22 21419 18120
spec 21662 21631 21663
subst 21647 21649 21431 21660 21664
refl 21643
law 21666
subst 21646 21642 21431 21665 21667
+ 21627 1
+ 5 21661
= 21669 21670
spec 22 21622 18120
spec 21671 21631 21672
subst 21641 21643 21432 21668 21673
refl 21637
law 21675
subst 21640 21636 21432 21674 21676
+ 21628 1
+ 51 21669
= 21678 21679
spec 20119 21623 20120
spec 21680 21631 21681
subst 21635 21637 21433 21677 21682
* 51 21624
* 1 21624
+ 21684 21685
* 51 21628
* 5 21628
+ 21687 21688
= 21689 1
+ 21624 21685
+ 21628 21688
= 21692 21678
= 21688 1
* 1 21623
+ 52 21695
* 5 21627
+ 18170 21697
= 21698 1
+ 1 21695
+ 5 21697
= 21701 8
= 21697 1
* 1 21622
+ 21419 21704
* 5 21626
+ 354 21706
= 21707 21489
* 5 8
+ 354 59
= 21709 21710
spec 73 1 18223
spec 21711 21419 21712
refl 21705
law 21714
subst 21708 21704 21427 21713 21715
spec 21711 21622 21712
subst 21703 21705 21428 21716 21717
refl 21700
law 21719
subst 21702 21695 21428 21718 21720
+ 1 21697
= 21698 21722
refl 21696
law 21724
subst 21723 52 1 18231 21725
subst 21699 21700 21631 21721 21726
spec 18238 21623 18239
subst 21694 21696 21631 21727 21728
refl 21691
law 21730
subst 21693 21685 21631 21729 21731
+ 1 21688
= 21689 21733
= 21687 1
* 51 21623
+ 14774 21736
* 51 21627
+ 14774 21738
= 21739 1
+ 51 21736
+ 51 21738
= 21742 231
= 21738 1
* 51 21622
+ 55 21745
* 51 21626
+ 775 21747
= 21748 1
+ 1 21745
+ 5 21747
= 21751 8
= 21747 1
* 51 21419
+ 55 21754
* 51 354
+ 775 21756
= 21757 1
+ 1 21754
+ 5 21756
= 21760 8
spec 56 21419 2687
refl 21759
law 21763
subst 21761 21754 21419 21762 21764
+ 1 21756
= 21757 21766
refl 21755
law 21768
subst 21767 55 1 18711 21769
subst 21758 21759 21622 21765 21770
spec 19574 1 19575
spec 19573 21419 21772
subst 21753 21755 21622 21771 21773
refl 21750
law 21775
subst 21752 21745 21622 21774 21776
+ 1 21747
= 21748 21778
refl 21746
law 21780
subst 21779 55 1 18711 21781
subst 21749 21750 21623 21777 21782
spec 19573 21622 21772
subst 21744 21746 21623 21783 21784
refl 21741
law 21786
subst 21743 21736 21623 21785 21787
+ 1 21738
= 21739 21789
refl 21737
law 21791
subst 21790 14774 51 14853 21792
subst 21740 21741 21624 21788 21793
spec 20248 21623 20249
subst 21735 21737 21624 21794 21795
refl 21686
law 21797
subst 21734 21684 21624 21796 21798
subst 21690 21691 21632 21732 21799
spec 18335 1 18336
spec 18334 21624 21801
subst 21630 21686 21632 21800 21802
subst 21630 21632 21433 21683 21803
* 231 21435
* 18331 21438
= 21806 18332
= 21438 1
* 231 231
* 18331 18331
= 21810 1
+ 231 21622
spec 20118 21622 20682
* 1 231
+ 20246 21814
* 51 18331
* 5 18331
+ 21816 21817
= 21818 1
+ 231 21814
+ 18331 21817
= 21821 20117
= 21817 1
+ 52 21419
+ 18170 354
+ 1 354
= 21825 21826
refl 21824
law 21828
subst 21827 52 1 18231 21829
spec 18238 1 18239
subst 21823 21824 21622 21830 21831
refl 21820
law 21833
subst 21822 21814 21622 21832 21834
+ 1 21817
= 21818 21836
= 21816 1
+ 14774 775
= 21839 1
+ 51 55
+ 51 775
= 21842 231
refl 21841
law 21844
subst 21843 55 1 18711 21845
+ 1 775
= 21839 21847
refl 20247
law 21849
subst 21848 14774 51 14853 21850
subst 21840 21841 231 21846 21851
spec 20248 1 20249
subst 21838 20247 231 21852 21853
refl 21815
law 21855
subst 21837 20246 231 21854 21856
subst 21819 21820 21812 21835 21857
spec 18334 231 21801
subst 21811 21815 21812 21858 21859
subst 21811 21812 21624 21813 21860
* 231 208
* 18331 6
= 21863 18332
refl 21862
law 21865
subst 21864 208 231 20703 21866
* 1 6
= 21438 21868
refl 21435
law 21870
subst 21869 208 231 20703 21871
subst 21808 21862 21809 21867 21872
subst 21808 21809 21624 21861 21873
refl 21805
law 21875
subst 21807 21435 21624 21874 21876
* 1 21438
= 21439 21878
refl 21436
law 21880
subst 21879 208 231 20703 21881
subst 21621 21805 21625 21877 21882
subst 21621 21625 21433 21804 21883
refl 21437
law 21885
subst 21620 21436 21433 21884 21886
subst 21442 21602 21443 21619 21887
subst 21442 21443 21434 21601 21888
subst 21441 21437 21434 21889 21886
+ 51 231
+ 51 21622
* 21891 21892
+ 51 18331
+ 51 21626
* 21894 21895
= 21896 1
+ 1 21631
+ 51 21898
+ 21892 21899
+ 5 21633
+ 51 21901
+ 21895 21902
= 21903 1
+ 21622 21899
+ 51 21905
+ 21626 21902
+ 51 21907
= 21908 231
= 21907 1
+ 21419 21899
+ 1 21911
+ 354 21902
+ 5 21913
= 21914 8
= 21913 1
+ 21419 21898
+ 51 21917
+ 354 21901
+ 51 21919
= 21920 231
= 21919 1
spec 21655 21631 21656
subst 21922 21649 21431 21660 21923
refl 21918
law 21925
subst 21921 21917 21431 21924 21926
spec 21491 21898 21498
subst 21916 21918 21459 21927 21928
refl 21912
law 21930
subst 21915 21911 21459 21929 21931
spec 21662 21899 21663
subst 21910 21912 21460 21932 21933
subst 21910 21460 21433 21461 21934
refl 21906
law 21936
subst 21909 21905 21433 21935 21937
+ 21895 1
+ 51 21661
= 21939 21940
spec 20119 21622 20120
spec 21941 21899 21942
subst 21904 21906 21434 21938 21943
* 51 21892
* 231 21892
+ 21945 21946
* 51 21895
* 18331 21895
+ 21948 21949
= 21950 1
+ 21892 21946
+ 21895 21949
= 21953 21939
= 21949 1
+ 1 21427
+ 21892 21956
+ 5 21444
+ 21895 21958
= 21959 1
+ 21622 21956
+ 51 21961
+ 21626 21958
+ 51 21963
= 21964 231
= 21963 1
+ 21419 21956
+ 1 21967
+ 354 21958
+ 5 21969
= 21970 8
spec 21655 21427 21656
refl 21968
law 21973
subst 21971 21967 21631 21972 21974
spec 21662 21956 21663
subst 21966 21968 21898 21975 21976
refl 21962
law 21978
subst 21965 21961 21898 21977 21979
spec 21941 21956 21942
subst 21960 21962 21899 21980 21981
* 1 21892
+ 21945 21983
* 5 21895
+ 21948 21985
= 21986 1
+ 21892 21983
+ 21895 21985
= 21989 21939
= 21985 1
+ 52 21704
+ 18170 21706
= 21993 1
+ 1 21704
+ 5 21706
= 21996 8
refl 21995
law 21998
subst 21997 21704 21427 21713 21999
+ 1 21706
= 21993 22001
refl 21992
law 22003
subst 22002 52 1 18231 22004
subst 21994 21995 21956 22000 22005
spec 18238 21622 18239
subst 21991 21992 21956 22006 22007
refl 21988
law 22009
subst 21990 21983 21956 22008 22010
+ 1 21985
= 21986 22012
= 21948 1
+ 14774 21745
+ 14774 21747
= 22016 1
+ 51 21745
+ 51 21747
= 22019 231
refl 22018
law 22021
subst 22020 21745 21622 21774 22022
= 22016 21778
refl 22015
law 22025
subst 22024 14774 51 14853 22026
subst 22017 22018 21892 22023 22027
spec 20248 21622 20249
subst 22014 22015 21892 22028 22029
refl 21984
law 22031
subst 22013 21945 21892 22030 22032
subst 21987 21988 21957 22011 22033
spec 18334 21892 21801
subst 21955 21984 21957 22034 22035
subst 21955 21957 21899 21982 22036
refl 21952
law 22038
subst 21954 21946 21899 22037 22039
+ 1 21949
= 21950 22041
refl 21947
law 22043
subst 22042 21945 21892 22030 22044
subst 21951 21952 21900 22040 22045
* 21894 1
+ 55 18332
= 22047 22048
spec 18335 231 18336
spec 22049 21892 22050
subst 21897 21947 21900 22046 22051
subst 21897 21900 21434 21944 22052
* 208 1
s 22054
* 21891 22055
* 21894 21424
= 22057 22047
= 21424 1
+ 21622 51
+ 21626 51
= 22061 1
+ 51 21419
+ 1 22063
spec 19606 21419 19608
+ 21419 51
+ 1 22066
+ 354 51
+ 5 22068
= 22069 8
= 21489 21826
spec 15 21419 2687
spec 22071 51 22072
refl 22067
law 22074
subst 22070 22066 22063 22073 22075
spec 21662 51 21663
subst 22062 22067 22064 22076 22077
subst 22062 22064 21892 22065 22078
s 21622
= 1 22061
+ 21622 0
s 22082
+ 21626 0
s 22084
= 22085 208
add0 21622
law 22087
refl 22083
law 22089
subst 22086 22082 21622 22088 22090
addS 21622 0
law 22092
subst 22062 22083 22080 22091 22093
refl 22060
law 22095
subst 22081 22060 22080 22094 22096
= 21424 208
= 21423 1
* 231 1
* 18331 5
= 22101 1
+ 55 21419
+ 775 354
= 22104 21826
refl 22103
law 22106
subst 22105 55 1 18711 22107
spec 18334 1 21801
subst 22102 22103 21622 22108 22109
= 21423 64
refl 22054
law 22112
subst 22111 208 231 20703 22113
subst 22099 22100 21622 22110 22114
refl 22055
law 22116
subst 22098 22054 21622 22115 22117
subst 22059 22080 22060 22097 22118
subst 22059 22060 21892 22079 22119
refl 22056
law 22121
subst 22058 22055 21892 22120 22122
* 1 21424
= 21425 22124
s 208
= 898 1
+ 231 51
+ 18331 51
= 22129 1
+ 51 14879
+ 51 20660
= 22132 231
refl 22131
law 22134
subst 22133 14879 231 20687 22135
spec 20118 51 20682
subst 22130 22131 21891 22136 22137
s 231
= 1 22129
+ 231 0
s 22141
+ 18331 0
s 22143
= 22144 208
add0 231
law 22146
refl 22142
law 22148
subst 22145 22141 231 22147 22149
addS 231 0
law 22151
subst 22130 22142 22139 22150 22152
refl 22128
law 22154
subst 22140 22128 22139 22153 22155
= 898 208
refl 22126
law 22158
subst 22157 208 231 20703 22159
subst 22127 22139 22128 22156 22160
subst 22127 22128 21891 22138 22161
* 22126 22055
refl 22163
law 22164
subst 22125 22126 21891 22162 22165
subst 21426 22056 21893 22123 22166
subst 21426 21893 21434 22053 22167
subst 21426 21434 21437 21890 22168
subst 21422 208 5 14196 22169
mp 21415 21416 22170
intro 22171
mp 21412 2687 22172
intro 22173
gen 22174
mp 211 14189 22175
intro 22176
dne 22177
intro 22178
gen 22179
mp 362 21406 22180
intro 22181
spec 213 1 2687
mp 207 22183 12494
intro 22184
gen 22185
mp 353 22182 22186
intro 22187
imp 331 89
all 22189
= 16794 17
imp 22191 89
all 22192
imp 22193 89
imp 22194 89
imp 631 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
* 208 5
spec 315 22201 2687
spec 22200 17 22202
imp 639 89
all 22204
imp 22205 89
spec 22204 1 2687
imp 16801 639
* 396 1
+ 22209 5
= 22210 527
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
imp 2200 22215
imp 22216 89
imp 22217 2209
all 22218
= 324 534
imp 22220 89
all 22221
imp 22222 89
imp 22223 89
imp 322 22224
imp 22225 89
= 534 333
imp 22227 89
all 22228
imp 22229 89
imp 22230 89
imp 322 22231
imp 22232 89
imp 22226 22233
all 22234
all 22235
spec 344 127 2687
spec 22236 17 22237
spec 22219 5 22238
spec 22208 1 22239
mp 331 22240 2687
mp 340 22207 22241
intro 22242
mp 22206 2687 22243
intro 22244
gen 22245
mp 22190 22203 22246
intro 22247
dne 22248
gen 22249
gen 22250
gen 22251
mp 351 22188 22252
intro 22253
mp 330 2687 16940
intro 22255
dne 22256
mp 322 2687 22257
mp 328 2687 2687
intro 22259
intro 22260
mp 330 2687 22261
intro 22262
dne 22263
spec 479 1 2687
= 1 16953
subst 22266 324 142 2687 16961
subst 12212 324 333 16962 22267
mp 334 22265 22268
intro 22269
mp 481 2687 22270
intro 22271
gen 22272
mp 327 22264 22273
intro 22274
dne 22275
mp 337 22258 22276
intro 22277
intro 22278
gen 22279
gen 22280
gen 22281
gen 22282
mp 345 22254 22283
intro 22284
= 304 183
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
imp 302 22290
imp 22291 89
imp 22292 89
all 22293
imp 22294 89
imp 314 22295
all 22296
= 14201 0
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
imp 14200 22302
imp 22303 89
imp 22304 89
all 22305
imp 22306 89
ind 314
+ 58 0
= 22309 0
imp 22310 89
all 22311
imp 22312 89
imp 22313 89
imp 235 22314
imp 22315 89
spec 22305 0 2687
mp 235 2687 20626
* 208 0
+ 22319 0
= 22320 0
spec 22311 0 2687
* 6 0
+ 22323 0
= 22324 1
mul0 208
law 22326
add0 22319
law 22328
subst 22325 22319 0 22327 22329
mp 22321 22322 22330
intro 22331
mp 22313 22318 22332
intro 22333
mp 22316 22317 22334
intro 22335
mp 22307 22308 22336
+ 586 5
= 22338 298
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
imp 14216 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
mp 308 2687 2687
intro 22349
intro 22350
mp 310 2687 22351
intro 22352
dne 22353
+ 16992 5
= 22355 576
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
imp 14231 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
= 6 298
imp 22366 89
= 8179 576
imp 22368 89
all 22369
imp 22370 89
+ 586 183
= 22372 298
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
imp 22371 22377
imp 22378 89
spec 22363 6 2687
imp 20659 89
= 1918 5
imp 22382 89
all 22383
imp 22384 89
imp 22381 22385
imp 7575 22386
spec 225 6 2687
spec 22387 298 22388
mp 16185 22389 2687
mp 22367 22390 2687
mp 22371 2687 22391
+ 303 6
= 22393 183
spec 22374 1 2687
+ 583 183
= 22396 1
s 304
s 16983
= 22399 208
refl 22398
law 22401
subst 22400 304 17 2687 22402
addS 303 5
law 22404
subst 22397 22398 183 22403 22405
mp 22394 22395 22406
intro 22407
mp 22376 22392 22408
intro 22409
mp 22379 22380 22410
intro 22411
mp 22365 2687 22412
intro 22413
+ 586 0
= 22415 298
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
imp 12159 22420
imp 22421 89
spec 22363 0 2687
spec 235 127 2687
mp 12159 2687 22424
* 298 208
+ 22426 0
= 22427 183
spec 22417 208 2687
+ 17402 0
= 22430 1
+ 303 298
= 17247 1
+ 64 1
+ 64 183
= 22434 22435
= 1 576
= 1 183
refl 6
law 22439
subst 22438 6 298 2687 22440
refl 298
law 22442
subst 22437 298 6 22441 22443
+ 58 6
refl 22445
law 22446
subst 22436 6 298 22444 22447
subst 22433 22393 183 22406 22448
mulS 298 1
law 22450
add0 22426
law 22452
subst 22431 22426 22432 22451 22453
subst 22431 22432 183 22449 22454
mp 22428 22429 22455
intro 22456
mp 22419 22425 22457
intro 22458
mp 22422 22423 22459
intro 22460
mp 22365 2687 22461
intro 22462
mp 22367 22414 22463
intro 22464
dne 22465
mp 22365 2687 22466
intro 22467
gen 22468
mp 307 22354 22469
intro 22470
dne 22471
intro 22472
mp 310 2687 17138
intro 22474
dne 22475
mp 302 22473 22476
mp 22348 2687 22477
intro 22478
gen 22479
mp 313 2687 22480
intro 22481
dne 22482
intro 22483
gen 22484
mp 22297 22337 22485
gen 22486
mp 316 22285 22487
intro 22488
= 8 298
imp 22490 89
all 22491
imp 22492 89
imp 22493 283
imp 244 22494
all 22495
imp 22496 287
imp 22497 89
imp 22498 89
imp 244 22499
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
imp 295 22504
all 22505
imp 1292 283
imp 244 22507
all 22508
imp 22509 215
imp 22510 89
imp 22511 89
imp 244 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
ind 295
= 59 183
imp 22519 89
all 22520
imp 22521 89
imp 1292 22522
imp 244 22523
all 22524
imp 117 89
imp 22525 22526
imp 22527 89
imp 22528 89
imp 235 22529
imp 22530 89
spec 22515 208 2687
= 231 0
imp 22533 89
all 22534
imp 22535 89
spec 196 0 2687
spec 12164 1 12165
spec 12163 0 22538
mp 244 22539 2687
mp 1292 22540 2687
mp 22536 22537 22541
intro 22542
dne 22543
intro 22544
intro 22545
gen 22546
mp 22525 2687 22547
mp 117 22548 16776
intro 22549
mp 22528 22318 22550
intro 22551
mp 22531 22532 22552
intro 22553
mp 22517 22518 22554
= 8 576
imp 22556 89
all 22557
imp 22558 89
imp 22559 283
imp 244 22560
all 22561
imp 650 89
imp 22562 22563
imp 22564 89
imp 22565 89
imp 244 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
* 5 183
= 231 22572
imp 22573 89
all 22574
imp 22575 89
* 17 298
= 59 22577
imp 22578 89
all 22579
imp 22580 89
imp 22493 22581
imp 244 22582
all 22583
= 128 22572
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
imp 22584 22589
imp 22590 89
imp 22591 89
imp 22576 22592
imp 22593 89
spec 22569 21868 2687
spec 251 1 2687
spec 250 6 22596
mp 244 22597 2687
spec 235 5 2687
mp 12514 22598 22599
mp 22576 2687 22600
imp 22438 89
= 70 163
imp 22603 89
all 22604
imp 22605 89
imp 9819 22606
spec 263 5 9860
spec 22607 183 22608
imp 378 431
imp 244 22610
spec 22611 1 2687
mp 244 22612 2687
spec 266 17 19952
spec 224 183 17499
mp 22493 22615 2687
mp 22602 22616 2687
mp 302 22614 22617
mp 279 22613 22618
mp 283 22609 22619
mp 22581 2687 22620
intro 22621
= 64 22572
spec 22579 5 2687
= 11815 22577
subst 847 1 183 2687 9917
* 1 298
= 303 22627
spec 66 183 2687
spec 22628 5 22629
subst 22625 183 1 22626 22630
mp 22623 22624 22631
intro 22632
mp 22581 2687 22633
intro 22634
mp 22602 22622 22635
intro 22636
dne 22637
intro 22638
intro 22639
gen 22640
mp 22584 2687 22641
= 8 22572
imp 22643 89
all 22644
imp 22645 89
spec 4114 1 4115
spec 17650 21868 22647
mp 136 22648 2687
spec 274 1 2687
spec 273 6 22650
mp 12514 22651 22599
mp 22646 22649 22652
mp 22588 22642 22653
intro 22654
mp 22591 22601 22655
intro 22656
mp 22594 22595 22657
intro 22658
intro 22659
mp 136 2687 2687
intro 22661
intro 22662
mp 288 2687 22663
intro 22664
dne 22665
mp 136 22660 22666
intro 22667
mp 286 2687 2687
intro 22669
intro 22670
mp 288 2687 22671
intro 22672
dne 22673
mp 286 22668 22674
intro 22675
mp 289 2687 2687
intro 22677
intro 22678
mp 291 2687 22679
intro 22680
dne 22681
mp 289 22676 22682
intro 22683
mp 291 2687 16146
intro 22685
dne 22686
mp 244 22684 22687
intro 22688
mp 292 22689 2687
mp 22571 2687 22690
intro 22691
gen 22692
mp 294 2687 22693
intro 22694
dne 22695
intro 22696
gen 22697
mp 22506 22555 22698
gen 22699
mp 297 22489 22700
intro 22701
+ 18173 1
= 22703 69
imp 22704 89
all 22705
imp 22706 89
= 25 18173
imp 22708 89
all 22709
imp 22710 89
= 128 18980
imp 22712 89
all 22713
imp 22714 89
+ 18980 1
= 22716 5
imp 22717 89
all 22718
imp 22719 89
imp 22720 136
imp 22715 22721
spec 17651 18170 17652
spec 22722 59 22723
= 5 18170
spec 17502 18170 17503
= 1 18173
refl 18170
law 22728
subst 22727 18170 5 10207 22729
mp 22725 22726 22730
mp 22711 22724 22731
= 22716 163
imp 22733 89
all 22734
imp 22735 89
imp 244 22736
imp 19777 22737
= 162 1362
imp 22739 89
all 22740
imp 22741 89
imp 123 22742
imp 17699 22743
all 22744
= 11751 163
imp 22746 89
all 22747
imp 22748 89
imp 123 22749
imp 12203 22750
all 22751
all 22752
spec 172 5 2687
spec 22753 5 22754
spec 22745 51 22755
spec 22738 1 22756
mp 16177 22757 16179
mp 244 22758 2687
mp 22707 22732 22759
intro 22760
gen 22761
gen 22762
mp 275 22702 22763
intro 22764
+ 10503 1
= 22766 20660
imp 22767 89
all 22768
imp 22769 89
= 10558 18
imp 22771 89
all 22772
imp 22773 89
imp 22774 17648
all 22775
spec 181 5 2687
spec 22776 1 22777
spec 179 51 22778
= 184 20660
imp 22780 89
all 22781
imp 22782 89
= 22766 183
imp 22784 89
all 22785
imp 22786 89
+ 10508 1
= 22788 298
imp 22789 89
all 22790
imp 22791 89
= 22788 5
imp 22793 89
all 22794
imp 22795 89
imp 7575 22796
imp 22792 22797
+ 10545 1
= 22799 17
imp 22800 89
all 22801
imp 22802 89
= 22799 5
imp 22804 89
all 22805
imp 22806 89
imp 123 22807
imp 22803 22808
all 22809
spec 140 20660 2687
spec 22810 6 22811
spec 22798 14879 22812
= 20660 6
imp 20663 22796
spec 125 20660 2687
spec 22815 6 22816
subst 22438 6 18331 20675 22440
subst 20663 18331 6 22818 20661
mp 22814 22817 22819
mp 22787 22813 22820
= 7 20660
imp 22822 89
all 22823
imp 22824 89
imp 201 7575
imp 12220 22826
spec 9233 208 9234
spec 22827 14879 22828
mp 188 22829 2687
= 208 14879
imp 20685 201
spec 125 208 2687
spec 22832 14879 22833
subst 20688 14879 231 20687 20701
subst 20685 231 14879 22835 20703
mp 22831 22834 22836
mp 22825 22830 22837
mp 22783 22821 22838
mp 22770 22779 22839
intro 22840
gen 22841
gen 22842
mp 268 22765 22843
intro 22844
= 1364 363
imp 22846 89
all 22847
imp 22848 89
* 127 64
= 22850 69
spec 22847 64 2687
* 142 12983
= 22853 1
* 253 5
* 1362 17
= 22856 11815
refl 22855
law 22858
subst 22857 253 17 2687 22859
= 1 22856
spec 10419 5 10425
subst 22861 22855 22850 22862 22859
subst 22854 22855 69 22860 22863
mp 22851 22852 22864
intro 22865
mp 22849 2687 22866
intro 22867
gen 22868
mp 256 2687 22869
intro 22870
dne 22871
intro 22872
gen 22873
gen 22874
gen 22875
mp 265 22845 22876
intro 22877
+ 14774 1
= 22879 69
imp 22880 89
all 22881
imp 22882 89
= 231 14774
imp 22884 89
all 22885
imp 22886 89
= 22879 5
imp 22888 89
all 22889
imp 22890 89
imp 22891 244
imp 22887 22892
spec 12164 14774 12165
spec 22893 59 22894
= 51 14774
= 51 1
imp 22897 244
spec 125 51 2687
spec 22898 14774 22899
= 1 14774
refl 14774
law 22902
subst 22901 14774 51 14853 22903
mp 22896 22900 22904
mp 22887 22895 22905
= 22879 163
imp 22907 89
all 22908
imp 22909 89
imp 244 22910
imp 508 22911
= 17710 1362
imp 22913 89
all 22914
imp 22915 89
imp 123 22916
imp 374 22917
all 22918
spec 17725 5 17726
spec 22919 51 22920
spec 22912 1 22921
mp 240 22922 2687
mp 244 22923 2687
mp 22883 22906 22924
intro 22925
intro 22926
gen 22927
gen 22928
mp 252 22878 22929
intro 22930
gen 12520
mp 236 22931 22932
intro 22933
spec 9233 1 9234
spec 15014 5 22935
spec 8490 1 8491
mp 123 22937 2687
mp 202 22938 2687
mp 201 22936 22939
mp 219 22940 2687
mp 9215 9216 22941
intro 22942
dne 22943
intro 22944
intro 22945
gen 22946
gen 22947
mp 230 22934 22948
intro 22949
mp 207 22183 2687
= 577 127
imp 22952 89
all 22953
imp 22954 89
spec 22953 1 2687
+ 576 5
= 22957 1
= 1 148
refl 150
law 22960
subst 22959 150 17 2687 22961
subst 1243 17 150 22962 6173
= 22957 143
+ 51 10504
+ 127 208
+ 142 6
= 1 22967
= 22967 1
+ 142 18331
= 22970 1
+ 51 10557
= 22972 231
spec 12841 1 12842
refl 10536
law 22975
subst 22973 128 10504 22974 22976
+ 142 231
+ 51 143
= 22978 22979
spec 18570 51 18571
spec 22980 1 22981
subst 22971 10536 22965 22977 22982
= 22967 143
refl 22966
law 22985
subst 22984 208 231 20703 22986
subst 22969 10535 22965 22983 22987
subst 22968 22966 22965 22988 22986
+ 10476 1
+ 10533 5
= 22991 1
+ 10533 1
= 22993 22979
spec 20119 127 20120
spec 22994 1 22995
subst 22992 10536 22965 22977 22996
= 22957 13
refl 680
law 22999
subst 22998 298 10476 19149 23000
subst 22958 22990 22965 22997 23001
subst 22958 22965 22966 22989 23002
subst 22964 208 5 14196 23003
subst 22958 150 17 22963 23004
mp 15009 22956 23005
intro 23006
mp 22955 2687 23007
intro 23008
gen 23009
mp 211 22951 23010
intro 23011
dne 23012
mp 15012 2687 23013
intro 23014
= 127 128
subst 23016 0 1 9926 10233
subst 11545 25 5 2687 23017
mp 37 2687 23018
intro 23019
dne 23020
mp 15012 2687 23021
intro 23022
mp 207 23015 23023
intro 23024
dne 23025
mp 15012 2687 23026
intro 23027
gen 23028
mp 122 2687 23029
intro 23030
dne 23031
intro 23032
intro 23033
gen 23034
gen 23035
mp 226 22950 23036
intro 23037
imp 201 89
= 8 183
imp 23040 89
all 23041
imp 23042 89
imp 23039 23043
all 23044
imp 221 23045
all 23046
imp 112 89
imp 23048 1292
all 23049
ind 221
mp 112 2687 9995
intro 23052
dne 23053
intro 23054
gen 23055
mp 23050 23051 23056
= 25 298
imp 23058 89
all 23059
imp 23060 89
spec 190 1 2687
spec 189 17 23062
imp 22563 378
spec 23064 1 2687
imp 650 12187
spec 190 17 2687
spec 23066 1 23067
mp 136 23068 2687
subst 4100 208 5 14196 23069
mp 15012 2687 23070
intro 23071
mp 287 23065 23072
mp 279 23063 23073
subst 22559 208 5 14196 23074
mp 23061 2687 23075
intro 23076
gen 23077
mp 211 22951 23078
intro 23079
dne 23080
mp 23043 2687 23081
intro 23082
spec 112 6 2687
subst 22493 0 1 9926 23084
mp 23043 2687 23085
intro 23086
mp 207 23083 23087
intro 23088
dne 23089
intro 23090
gen 23091
intro 23092
gen 23093
mp 23047 23057 23094
mp 222 23038 23095
intro 23096
= 208 0
imp 23098 89
= 6 208
imp 23100 89
all 23101
imp 23102 89
imp 23099 23103
imp 213 23104
all 23105
imp 12471 89
= 0 208
imp 23108 89
all 23109
imp 23110 89
imp 23107 23111
ind 213
mp 12471 2687 9998
intro 23114
dne 23115
intro 23116
mp 23112 23113 23117
= 208 208
spec 23101 1 2687
refl 208
law 23121
mp 23119 23120 23122
intro 23123
intro 23124
intro 23125
gen 23126
mp 23106 23118 23127
mp 214 23097 23128
intro 23129
mp 201 22936 2687
spec 125 1 2687
spec 124 5 23132
subst 1263 5 1 2687 8540
mp 847 23133 23134
mp 219 23131 23135
mp 9215 9216 23136
intro 23137
intro 23138
gen 23139
gen 23140
mp 205 23130 23141
intro 23142
nz 1
law 23144
+ 5 208
= 23146 12758
+ 1 6
= 23148 9192
= 6 0
imp 23149 23150
+ 1 183
= 23152 13
= 183 5
imp 23153 23154
all 23155
spec 46 208 2687
spec 23156 0 23157
spec 23151 5 23158
+ 17 6
= 23160 1
= 1 10226
refl 12758
law 23163
subst 23162 12758 5 12760 23164
subst 20644 5 12758 23165 2687
+ 17 18331
= 23167 1
+ 17 231
= 23169 20653
spec 18414 51 18415
spec 23170 1 23171
subst 23168 19605 20641 20651 23172
= 23160 25
refl 23146
law 23175
subst 23174 208 231 20703 23176
subst 23161 19604 20641 23173 23177
subst 23161 20641 7 20680 23178
subst 23161 7 12758 23166 23179
mp 23147 23159 23180
mp 23098 23145 23181
mp 89 2687 23182
intro 23183
gen 23184
mp 194 2687 23185
intro 23186
dne 23187
intro 23188
gen 23189
mp 197 23143 23190
intro 23191
spec 12218 1 2687
+ 298 5
= 23194 208
= 1 150
refl 25
law 23197
subst 23196 25 5 2687 23198
subst 1263 5 25 23199 8540
= 23194 1
+ 51 42
s 25
s 150
= 1 23204
= 23204 1
+ 42 51
+ 13234 51
= 23208 1
+ 1 10474
spec 19606 17 19608
+ 1 10503
+ 5 10508
= 23213 8
refl 23212
law 23215
subst 23214 10503 10474 10507 23216
+ 13234 1
= 23218 18412
spec 22 17 18120
spec 23219 51 23220
subst 23209 23212 23210 23217 23221
subst 23209 23210 23202 23211 23222
s 42
= 1 23208
+ 42 0
s 23226
+ 13234 0
s 23228
= 23229 208
add0 42
law 23231
refl 23227
law 23233
subst 23230 23226 42 23232 23234
addS 42 0
law 23236
subst 23209 23227 23224 23235 23237
refl 23207
law 23239
subst 23225 23207 23224 23238 23240
= 23204 208
refl 23203
law 23243
subst 23242 25 42 13269 23244
subst 23206 23224 23207 23241 23245
subst 23206 23207 23202 23223 23246
subst 23205 23203 23202 23247 23244
+ 10476 5
= 23249 1
+ 51 150
= 23251 231
refl 20653
law 23253
subst 23252 25 42 13269 23254
= 22990 10536
spec 20119 17 20120
spec 23256 1 23257
subst 23250 20653 23202 23255 23258
= 23194 13
refl 184
law 23261
subst 23260 183 10474 10523 23262
subst 23201 20652 23202 23259 23263
subst 23201 23202 23203 23248 23264
subst 23195 25 5 23200 23265
mp 185 23193 23266
intro 23267
mp 12220 2687 23268
intro 23269
gen 23270
mp 122 2687 23271
intro 23272
dne 23273
intro 23274
gen 23275
gen 23276
mp 191 23192 23277
intro 23278
spec 145 1 2687
+ 128 5
= 23281 18
= 10558 128
= 10557 127
imp 23283 23284
= 15702 8
= 15701 5
imp 23286 23287
all 23288
spec 40 128 2687
spec 23289 17 23290
spec 23285 5 23291
+ 10557 17
= 23293 1
+ 1 13234
+ 148 5
= 1 23296
= 23296 1
+ 10469 5
= 23299 1
+ 5 10504
spec 32 127 18430
+ 17 10557
= 23303 25
refl 18412
law 23305
subst 23304 128 10504 22974 23306
+ 10469 1
+ 17 143
= 23308 23309
spec 18078 127 18079
spec 23310 1 23311
subst 23300 18412 23301 23307 23312
subst 23300 23301 23295 23302 23313
= 23296 13
refl 174
law 23316
subst 23315 150 13234 13554 23317
subst 23298 23218 23295 23314 23318
subst 23297 174 23295 23319 23317
+ 10504 5
+ 5 142
+ 23322 17
= 23323 1
+ 1 150
+ 5 148
= 23326 8
refl 23325
law 23328
subst 23327 150 13234 13554 23329
+ 23322 1
= 23331 10539
spec 22 127 18120
spec 23332 5 23333
subst 23324 23325 23295 23330 23334
= 23293 42
refl 23281
law 23337
subst 23336 128 10504 22974 23338
subst 23294 23321 23295 23335 23339
subst 23294 23295 174 23320 23340
subst 23294 174 18 2687 23341
mp 23282 23292 23342
mp 129 23280 23343
intro 23344
mp 147 2687 23345
intro 23346
gen 23347
mp 177 2687 23348
intro 23349
dne 23350
intro 23351
gen 23352
gen 23353
gen 23354
mp 182 23279 23355
intro 23356
+ 1698 1
= 23358 161
imp 23359 89
all 23360
imp 23361 89
+ 10319 1
= 23363 1698
imp 23364 89
all 23365
imp 23366 89
+ 12847 1364
+ 1698 23368
= 23369 161
spec 23365 23368 2687
+ 14449 64
+ 10319 23372
= 23373 1618
= 1 17967
refl 490
law 23376
subst 23375 490 142 2687 23377
subst 5949 142 490 23378 12337
* 17967 5
+ 14449 23380
+ 10319 23381
* 17967 1
= 23382 23383
= 1 10557
refl 128
law 23386
subst 23385 128 17 2687 23387
subst 1243 17 128 23388 6173
= 23382 1
+ 12847 1188
+ 10239 23391
+ 64 23392
* 490 128
* 17967 10557
= 1 23395
= 23395 1
+ 5 379
* 23398 10504
+ 17 527
* 23400 23322
= 23401 1
+ 64 12847
+ 10239 1188
+ 23403 23404
+ 12983 14449
+ 1498 14388
+ 23406 23407
= 23408 1
+ 12847 23404
+ 64 23410
+ 14449 23407
+ 12983 23412
= 23413 18817
+ 14449 18048
+ 1498 20104
= 23415 23416
spec 21107 10239 21108
spec 23417 1188 23418
refl 23411
law 23420
subst 23414 23410 23392 23419 23421
+ 23406 1
+ 12983 20104
= 23423 23424
spec 18927 12847 18928
spec 23425 23404 23426
subst 23409 23411 23393 23422 23427
* 5 10504
* 379 10504
+ 23429 23430
* 17 23322
* 527 23322
+ 23432 23433
= 23434 1
+ 23403 23430
+ 23406 23433
= 23437 23423
= 23433 1
+ 1331 1698
+ 11999 10319
= 23441 1
+ 10239 1698
+ 1498 10319
= 23444 18048
spec 18640 127 18641
refl 23443
law 23447
subst 23445 1698 1188 23446 23448
+ 1 10319
= 23441 23450
refl 23440
law 23452
subst 23451 1331 10239 18642 23453
subst 23442 23443 23404 23449 23454
* 527 8
+ 11999 2090
= 23456 23457
spec 14037 1 14038
spec 23458 127 23459
subst 23439 23440 23404 23455 23460
refl 23436
law 23462
subst 23438 23430 23404 23461 23463
+ 1 23433
= 23434 23465
= 23432 1
+ 59 12847
+ 69 14449
= 23469 20944
refl 23468
law 23471
subst 23470 59 64 20164 23472
spec 18187 1 18188
spec 72 127 23474
subst 23467 23468 23403 23473 23475
refl 23431
law 23477
subst 23466 23429 23403 23476 23478
subst 23435 23436 23405 23464 23479
* 23400 1
+ 70 2090
= 23481 23482
* 150 1
+ 253 59
= 23484 23485
all 23486
spec 80 5 2687
spec 23487 379 23488
spec 23483 10504 23489
subst 23402 23431 23405 23480 23490
subst 23402 23405 23393 23428 23491
* 23398 128
* 23400 10557
= 23494 23481
refl 23493
law 23496
subst 23495 128 10504 22974 23497
* 1 10557
= 23395 23499
spec 13338 5 13339
refl 23394
law 23502
subst 23500 490 23398 23501 23503
subst 23397 23493 23399 23498 23504
subst 23397 23399 23393 23492 23505
subst 23396 23394 23393 23506 23503
+ 10239 12847
+ 64 23508
+ 1188 23509
+ 1498 14449
+ 12983 23511
+ 14388 23512
= 23513 1
+ 1188 23508
+ 64 23515
+ 14388 23511
+ 12983 23517
= 23518 18817
= 23517 1
+ 1188 12847
+ 10239 23521
+ 14388 14449
+ 1498 23523
= 23524 18048
+ 14388 1
+ 1 14388
= 23526 23527
spec 15 1188 2687
spec 23528 12847 23529
refl 23522
law 23531
subst 23525 23521 23391 23530 23532
+ 14388 18048
+ 1498 23526
= 23534 23535
+ 14415 8
+ 14415 1
+ 5 23538
= 23537 23539
all 23540
spec 34 1188 2687
spec 23541 10239 23542
spec 23536 12847 23543
subst 23520 23522 23392 23533 23544
refl 23516
law 23546
subst 23519 23515 23392 23545 23547
+ 14388 18817
+ 12983 23526
= 23549 23550
spec 23541 64 23542
spec 23551 23508 23552
subst 23514 23516 23393 23548 23553
* 490 1
+ 12847 23555
+ 1188 23556
+ 14388 23381
= 23558 23526
= 23381 1
+ 64 10239
+ 12847 23561
+ 12983 1498
+ 14449 23563
= 23564 1
+ 12847 10239
+ 64 23566
+ 14449 1498
+ 12983 23568
= 23569 18817
spec 20945 10239 20946
refl 23567
law 23572
subst 23570 23566 23508 23571 23573
+ 14449 18817
= 23575 23424
spec 21107 64 21108
spec 23576 10239 23577
subst 23565 23567 23509 23574 23578
= 23381 20104
= 23380 1
* 23398 1
* 23400 5
= 23583 1
+ 59 1331
+ 69 11999
= 23586 1
+ 64 1331
+ 12983 11999
= 23589 18817
refl 23588
law 23591
subst 23590 1331 10239 18642 23592
= 23586 14006
refl 23585
law 23595
subst 23594 59 64 20164 23596
subst 23587 23588 23561 23593 23597
spec 23483 1 23489
subst 23584 23585 23561 23598 23599
= 23380 64
refl 23555
law 23602
subst 23601 490 23398 23501 23603
subst 23581 23582 23561 23600 23604
refl 23556
law 23606
subst 23580 23555 23561 23605 23607
subst 23560 23562 23509 23579 23608
refl 23557
law 23610
subst 23559 23556 23509 23609 23611
+ 1 23381
= 23382 23613
+ 1698 23556
refl 23615
law 23616
subst 23614 1698 1188 23446 23617
subst 23390 23557 23510 23612 23618
subst 23390 23510 23393 23554 23619
subst 23390 23393 23394 23507 23620
subst 23384 128 17 23389 23621
subst 23374 490 142 23379 23622
mp 23370 23371 23623
intro 23624
mp 23367 2687 23625
intro 23626
gen 23627
mp 131 2687 23628
intro 23629
dne 23630
mp 23362 2687 23631
intro 23632
gen 23633
mp 146 2687 23634
intro 23635
dne 23636
intro 23637
intro 23638
gen 23639
gen 23640
gen 23641
gen 23642
mp 173 23357 23643
intro 23644
+ 10466 1
= 23646 148
imp 23647 89
all 23648
imp 23649 89
+ 1701 1
= 23651 10466
imp 23652 89
all 23653
imp 23654 89
+ 10466 8
= 23656 148
spec 23653 8 2687
+ 1701 18
= 23659 10504
+ 17967 1
= 23659 23661
= 23659 1
+ 5 10530
+ 1 23664
+ 490 128
+ 17967 10557
= 1 23667
= 23667 1
+ 23398 10504
+ 23400 23322
= 23671 1
+ 1 10530
+ 5 23673
spec 32 10530 18430
+ 379 10504
+ 5 23676
+ 527 23322
+ 17 23678
= 23679 25
= 23678 1
+ 1 10466
+ 5 1701
= 23683 8
spec 13338 127 13339
refl 23682
law 23686
subst 23684 10466 10530 23685 23687
+ 534 8
+ 5 11264
= 23689 23690
all 23691
spec 34 379 2687
spec 23692 1 23693
spec 10495 127 23694
subst 23681 23682 23673 23688 23695
refl 23677
law 23697
subst 23680 23676 23673 23696 23698
+ 23400 1
+ 17 10493
= 23700 23701
spec 18078 379 18079
spec 23702 10504 23703
subst 23672 23677 23674 23699 23704
subst 23672 23674 23665 23675 23705
+ 23398 128
+ 23400 10557
= 23708 23700
refl 23707
law 23710
subst 23709 128 10504 22974 23711
+ 1 10557
= 23667 23713
refl 23666
law 23715
subst 23714 490 23398 23501 23716
subst 23669 23707 23670 23712 23717
subst 23669 23670 23665 23706 23718
subst 23668 23666 23665 23719 23716
+ 10530 13
+ 142 527
+ 23722 13684
= 23723 1
+ 1 23398
+ 127 23725
+ 5 23400
+ 142 23727
= 23728 1
+ 127 23398
+ 1 23730
+ 142 23400
+ 5 23732
= 23733 8
+ 142 25
= 23735 23309
spec 18570 5 18571
spec 23736 379 23737
refl 23731
law 23739
subst 23734 23730 23664 23738 23740
spec 10540 23398 18578
subst 23729 23731 23665 23741 23742
+ 379 13
+ 127 23744
+ 527 13684
+ 142 23746
= 23747 143
= 23746 1
+ 1 490
+ 5 17967
= 23751 8
refl 23750
law 23753
subst 23752 490 23398 23501 23754
spec 10495 5 23694
subst 23749 23750 23725 23755 23756
refl 23745
law 23758
subst 23748 23744 23725 23757 23759
+ 23722 1
+ 142 10493
= 23761 23762
= 13763 18567
all 23764
spec 23 127 2687
spec 23765 379 23766
spec 23763 13 23767
subst 23724 23745 23726 23760 23768
subst 23724 23726 23665 23743 23769
+ 10530 8
+ 23722 18
= 23772 23761
refl 23771
law 23774
subst 23773 8 13 13714 23775
+ 1 18
= 23659 23777
refl 23656
law 23779
subst 23778 10466 10530 23685 23780
subst 23663 23771 23721 23776 23781
subst 23663 23721 23665 23770 23782
subst 23663 23665 23666 23720 23783
subst 23662 128 17 23389 23784
subst 23660 490 142 23379 23785
mp 23657 23658 23786
intro 23787
mp 23655 2687 23788
intro 23789
gen 23790
mp 131 2687 23791
intro 23792
dne 23793
mp 23650 2687 23794
intro 23795
gen 23796
mp 146 2687 23797
intro 23798
dne 23799
intro 23800
intro 23801
gen 23802
gen 23803
gen 23804
gen 23805
mp 160 23645 23806
intro 23807
= 10538 17
spec 12201 8 2687
+ 379 18
= 23811 1
= 23811 13
= 1 15701
subst 23814 10557 127 2687 15830
refl 127
law 23816
subst 5927 127 10557 23815 23817
+ 1 23322
+ 15701 5
= 1 23820
= 23820 1
+ 15994 5
= 23823 1
+ 5 12325
spec 32 142 18430
+ 17 490
= 23827 25
spec 10483 1 10484
refl 10539
law 23830
subst 23828 143 12325 23829 23831
+ 15994 1
+ 17 4103
= 23833 23834
spec 18078 142 18079
spec 23835 1 23836
subst 23824 10539 23825 23832 23837
subst 23824 23825 23819 23826 23838
= 23820 13
spec 10483 5 10484
refl 10558
law 23842
subst 23840 10557 23322 23841 23843
subst 23822 23331 23819 23839 23844
subst 23821 10558 23819 23845 23843
+ 142 13
+ 379 13684
= 23848 1
+ 5 15701
= 23850 8
refl 23713
law 23852
subst 23851 10557 23322 23841 23853
spec 10496 1 10497
spec 18569 5 23855
subst 23849 23713 23819 23854 23856
= 23811 4103
refl 10538
law 23859
subst 23858 8 13 13714 23860
subst 23812 23847 23819 23857 23861
subst 23812 23819 10558 23846 23862
subst 23813 10557 127 23818 23863
subst 23812 128 17 23389 23864
mp 23809 23810 23865
intro 23866
mp 12203 2687 23867
intro 23868
gen 23869
mp 131 2687 23870
intro 23871
dne 23872
mp 17648 2687 23873
intro 23874
gen 23875
mp 131 2687 23876
intro 23877
dne 23878
intro 23879
intro 23880
gen 23881
gen 23882
gen 23883
mp 141 23808 23884
intro 23885
= 12758 1
spec 121 0 2687
= 10226 1
subst 23889 5 1 2687 12760
mp 23887 23888 23890
intro 23891
intro 23892
gen 23893
gen 23894
mp 126 23886 23895
intro 23896
= 14879 208
spec 115 51 2687
= 1 6
subst 23900 208 231 20703 23122
subst 20689 231 208 23901 20687
mp 23898 23899 23902
intro 23903
gen 23904
mp 118 23897 23905
intro 23906
spec 110 1 2687
mp 3 23908 11918
intro 23909
gen 23910
mp 113 23907 23911
intro 23912
= 9192 1
spec 105 0 2687
mp 23914 23915 20693
intro 23916
gen 23917
mp 108 23913 23918
intro 23919
* 1 0
= 23921 0
spec 100 0 2687
mul0 1
law 23924
mp 23922 23923 23925
intro 23926
gen 23927
mp 103 23920 23928
intro 23929
spec 95 1 2687
mp 56 23931 18711
intro 23932
gen 23933
mp 98 23930 23934
intro 23935
spec 90 51 2687
mp 53 23937 18231
intro 23938
gen 23939
mp 93 23936 23940
intro 23941
* 69 208
* 5 208
* 17 23944
= 23943 23945
imp 84 23946
all 23947
* 59 0
* 5 23921
= 23949 23950
ind 84
* 69 0
= 23953 1
= 10012 70
= 1 12473
refl 23921
law 23957
subst 23956 23921 0 23925 23958
refl 12473
law 23960
subst 23955 0 23921 23959 23961
= 1 10012
mul0 5
law 23964
subst 23963 12473 0 23965 23961
subst 9989 12473 23950 23962 23966
mul0 59
law 23968
subst 23954 0 23950 23967 23969
mp 23951 23952 23970
* 363 6
= 23972 1
+ 82 69
* 363 5
+ 23975 363
= 23976 1
+ 83 69
+ 21348 363
= 23979 1
+ 59 5
* 17 23981
+ 69 17
* 127 23983
= 23984 253
* 17 6
= 1 23986
mulS 5 1
law 23988
refl 23944
law 23990
subst 23987 23944 23981 23989 23991
refl 23982
law 23993
subst 23985 23981 23944 23992 23994
= 1 23984
* 127 1228
+ 21348 253
= 23997 23998
spec 18993 59 18994
spec 23999 5 24000
subst 23996 23982 23978 24001 23994
subst 23980 23982 23945 23995 24002
= 23976 20450
refl 23974
law 24005
subst 24004 82 83 2687 24006
subst 23977 23978 23945 24003 24007
mulS 69 1
law 24009
subst 23973 23974 23945 24008 24010
intro 24011
gen 24012
mp 23948 23971 24013
gen 24014
gen 24015
mp 87 23942 24016
intro 24017
* 13724 5
= 24019 1
* 1 18
* 5 13724
= 24022 1
+ 11815 64
+ 12847 12983
= 24025 1
+ 70 64
+ 163 12983
= 24028 9961
spec 66 1 2687
spec 65 5 24030
refl 24027
law 24032
subst 24029 64 59 24031 24033
+ 1 12983
= 24025 24035
spec 65 17 24030
refl 24024
law 24038
subst 24036 11815 70 24037 24039
subst 24026 24027 77 24034 24040
* 5 128
+ 12847 59
= 24042 24043
spec 73 17 18223
spec 24044 5 24045
subst 24023 24024 77 24041 24046
* 13724 1
* 1 13724
= 24048 24049
spec 66 18 2687
spec 24050 1 24051
subst 24020 24021 77 24047 24052
gen 24053
gen 24054
gen 24055
mp 81 24018 24056
intro 24057
* 17 23146
* 17 208
+ 69 24060
= 24059 24061
imp 72 24062
all 24063
* 5 9192
+ 59 12473
= 24065 24066
ind 72
* 17 12758
= 24069 1
= 69 1
+ 59 0
+ 69 0
= 24073 1228
refl 24072
law 24075
subst 24074 0 12473 23966 24076
= 1 24073
add0 59
law 24079
subst 24078 24072 59 24080 24076
subst 24071 24072 24066 24077 24081
= 24069 70
refl 24065
law 24084
subst 24083 9192 1 20693 24085
subst 24070 59 24066 24082 24086
mp 24067 24068 24087
* 127 23160
= 24089 1
* 17 9
s 18
* 127 24092
= 24093 1
+ 68 17
* 127 18
+ 24096 127
= 24097 1
+ 71 17
+ 363 163
+ 24100 127
= 24101 1
+ 70 17
+ 69 24103
+ 163 127
+ 363 24105
= 24106 1414
* 127 6
= 1 24108
mulS 17 1
law 24110
refl 24060
law 24112
subst 24109 24060 24103 24111 24113
refl 24104
law 24115
subst 24107 24103 24060 24114 24116
+ 24100 1
+ 363 9961
= 24118 24119
+ 11974 1
+ 1445 8
= 24121 24122
all 24123
spec 23 69 2687
spec 24124 70 24125
spec 24120 17 24126
subst 24102 24104 24061 24117 24127
= 24097 10504
refl 24095
law 24130
subst 24129 68 71 2687 24131
subst 24098 24099 24061 24128 24132
mulS 17 8
law 24134
subst 24094 24095 24061 24133 24135
= 24089 253
addS 5 1
law 24138
refl 24059
law 24140
subst 24137 23146 9 24139 24141
subst 24090 24091 24061 24136 24142
intro 24143
gen 24144
mp 24064 24088 24145
gen 24146
gen 24147
mp 75 24058 24148
intro 24149
= 23944 22201
imp 65 24151
all 24152
= 23921 48
ind 65
= 12473 1
subst 9946 48 0 9944 9948
subst 24156 0 48 24157 23925
mp 24154 24155 24158
= 23986 1
= 23983 1
+ 64 5
* 6 17
= 1 24163
spec 62 1 2687
spec 61 5 24165
refl 22201
law 24167
subst 24164 22201 24162 24166 24168
= 23983 42
refl 23981
law 24171
subst 24170 59 64 2687 24172
subst 24161 24162 22201 24169 24173
subst 24160 23981 22201 24174 23989
intro 24175
gen 24176
mp 24153 24159 24177
gen 24178
mp 67 24150 24179
intro 24180
* 6 208
+ 23944 208
= 24182 24183
imp 61 24184
all 24185
+ 23921 0
= 22319 24187
ind 61
= 22323 1
+ 12473 0
= 1 24191
add0 23921
law 24193
refl 24187
law 24195
subst 24192 24187 23921 24194 24196
subst 9989 23921 24187 24197 23959
subst 24190 0 24187 24198 22327
mp 24188 24189 24199
* 183 6
= 24201 1
+ 12232 183
= 24203 1
+ 60 6
+ 69 5
+ 24206 183
= 24207 1
+ 60 5
s 24209
+ 24206 17
s 24211
= 24212 1
+ 23981 1
s 24214
+ 23983 5
s 24216
= 24217 1
+ 23981 208
+ 23983 6
= 24220 23148
refl 24219
law 24222
subst 24221 23981 23944 23992 24223
= 1 24220
addS 23981 1
law 24226
subst 24225 24219 24215 24227 24223
subst 24218 24219 24183 24224 24228
= 24212 208
+ 24206 1
+ 1228 5
= 24231 24232
+ 460 1
+ 1414 5
= 24234 24235
all 24236
spec 29 59 2687
spec 24237 1 24238
spec 24233 5 24239
refl 24210
law 24241
subst 24230 24209 24214 24240 24242
subst 24213 24215 24183 24229 24243
addS 60 5
law 24245
subst 24208 24210 24183 24244 24246
= 24203 23152
subst 24248 58 60 2687 22447
subst 24204 24205 24183 24247 24249
mulS 6 1
law 24251
subst 24202 22445 24183 24250 24252
intro 24253
gen 24254
mp 24186 24200 24255
gen 24256
mp 63 24181 24257
intro 24258
* 51 208
= 24260 208
imp 56 24261
all 24262
= 9092 0
ind 56
mp 24264 24265 9172
* 51 6
= 24267 1
+ 55 51
+ 775 51
= 24270 1
+ 55 0
s 24272
+ 775 0
s 24274
= 24275 1
s 55
= 776 208
refl 24277
law 24279
subst 24278 55 1 2687 24280
= 24275 208
add0 55
law 24283
refl 24273
law 24285
subst 24282 24272 55 24284 24286
subst 24276 24277 208 24281 24287
addS 55 0
law 24289
subst 24271 24273 208 24288 24290
mulS 51 1
law 24292
subst 24268 24269 208 24291 24293
intro 24294
gen 24295
mp 24263 24266 24296
mp 57 24259 24297
intro 24298
= 18170 1
+ 23921 1
+ 12473 5
= 24302 1
= 24302 13
refl 24301
law 24305
subst 24304 23921 0 23925 24306
subst 24303 2 1 11918 24307
mulS 1 0
law 24309
subst 24300 24301 1 24308 24310
gen 24311
mp 54 24299 24312
intro 24313
* 0 208
= 24315 0
imp 49 24316
all 24317
* 0 0
= 24319 0
ind 49
mul0 0
law 24322
mp 24320 24321 24323
* 0 6
= 24325 1
+ 48 0
+ 9945 0
= 24328 1
add0 48
law 24330
subst 24329 48 0 2687 24331
mulS 0 1
law 24333
subst 24326 24327 0 24332 24334
intro 24335
gen 24336
mp 24318 24324 24337
mp 50 24314 24338
intro 24339
= 128 25
imp 24341 2162
= 143 8
imp 24343 6097
all 24344
spec 40 17 2687
spec 24345 5 24346
spec 24342 1 24347
= 150 1
= 13234 1
spec 14 5 20686
subst 24350 13 8 24351 2687
subst 24349 42 8 24352 13269
mp 36 24348 24353
intro 24354
gen 24355
gen 24356
gen 24357
mp 47 24340 24358
intro 24359
+ 17 208
= 24361 23146
imp 24362 37
imp 38 24363
all 24364
= 12758 9192
imp 24366 119
ind 38
subst 23889 9192 1 20693 2687
subst 1461 12758 1 24369 23165
intro 24370
mp 24367 24368 24371
= 23203 9
inj 25 8
law 24374
+ 127 6
= 24376 1
subst 24377 23146 9 24139 2687
= 1 24376
addS 17 1
law 24380
refl 24361
law 24382
subst 24379 24361 23203 24381 24383
subst 23206 24361 9 24378 24384
mp 24373 24375 24385
mp 36 2687 24386
intro 24387
intro 24388
gen 24389
mp 24365 24372 24390
gen 24391
gen 24392
mp 41 24360 24393
intro 24394
+ 127 18
= 24396 1
+ 13724 5
= 24398 1
+ 13684 1
+ 13813 1
= 24401 18844
spec 18078 17 18079
spec 24402 1 24403
= 24398 13
spec 10505 5 10506
refl 19
law 24407
subst 24405 18 13684 24406 24408
subst 24399 24400 31 24404 24409
= 1 24398
+ 13724 1
= 24412 18843
spec 10560 5 10561
spec 24413 1 24414
subst 24411 19 20 24415 24408
subst 24397 19 31 24410 24416
gen 24417
gen 24418
gen 24419
mp 35 24395 24420
intro 24421
+ 17 13
+ 150 17
= 1 24424
spec 10560 1 10561
spec 18077 5 24426
refl 26
law 24428
subst 24425 26 24423 24427 24429
= 24396 128
refl 20
law 24432
subst 24431 8 13 13714 24433
subst 24397 24423 26 24430 24434
subst 24399 20 26 24435 24415
gen 24436
gen 24437
gen 24438
mp 30 24422 24439
intro 24440
+ 18 208
+ 17 23146
= 24442 24443
imp 21 24444
all 24445
+ 8 0
+ 5 9192
= 24447 24448
ind 21
+ 18 0
= 24451 1
= 18 25
= 1 12758
refl 9192
law 24455
subst 24454 9192 1 20693 24456
refl 8
law 24458
subst 24453 1 9192 24457 24459
add0 8
law 24461
subst 24452 8 24448 24460 24462
mp 24449 24450 24463
+ 13724 6
= 24465 1
s 19
s 24398
= 24468 1
s 20
s 24396
= 24471 1
+ 17 9
+ 127 24092
= 24474 128
= 1 23160
subst 24476 23146 9 24139 23176
refl 24473
law 24478
subst 24475 9 23146 24477 24479
= 1 24474
addS 17 8
law 24482
subst 24481 24473 24470 24483 24479
subst 24472 24473 24443 24480 24484
= 24468 208
refl 24467
law 24487
subst 24486 19 20 2687 24488
subst 24469 24470 24443 24485 24489
addS 18 1
law 24491
subst 24466 24467 24443 24490 24492
intro 24493
gen 24494
mp 24446 24464 24495
gen 24496
gen 24497
mp 24 24441 24498
intro 24499
= 23146 20636
imp 14 24501
all 24502
= 9192 2
ind 14
= 1 13753
refl 2
law 24507
subst 24506 2 1 11918 24508
subst 23887 1 2 24509 20693
mp 24504 24505 24510
= 24092 1
s 13
= 1 20639
spec 11 1 2687
spec 10 5 24515
subst 24514 20636 24513 24516 20705
= 24092 208
refl 9
law 24519
subst 24518 8 13 2687 24520
subst 24512 24513 20636 24517 24521
subst 23161 9 20636 24522 24139
intro 24523
gen 24524
mp 24503 24511 24525
gen 24526
mp 16 24500 24527
intro 24528
+ 6 208
s 23146
= 24530 24531
imp 10 24532
all 24533
+ 208 0
= 24535 20690
ind 10
+ 6 0
= 24538 1
subst 23100 1 9192 24457 23122
add0 208
law 24541
subst 24539 208 20690 24540 24542
mp 24536 24537 24543
+ 183 6
= 24545 1
s 7
s 20642
= 24548 1
s 9
s 24092
= 24551 208
refl 24550
law 24553
subst 24552 9 23146 24477 24554
= 24548 208
refl 24547
law 24557
subst 24556 7 9 2687 24558
subst 24549 24550 24531 24555 24559
addS 6 1
law 24561
subst 24546 24547 24531 24560 24562
intro 24563
gen 24564
mp 24534 24544 24565
gen 24566
mp 12 24529 24567
intro 24568
+ 0 208
= 24570 208
imp 3 24571
all 24572
= 9189 0
ind 3
mp 24574 24575 9191
+ 0 6
= 24577 1
s 2
s 13753
= 24580 208
refl 24579
law 24582
subst 24581 2 1 2687 24583
addS 0 1
law 24585
subst 24578 24579 208 24584 24586
intro 24587
gen 24588
mp 24573 24576 24589
mp 4 24569 24590"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False)) → ((((∀ n8 : Nat, (((n2 * n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n5 + (n0 * n7)) = (n6 + (n0 * n8))) → False)) → False) → False)) → False) → (n3 = n4)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = n4)))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False)) → ((((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = (n3 + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n1 = n2))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) ∧ (∀ n7 : Nat, (((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))))))) → (∃ n8 : Nat, ((n2 * n8) = n7))) ∧ ((∃ n8 : Nat, ((n2 * n8) = n7)) → (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n1)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n1))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ (∃ n9 : Nat, (∃ n10 : Nat, ((n8 + (n0 * n9)) = ((Nat.succ 0) + (n0 * n10))))))))))) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((n5 + (n0 * n7)) = (n6 + (n0 * n8))))) → (n3 = n4)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n3) * n1))) + n4)))) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (n3 = n4)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + n3))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → (∃ n5 : Nat, ((n2 * n5) = n4))) ∧ ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))))))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = (n3 + (n0 * n7)))))))))))))))))))))) :=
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
