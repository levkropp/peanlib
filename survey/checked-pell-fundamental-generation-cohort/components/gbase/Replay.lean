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
  peanis_table% "v n9
v n8
* 0 1
z
= 2 3
v n7
v n6
* 5 6
= 7 3
v n5
v n4
* 9 10
= 11 3
* 5 5
* 6 6
+ 13 14
* 9 9
* 10 10
+ 16 17
* 1 18
* 10 9
+ 20 11
* 0 21
+ 19 22
+ 15 23
+ 24 3
* 6 5
+ 26 7
* 0 18
* 1 21
+ 28 29
+ 27 30
s 3
+ 31 32
= 25 33
+ 32 5
s 35
v n0
+ 36 37
= 38 1
bot
imp 39 40
all 41
imp 42 40
s 9
+ 44 37
= 45 6
imp 46 40
all 47
imp 48 40
v n3
v n2
* 50 51
= 52 3
v n1
* 54 37
= 55 3
* 50 50
* 51 51
+ 57 58
v n12
* 54 54
* 37 37
+ 61 62
* 60 63
v n13
* 37 54
+ 66 55
* 65 67
+ 64 68
+ 59 69
+ 70 3
* 51 50
+ 72 52
* 65 63
* 60 67
+ 74 75
+ 73 76
+ 77 32
= 71 78
+ 32 50
s 80
+ 81 37
= 82 10
imp 83 40
all 84
imp 85 40
v n11
+ 60 87
+ 88 37
+ 10 50
= 89 90
imp 91 40
all 92
imp 93 40
imp 86 94
imp 79 95
imp 56 96
imp 53 97
all 98
all 99
all 100
all 101
imp 102 40
imp 49 103
imp 104 40
imp 105 40
imp 43 106
imp 107 40
* 1 63
* 0 67
+ 109 110
+ 59 111
+ 112 3
* 0 63
* 1 67
+ 114 115
+ 73 116
+ 117 32
= 113 118
s 50
+ 120 37
= 121 10
imp 122 40
all 123
imp 124 40
+ 54 37
= 126 51
imp 127 40
all 128
imp 129 40
= 126 3
+ 9 10
= 126 132
imp 133 40
all 134
imp 135 40
+ 32 3
* 137 137
+ 138 32
+ 3 3
* 140 140
+ 141 3
+ 139 142
* 143 143
+ 144 139
s 145
+ 146 37
* 32 54
s 148
= 147 149
imp 150 40
all 151
imp 152 40
* 37 149
+ 154 145
= 51 155
imp 156 40
all 157
imp 158 40
imp 159 40
imp 153 160
imp 161 40
+ 5 6
* 163 163
+ 164 5
* 132 132
+ 166 9
+ 165 167
* 168 168
+ 169 165
s 170
+ 171 37
* 120 54
s 173
= 172 174
imp 175 40
all 176
imp 177 40
* 37 174
+ 179 170
= 51 180
imp 181 40
all 182
imp 183 40
imp 184 40
imp 178 185
imp 186 40
= 121 6
imp 188 40
all 189
imp 190 40
s 51
+ 192 37
* 120 10
s 194
= 193 195
imp 196 40
all 197
imp 198 40
* 37 195
+ 200 51
= 9 201
imp 202 40
all 203
imp 204 40
imp 205 40
imp 199 206
imp 207 40
s 54
+ 209 37
s 120
* 211 10
s 212
= 210 213
imp 214 40
all 215
imp 216 40
* 37 213
+ 218 54
= 9 219
imp 220 40
all 221
imp 222 40
imp 223 40
imp 217 224
imp 225 40
= 0 170
+ 50 51
* 228 228
+ 229 50
* 126 126
+ 231 54
+ 230 232
* 233 233
+ 234 230
= 1 235
v n21
* 5 237
v n20
* 6 239
+ 238 240
v n23
v n19
* 9 243
v n18
* 10 245
+ 244 246
* 242 247
v n22
* 10 243
* 9 245
+ 250 251
* 249 252
+ 248 253
+ 241 254
+ 255 51
* 6 237
* 5 239
+ 257 258
* 249 247
* 242 252
+ 260 261
+ 259 262
+ 263 50
= 256 264
* 5 243
* 6 245
+ 266 267
* 9 237
* 10 239
+ 269 270
+ 268 271
+ 272 37
* 6 243
* 5 245
+ 274 275
* 10 237
* 9 239
+ 277 278
+ 276 279
+ 280 54
= 273 281
imp 282 40
imp 56 283
imp 284 40
imp 285 40
imp 265 286
imp 287 40
imp 288 40
imp 53 289
imp 290 40
imp 291 40
imp 236 292
imp 293 40
imp 294 40
imp 227 295
imp 296 40
imp 297 40
all 298
imp 299 40
imp 300 40
all 301
imp 302 40
imp 303 40
all 304
imp 305 40
imp 306 40
all 307
imp 308 40
imp 309 40
all 310
imp 311 40
imp 312 40
all 313
imp 314 40
imp 315 40
all 316
imp 317 40
imp 318 40
all 319
imp 320 40
imp 226 321
imp 208 322
imp 191 323
all 324
all 325
all 326
imp 327 40
imp 187 328
imp 329 40
imp 330 40
imp 162 331
imp 332 40
imp 333 40
all 334
imp 335 40
imp 336 40
all 337
imp 338 40
imp 339 40
imp 136 340
imp 341 40
imp 342 40
all 343
imp 344 40
imp 131 345
imp 130 346
imp 125 347
imp 119 348
imp 56 349
imp 53 350
imp 108 351
imp 34 352
imp 12 353
imp 8 354
imp 4 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
all 363
all 364
all 365"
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
v n5
+ 231 17
+ 127 112
= 232 233
= 113 18
+ 231 1
+ 127 5
= 236 237
imp 235 238
imp 234 239
all 240
all 241
all 242
all 243
all 244
all 245
v n7
+ 247 127
v n6
+ 249 231
= 248 250
+ 247 112
+ 252 128
+ 249 17
+ 231 5
+ 254 255
= 253 256
imp 235 257
imp 251 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
all 266
+ 5 17
+ 1 112
= 268 269
imp 235 270
all 271
all 272
all 273
all 274
= 59 0
* 5 5
* 1 1
+ 277 278
+ 279 0
+ 64 59
* 8 8
+ 281 282
= 280 283
imp 276 284
all 285
all 286
= 18 113
imp 235 288
all 289
all 290
all 291
all 292
* 231 5
* 127 1
+ 294 295
* 112 1
+ 69 297
+ 296 298
* 127 5
* 231 1
+ 300 301
+ 148 70
+ 302 303
= 299 304
imp 234 305
all 306
all 307
all 308
all 309
all 310
all 311
* 247 112
* 249 17
+ 313 314
+ 315 302
* 249 112
* 247 17
+ 317 318
+ 319 296
= 316 320
imp 235 321
imp 251 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
* 112 17
= 332 0
* 112 112
* 17 17
+ 334 335
* 127 279
* 231 281
+ 337 338
+ 336 339
+ 340 0
* 17 112
+ 342 332
* 231 279
* 127 281
+ 344 345
+ 343 346
+ 347 51
= 341 348
+ 112 17
* 350 350
* 127 282
+ 351 352
* 231 282
+ 51 354
= 353 355
imp 349 356
imp 276 357
imp 333 358
all 359
all 360
all 361
all 362
all 363
all 364
= 7 17
imp 366 89
all 367
imp 368 89
imp 200 369
all 370
all 371
s 127
+ 373 1
= 374 112
imp 375 89
all 376
imp 377 89
+ 51 1
= 379 17
imp 380 89
all 381
imp 382 89
s 146
+ 384 1
= 385 148
imp 386 89
all 387
imp 388 89
imp 108 389
imp 383 390
imp 378 391
all 392
all 393
all 394
all 395
= 379 6
imp 397 89
all 398
imp 399 89
all 400
s 51
+ 402 1
= 403 5
imp 404 89
all 405
imp 406 89
= 403 277
imp 408 89
all 409
imp 410 89
imp 407 411
all 412
imp 173 108
all 414
all 415
= 278 51
= 1 51
imp 417 418
all 419
* 231 127
= 421 0
= 350 51
imp 216 423
imp 356 424
imp 276 425
imp 333 426
imp 422 427
all 428
all 429
all 430
all 431
all 432
all 433
= 5 0
imp 192 435
imp 276 436
all 437
all 438
imp 369 191
imp 276 440
all 441
all 442
imp 204 191
imp 276 444
all 445
all 446
s 112
+ 448 1
* 51 5
s 450
= 449 451
imp 452 89
all 453
imp 454 89
* 1 451
+ 456 112
= 17 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 455 462
imp 463 89
= 449 0
imp 465 89
all 466
imp 467 89
* 448 127
s 469
= 169 470
imp 471 89
all 472
imp 473 89
* 1 470
+ 475 17
= 231 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 474 481
imp 482 89
s 448
* 484 127
s 485
= 7 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 5
= 231 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
v n9
+ 247 249
* 501 501
+ 502 247
+ 231 127
* 504 504
+ 505 231
+ 503 506
* 507 507
+ 508 503
= 500 509
v n8
+ 351 112
+ 282 5
+ 512 513
* 514 514
+ 515 512
= 511 516
v n17
* 247 518
v n16
* 249 520
+ 519 521
v n19
v n15
* 231 524
v n14
* 127 526
+ 525 527
* 523 528
v n18
* 127 524
* 231 526
+ 531 532
* 530 533
+ 529 534
+ 522 535
+ 536 17
* 249 518
* 247 520
+ 538 539
* 530 528
* 523 533
+ 541 542
+ 540 543
+ 544 112
= 537 545
* 247 524
* 249 526
+ 547 548
* 231 518
* 127 520
+ 550 551
+ 549 552
+ 553 1
* 249 524
* 247 526
+ 555 556
* 127 518
* 231 520
+ 558 559
+ 557 560
+ 561 5
= 554 562
imp 563 89
imp 276 564
imp 565 89
imp 566 89
imp 546 567
imp 568 89
imp 569 89
imp 333 570
imp 571 89
imp 572 89
imp 517 573
imp 574 89
imp 575 89
imp 510 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
imp 584 89
all 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 89
all 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 499 602
imp 483 603
imp 468 604
all 605
all 606
all 607
imp 608 89
imp 464 609
imp 610 89
imp 611 89
imp 464 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
all 621
all 622
all 623
all 624
all 625
all 626
* 511 282
+ 351 628
* 500 282
+ 51 630
= 629 631
= 17 0
= 112 51
= 51 112
= 0 17
= 0 5
= 0 1
imp 638 89
imp 637 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
imp 644 89
imp 635 645
imp 646 89
= 2 233
imp 648 89
all 649
imp 650 89
+ 51 0
* 652 652
+ 653 51
+ 0 0
* 655 655
+ 656 0
+ 654 657
* 658 658
+ 659 654
s 660
+ 661 1
= 662 451
imp 663 89
all 664
imp 665 89
+ 456 660
= 17 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 666 672
imp 673 89
* 250 250
+ 675 249
* 233 233
+ 677 127
+ 676 678
* 679 679
+ 680 676
s 681
+ 682 1
= 683 451
imp 684 89
all 685
imp 686 89
+ 456 681
= 17 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
v n20
* 247 696
* 249 523
+ 697 698
v n22
* 231 530
+ 701 558
* 700 702
v n21
* 127 530
+ 705 550
* 704 706
+ 703 707
+ 699 708
+ 709 17
* 249 696
* 247 523
+ 711 712
* 704 702
* 700 706
+ 714 715
+ 713 716
+ 717 112
= 710 718
* 247 530
+ 720 538
* 231 696
* 127 523
+ 722 723
+ 721 724
+ 725 1
* 249 530
+ 727 519
* 127 696
* 231 523
+ 729 730
+ 728 731
+ 732 5
= 726 733
imp 734 89
imp 276 735
imp 736 89
imp 737 89
imp 719 738
imp 739 89
imp 740 89
imp 333 741
imp 742 89
imp 743 89
imp 517 744
imp 745 89
imp 746 89
imp 510 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
imp 499 773
imp 483 774
imp 468 775
all 776
all 777
all 778
imp 779 89
imp 695 780
imp 781 89
imp 782 89
imp 674 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 89
imp 651 792
imp 793 89
= 8 504
imp 795 89
all 796
imp 797 89
s 509
+ 799 1
* 448 5
s 801
= 800 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 509
= 17 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 449 249
imp 816 89
all 817
imp 818 89
* 247 704
+ 820 711
v n23
+ 730 705
* 822 823
+ 723 701
* 700 825
+ 824 826
+ 821 827
+ 828 17
* 249 704
+ 830 697
* 700 823
* 822 825
+ 832 833
+ 831 834
+ 835 112
= 829 836
+ 712 727
* 231 704
+ 839 729
+ 838 840
+ 841 1
+ 698 720
* 127 704
+ 844 722
+ 843 845
+ 846 5
= 842 847
imp 848 89
imp 276 849
imp 850 89
imp 851 89
imp 837 852
imp 853 89
imp 854 89
imp 333 855
imp 856 89
imp 857 89
imp 517 858
imp 859 89
imp 860 89
imp 510 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 499 887
imp 483 888
imp 819 889
all 890
all 891
all 892
imp 893 89
imp 815 894
imp 895 89
imp 896 89
imp 674 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
imp 798 906
imp 907 89
imp 908 89
hyp
spec 909 0 910
spec 97 350 910
mp 651 910 912
+ 231 112
* 914 914
+ 915 231
+ 503 916
* 917 917
+ 918 503
s 919
+ 920 1
= 921 451
imp 922 89
all 923
imp 924 89
+ 456 919
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 925 931
imp 932 89
imp 468 889
all 934
all 935
all 936
imp 937 89
imp 933 938
imp 939 89
imp 940 89
imp 674 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
+ 112 0
* 950 950
+ 951 112
+ 503 952
* 953 953
+ 954 503
s 955
+ 956 1
= 957 451
imp 958 89
all 959
imp 960 89
+ 456 955
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 938
imp 970 89
imp 971 89
imp 674 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
* 252 252
+ 981 247
+ 982 657
* 983 983
+ 984 982
s 985
+ 986 1
= 987 451
imp 988 89
all 989
imp 990 89
+ 456 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 938
imp 1000 89
imp 1001 89
imp 674 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
+ 952 657
* 1011 1011
+ 1012 952
s 1013
+ 1014 1
= 1015 451
imp 1016 89
all 1017
imp 1018 89
+ 456 1013
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 1027 938
imp 1028 89
imp 1029 89
imp 674 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 464 938
imp 1039 89
imp 1040 89
imp 464 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
* 247 700
+ 1050 830
v n24
+ 722 527
* 1052 1053
+ 729 532
* 822 1055
+ 1054 1056
+ 1051 1057
+ 1058 17
* 249 700
+ 1060 820
* 822 1053
* 1052 1055
+ 1062 1063
+ 1061 1064
+ 1065 112
= 1059 1066
+ 697 548
* 231 700
+ 1069 844
+ 1068 1070
+ 1071 1
+ 711 556
* 127 700
+ 1074 839
+ 1073 1075
+ 1076 5
= 1072 1077
imp 1078 89
imp 276 1079
imp 1080 89
imp 1081 89
imp 1067 1082
imp 1083 89
imp 1084 89
imp 333 1085
imp 1086 89
imp 1087 89
imp 517 1088
imp 1089 89
imp 1090 89
imp 510 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 499 1117
imp 483 1118
imp 468 1119
all 1120
all 1121
all 1122
imp 1123 89
imp 464 1124
imp 1125 89
imp 1126 89
imp 464 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
all 1135
* 247 822
+ 1137 1060
v n25
* 1139 528
* 1052 533
+ 1140 1141
+ 1138 1142
+ 1143 17
* 249 822
+ 1145 1050
* 1052 528
* 1139 533
+ 1147 1148
+ 1146 1149
+ 1150 112
= 1144 1151
* 231 822
+ 1153 1074
+ 549 1154
+ 1155 1
* 127 822
+ 1157 1069
+ 557 1158
+ 1159 5
= 1156 1160
imp 1161 89
imp 276 1162
imp 1163 89
imp 1164 89
imp 1152 1165
imp 1166 89
imp 1167 89
imp 333 1168
imp 1169 89
imp 1170 89
imp 517 1171
imp 1172 89
imp 1173 89
imp 510 1174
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
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 499 1200
imp 483 1201
imp 468 1202
all 1203
all 1204
all 1205
imp 1206 89
imp 464 1207
imp 1208 89
imp 1209 89
imp 464 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
all 1218
all 1219
* 247 1052
+ 1221 521
v n26
* 1223 528
+ 1224 1148
+ 1222 1225
+ 1226 17
* 249 1052
+ 1228 539
* 1223 533
+ 1140 1230
+ 1229 1231
+ 1232 112
= 1227 1233
* 231 1052
+ 1235 551
+ 549 1236
+ 1237 1
* 127 1052
+ 1239 559
+ 557 1240
+ 1241 5
= 1238 1242
imp 1243 89
imp 276 1244
imp 1245 89
imp 1246 89
imp 1234 1247
imp 1248 89
imp 1249 89
imp 333 1250
imp 1251 89
imp 1252 89
imp 517 1253
imp 1254 89
imp 1255 89
imp 510 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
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
imp 499 1282
imp 483 1283
imp 468 1284
all 1285
all 1286
all 1287
imp 1288 89
imp 464 1289
imp 1290 89
imp 1291 89
imp 464 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
all 1300
all 1301
all 1302
v n27
* 1304 528
+ 1305 1230
+ 522 1306
+ 1307 17
* 1304 533
+ 1224 1309
+ 540 1310
+ 1311 112
= 1308 1312
imp 1313 567
imp 1314 89
imp 1315 89
imp 333 1316
imp 1317 89
imp 1318 89
imp 517 1319
imp 1320 89
imp 1321 89
imp 510 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 499 1348
imp 483 1349
imp 468 1350
all 1351
all 1352
all 1353
imp 1354 89
imp 464 1355
imp 1356 89
imp 1357 89
imp 464 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
all 1366
all 1367
all 1368
all 1369
v n28
* 1371 528
+ 1372 534
+ 522 1373
+ 1374 17
* 1371 533
+ 541 1376
+ 540 1377
+ 1378 112
= 1375 1379
imp 1380 567
imp 1381 89
imp 1382 89
imp 333 1383
imp 1384 89
imp 1385 89
imp 517 1386
imp 1387 89
imp 1388 89
imp 510 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 499 1415
imp 483 1416
imp 468 1417
all 1418
all 1419
all 1420
imp 1421 89
imp 464 1422
imp 1423 89
imp 1424 89
imp 464 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
all 1433
all 1434
all 1435
all 1436
all 1437
spec 626 500 910
spec 1438 511 1439
spec 1370 247 1440
spec 1303 249 1441
spec 1220 231 1442
spec 1136 127 1443
spec 1049 660 1444
subst 1038 51 112 910 1445
subst 1010 0 17 910 1446
subst 980 0 5 910 1447
subst 949 0 1 910 1448
mp 791 913 1449
intro 1450
mp 794 911 1451
intro 1452
intro 1453
mp 638 910 910
intro 1455
intro 1456
mp 640 910 1457
intro 1458
dne 1459
mp 638 1454 1460
intro 1461
mp 637 910 910
intro 1463
intro 1464
mp 640 910 1465
intro 1466
dne 1467
mp 637 1462 1468
intro 1469
mp 641 910 910
intro 1471
intro 1472
mp 643 910 1473
intro 1474
dne 1475
mp 641 1470 1476
intro 1477
mp 636 910 910
intro 1479
intro 1480
mp 643 910 1481
intro 1482
dne 1483
mp 636 1478 1484
intro 1485
mp 644 910 910
intro 1487
intro 1488
mp 646 910 1489
intro 1490
dne 1491
mp 644 1486 1492
intro 1493
mp 635 910 910
intro 1495
intro 1496
mp 646 910 1497
intro 1498
dne 1499
mp 635 1494 1500
intro 1501
= 1 127
refl 112
law 1504
subst 1503 112 51 910 1505
mp 635 910 1506
= 1 112
refl 17
law 1509
subst 1508 17 0 910 1510
mp 636 910 1511
= 1 17
refl 5
law 1514
subst 1513 5 0 910 1515
mp 637 910 1516
= 1 5
refl 1
law 1519
subst 1518 1 0 910 1520
mp 638 1517 1521
intro 1522
mp 641 1512 1523
intro 1524
mp 644 1507 1525
intro 1526
mp 647 1502 1527
intro 1528
= 17 1
= 17 25
+ 17 0
= 1 1532
+ 5 0
add0 5
law 1535
refl 1534
law 1537
subst 1533 1534 5 1536 1538
subst 1531 0 1 1521 1539
subst 1530 8 0 910 1540
mp 435 1529 1541
intro 1542
= 127 1
= 127 128
+ 127 0
= 1 1546
add0 112
law 1548
refl 950
law 1550
subst 1547 950 112 1549 1551
subst 1545 0 17 1511 1552
subst 1544 350 51 910 1553
mp 634 1543 1554
intro 1555
= 70 0
= 8 112
imp 1558 89
all 1559
imp 1560 89
imp 1561 191
imp 1557 1562
spec 446 5 910
spec 1563 1 1564
mp 276 1565 910
mp 204 1566 910
mp 191 1556 1567
intro 1568
= 449 127
imp 1570 89
all 1571
imp 1572 89
= 295 0
= 7 231
imp 1575 89
all 1576
imp 1577 89
imp 1578 191
imp 1574 1579
spec 442 112 910
spec 1580 17 1581
mp 333 1582 910
mp 1573 1583 910
mp 633 1569 1584
intro 1585
* 500 511
= 1587 0
v n10
* 1589 500
= 1590 0
* 127 112
= 1592 0
* 25 25
* 500 1594
+ 677 1595
* 1589 1594
+ 51 1597
= 1596 1598
= 25 0
= 233 51
imp 1600 1601
imp 1599 1602
imp 1557 1603
imp 1593 1604
imp 1591 1605
v n11
* 1607 1589
= 1608 0
* 1589 282
+ 505 1610
* 1607 282
+ 51 1612
= 1611 1613
= 504 51
imp 216 1615
imp 1614 1616
imp 276 1617
imp 422 1618
imp 1609 1619
all 1620
v n12
* 1622 1607
= 1623 0
= 314 0
* 254 254
+ 1626 1612
* 1622 282
+ 51 1628
= 1627 1629
= 254 51
imp 216 1631
imp 1630 1632
imp 276 1633
imp 1625 1634
imp 1624 1635
all 1636
all 1637
v n13
* 1639 1622
= 1640 0
+ 351 1628
* 1639 282
+ 51 1643
= 1642 1644
imp 1645 424
imp 276 1646
imp 333 1647
imp 1641 1648
all 1649
all 1650
all 1651
* 526 127
= 1653 0
* 526 282
+ 51 1655
= 353 1656
imp 1657 424
imp 276 1658
imp 333 1659
imp 1654 1660
all 1661
all 1662
all 1663
all 1664
spec 433 500 910
spec 1665 511 1666
spec 1652 112 1667
spec 1638 17 1668
spec 1621 5 1669
spec 1606 1 1670
mp 1588 1671 910
mp 333 1672 910
mp 276 1673 910
mp 632 1674 910
mp 216 1675 910
mp 423 1586 1676
intro 1677
* 511 279
* 500 281
+ 1679 1680
+ 336 1681
+ 1682 0
* 500 279
* 511 281
+ 1684 1685
+ 343 1686
+ 1687 51
= 1683 1688
* 127 127
+ 1690 334
+ 335 278
* 500 1692
* 1 17
+ 1694 70
* 1589 1695
+ 1693 1696
+ 1691 1697
+ 1698 0
* 112 127
+ 1700 1592
* 1589 1692
* 500 1695
+ 1702 1703
+ 1701 1704
+ 1705 51
= 1699 1706
imp 1707 1599
imp 1557 1708
imp 1593 1709
* 231 231
+ 1711 1690
* 1589 279
* 1607 281
+ 1713 1714
+ 1712 1715
+ 1716 0
* 127 231
+ 1718 421
* 1607 279
* 1589 281
+ 1720 1721
+ 1719 1722
+ 1723 51
= 1717 1724
imp 1725 1614
imp 276 1726
imp 422 1727
all 1728
* 249 249
+ 1730 335
* 1622 281
+ 1720 1732
+ 1731 1733
+ 1734 0
* 17 249
+ 1736 314
* 1622 279
+ 1738 1714
+ 1737 1739
+ 1740 51
= 1735 1741
imp 1742 1630
imp 276 1743
imp 1625 1744
all 1745
all 1746
* 1639 281
+ 1738 1748
+ 336 1749
+ 1750 0
* 1639 279
+ 1752 1732
+ 343 1753
+ 1754 51
= 1751 1755
imp 1756 1645
imp 276 1757
imp 333 1758
all 1759
all 1760
all 1761
* 526 281
+ 337 1763
+ 336 1764
+ 1765 0
* 526 279
+ 1767 345
+ 343 1768
+ 1769 51
= 1766 1770
imp 1771 1657
imp 276 1772
imp 333 1773
all 1774
all 1775
all 1776
all 1777
spec 364 500 910
spec 1778 511 1779
spec 1762 112 1780
spec 1747 17 1781
spec 1729 5 1782
spec 1710 1 1783
mp 333 1784 910
mp 276 1785 910
mp 1689 1786 910
mp 632 1678 1787
intro 1788
intro 1789
intro 1790
intro 1791
intro 1792
intro 1793
intro 1794
intro 1795
intro 1796
intro 1797
intro 1798
gen 1799
gen 1800
gen 1801
gen 1802
gen 1803
gen 1804
gen 1805
gen 1806
gen 1807
gen 1808
intro 1809
= 169 451
imp 1811 89
all 1812
imp 1813 89
+ 456 17
= 17 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
+ 539 555
* 127 1639
+ 532 1824
* 530 1825
* 231 1639
+ 527 1827
* 518 1828
+ 1826 1829
+ 1823 1830
+ 1831 17
+ 521 547
* 518 1825
* 530 1828
+ 1834 1835
+ 1833 1836
+ 1837 112
= 1832 1838
* 249 1639
+ 556 1840
+ 559 531
+ 1841 1842
+ 1843 1
* 247 1639
+ 548 1845
+ 551 525
+ 1846 1847
+ 1848 5
= 1844 1849
imp 1850 89
imp 276 1851
imp 1852 89
imp 1853 89
imp 1839 1854
imp 1855 89
imp 1856 89
imp 333 1857
imp 1858 89
imp 1859 89
imp 517 1860
imp 1861 89
imp 1862 89
imp 510 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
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
imp 499 1889
imp 483 1890
imp 468 1891
all 1892
all 1893
all 1894
imp 1895 89
imp 1822 1896
imp 1897 89
imp 1898 89
imp 1822 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
spec 618 1 910
= 7 451
imp 1906 89
all 1907
imp 1908 89
+ 456 5
= 5 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
= 127 476
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 474 1922
imp 1923 89
= 127 492
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 490 1929
imp 1930 89
* 127 1622
+ 1827 1932
* 518 1933
* 231 1622
+ 1824 1935
* 520 1936
+ 1934 1937
+ 549 1938
+ 1939 17
* 520 1933
* 518 1936
+ 1941 1942
+ 557 1943
+ 1944 112
= 1940 1945
* 249 1622
+ 1845 1947
+ 1948 528
+ 1949 1
* 247 1622
+ 1840 1951
+ 1952 533
+ 1953 5
= 1950 1954
imp 1955 89
imp 276 1956
imp 1957 89
imp 1958 89
imp 1946 1959
imp 1960 89
imp 1961 89
imp 333 1962
imp 1963 89
imp 1964 89
imp 517 1965
imp 1966 89
imp 1967 89
imp 510 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1931 1994
imp 1924 1995
imp 468 1996
all 1997
all 1998
all 1999
imp 2000 89
imp 1917 2001
imp 2002 89
imp 2003 89
imp 1917 2004
imp 2005 89
spec 1902 1 910
s 55
= 6 1
= 1 451
= 451 1
+ 1 51
spec 15 1 910
spec 14 51 2013
+ 5 51
= 1 2015
= 2015 1
+ 1 0
s 2018
s 1534
= 2020 193
add0 1
law 2022
refl 2019
law 2024
subst 2021 2018 1 2023 2025
addS 1 0
law 2027
subst 2017 2019 193 2026 2028
refl 2012
law 2030
subst 2016 2012 193 2029 2031
= 451 193
spec 56 1 910
refl 2008
law 2035
subst 2033 55 1 2034 2036
subst 2011 193 2012 2032 2037
subst 2011 2012 379 2014 2038
subst 2010 2008 379 2039 2036
subst 2009 2012 379 2014 2032
subst 2009 379 2008 2040 2041
spec 92 193 910
subst 186 193 2008 2042 2043
mp 1909 910 2044
* 0 2008
+ 2046 1
= 1 2047
spec 1912 0 910
* 0 451
+ 2050 5
= 1 2051
= 2051 1
spec 3 1 910
= 2051 13
= 2050 1
* 0 379
spec 49 379 910
= 2050 48
refl 2046
law 2060
subst 2059 2008 379 2039 2061
subst 2056 2057 0 2058 2062
refl 2047
law 2064
subst 2055 2046 0 2063 2065
subst 2053 2 1 2054 2066
subst 2052 2047 1 2067 2065
mp 2048 2049 2068
intro 2069
mp 1914 2045 2070
intro 2071
mp 1917 910 2072
= 449 112
imp 2074 89
all 2075
imp 2076 89
spec 181 17 910
= 2 112
imp 2079 89
all 2080
imp 2081 89
= 374 0
imp 2083 89
all 2084
imp 2085 89
= 374 5
imp 2087 89
all 2088
imp 2089 89
imp 97 2090
imp 2086 2091
s 231
+ 2093 1
= 2094 17
imp 2095 89
all 2096
imp 2097 89
= 2094 5
imp 2099 89
all 2100
imp 2101 89
imp 108 2102
imp 2098 2103
all 2104
spec 125 168 910
spec 2105 0 2106
spec 2092 17 2107
mp 468 2108 910
spec 97 17 910
mp 2082 2109 2110
mp 2077 2078 2111
intro 2112
dne 2113
intro 2114
intro 2115
intro 2116
gen 2117
gen 2118
gen 2119
mp 2000 2073 2120
intro 2121
mp 2003 2073 2122
intro 2123
mp 2006 2007 2124
intro 2125
mp 1904 1905 2126
intro 2127
gen 2128
gen 2129
gen 2130
gen 2131
gen 2132
gen 2133
gen 2134
mp 627 1810 2135
intro 2136
= 379 0
imp 2138 89
all 2139
imp 2140 89
spec 181 0 910
imp 216 89
all 2143
imp 2144 89
= 379 5
imp 2146 89
all 2147
imp 2148 89
imp 108 2149
imp 383 2150
all 2151
spec 125 51 910
spec 2152 1 2153
spec 2151 0 2154
imp 639 2149
imp 97 2156
spec 210 0 910
spec 2157 1 2158
spec 97 1 910
mp 97 2159 2160
refl 0
law 2162
subst 191 0 1 910 2163
mp 191 910 2164
intro 2165
mp 639 2161 2166
mp 2149 2155 2167
spec 110 1 910
spec 109 0 2169
spec 214 1 910
spec 213 0 2171
subst 108 5 0 910 910
mp 2145 2172 2173
mp 97 2174 2160
mp 191 2170 2175
mp 2145 2168 2176
mp 2141 2142 2177
intro 2178
dne 2179
intro 2180
imp 192 633
imp 1557 2182
spec 438 5 910
spec 2183 1 2184
mp 276 2185 910
mp 192 2186 910
mp 435 2181 2187
mp 191 910 2188
intro 2189
mp 191 910 910
intro 2191
mp 192 2190 2192
intro 2193
dne 2194
intro 2195
intro 2196
gen 2197
gen 2198
mp 447 2137 2199
intro 2200
imp 435 89
= 64 0
spec 438 1 910
spec 437 5 2204
* 5 17
= 2206 1
= 1 69
= 70 1694
spec 66 5 910
spec 2209 1 2210
refl 59
law 2212
subst 2208 59 64 2211 2213
subst 2207 59 0 910 2214
mp 2203 2205 2215
imp 2149 639
spec 189 0 910
spec 2217 5 2218
= 379 168
imp 2220 89
all 2221
imp 2222 89
imp 186 2149
imp 2223 2224
spec 2152 193 2153
spec 2225 5 2226
imp 97 400
spec 175 0 910
spec 2228 1 2229
mp 97 2230 2160
mp 400 2227 2231
mp 369 2232 910
mp 383 2219 2233
mp 637 2234 1516
intro 2235
mp 2202 2216 2236
intro 2237
intro 2238
gen 2239
gen 2240
mp 443 2201 2241
intro 2242
spec 198 1 910
mp 192 2244 910
* 0 193
= 220 2246
* 112 193
= 2248 2246
= 112 0
imp 2249 2250
* 127 193
= 2252 221
= 127 5
imp 2253 2254
all 2255
spec 229 17 910
spec 2256 0 2257
spec 2251 1 2258
mp 2247 2259 910
intro 2260
* 112 6
= 2262 1
= 332 1
* 0 6
= 1 2265
spec 49 193 910
refl 2246
law 2268
subst 2266 2246 0 2267 2269
subst 2264 0 2246 2270 910
= 2262 297
subst 1513 5 193 910 1515
refl 220
law 2274
subst 2272 193 5 2273 2275
subst 2263 69 2246 2271 2276
mp 2247 2261 2277
mp 633 910 2278
intro 2279
gen 2280
mp 196 2245 2281
intro 2282
dne 2283
intro 2284
intro 2285
gen 2286
gen 2287
mp 439 2243 2288
intro 2289
= 351 51
spec 419 350 910
= 677 1
* 18 18
* 231 2294
+ 677 2295
= 2296 1
* 249 278
+ 51 2298
= 2299 51
= 1 18
refl 8
law 2302
subst 2301 8 0 910 2303
* 0 0
* 249 2305
+ 51 2306
= 2307 1
add0 51
law 2309
= 2307 379
* 231 2305
= 2306 1
* 231 0
mul0 231
law 2315
* 249 1
= 2306 2317
mul0 0
law 2319
refl 2312
law 2321
subst 2318 2305 0 2320 2322
subst 2313 2314 0 2316 2323
+ 51 2312
refl 2325
law 2326
subst 2311 2312 0 2324 2327
subst 2308 652 51 2310 2328
subst 2300 0 8 2304 2329
subst 2297 355 51 2330 910
* 231 278
+ 677 2332
= 677 2333
+ 342 334
+ 342 2335
+ 335 2336
* 127 2305
+ 351 2338
+ 677 2312
= 1 2340
= 2340 1
+ 2337 0
add0 2337
law 2344
+ 2337 2338
+ 1700 1690
+ 1700 2347
+ 334 2348
+ 2349 2312
+ 2349 1
= 2350 2351
= 2312 1
* 127 0
mul0 127
law 2355
= 2312 301
refl 2338
law 2358
subst 2357 2305 0 2320 2359
subst 2353 2354 0 2356 2360
refl 2346
law 2362
subst 2352 2338 0 2361 2363
+ 1 2312
= 2340 2365
+ 17 112
* 2367 2367
+ 112 127
* 2369 2369
= 2370 1
+ 335 342
+ 2372 2335
+ 334 1700
+ 2374 1
+ 1700 1
+ 334 2376
= 2375 2377
+ 1690 5
+ 2379 1
+ 1690 8
= 2380 2381
all 2382
spec 23 335 910
spec 2383 342 2384
spec 2378 2335 2385
* 17 2367
* 112 2367
+ 2387 2388
* 112 2369
* 127 2369
+ 2390 2391
= 2392 1
+ 2372 2388
+ 2374 2391
= 2395 2375
= 2391 1
+ 332 334
+ 1592 1690
+ 1 1690
= 2399 2400
* 1 127
= 295 2402
spec 66 112 910
spec 2403 17 2404
refl 2398
law 2406
subst 2401 332 342 2405 2407
* 127 113
+ 1592 295
= 2409 2410
* 231 8
+ 294 301
= 2412 2413
all 2414
spec 74 112 910
spec 2415 17 2416
spec 2411 112 2417
subst 2397 2398 2335 2408 2418
refl 2394
law 2420
subst 2396 2388 2335 2419 2421
+ 1 2391
= 2392 2423
* 112 113
+ 334 297
= 2425 2426
* 127 8
+ 300 295
= 2428 2429
all 2430
spec 74 17 910
spec 2431 17 2432
spec 2427 112 2433
refl 2389
law 2435
subst 2424 2387 2372 2434 2436
subst 2393 2394 2373 2422 2437
* 2369 1
+ 297 295
= 2439 2440
* 237 1
+ 295 59
= 2442 2443
all 2444
spec 80 17 910
spec 2445 112 2446
spec 2441 2367 2447
subst 2371 2389 2373 2438 2448
subst 2371 2373 2337 2386 2449
* 2367 350
* 2369 233
= 2452 2439
+ 1 127
= 128 2454
spec 15 112 910
spec 2455 17 2456
refl 2451
law 2458
subst 2453 350 2367 2457 2459
* 1 233
= 677 2461
refl 351
law 2463
subst 2462 350 2367 2457 2464
subst 2293 2451 2368 2460 2465
subst 2293 2368 2337 2450 2466
refl 2339
law 2468
subst 2366 351 2337 2467 2469
subst 2342 2346 2343 2364 2470
subst 2342 2343 2337 2345 2471
subst 2341 2339 2337 2472 2469
subst 2293 2337 2339 2473 2467
subst 2334 0 8 2304 2474
subst 2293 353 51 2331 2475
mp 2291 2292 2476
intro 2477
intro 2478
intro 2479
intro 2480
intro 2481
gen 2482
gen 2483
gen 2484
gen 2485
gen 2486
gen 2487
mp 434 2290 2488
intro 2489
imp 418 89
= 8 51
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
= 403 51
imp 2497 89
all 2498
imp 2499 89
spec 181 51 910
+ 277 1
= 2502 51
imp 2503 89
all 2504
imp 2505 89
= 403 335
imp 2507 89
all 2508
imp 2509 89
+ 335 1
= 2511 5
imp 2512 89
all 2513
imp 2514 89
imp 2515 407
imp 2510 2516
= 403 17
imp 2518 89
all 2519
imp 2520 89
imp 108 407
imp 2521 2522
all 2523
spec 125 402 910
spec 2524 278 2525
spec 2517 51 2526
spec 412 1 910
mp 407 2528 910
mp 411 2527 2529
= 277 1
imp 2531 2515
spec 110 278 910
spec 2532 51 2533
mp 417 2534 910
mp 2506 2530 2535
mp 2500 2501 2536
intro 2537
dne 2538
intro 2539
spec 371 1 910
spec 370 51 2541
mp 2496 2542 910
mp 407 2540 2543
mp 418 910 2544
intro 2545
= 51 0
nz 0
law 2548
= 51 1
= 278 0
= 7 51
imp 2552 89
all 2553
imp 2554 89
spec 415 1 910
spec 414 0 2556
spec 210 1 910
spec 209 51 2558
mp 2495 2559 910
mp 2491 2560 910
mp 2555 2557 2561
mp 2145 2172 2562
mp 97 2563 2160
subst 1518 1 0 2564 1520
subst 2551 0 1 2565 2320
= 1 277
refl 278
law 2568
subst 2567 278 51 910 2569
subst 2550 278 0 2566 2570
mp 2547 2549 2571
intro 2572
dne 2573
mp 418 910 2574
intro 2575
mp 2496 2546 2576
intro 2577
dne 2578
mp 418 910 2579
intro 2580
mp 418 910 910
intro 2582
mp 2491 2581 2583
intro 2584
dne 2585
intro 2586
gen 2587
mp 420 2490 2588
intro 2589
+ 17 51
+ 2591 1
= 2592 2015
imp 2593 89
all 2594
imp 2595 89
+ 237 1
= 2597 18
imp 2598 89
all 2599
imp 2600 89
= 128 17
imp 2602 89
all 2603
imp 2604 89
imp 2601 2605
all 2606
spec 166 5 910
spec 2607 1 2608
spec 164 51 2609
= 169 2015
imp 2611 89
all 2612
imp 2613 89
= 2592 168
imp 2615 89
all 2616
imp 2617 89
+ 112 51
+ 2619 1
= 2620 448
imp 2621 89
all 2622
imp 2623 89
= 449 5
imp 2625 89
all 2626
imp 2627 89
= 2620 5
imp 2629 89
all 2630
imp 2631 89
imp 2628 2632
imp 2624 2633
+ 127 51
+ 2635 1
= 2636 17
imp 2637 89
all 2638
imp 2639 89
= 2636 5
imp 2641 89
all 2642
imp 2643 89
imp 108 2644
imp 2640 2645
all 2646
spec 125 2015 910
spec 2647 6 2648
spec 2634 2012 2649
= 2015 6
= 2591 1
imp 2652 2632
spec 110 2015 910
spec 2653 6 2654
+ 51 5
= 1 168
= 168 1
= 25 42
spec 15 5 910
spec 2659 51 2660
= 1 2591
s 1532
= 2663 193
refl 2020
law 2665
subst 2664 1534 5 1536 2666
addS 5 0
law 2668
subst 2652 2020 6 2667 2669
refl 2015
law 2671
subst 2662 2015 6 2670 2672
subst 2658 2015 2656 2661 2673
refl 6
law 2675
subst 2657 6 2656 2674 2676
subst 2652 2656 6 2677 2661
mp 2651 2655 2678
mp 2618 2650 2679
= 7 2015
imp 2681 89
all 2682
imp 2683 89
= 449 168
imp 2685 89
all 2686
imp 2687 89
imp 186 2628
imp 2688 2689
= 374 17
imp 2691 89
all 2692
imp 2693 89
imp 108 2090
imp 2694 2695
all 2696
spec 125 6 910
spec 2697 193 2698
spec 2690 2012 2699
mp 173 2700 910
= 193 2012
imp 2009 186
spec 110 193 910
spec 2703 2012 2704
subst 2016 2012 379 2014 2031
subst 2009 379 2012 2706 2041
mp 2702 2705 2707
mp 2684 2701 2708
mp 2614 2680 2709
mp 2596 2610 2710
intro 2711
gen 2712
gen 2713
mp 416 2590 2714
intro 2715
* 51 51
s 2717
+ 2718 1
= 2719 277
imp 2720 89
all 2721
imp 2722 89
= 403 2718
imp 2724 89
all 2725
imp 2726 89
= 2719 5
imp 2728 89
all 2729
imp 2730 89
imp 2731 407
imp 2727 2732
spec 2524 2718 2525
spec 2733 278 2734
= 402 2718
= 402 1
imp 2737 407
spec 110 402 910
spec 2738 2718 2739
+ 51 51
= 1 2718
= 2718 1
= 1 2741
= 2741 1
s 652
= 2746 193
refl 2746
law 2748
subst 2747 652 51 2310 2749
addS 51 0
law 2751
subst 2745 2746 402 2750 2752
refl 2741
law 2754
subst 2744 2741 402 2753 2755
= 2718 193
spec 56 51 910
refl 2718
law 2759
subst 2757 2717 51 2758 2760
subst 2743 402 2741 2756 2761
subst 2742 2718 2741 2762 2760
subst 2737 2741 2718 2763 2756
mp 2736 2740 2764
mp 2727 2735 2765
= 2502 277
imp 2767 89
all 2768
imp 2769 89
= 2719 335
imp 2771 89
all 2772
imp 2773 89
imp 2515 2731
imp 2774 2775
= 2719 17
imp 2777 89
all 2778
imp 2779 89
imp 108 2731
imp 2780 2781
all 2782
spec 125 2718 910
spec 2783 278 2784
spec 2776 278 2785
= 379 51
imp 2787 89
all 2788
imp 2789 89
= 2719 69
imp 2791 89
all 2792
imp 2793 89
imp 2149 2794
imp 2790 2795
imp 2521 2796
= 403 112
imp 2798 89
all 2799
imp 2800 89
* 51 17
s 2802
+ 2803 1
= 2804 148
imp 2805 89
all 2806
imp 2807 89
imp 108 2808
imp 383 2809
imp 2801 2810
all 2811
all 2812
spec 395 51 910
spec 2813 1 2814
spec 2812 51 2815
spec 2797 1 2816
mp 407 2817 910
spec 400 0 910
mp 2790 2818 2819
= 379 402
imp 2821 89
all 2822
imp 2823 89
imp 407 2149
imp 2824 2825
spec 2152 402 2153
spec 2826 1 2827
spec 102 51 910
mp 2824 2828 2829
mp 407 2830 910
mp 2149 2820 2831
mp 2723 2786 2832
= 278 278
spec 2532 278 2533
mp 2834 2835 2569
mp 2770 2833 2836
mp 2723 2766 2837
intro 2838
gen 2839
mp 413 2716 2840
intro 2841
gen 2231
mp 401 2842 2843
intro 2844
* 373 17
+ 2846 1
= 2847 148
imp 2848 89
all 2849
imp 2850 89
= 385 2846
imp 2852 89
all 2853
imp 2854 89
* 231 112
s 2856
+ 2857 1
* 2093 112
= 2858 2859
imp 2860 89
all 2861
imp 2862 89
+ 2859 1
= 2864 5
imp 2865 89
all 2866
imp 2867 89
= 2858 5
imp 2869 89
all 2870
imp 2871 89
imp 2868 2872
imp 2863 2873
* 249 127
s 2875
+ 2876 1
= 2877 17
imp 2878 89
all 2879
imp 2880 89
= 2877 5
imp 2882 89
all 2883
imp 2884 89
imp 108 2885
imp 2881 2886
all 2887
s 148
spec 125 2889 910
spec 2888 801 2890
spec 2874 70 2891
+ 146 51
+ 2893 1
= 2894 2846
imp 2895 89
all 2896
imp 2897 89
= 385 2893
imp 2899 89
all 2900
imp 2901 89
+ 2856 51
= 2858 2903
imp 2904 89
all 2905
imp 2906 89
+ 2903 1
= 2908 5
imp 2909 89
all 2910
imp 2911 89
imp 2912 2872
imp 2907 2913
+ 148 51
spec 2888 2915 2890
spec 2914 801 2916
= 2889 2915
= 384 1
imp 2919 2872
spec 110 2889 910
spec 2920 2915 2921
* 5 112
+ 51 2923
= 1 2893
= 2893 1
+ 2923 51
* 17 127
+ 2928 1
+ 1 2928
= 2929 2930
spec 15 2923 910
spec 2931 51 2932
= 2893 2012
spec 2403 5 2404
refl 2915
law 2936
subst 2934 148 2923 2935 2937
subst 2926 2927 2924 2933 2938
subst 2925 2915 2924 2939 2937
s 2923
+ 2928 51
= 1 2942
= 2942 1
+ 2923 0
s 2945
+ 2928 0
s 2947
= 2948 193
add0 2923
law 2950
refl 2946
law 2952
subst 2949 2945 2923 2951 2953
addS 2923 0
law 2955
subst 2944 2946 2941 2954 2956
refl 2927
law 2958
subst 2943 2927 2941 2957 2959
= 384 193
refl 2889
law 2962
subst 2961 148 2923 2935 2963
subst 2919 2941 2927 2960 2964
subst 2919 2927 2924 2933 2965
subst 2919 2924 2915 2940 2966
mp 2918 2922 2967
mp 2902 2917 2968
+ 146 17
+ 2970 1
= 2971 2846
imp 2972 89
all 2973
imp 2974 89
= 2894 2970
imp 2976 89
all 2977
imp 2978 89
+ 2856 112
= 2908 2980
imp 2981 89
all 2982
imp 2983 89
+ 2980 1
= 2985 5
imp 2986 89
all 2987
imp 2988 89
imp 2989 2912
imp 2984 2990
+ 2875 51
+ 2992 1
= 2993 17
imp 2994 89
all 2995
imp 2996 89
= 2993 5
imp 2998 89
all 2999
imp 3000 89
imp 108 3001
imp 2997 3002
all 3003
+ 148 5
spec 125 2915 910
spec 3004 3005 3006
spec 2991 801 3007
= 147 146
imp 3009 89
all 3010
imp 3011 89
+ 2856 1
= 3013 2856
imp 3014 89
all 3015
imp 3016 89
+ 2856 5
= 2908 3018
imp 3019 89
all 3020
imp 3021 89
imp 2149 3022
imp 3017 3023
+ 2875 1
= 3025 2875
imp 3026 89
all 3027
imp 3028 89
+ 2875 17
+ 3030 1
+ 2875 5
= 3031 3032
imp 3033 89
all 3034
imp 3035 89
imp 108 3036
imp 3029 3037
all 3038
* 247 231
+ 3040 1
= 3041 112
imp 3042 89
all 3043
imp 3044 89
+ 3040 17
+ 3046 1
= 3047 135
imp 3048 89
all 3049
imp 3050 89
imp 108 3051
imp 3045 3052
all 3053
all 3054
spec 144 148 910
spec 3055 148 3056
spec 3039 51 3057
spec 3024 5 3058
spec 92 148 910
mp 3012 3059 3060
mp 383 3061 910
mp 2979 3008 3062
= 3005 801
= 2970 1
imp 3065 2989
spec 110 3005 910
spec 3066 801 3067
+ 5 2923
= 1 2846
= 2846 1
+ 51 112
* 3072 5
+ 51 127
* 3074 17
= 3075 1
+ 450 148
+ 2802 146
= 3078 1
+ 5 148
+ 17 146
= 3081 25
refl 3080
law 3083
subst 3082 148 2923 2935 3084
+ 1 146
= 3078 3086
spec 56 5 910
refl 3077
law 3089
subst 3087 450 5 3088 3090
subst 3079 3080 3069 3085 3091
* 3074 1
+ 55 295
= 3093 3094
* 2656 1
+ 55 59
= 3096 3097
all 3098
spec 80 51 910
spec 3099 112 3100
spec 3095 5 3101
subst 3076 3077 3069 3092 3102
= 2846 1694
= 373 1
spec 2455 51 2456
= 1 2635
= 2635 1
s 950
s 1546
= 3110 193
refl 3109
law 3112
subst 3111 950 112 1549 3113
addS 112 0
law 3115
subst 3108 3109 448 3114 3116
refl 2619
law 3118
subst 3107 2619 448 3117 3119
subst 3105 2619 3072 3106 3120
refl 801
law 3122
subst 3104 448 3072 3121 3123
subst 3071 3073 3069 3103 3124
subst 3070 801 3069 3125 3123
+ 2923 5
spec 2931 5 2932
= 2970 42
refl 3005
law 3130
subst 3129 148 2923 2935 3131
subst 3065 3127 3069 3128 3132
subst 3065 3069 801 3126 3133
mp 3064 3068 3134
mp 2975 3063 3135
mp 2898 2969 3136
mp 2855 2892 3137
= 2094 127
imp 3139 89
all 3140
imp 3141 89
= 2864 300
imp 3143 89
all 3144
imp 3145 89
imp 121 3146
imp 3142 3147
s 249
+ 3149 1
= 3150 231
imp 3151 89
all 3152
imp 3153 89
* 3149 17
+ 3155 1
= 3156 294
imp 3157 89
all 3158
imp 3159 89
imp 108 3160
imp 3154 3161
all 3162
s 247
+ 3164 1
= 3165 112
imp 3166 89
all 3167
imp 3168 89
* 3164 17
+ 3170 1
= 3171 148
imp 3172 89
all 3173
imp 3174 89
imp 108 3175
imp 3169 3176
all 3177
all 3178
spec 157 448 910
spec 3179 17 3180
spec 3163 5 3181
spec 3148 1 3182
mp 378 3183 910
mp 108 3184 910
mp 2851 3138 3185
intro 3186
intro 3187
intro 3188
gen 3189
gen 3190
gen 3191
gen 3192
mp 396 2845 3193
intro 3194
imp 1518 89
spec 209 5 2558
imp 121 89
imp 3198 1561
spec 206 5 910
spec 3199 1 3200
mp 200 3201 910
mp 204 3197 3202
imp 1530 121
spec 110 5 910
spec 3204 1 3205
subst 1518 1 5 910 1520
mp 104 3206 3207
mp 108 910 3208
intro 3209
mp 3196 3203 3210
intro 3211
gen 3212
gen 3213
mp 372 3195 3214
intro 3215
+ 352 2314
+ 351 3217
+ 3218 0
* 249 0
+ 2295 3220
+ 677 3221
+ 3222 0
= 3223 1
+ 354 2354
+ 0 3225
+ 3226 51
* 249 2294
+ 3228 2314
+ 0 3229
+ 3230 51
= 3231 1
* 1 231
* 1 3233
* 5 231
* 1 3235
* 5 3235
+ 3236 3237
+ 3236 3238
+ 3234 3239
+ 51 3240
+ 51 3228
= 1 3242
= 3242 379
= 3228 1
+ 64 277
+ 64 3246
+ 278 3247
* 231 3248
+ 2206 335
+ 2206 3250
+ 277 3251
* 249 3252
= 3253 1
* 231 3247
+ 2332 3255
* 249 277
* 249 3251
+ 3257 3258
= 3259 1
+ 3234 3255
* 5 249
* 5 3262
+ 3263 3258
+ 3263 1
= 3264 3265
= 3258 1
* 231 64
* 231 3246
+ 3268 3269
* 249 2206
* 249 3250
+ 3271 3272
= 3273 1
+ 3236 3269
* 5 1736
+ 3276 3272
+ 3276 1
= 3277 3278
= 3272 1
* 231 277
+ 3268 3281
* 249 335
+ 3271 3283
= 3284 1
+ 3236 3281
+ 3276 3283
= 3287 3278
= 3283 1
* 5 294
* 17 314
= 3291 70
* 1 249
= 2317 3293
spec 66 231 910
spec 3294 5 3295
refl 3290
law 3297
subst 3292 294 3235 3296 3298
* 3235 5
* 1736 1
* 17 2317
= 3301 3302
* 148 1
* 112 59
= 3304 3305
all 3306
spec 86 5 910
spec 3307 231 3308
spec 3303 5 3309
* 294 5
* 314 17
= 3312 1694
refl 3311
law 3314
subst 3313 294 3235 3296 3315
= 1 3312
* 314 1
* 249 70
= 3318 3319
* 247 5
* 3321 1
* 247 59
= 3322 3323
all 3324
spec 86 231 910
spec 3325 5 3326
spec 3320 5 3327
subst 3317 3311 3281 3328 3315
subst 3289 3311 3300 3316 3329
subst 3289 3300 3290 3310 3330
subst 3289 3290 3237 3299 3331
refl 3286
law 3333
subst 3288 3281 3237 3332 3334
+ 1 3283
= 3284 3336
= 3271 1
* 1 294
* 5 314
= 3340 59
refl 3339
law 3342
subst 3341 294 3235 3296 3343
* 3233 5
* 3262 1
* 5 2317
= 3346 3347
spec 86 1 910
spec 85 231 3349
spec 3348 5 3350
* 301 5
* 249 5
* 3353 17
= 3354 1694
spec 3294 1 3295
refl 3352
law 3357
subst 3355 301 3233 3356 3358
= 1 3354
* 3353 1
* 249 59
= 3361 3362
spec 3325 1 3326
spec 3363 5 3364
subst 3360 3352 3268 3365 3358
subst 3338 3352 3345 3359 3366
subst 3338 3345 3339 3351 3367
subst 3338 3339 3236 3344 3368
refl 3282
law 3370
subst 3337 3268 3236 3369 3371
subst 3285 3286 3238 3335 3372
+ 2206 1
* 249 3374
+ 3271 2317
= 3375 3376
* 247 8
* 247 1
+ 3321 3379
= 3378 3380
all 3381
spec 74 231 910
spec 3382 64 3383
spec 3377 277 3384
subst 3280 3282 3238 3373 3385
refl 3275
law 3387
subst 3279 3269 3238 3386 3388
+ 1 3272
= 3273 3390
refl 3270
law 3392
subst 3391 3268 3236 3369 3393
subst 3274 3275 3239 3389 3394
spec 3377 3246 3384
subst 3267 3270 3239 3395 3396
refl 3261
law 3398
subst 3266 3255 3239 3397 3399
+ 1 3258
= 3259 3401
= 3257 1
* 1 301
* 5 3353
= 3405 59
refl 3404
law 3407
subst 3406 301 3233 3356 3408
* 3233 1
spec 3348 1 3350
* 301 1
* 3353 5
= 3413 64
refl 3412
law 3415
subst 3414 301 3233 3356 3416
= 1 3413
spec 3363 1 3364
subst 3418 3412 2332 3419 3416
subst 3403 3412 3410 3417 3420
subst 3403 3410 3404 3411 3421
subst 3403 3404 3234 3409 3422
refl 3256
law 3424
subst 3402 2332 3234 3423 3425
subst 3260 3261 3240 3400 3426
* 249 2502
+ 3257 2317
= 3428 3429
spec 3382 278 3383
spec 3430 3247 3431
subst 3254 3256 3240 3427 3432
= 3228 2317
= 2294 1
* 13 13
* 268 268
= 3437 1
+ 278 64
+ 3439 3246
+ 277 2206
+ 3441 1
+ 277 3374
= 3442 3443
+ 335 5
+ 3445 1
+ 335 8
= 3446 3447
all 3448
spec 23 278 910
spec 3449 64 3450
spec 3444 3246 3451
* 1 13
* 5 13
+ 3453 3454
* 5 268
* 17 268
+ 3456 3457
= 3458 1
+ 3439 3454
+ 3441 3457
= 3461 3442
= 3457 1
+ 59 277
+ 69 335
+ 1 335
= 3465 3466
refl 3464
law 3468
subst 3467 59 64 2211 3469
* 112 8
+ 148 297
= 3471 3472
all 3473
spec 74 5 910
spec 3474 1 3475
spec 72 5 3476
subst 3463 3464 3246 3470 3477
refl 3460
law 3479
subst 3462 3454 3246 3478 3480
+ 1 3457
= 3458 3482
* 5 8
+ 277 59
= 3484 3485
spec 74 1 910
spec 73 1 3487
spec 3486 5 3488
refl 3455
law 3490
subst 3483 3453 3439 3489 3491
subst 3459 3460 3440 3481 3492
* 268 1
+ 59 70
= 3494 3495
spec 80 1 910
spec 79 5 3497
spec 3496 13 3498
subst 3438 3455 3440 3493 3499
subst 3438 3440 3248 3452 3500
* 13 8
* 268 18
= 3503 3494
spec 2659 1 2660
refl 3502
law 3506
subst 3504 8 13 3505 3507
* 1 18
= 2294 3509
refl 282
law 3511
subst 3510 8 13 3505 3512
subst 3435 3502 3436 3508 3513
subst 3435 3436 3248 3501 3514
refl 354
law 3516
subst 3434 282 3248 3515 3517
subst 3245 3249 3240 3433 3518
refl 355
law 3520
subst 3244 354 3240 3519 3521
subst 3243 355 3241 3522 3521
+ 3240 51
* 17 1736
+ 3276 3525
+ 3276 3526
+ 3263 3527
+ 3528 51
= 3529 1
+ 51 3239
+ 3234 3531
+ 3263 379
+ 51 3265
= 3533 3534
* 17 247
* 17 3536
+ 3537 8
+ 3537 1
+ 5 3539
= 3538 3540
all 3541
spec 34 3234 910
spec 3542 51 3543
spec 3535 3239 3544
+ 3239 51
+ 3234 3546
+ 3527 51
+ 3263 3548
= 3549 3265
= 3548 1
+ 51 3238
+ 3236 3552
+ 3276 379
+ 51 3278
= 3554 3555
* 112 247
* 17 3557
+ 3558 8
+ 3558 1
+ 5 3560
= 3559 3561
all 3562
spec 34 3236 910
spec 3563 51 3564
spec 3556 3238 3565
+ 3238 51
+ 3236 3567
+ 3526 51
+ 3276 3569
= 3570 3278
= 3569 1
+ 51 3237
+ 3236 3573
spec 3556 3237 3565
+ 3237 51
+ 3236 3576
+ 3525 51
+ 3276 3578
= 3579 3278
+ 3525 1
+ 1 3525
= 3581 3582
spec 15 3237 910
spec 3583 51 3584
refl 3577
law 3586
subst 3580 3576 3573 3585 3587
+ 3526 1
+ 3276 3581
= 3589 3590
+ 3558 5
+ 3592 1
= 3593 3559
all 3594
spec 23 3236 910
spec 3595 3237 3596
spec 3591 51 3597
subst 3572 3577 3574 3588 3598
subst 3572 3574 3552 3575 3599
refl 3568
law 3601
subst 3571 3567 3552 3600 3602
+ 3527 1
+ 3276 3589
= 3604 3605
spec 3595 3238 3596
spec 3606 51 3607
subst 3551 3568 3553 3603 3608
subst 3551 3553 3531 3566 3609
refl 3547
law 3611
subst 3550 3546 3531 3610 3612
+ 3528 1
+ 3263 3604
= 3614 3615
+ 3537 5
+ 3617 1
= 3618 3538
all 3619
spec 23 3234 910
spec 3620 3239 3621
spec 3616 51 3622
subst 3530 3547 3532 3613 3623
subst 3530 3532 3241 3545 3624
= 3231 2012
= 3230 1
+ 0 3240
spec 3 3240 910
= 3230 2
= 3229 1
+ 3240 0
add0 3240
law 3633
+ 3240 2354
+ 3528 2314
= 3636 3614
refl 3635
law 3638
subst 3637 2354 0 2356 3639
+ 1 2314
= 3229 3641
refl 3225
law 3643
subst 3642 354 3240 3519 3644
subst 3631 3635 3632 3640 3645
subst 3631 3632 3240 3634 3646
refl 3226
law 3648
subst 3630 3225 3240 3647 3649
subst 3627 3628 3240 3629 3650
refl 3227
law 3652
subst 3626 3226 3240 3651 3653
subst 3232 3524 3241 3625 3654
subst 3232 3241 355 3523 3655
+ 3218 347
+ 3226 340
= 3657 3658
+ 335 277
* 249 3660
+ 2206 69
* 231 3662
+ 3661 3663
+ 1701 3664
+ 3222 3665
* 231 3660
* 249 3662
+ 3667 3668
+ 1691 3669
+ 3230 3670
= 3666 3671
+ 3670 1
+ 3665 51
= 3673 3674
+ 3222 1
= 3676 3231
imp 3675 3677
imp 3672 3678
* 249 351
* 247 0
+ 3680 3681
+ 505 3682
* 247 336
* 249 343
+ 3684 3685
+ 1719 3686
+ 3683 3687
* 247 351
+ 3689 3220
+ 0 3690
* 249 336
* 247 343
+ 3692 3693
+ 1712 3694
+ 3691 3695
= 3688 3696
+ 3695 1
+ 3687 5
= 3698 3699
+ 3683 1
+ 3691 5
= 3701 3702
imp 3700 3703
imp 3697 3704
all 3705
* 247 677
* 511 0
+ 3707 3708
+ 675 3709
+ 3710 17
* 511 677
+ 3712 3681
+ 0 3713
+ 1730 1711
* 247 1691
* 511 1701
+ 3716 3717
+ 3715 3718
+ 3714 3719
= 3711 3720
+ 3719 1
= 3722 18
+ 3710 1
+ 3714 5
= 3724 3725
imp 3723 3726
imp 3721 3727
all 3728
all 3729
* 511 505
* 500 0
+ 3731 3732
+ 502 3733
+ 3734 17
* 500 505
+ 3736 3708
+ 0 3737
+ 3738 112
= 3735 3739
+ 3734 1
+ 3738 5
= 3741 3742
imp 235 3743
imp 3740 3744
all 3745
all 3746
all 3747
+ 511 247
* 3749 3749
* 500 675
* 1589 0
+ 3751 3752
+ 3750 3753
+ 3754 17
= 3755 233
+ 3754 1
= 3757 237
imp 235 3758
imp 3756 3759
all 3760
all 3761
all 3762
all 3763
spec 245 3218 910
spec 3764 3226 3765
spec 3748 340 3766
spec 3730 347 3767
spec 3706 51 3768
spec 3679 0 3769
+ 3217 346
+ 3225 339
= 3771 3772
+ 351 343
+ 0 336
= 3774 3775
+ 677 1701
+ 0 1691
= 3777 3778
+ 3221 1
+ 3229 3669
= 3780 3781
+ 1701 1
+ 3222 3783
= 3784 3671
imp 3782 3785
imp 3779 3786
+ 505 1719
+ 0 1712
= 3788 3789
+ 3682 1
+ 3690 5
= 3791 3792
+ 1719 1
+ 3683 3794
+ 1712 5
+ 3691 3796
= 3795 3797
imp 3793 3798
imp 3790 3799
all 3800
* 231 249
* 249 231
+ 3802 3803
+ 675 3804
+ 0 3715
= 3805 3806
+ 3709 1
= 3808 18
+ 3804 1
+ 3710 3810
+ 0 17
+ 3715 5
+ 3812 3813
= 3811 3814
imp 3809 3815
imp 3807 3816
all 3817
all 3818
* 249 247
* 247 249
+ 3820 3821
+ 502 3822
* 247 247
+ 3824 1730
+ 0 3825
= 3823 3826
+ 502 112
+ 3822 1
+ 3828 3829
+ 3825 5
+ 3812 3831
= 3830 3832
imp 235 3833
imp 3827 3834
all 3835
all 3836
all 3837
+ 3750 127
* 511 511
+ 3840 3824
+ 0 3841
= 3839 3842
+ 3750 112
+ 3844 128
+ 3841 5
+ 3812 3846
= 3845 3847
imp 235 3848
imp 3843 3849
all 3850
all 3851
all 3852
all 3853
+ 500 511
* 3855 3855
+ 3856 127
+ 0 231
= 3857 3858
+ 3856 112
+ 3860 128
+ 3812 255
= 3861 3862
imp 235 3863
imp 3859 3864
all 3865
all 3866
all 3867
all 3868
all 3869
+ 1589 500
* 3871 3871
+ 3872 127
= 3873 250
+ 3872 112
+ 3875 128
= 3876 256
imp 235 3877
imp 3874 3878
all 3879
all 3880
all 3881
all 3882
all 3883
all 3884
spec 266 351 910
spec 3885 0 3886
spec 3870 336 3887
spec 3854 343 3888
spec 3838 3217 3889
spec 3819 3225 3890
spec 3801 339 3891
spec 3787 346 3892
+ 336 0
+ 343 351
= 3894 3895
+ 1691 1
+ 1701 677
= 3897 3898
+ 1 1691
= 3777 3900
imp 3899 3901
+ 1712 1
+ 1719 5
= 3903 3904
+ 5 1719
+ 1 1712
= 3906 3907
imp 3905 3908
all 3909
+ 3715 1
= 3911 18
+ 1 3715
= 268 3913
imp 3912 3914
all 3915
all 3916
spec 274 336 910
spec 3917 343 3918
spec 3910 351 3919
spec 3902 0 3920
+ 1690 278
+ 3922 0
+ 2402 295
* 128 128
+ 3924 3925
= 3923 3926
imp 1574 3927
spec 286 112 910
spec 3928 17 3929
mp 333 3930 910
mp 3896 3921 3931
mp 3776 3893 3932
= 3772 3771
+ 3229 1
+ 3221 3664
= 3935 3936
= 3936 3935
imp 3937 3938
+ 3690 1
+ 3682 5
= 3940 3941
= 3941 3940
imp 3942 3943
all 3944
+ 3713 1
= 3946 18
= 18 3946
imp 3947 3948
all 3949
all 3950
spec 292 3225 910
spec 3951 3217 3952
spec 3945 346 3953
spec 3939 339 3954
+ 282 281
+ 0 279
= 3956 3957
+ 127 231
= 504 3959
+ 231 249
= 250 3961
+ 2294 1
+ 0 3660
= 3963 3964
+ 3667 2317
+ 3229 3966
+ 3661 301
+ 3221 3968
= 3967 3969
imp 3965 3970
imp 3962 3971
+ 249 247
= 501 3973
+ 351 1
+ 0 5
= 3975 3976
+ 3353 3379
+ 3690 3978
+ 3321 2317
+ 3682 3980
= 3979 3981
imp 3977 3982
imp 3974 3983
all 3984
+ 247 511
= 3749 3986
+ 677 1
= 3988 18
+ 3712 318
* 511 1
+ 3321 3991
+ 3990 3992
* 511 17
+ 3707 3994
* 511 5
+ 3996 3379
+ 3995 3997
= 3993 3998
imp 3989 3999
imp 3987 4000
all 4001
all 4002
+ 511 500
= 3855 4004
* 500 112
+ 4006 3994
* 500 1
+ 3996 4008
+ 4007 4009
* 511 112
* 500 17
+ 4011 4012
* 500 5
+ 4014 3991
+ 4013 4015
= 4010 4016
imp 235 4017
imp 4005 4018
all 4019
all 4020
all 4021
+ 1589 127
+ 500 1589
= 4023 4024
* 1589 112
+ 4026 4012
* 1589 1
+ 300 4028
+ 4027 4029
* 1589 17
+ 4006 4031
* 1589 5
+ 4033 295
+ 4032 4034
= 4030 4035
imp 235 4036
imp 4025 4037
all 4038
all 4039
all 4040
all 4041
+ 1607 127
+ 1589 231
= 4043 4044
* 1607 112
+ 4046 4031
+ 4047 302
* 1607 17
+ 4026 4049
+ 4050 296
= 4048 4051
imp 235 4052
imp 4045 4053
all 4054
all 4055
all 4056
all 4057
all 4058
+ 1622 127
= 4060 250
* 1622 112
+ 4062 314
+ 4063 302
* 1622 17
+ 317 4065
+ 4066 296
= 4064 4067
imp 235 4068
imp 4061 4069
all 4070
all 4071
all 4072
all 4073
all 4074
all 4075
spec 330 231 910
spec 4076 127 4077
spec 4059 231 4078
spec 4042 127 4079
spec 4022 282 4080
spec 4003 0 4081
spec 3985 279 4082
spec 3972 281 4083
+ 249 1
+ 1 249
= 4085 4086
spec 15 231 910
spec 4087 127 4088
mp 3960 4084 4089
+ 3660 1
+ 3662 2294
= 4091 4092
+ 2294 3662
+ 1 3660
= 4094 4095
imp 4093 4096
+ 336 1
+ 343 5
= 4098 4099
+ 5 343
+ 1 336
= 4101 4102
imp 4100 4103
all 4104
= 3897 18
= 268 3900
imp 4106 4107
all 4108
all 4109
spec 274 279 910
spec 4110 281 4111
spec 4105 282 4112
spec 4097 0 4113
+ 1692 0
+ 1695 1594
= 4115 4116
imp 1557 4117
spec 286 5 910
spec 4118 1 4119
mp 276 4120 910
mp 284 4114 4121
mp 3958 4090 4122
mp 3934 3955 4123
mp 3773 3933 4124
mp 3659 3770 4125
mp 349 4126 910
subst 3224 3227 355 3656 4127
* 1 2402
* 5 127
* 1 4130
* 5 4130
+ 4132 2337
+ 4131 4133
+ 4131 4134
+ 4129 4135
= 1 3223
+ 4136 0
add0 4136
law 4139
= 3223 2018
= 3222 1
+ 4131 4132
+ 4131 4143
+ 4129 4144
+ 2337 4145
* 17 231
* 5 4147
* 17 4147
+ 4148 4149
+ 4148 4150
+ 3237 4151
+ 2349 4152
= 4153 1
+ 4132 2336
+ 4131 4155
+ 4131 4156
+ 4129 4157
+ 335 4158
+ 4149 2348
+ 4148 4160
+ 4148 4161
+ 3237 4162
+ 334 4163
= 4164 1
+ 335 4157
+ 4129 4166
+ 334 4162
+ 3237 4168
+ 3237 1
= 4169 4170
= 4168 1
+ 335 4156
+ 4131 4173
+ 334 4161
+ 4148 4175
+ 4148 1
= 4176 4177
= 4175 1
+ 335 4155
+ 4131 4180
+ 334 4160
+ 4148 4182
= 4183 4177
+ 4149 1
+ 334 4185
+ 334 1
+ 4149 4187
= 4186 4188
+ 1690 1
+ 5 4190
= 2381 4191
all 4192
spec 34 335 910
spec 4193 4132 4194
spec 4189 2336 4195
refl 4181
law 4197
subst 4184 4180 4133 4196 4198
+ 334 4177
+ 4148 4187
= 4200 4201
spec 4193 4131 4194
spec 4202 4155 4203
subst 4179 4181 4134 4199 4204
refl 4174
law 4206
subst 4178 4173 4134 4205 4207
spec 4202 4156 4203
subst 4172 4174 4135 4208 4209
refl 4167
law 4211
subst 4171 4166 4135 4210 4212
+ 334 4170
+ 3237 4187
= 4214 4215
spec 4193 4129 4194
spec 4216 4157 4217
subst 4165 4167 4136 4213 4218
+ 2336 4145
+ 335 4220
+ 2348 4152
+ 334 4222
= 4223 4187
= 4222 1
+ 4132 2335
+ 4131 4226
+ 4131 4227
+ 4129 4228
+ 342 4229
+ 4149 2347
+ 4148 4231
+ 4148 4232
+ 3237 4233
+ 1700 4234
= 4235 1
+ 342 4228
+ 4129 4237
+ 1700 4233
+ 3237 4239
= 4240 4170
= 4239 1
+ 342 4227
+ 4131 4243
+ 1700 4232
+ 4148 4245
= 4246 4177
= 4245 1
+ 342 4226
+ 4131 4249
+ 1700 4231
+ 4148 4251
= 4252 4177
+ 1700 4185
+ 4149 2376
= 4254 4255
+ 1718 8
+ 1718 1
+ 5 4258
= 4257 4259
all 4260
spec 34 342 910
spec 4261 4132 4262
spec 4256 2335 4263
refl 4250
law 4265
subst 4253 4249 4155 4264 4266
+ 1700 4177
+ 4148 2376
= 4268 4269
spec 4261 4131 4262
spec 4270 4226 4271
subst 4248 4250 4156 4267 4272
refl 4244
law 4274
subst 4247 4243 4156 4273 4275
spec 4270 4227 4271
subst 4242 4244 4157 4276 4277
refl 4238
law 4279
subst 4241 4237 4157 4278 4280
+ 1700 4170
+ 3237 2376
= 4282 4283
spec 4261 4129 4262
spec 4284 4228 4285
subst 4236 4238 4158 4281 4286
+ 2335 4145
+ 342 4288
+ 2347 4152
+ 1700 4290
= 4291 2376
= 4290 1
+ 4132 334
+ 4131 4294
+ 4131 4295
+ 4129 4296
+ 342 4297
+ 4149 1690
+ 4148 4299
+ 4148 4300
+ 3237 4301
+ 1700 4302
= 4303 1
+ 342 4296
+ 4129 4305
+ 1700 4301
+ 3237 4307
= 4308 4170
= 4307 1
+ 342 4295
+ 4131 4311
+ 1700 4300
+ 4148 4313
= 4314 4177
= 4313 1
+ 342 4294
+ 4131 4317
+ 1700 4299
+ 4148 4319
= 4320 4177
spec 4256 334 4263
refl 4318
law 4323
subst 4321 4317 4226 4322 4324
spec 4270 4294 4271
subst 4316 4318 4227 4325 4326
refl 4312
law 4328
subst 4315 4311 4227 4327 4329
spec 4270 4295 4271
subst 4310 4312 4228 4330 4331
refl 4306
law 4333
subst 4309 4305 4228 4332 4334
spec 4284 4296 4285
subst 4304 4306 4229 4335 4336
+ 334 4145
+ 342 4338
+ 1690 4152
+ 1700 4340
= 4341 2376
= 4340 1
+ 334 4144
+ 4129 4344
+ 1690 4151
+ 3237 4346
= 4347 4170
= 4346 1
+ 334 4143
+ 4131 4350
+ 1690 4150
+ 4148 4352
= 4353 4177
= 4352 1
+ 334 4132
+ 4131 4356
+ 1690 4149
+ 4148 4358
= 4359 4177
= 4190 2400
spec 15 334 910
spec 4361 4132 4362
refl 4357
law 4364
subst 4360 4356 4294 4363 4365
+ 1690 4177
+ 4148 4190
= 4367 4368
+ 1711 8
+ 1711 1
+ 5 4371
= 4370 4372
all 4373
spec 34 334 910
spec 4374 4131 4375
spec 4369 4132 4376
subst 4355 4357 4295 4366 4377
refl 4351
law 4379
subst 4354 4350 4295 4378 4380
spec 4369 4143 4376
subst 4349 4351 4296 4381 4382
refl 4345
law 4384
subst 4348 4344 4296 4383 4385
+ 1690 4170
+ 3237 4190
= 4387 4388
spec 4374 4129 4375
spec 4389 4144 4390
subst 4343 4345 4297 4386 4391
refl 4339
law 4393
subst 4342 4338 4297 4392 4394
+ 2347 1
+ 1700 4190
= 4396 4397
+ 1718 5
+ 4399 1
= 4400 4257
all 4401
spec 23 342 910
spec 4402 334 4403
spec 4398 4145 4404
subst 4293 4339 4298 4395 4405
subst 4293 4298 4229 4337 4406
refl 4289
law 4408
subst 4292 4288 4229 4407 4409
+ 2348 1
+ 1700 4396
= 4411 4412
spec 4402 2335 4403
spec 4413 4145 4414
subst 4225 4289 4230 4410 4415
subst 4225 4230 4158 4287 4416
refl 4221
law 4418
subst 4224 4220 4158 4417 4419
+ 334 4411
= 2351 4421
spec 2383 2336 2384
spec 4422 4145 4423
subst 4154 4221 4159 4420 4424
subst 4154 4159 4136 4219 4425
+ 2337 3217
+ 2349 3221
= 4428 2351
= 3221 1
+ 4145 0
add0 4145
law 4432
+ 4145 2314
+ 4152 3220
+ 4152 1
= 4435 4436
refl 4434
law 4438
subst 4437 2314 0 2316 4439
+ 1 3220
= 3221 4441
= 2295 1
* 127 3248
* 231 3252
= 4445 1
* 127 278
* 127 3247
+ 4447 4448
* 231 3251
+ 3281 4450
= 4451 1
+ 4129 4448
+ 3237 4450
= 4454 4170
= 4450 1
* 127 64
* 127 3246
+ 4457 4458
* 231 2206
* 231 3250
+ 4460 4461
= 4462 1
+ 4131 4458
+ 4148 4461
= 4465 4177
= 4461 1
* 127 277
+ 4457 4468
* 231 335
+ 4460 4470
= 4471 1
+ 4131 4468
+ 4148 4470
= 4474 4177
= 4470 1
* 5 300
* 231 17
* 17 4478
= 4479 70
= 301 3233
spec 66 127 910
spec 4481 5 4482
refl 4477
law 4484
subst 4480 300 4130 4483 4485
* 4130 5
* 4147 1
* 17 301
= 4488 4489
spec 3307 127 3308
spec 4490 5 4491
* 300 5
* 4478 17
= 4494 1694
refl 4493
law 4496
subst 4495 300 4130 4483 4497
= 1 4494
* 4478 1
* 231 70
= 4500 4501
all 3363
spec 86 127 910
spec 4503 5 4504
spec 4502 5 4505
subst 4499 4493 4468 4506 4497
subst 4476 4493 4487 4498 4507
subst 4476 4487 4477 4492 4508
subst 4476 4477 4132 4486 4509
refl 4473
law 4511
subst 4475 4468 4132 4510 4512
+ 1 4470
= 4471 4514
= 4460 1
* 1 300
* 5 4478
= 4518 59
refl 4517
law 4520
subst 4519 300 4130 4483 4521
* 2402 5
* 3235 1
* 5 301
= 4524 4525
spec 85 127 3349
spec 4526 5 4527
* 295 5
* 294 17
= 4530 1694
spec 4481 1 4482
refl 4529
law 4533
subst 4531 295 2402 4532 4534
= 1 4530
* 294 1
* 231 59
= 4537 4538
spec 4503 1 4504
spec 4539 5 4540
subst 4536 4529 4457 4541 4534
subst 4516 4529 4523 4535 4542
subst 4516 4523 4517 4528 4543
subst 4516 4517 4131 4522 4544
refl 4469
law 4546
subst 4515 4457 4131 4545 4547
subst 4472 4473 4143 4513 4548
* 231 3374
+ 4460 301
= 4550 4551
* 249 8
+ 3353 2317
= 4553 4554
all 4555
spec 74 127 910
spec 4556 64 4557
spec 4552 277 4558
subst 4467 4469 4143 4549 4559
refl 4464
law 4561
subst 4466 4458 4143 4560 4562
+ 1 4461
= 4462 4564
refl 4459
law 4566
subst 4565 4457 4131 4545 4567
subst 4463 4464 4144 4563 4568
spec 4552 3246 4558
subst 4456 4459 4144 4569 4570
refl 4453
law 4572
subst 4455 4448 4144 4571 4573
+ 1 4450
= 4451 4575
= 3281 1
* 1 295
= 3290 59
refl 4578
law 4580
subst 4579 295 2402 4532 4581
* 2402 1
spec 4526 1 4527
* 295 1
= 3311 64
refl 4585
law 4587
subst 4586 295 2402 4532 4588
= 1 3311
spec 4539 1 4540
subst 4590 4585 4447 4591 4588
subst 4577 4585 4583 4589 4592
subst 4577 4583 4578 4584 4593
subst 4577 4578 4129 4582 4594
refl 4449
law 4596
subst 4576 4447 4129 4595 4597
subst 4452 4453 4145 4574 4598
* 231 2502
+ 3281 301
= 4600 4601
spec 4556 278 4557
spec 4602 3247 4603
subst 4446 4449 4145 4599 4604
= 2295 301
refl 352
law 4607
subst 4606 282 3248 3515 4608
subst 4443 4444 4145 4605 4609
refl 3217
law 4611
subst 4442 352 4145 4610 4612
subst 4430 4434 4431 4440 4613
subst 4430 4431 4145 4433 4614
refl 4427
law 4616
subst 4429 3217 4145 4615 4617
+ 1 3221
= 3222 4619
refl 3218
law 4621
subst 4620 351 2337 2467 4622
subst 4142 4427 4146 4618 4623
subst 4142 4146 4136 4426 4624
refl 3219
law 4626
subst 4141 3218 4136 4625 4627
subst 3224 4138 4136 4140 4628
subst 4137 3219 4136 4629 4627
+ 2337 352
+ 2349 2295
= 4632 2351
refl 4631
law 4634
subst 4633 352 4145 4610 4635
+ 1 2295
= 2296 4637
refl 353
law 4639
subst 4638 351 2337 2467 4640
subst 2297 4631 4146 4636 4641
subst 2297 4146 4136 4426 4642
subst 2297 4136 3219 4630 4643
subst 2297 3219 355 4128 4644
intro 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
gen 4651
gen 4652
gen 4653
mp 365 3216 4654
intro 4655
+ 2856 146
+ 4657 302
+ 1592 4478
+ 4659 296
= 4658 4660
+ 315 4659
+ 319 4657
= 4662 4663
* 511 127
+ 4665 313
+ 421 317
+ 4666 4667
* 247 127
+ 4669 4011
+ 2875 2856
+ 4670 4671
= 4668 4672
+ 4671 1
+ 314 294
+ 4667 4675
= 4674 4676
+ 4666 1
+ 4670 4675
= 4678 4679
imp 4677 4680
imp 4673 4681
* 500 231
+ 4683 4665
+ 3803 4669
+ 4684 4685
* 511 231
* 500 127
+ 4687 4688
+ 3040 2875
+ 4689 4690
= 4686 4691
+ 4690 1
+ 4685 5
= 4693 4694
+ 4684 1
+ 4689 5
= 4696 4697
imp 4695 4698
imp 4692 4699
all 4700
* 1589 249
+ 4702 4683
+ 4703 17
* 500 249
* 1589 231
+ 4705 4706
* 511 249
+ 4708 3040
+ 4707 4709
= 4704 4710
+ 4709 1
= 4712 18
+ 4703 1
+ 4707 5
= 4714 4715
imp 4713 4716
imp 4711 4717
all 4718
all 4719
* 1607 247
+ 4721 4702
+ 4722 17
* 1589 247
* 1607 249
+ 4724 4725
+ 4726 112
= 4723 4727
+ 4722 1
+ 4726 5
= 4729 4730
imp 235 4731
imp 4728 4732
all 4733
all 4734
all 4735
* 1622 511
+ 4737 4721
+ 4738 17
= 4739 233
+ 4738 1
= 4741 237
imp 235 4742
imp 4740 4743
all 4744
all 4745
all 4746
all 4747
spec 245 315 910
spec 4748 319 4749
spec 4736 4657 4750
spec 4720 4659 4751
spec 4701 296 4752
spec 4682 302 4753
+ 511 231
= 4755 501
+ 4665 3379
+ 421 2317
+ 4757 4758
+ 4669 3991
+ 2875 301
+ 4760 4761
= 4759 4762
imp 4756 4763
+ 500 249
= 4765 3749
+ 4015 3978
+ 4009 3980
= 4767 4768
imp 4766 4769
all 4770
+ 1589 17
= 4772 3855
+ 4033 4008
+ 69 3991
+ 4774 4775
+ 4014 4028
+ 3996 70
+ 4777 4778
= 4776 4779
imp 4773 4780
all 4781
all 4782
+ 1607 17
+ 1589 112
= 4784 4785
* 1607 5
+ 4787 4028
+ 4788 298
* 1607 1
+ 4033 4790
+ 4791 303
= 4789 4792
imp 4786 4793
all 4794
all 4795
all 4796
+ 1622 17
= 4798 233
* 1622 5
+ 4800 295
+ 4801 298
* 1622 1
+ 300 4803
+ 4804 303
= 4802 4805
imp 4799 4806
all 4807
all 4808
all 4809
all 4810
spec 311 247 910
spec 4811 249 4812
spec 4797 231 4813
spec 4783 127 4814
spec 4771 112 4815
spec 4764 17 4816
mp 251 4817 910
mp 4664 4754 4818
* 112 231
+ 4820 2928
+ 4821 302
+ 4147 1700
+ 4823 296
= 4822 4824
+ 4657 4823
+ 4659 4821
= 4826 4827
* 112 249
+ 4829 1718
+ 4671 4830
* 127 249
+ 4832 4820
+ 4667 4833
= 4831 4834
+ 4833 1
+ 4830 4675
= 4836 4837
imp 4838 4677
imp 4835 4839
* 127 247
+ 4841 3802
+ 4690 4842
* 231 247
+ 4844 4832
+ 4685 4845
= 4843 4846
+ 4845 1
+ 4842 5
= 4848 4849
imp 4850 4695
imp 4847 4851
all 4852
+ 4709 17
+ 3821 4687
* 249 511
+ 4856 4844
+ 4855 4857
= 4854 4858
+ 4857 1
= 4860 18
+ 4855 5
= 4712 4862
imp 4861 4863
imp 4859 4864
all 4865
all 4866
* 500 247
+ 4868 4708
+ 4869 17
* 511 247
+ 4871 4705
+ 4872 112
= 4870 4873
+ 4869 1
+ 4872 5
= 4875 4876
imp 235 4877
imp 4874 4878
all 4879
all 4880
all 4881
* 1589 511
+ 4883 4868
+ 4884 17
= 4885 233
+ 4884 1
= 4887 237
imp 235 4888
imp 4886 4889
all 4890
all 4891
all 4892
all 4893
spec 245 4657 910
spec 4894 4659 4895
spec 4882 4821 4896
spec 4867 4823 4897
spec 4853 296 4898
spec 4840 302 4899
= 4831 1
+ 1700 4820
+ 4147 4902
+ 2928 4903
= 1 4834
= 4834 1
+ 2928 4820
+ 4823 4907
+ 4820 4832
+ 4830 4909
= 4910 1
+ 2928 4902
+ 4147 4912
+ 4820 1
+ 4829 4914
+ 4829 1
+ 4820 4916
= 4915 4917
+ 4841 8
+ 4841 1
+ 5 4920
= 4919 4921
all 4922
spec 34 4147 910
spec 4923 2928 4924
spec 4918 4902 4925
+ 1700 4907
+ 4147 4927
+ 1718 4909
+ 4829 4929
= 4930 4916
+ 1718 4914
+ 4820 4258
= 4932 4933
+ 3802 8
+ 3802 1
+ 5 4936
= 4935 4937
all 4938
spec 34 1700 910
spec 4939 2928 4940
spec 4934 4820 4941
refl 4928
law 4943
subst 4931 4927 4912 4942 4944
+ 4830 1
+ 4829 4258
= 4946 4947
+ 4841 5
+ 4949 1
= 4950 4919
all 4951
spec 23 4147 910
spec 4952 1700 4953
spec 4948 4907 4954
subst 4911 4928 4913 4945 4955
subst 4911 4913 4904 4926 4956
+ 4823 4821
+ 4830 4833
= 4959 4946
+ 4832 1
+ 1 4832
= 4961 4962
spec 15 4820 910
spec 4963 2928 4964
refl 4958
law 4966
subst 4960 4821 4907 4965 4967
+ 1 4833
= 4834 4969
= 4667 1
+ 1700 4147
+ 1 1718
= 4258 4973
spec 15 1700 910
spec 4974 4147 4975
+ 1700 4478
+ 1718 317
= 4978 4258
spec 3294 17 3295
refl 4977
law 4981
subst 4979 4478 4147 4980 4982
+ 1 317
= 4667 4984
spec 4481 112 4482
refl 4659
law 4987
subst 4985 1592 1700 4986 4988
subst 4971 4977 4972 4983 4989
subst 4971 4972 4823 4976 4990
refl 4827
law 4992
subst 4970 4659 4823 4991 4993
subst 4906 4958 4908 4968 4994
subst 4906 4908 4904 4957 4995
subst 4905 4827 4904 4996 4993
+ 4907 4823
+ 4909 4830
= 4999 1
+ 4820 4823
+ 2928 5001
+ 4832 4830
+ 4820 5003
= 5004 4914
= 5003 1
+ 4820 1700
+ 4147 5007
+ 4832 1718
+ 4829 5009
= 5010 4916
spec 4963 1700 4964
refl 5008
law 5013
subst 5011 5007 4902 5012 5014
+ 4832 4916
+ 4829 4961
= 5016 5017
+ 4844 8
+ 4844 1
+ 5 5020
= 5019 5021
all 5022
spec 34 4820 910
spec 5023 4147 5024
spec 5018 1700 5025
subst 5006 5008 4903 5015 5026
refl 5002
law 5028
subst 5005 5001 4903 5027 5029
+ 4909 1
+ 4820 4961
= 5031 5032
+ 4832 5
+ 5034 1
+ 4832 8
= 5035 5036
all 5037
spec 23 2928 910
spec 5038 4820 5039
spec 5033 4823 5040
subst 5000 5002 4904 5030 5041
+ 1 4830
= 4831 5043
= 4671 1
+ 4820 146
+ 4832 2856
= 5047 4961
spec 4481 17 4482
refl 5046
law 5050
subst 5048 146 2928 5049 5051
+ 1 2856
= 4671 5053
spec 3294 112 3295
refl 4657
law 5056
subst 5054 2856 4820 5055 5057
subst 5045 5046 4821 5052 5058
subst 5045 4821 4907 4965 5059
refl 4826
law 5061
subst 5044 4657 4907 5060 5062
subst 4901 4998 4904 5042 5063
subst 4901 4904 4827 4997 5064
mp 4828 4900 5065
+ 3235 2402
+ 5067 302
+ 3233 4130
+ 5069 296
= 5068 5070
+ 4821 5069
+ 4823 5067
= 5072 5073
+ 3262 4147
+ 4833 5075
+ 1736 3235
+ 4830 5077
= 5076 5078
+ 5077 1
+ 5075 4675
= 5080 5081
imp 5082 4838
imp 5079 5083
+ 3536 4829
+ 4845 5085
+ 3557 1736
+ 4842 5087
= 5086 5088
+ 5087 1
+ 5085 5
= 5090 5091
imp 5092 4850
imp 5089 5093
all 5094
+ 4857 17
* 231 511
+ 5097 3820
* 127 511
+ 5099 3557
+ 5098 5100
= 5096 5101
+ 5100 1
= 5103 18
+ 5098 5
= 4860 5105
imp 5104 5106
imp 5102 5107
all 5108
all 5109
* 247 500
+ 5111 4856
+ 5112 17
* 249 500
* 247 511
+ 5114 5115
+ 5116 112
= 5113 5117
+ 5112 1
+ 5116 5
= 5119 5120
imp 235 5121
imp 5118 5122
all 5123
all 5124
all 5125
* 511 1589
+ 5127 5111
+ 5128 17
= 5129 233
+ 5128 1
= 5131 237
imp 235 5132
imp 5130 5133
all 5134
all 5135
all 5136
all 5137
spec 245 4821 910
spec 5138 4823 5139
spec 5126 5067 5140
spec 5110 5069 5141
spec 5095 296 5142
spec 5084 302 5143
= 237 350
+ 4832 297
+ 3262 70
+ 5146 5147
+ 4829 295
+ 1736 59
+ 5149 5150
= 5148 5151
imp 5145 5152
= 254 504
+ 3353 301
+ 69 295
+ 5155 5156
+ 294 2317
+ 300 70
+ 5158 5159
= 5157 5160
imp 5154 5161
all 5162
all 5163
+ 247 17
+ 249 112
= 5165 5166
+ 3980 298
+ 3978 303
= 5168 5169
imp 5167 5170
all 5171
all 5172
all 5173
+ 511 17
= 5175 233
+ 3996 295
+ 5177 298
+ 300 3991
+ 5179 303
= 5178 5180
imp 5176 5181
all 5182
all 5183
all 5184
all 5185
spec 311 112 910
spec 5186 17 5187
spec 5174 5 5188
spec 5164 1 5189
spec 307 231 5190
spec 5153 127 5191
mp 235 5192 910
mp 5074 5144 5193
+ 4478 3353
+ 5077 5195
= 5196 1
+ 4130 3235
+ 3233 5198
+ 2402 5199
= 1 5081
= 5081 1
+ 2402 3235
+ 5069 5203
+ 3235 1736
+ 5075 5205
= 5206 1
+ 2402 5198
+ 3233 5208
+ 3235 1
+ 3262 5210
+ 3262 1
+ 3235 5212
= 5211 5213
+ 3536 8
+ 3536 1
+ 5 5216
= 5215 5217
all 5218
spec 34 3233 910
spec 5219 2402 5220
spec 5214 5198 5221
+ 4130 5203
+ 3233 5223
+ 4147 5205
+ 3262 5225
= 5226 5212
+ 4147 5210
+ 4147 1
+ 3235 5229
= 5228 5230
+ 4829 8
+ 5 4916
= 5232 5233
all 5234
spec 34 4130 910
spec 5235 2402 5236
spec 5231 3235 5237
refl 5224
law 5239
subst 5227 5223 5208 5238 5240
+ 5075 1
+ 3262 5229
= 5242 5243
+ 3536 5
+ 5245 1
= 5246 5215
all 5247
spec 23 3233 910
spec 5248 4130 5249
spec 5244 5203 5250
subst 5207 5224 5209 5241 5251
subst 5207 5209 5200 5222 5252
= 5081 5242
= 4675 1
+ 1736 1
+ 1 1736
= 5256 5257
spec 15 3235 910
spec 5258 2402 5259
+ 3235 295
+ 1736 294
= 5262 5256
refl 5261
law 5264
subst 5263 295 2402 4532 5265
+ 1 294
= 4675 5267
refl 296
law 5269
subst 5268 294 3235 3296 5270
subst 5255 5261 5067 5266 5271
subst 5255 5067 5203 5260 5272
refl 5070
law 5274
subst 5254 296 5203 5273 5275
subst 5202 5204 5200 5253 5276
subst 5201 5070 5200 5277 5275
+ 5203 5069
+ 5205 5075
= 5280 1
+ 3235 5069
+ 2402 5282
+ 1736 5075
+ 3235 5284
= 5285 5210
= 5284 1
+ 3235 4130
+ 3233 5288
+ 1736 4147
+ 3262 5290
= 5291 5212
spec 5258 4130 5259
refl 5289
law 5294
subst 5292 5288 5198 5293 5295
+ 1736 5212
+ 3262 5256
= 5297 5298
+ 3557 8
+ 3557 1
+ 5 5301
= 5300 5302
all 5303
spec 34 3235 910
spec 5304 3233 5305
spec 5299 4130 5306
subst 5287 5289 5199 5296 5307
refl 5283
law 5309
subst 5286 5282 5199 5308 5310
+ 5205 1
+ 3235 5256
= 5312 5313
+ 1736 5
+ 5315 1
+ 1736 8
= 5316 5317
all 5318
spec 23 2402 910
spec 5319 3235 5320
spec 5314 5069 5321
subst 5281 5283 5200 5311 5322
+ 5203 302
+ 5205 5195
= 5325 5312
= 5195 1
+ 4130 3233
+ 1 4147
= 5229 5329
spec 15 4130 910
spec 5330 3233 5331
+ 4130 301
+ 4147 3353
= 5334 5229
refl 5333
law 5336
subst 5335 301 3233 3356 5337
+ 1 3353
= 5195 5339
refl 302
law 5341
subst 5340 300 4130 4483 5342
subst 5327 5333 5328 5338 5343
subst 5327 5328 5069 5332 5344
refl 5324
law 5346
subst 5326 302 5069 5345 5347
+ 1 5195
= 5196 5349
refl 5068
law 5351
subst 5350 5067 5203 5260 5352
subst 5197 5324 5279 5348 5353
subst 5197 5279 5200 5323 5354
subst 5197 5200 5070 5278 5355
mp 5071 5194 5356
mp 4825 5066 5357
mp 4661 4819 5358
intro 5359
intro 5360
gen 5361
gen 5362
gen 5363
gen 5364
gen 5365
gen 5366
gen 5367
gen 5368
mp 331 4656 5369
intro 5370
+ 332 300
+ 4675 5372
= 5373 1
* 232 5
* 233 1
+ 5375 5376
* 5166 17
* 504 5
+ 5378 5379
= 5380 1
* 233 5
+ 5382 5376
* 504 17
+ 5384 5379
= 5385 1
* 232 1
+ 5382 5387
* 5166 5
+ 5384 5389
= 5390 1
+ 2923 4130
+ 3233 5392
+ 1694 5393
+ 146 148
+ 5195 5395
= 1 5396
= 5396 1
+ 1694 2923
+ 5069 5399
+ 2923 2928
+ 5075 5401
= 5402 1
+ 1694 5392
+ 3233 5404
+ 2923 1
+ 3262 5406
+ 2923 5212
= 5407 5408
spec 5219 1694 5220
spec 5409 5392 5410
+ 4130 5399
+ 3233 5412
+ 4147 5401
+ 3262 5414
= 5415 5212
= 5414 1
+ 4130 2923
+ 1694 5418
+ 4147 2928
+ 2923 5420
= 5421 5406
spec 5330 2923 5331
refl 5419
law 5424
subst 5422 5418 5392 5423 5425
+ 4147 5406
+ 2923 5229
= 5427 5428
spec 5235 1694 5236
spec 5429 2923 5430
subst 5417 5419 5404 5426 5431
refl 5413
law 5433
subst 5416 5412 5404 5432 5434
spec 5244 5399 5250
subst 5403 5413 5405 5435 5436
subst 5403 5405 5394 5411 5437
+ 5069 303
+ 5075 5395
= 5440 5242
= 5395 1
+ 2923 1694
spec 2931 1694 2932
+ 2923 70
+ 2928 148
= 5446 2929
* 1 112
= 297 5448
spec 66 17 910
spec 5449 1 5450
refl 5445
law 5452
subst 5447 70 1694 5451 5453
+ 1 148
= 5395 5455
refl 303
law 5457
subst 5456 148 2923 2935 5458
subst 5442 5445 5443 5454 5459
subst 5442 5443 5399 5444 5460
refl 5439
law 5462
subst 5441 303 5399 5461 5463
+ 1 5395
= 5396 5465
refl 304
law 5467
subst 5466 302 5069 5345 5468
subst 5398 5439 5400 5464 5469
subst 5398 5400 5394 5438 5470
subst 5397 304 5394 5471 5468
+ 1694 3233
+ 5392 5473
+ 2928 4147
+ 2923 3262
+ 5475 5476
= 5477 1
+ 1694 5069
+ 2923 5479
+ 2923 5075
+ 2928 5481
= 5482 1
+ 2923 5069
+ 1694 5484
+ 2928 5075
+ 2923 5486
= 5487 5406
+ 2928 5212
+ 3262 2929
= 5489 5490
+ 4820 8
+ 5 4914
= 5492 5493
all 5494
spec 34 2923 910
spec 5495 3233 5496
spec 5491 4130 5497
refl 5485
law 5499
subst 5488 5484 5393 5498 5500
+ 2928 5406
+ 2923 2929
= 5502 5503
spec 5495 1694 5496
spec 5504 5069 5505
subst 5483 5485 5394 5501 5506
+ 4130 5473
+ 2923 5508
+ 4147 5476
+ 2928 5510
= 5511 2929
= 5510 1
+ 1694 5328
+ 4147 3262
+ 2923 5515
= 5516 5406
refl 5514
law 5518
subst 5517 5328 5069 5332 5519
spec 5429 3233 5430
subst 5513 5514 5479 5520 5521
refl 5509
law 5523
subst 5512 5508 5479 5522 5524
+ 5475 1
+ 2928 5229
= 5526 5527
+ 4820 5
+ 5529 1
= 5530 5492
all 5531
spec 23 2923 910
spec 5532 4130 5533
spec 5528 5473 5534
subst 5478 5509 5480 5525 5535
subst 5478 5480 5394 5507 5536
+ 5392 5387
+ 5475 5389
= 5539 5526
= 5389 1
+ 17 231
* 5542 1
+ 112 249
* 5544 5
= 5545 1
+ 70 301
+ 148 3353
= 5548 1
+ 1694 301
+ 2923 3353
= 5551 5406
refl 5550
law 5553
subst 5552 301 3233 3356 5554
= 5548 5339
refl 5547
law 5557
subst 5556 70 1694 5451 5558
subst 5549 5550 5473 5555 5559
* 5544 1
+ 297 2317
= 5561 5562
spec 2445 231 2446
spec 5563 1 5564
subst 5546 5547 5473 5560 5565
= 5389 64
spec 4087 17 4088
refl 5387
law 5569
subst 5567 232 5542 5568 5570
subst 5541 5543 5473 5566 5571
refl 5538
law 5573
subst 5540 5387 5473 5572 5574
+ 1 5389
= 5390 5576
= 5384 1
* 2369 5
* 3959 17
= 5580 1
+ 148 300
+ 146 4478
= 5583 1
+ 2923 300
+ 2928 4478
= 5586 2929
refl 5585
law 5588
subst 5587 300 4130 4483 5589
+ 1 4478
= 5583 5591
refl 5582
law 5593
subst 5592 148 2923 2935 5594
subst 5584 5585 5392 5590 5595
* 3959 1
+ 295 301
= 5597 5598
* 255 1
+ 301 59
= 5600 5601
all 5602
spec 80 112 910
spec 5603 127 5604
spec 5599 5 5605
subst 5581 5582 5392 5596 5606
= 5384 1694
+ 1 231
= 236 5609
spec 15 127 910
spec 5610 112 5611
refl 5382
law 5613
subst 5608 233 2369 5612 5614
subst 5578 5579 5392 5607 5615
refl 5388
law 5617
subst 5577 5382 5392 5616 5618
subst 5391 5538 5474 5575 5619
subst 5391 5474 5394 5537 5620
subst 5391 5394 304 5472 5621
+ 5384 64
= 5385 5623
= 1 5166
refl 232
law 5626
subst 5625 232 233 910 5627
refl 5383
law 5629
subst 5624 233 232 5628 5630
subst 5386 5388 304 5622 5631
+ 1694 5379
= 5380 5633
refl 5377
law 5635
subst 5634 232 233 910 5636
subst 5381 5383 304 5632 5637
+ 2206 3235
+ 2402 5639
+ 5448 5640
= 1 5380
+ 5448 2402
+ 5639 5643
+ 342 1736
+ 5645 5198
= 5646 1
+ 5448 5203
+ 2206 5648
+ 4130 5205
+ 342 5650
= 5651 1
+ 2206 5203
+ 5448 5653
+ 342 5205
+ 4130 5655
+ 4130 1
= 5656 5657
+ 342 5210
+ 342 1
+ 3235 5660
= 5659 5661
+ 1700 8
+ 5 2376
= 5663 5664
all 5665
spec 34 2206 910
spec 5666 2402 5667
spec 5662 3235 5668
refl 5654
law 5670
subst 5658 5653 5640 5669 5671
+ 342 5657
+ 4130 5660
= 5673 5674
spec 5666 5448 5667
spec 5675 5203 5676
subst 5652 5654 5641 5672 5677
+ 3235 5643
+ 2206 5679
+ 1736 5198
+ 342 5681
= 5682 5660
= 5681 1
+ 5448 5067
+ 4130 5077
= 5686 5657
refl 5685
law 5688
subst 5687 5067 5203 5260 5689
+ 1736 5657
+ 4130 5256
= 5691 5692
spec 5304 5448 5305
spec 5693 2402 5694
subst 5684 5685 5648 5690 5695
refl 5680
law 5697
subst 5683 5679 5648 5696 5698
+ 5645 1
+ 342 5256
= 5700 5701
+ 1700 5
+ 5703 1
= 5704 5663
all 5705
spec 23 2206 910
spec 5706 3235 5707
spec 5702 5643 5708
subst 5647 5680 5649 5699 5709
subst 5647 5649 5641 5678 5710
+ 5639 5376
+ 5645 5379
= 5713 5700
= 5379 1
* 3959 5
= 5716 1
+ 300 294
= 5718 1
+ 5448 295
+ 4130 294
= 5721 5657
refl 5720
law 5723
subst 5722 295 2402 4532 5724
= 5718 5267
spec 2403 1 2404
refl 2440
law 5728
subst 5726 297 5448 5727 5729
subst 5719 5720 5643 5725 5730
spec 5599 1 5605
subst 5717 2440 5643 5731 5732
= 5379 64
refl 5376
law 5735
subst 5734 233 2369 5612 5736
subst 5715 2439 5643 5733 5737
refl 5712
law 5739
subst 5714 5376 5643 5738 5740
+ 1 5379
= 5380 5742
= 5378 1
* 5542 5
* 5544 17
= 5746 1
+ 69 294
+ 332 314
= 5749 1
+ 2206 294
+ 342 314
= 5752 5660
refl 5751
law 5754
subst 5753 294 3235 3296 5755
+ 1 314
= 5749 5757
spec 5449 5 5450
refl 5748
law 5760
subst 5758 69 2206 5759 5761
subst 5750 5751 5639 5756 5762
spec 5563 5 5564
subst 5747 5748 5639 5763 5764
= 5378 1694
refl 5375
law 5767
subst 5766 232 5542 5568 5768
subst 5744 5745 5639 5765 5769
subst 5743 5375 5639 5770 5636
subst 5381 5712 5644 5741 5771
subst 5381 5644 5641 5711 5772
subst 5642 5377 5641 5773 5636
+ 5448 2206
+ 5203 5775
+ 4130 342
+ 5205 5777
= 5778 1
+ 5448 5639
+ 2402 5780
+ 3235 5657
+ 4130 5210
= 5782 5783
+ 5 5256
= 5317 5785
all 5786
spec 34 2402 910
spec 5787 5448 5788
spec 5784 5639 5789
+ 3235 5775
+ 2402 5791
+ 1736 5777
+ 3235 5793
= 5794 5210
= 5793 1
+ 3235 2206
+ 5448 5797
+ 1736 342
+ 4130 5799
= 5800 5657
spec 5258 2206 5259
refl 5798
law 5803
subst 5801 5797 5639 5802 5804
spec 5693 2206 5694
subst 5796 5798 5780 5805 5806
refl 5792
law 5808
subst 5795 5791 5780 5807 5809
spec 5314 5775 5321
subst 5779 5792 5781 5810 5811
subst 5779 5781 5641 5790 5812
+ 5203 298
+ 5205 5372
= 5815 5312
= 5372 1
+ 2206 5448
+ 1 342
= 5660 5819
spec 15 2206 910
spec 5820 5448 5821
+ 2206 297
+ 342 300
= 5824 5660
refl 5823
law 5826
subst 5825 297 5448 5727 5827
+ 1 300
= 5372 5829
refl 298
law 5831
subst 5830 69 2206 5759 5832
subst 5817 5823 5818 5828 5833
subst 5817 5818 5775 5822 5834
refl 5814
law 5836
subst 5816 298 5775 5835 5837
+ 1 5372
= 5373 5839
refl 299
law 5841
subst 5840 296 5203 5273 5842
subst 5374 5814 5776 5838 5843
subst 5374 5776 5641 5813 5844
subst 5374 5641 5377 5774 5845
subst 5374 5377 304 5638 5846
intro 5847
gen 5848
gen 5849
gen 5850
gen 5851
gen 5852
gen 5853
mp 312 5371 5854
intro 5855
= 350 1
refl 113
law 5858
= 1 237
subst 5860 113 18 910 5859
subst 5857 113 113 5859 5861
refl 18
law 5863
subst 5857 18 113 5862 5864
intro 5865
gen 5866
gen 5867
gen 5868
gen 5869
mp 293 5856 5870
intro 5871
+ 3660 0
= 5873 1
= 3660 1
s 402
s 5876
* 5877 59
+ 279 5878
* 5877 69
+ 3660 5880
= 5881 1
+ 64 3247
+ 64 5883
+ 278 5884
= 1 4092
= 4092 1
+ 64 64
+ 5888 3248
+ 2206 2206
+ 5890 3252
= 5891 1
+ 278 5883
+ 64 5893
+ 2206 2502
= 5895 3443
+ 342 8
+ 5 5660
= 5897 5898
all 5899
spec 34 64 910
spec 5900 278 5901
spec 5896 5883 5902
+ 64 3248
+ 64 5904
+ 2206 3252
+ 2206 5906
= 5907 3374
spec 5896 3247 5902
refl 5905
law 5910
subst 5908 5904 5893 5909 5911
+ 5890 1
+ 2206 3374
= 5913 5914
+ 342 5
+ 5916 1
= 5917 5897
all 5918
spec 23 64 910
spec 5919 64 5920
spec 5915 3248 5921
subst 5892 5905 5894 5912 5922
subst 5892 5894 5885 5903 5923
+ 5888 282
+ 5890 2294
= 5926 5913
refl 5925
law 5928
subst 5927 282 3248 3515 5929
+ 1 2294
= 4092 5931
= 3662 3374
refl 281
law 5934
subst 5933 59 64 2211 5935
refl 283
law 5937
subst 5932 281 5888 5936 5938
subst 5887 5925 5889 5930 5939
subst 5887 5889 5885 5924 5940
subst 5886 283 5885 5941 5938
+ 278 277
+ 64 5888
+ 64 5944
+ 5943 5945
+ 277 335
+ 2206 5890
+ 2206 5948
+ 5947 5949
= 5950 1
+ 277 5945
+ 278 5952
+ 335 5949
+ 277 5954
= 5955 2502
= 5954 1
+ 277 5944
+ 64 5958
+ 335 5948
+ 2206 5960
= 5961 3374
= 5960 1
+ 277 5888
+ 64 5964
+ 335 5890
+ 2206 5966
= 5967 3374
= 5966 1
+ 277 64
+ 64 5970
+ 335 2206
+ 2206 5972
= 5973 3374
= 2511 3466
spec 15 277 910
spec 5975 64 5976
refl 5971
law 5978
subst 5974 5970 3246 5977 5979
+ 335 3374
+ 2206 2511
= 5981 5982
+ 334 8
+ 5 4187
= 5984 5985
all 5986
spec 34 277 910
spec 5987 64 5988
spec 5983 64 5989
subst 5969 5971 3247 5980 5990
refl 5965
law 5992
subst 5968 5964 3247 5991 5993
spec 5983 5888 5989
subst 5963 5965 5883 5994 5995
refl 5959
law 5997
subst 5962 5958 5883 5996 5998
spec 5983 5944 5989
subst 5957 5959 5884 5999 6000
refl 5953
law 6002
subst 5956 5952 5884 6001 6003
+ 5947 1
+ 277 2511
= 6005 6006
spec 3449 277 3450
spec 6007 5945 6008
subst 5951 5953 5885 6004 6009
+ 5943 5878
+ 5947 5880
= 6012 6005
= 5880 1
+ 51 2741
+ 51 6015
* 6016 64
* 6016 2206
= 6018 1
* 51 64
* 6015 64
+ 6020 6021
* 51 2206
* 6015 2206
+ 6023 6024
= 6025 1
+ 64 6021
+ 2206 6024
= 6028 3374
= 6024 1
* 2741 64
+ 6020 6031
* 2741 2206
+ 6023 6033
= 6034 1
+ 64 6031
+ 2206 6033
= 6037 3374
= 6033 1
+ 6020 6020
+ 6023 6023
= 6041 1
+ 64 6020
+ 2206 6023
= 6044 3374
spec 56 64 910
refl 6043
law 6047
subst 6045 6020 64 6046 6048
+ 1 6023
= 6041 6050
refl 6040
law 6052
subst 6051 6020 64 6046 6053
subst 6042 6043 5888 6049 6054
* 2741 1
+ 55 55
= 6056 6057
spec 3099 51 3100
spec 6058 64 6059
subst 6039 6040 5888 6055 6060
refl 6036
law 6062
subst 6038 6031 5888 6061 6063
+ 1 6033
= 6034 6065
refl 6032
law 6067
subst 6066 6020 64 6046 6068
subst 6035 6036 5944 6064 6069
* 6015 1
+ 55 6056
= 6071 6072
spec 3099 2741 3100
spec 6073 64 6074
subst 6030 6032 5944 6070 6075
refl 6027
law 6077
subst 6029 6021 5944 6076 6078
+ 1 6024
= 6025 6080
refl 6022
law 6082
subst 6081 6020 64 6046 6083
subst 6026 6027 5945 6079 6084
* 6016 1
+ 55 6071
= 6086 6087
spec 3099 6015 3100
spec 6088 64 6089
subst 6019 6022 5945 6085 6090
* 6016 59
* 6016 69
= 6093 6086
refl 6092
law 6095
subst 6094 59 64 2211 6096
* 1 69
= 5880 6098
= 5877 1
+ 6015 51
= 6101 1
+ 2741 51
+ 51 6103
= 6104 379
+ 2741 1
+ 51 379
= 6106 6107
+ 2656 1
+ 51 8
= 6109 6110
all 6111
spec 23 51 910
spec 6112 51 6113
spec 6108 51 6114
refl 6104
law 6116
subst 6105 6103 6015 6115 6117
+ 6015 1
+ 51 6106
= 6119 6120
spec 6112 2741 6113
spec 6121 51 6122
subst 6102 6104 6016 6118 6123
s 6015
= 1 6101
+ 6015 0
s 6127
= 6128 193
add0 6015
law 6130
refl 6128
law 6132
subst 6129 6127 6015 6131 6133
addS 6015 0
law 6135
subst 6102 6128 6125 6134 6136
refl 6101
law 6138
subst 6126 6101 6125 6137 6139
= 5877 193
= 5876 1
s 2741
= 1 6103
= 6103 1
+ 2741 0
s 6146
= 6147 193
add0 2741
law 6149
refl 6147
law 6151
subst 6148 6146 2741 6150 6152
addS 2741 0
law 6154
subst 6145 6147 6143 6153 6155
refl 6103
law 6157
subst 6144 6103 6143 6156 6158
= 5876 193
refl 5876
law 6161
subst 6160 402 2741 2756 6162
subst 6142 6143 6103 6159 6163
subst 6142 6103 6015 6115 6164
refl 5877
law 6166
subst 6141 5876 6015 6165 6167
subst 6100 6125 6101 6140 6168
subst 6100 6101 6016 6124 6169
refl 5878
law 6171
subst 6099 5877 6016 6170 6172
subst 6014 6092 6017 6097 6173
subst 6014 6017 5945 6091 6174
refl 6011
law 6176
subst 6013 5878 5945 6175 6177
+ 1 5880
= 5881 6179
spec 5975 278 5976
refl 5879
law 6182
subst 6180 279 5943 6181 6183
subst 5882 6011 5946 6178 6184
subst 5882 5946 5885 6010 6185
subst 5882 5885 283 5942 6186
* 5877 1
+ 3660 6188
= 3660 6189
subst 2208 59 0 910 2213
* 5877 0
+ 279 6192
+ 3660 6192
= 1 6194
= 6194 1
+ 5943 0
add0 5943
law 6198
+ 5943 6192
+ 5947 6192
= 6201 6005
= 6192 1
* 6016 0
mul0 6016
law 6205
* 1 0
= 6192 6207
refl 6192
law 6209
subst 6208 5877 6016 6170 6210
subst 6203 6204 0 6206 6211
refl 6200
law 6213
subst 6202 6192 0 6212 6214
+ 1 6192
= 6194 6216
refl 6193
law 6218
subst 6217 279 5943 6181 6219
subst 6196 6200 6197 6215 6220
subst 6196 6197 5943 6199 6221
subst 6195 6193 5943 6222 6219
subst 5875 5943 6193 6223 6181
subst 6190 0 59 6191 6224
subst 5875 5879 283 6187 6225
= 1 3660
refl 279
law 6228
subst 6227 279 5943 6181 6229
= 5873 2018
refl 280
law 6232
subst 6231 279 5943 6181 6233
subst 5874 6197 5943 6199 6234
subst 5874 5943 279 6230 6235
subst 5874 279 283 6226 6236
intro 6237
gen 6238
gen 6239
mp 287 5872 6240
intro 6241
= 2367 1
spec 2455 1 2456
subst 5857 113 269 6244 5861
= 1 350
= 113 269
spec 15 17 910
spec 6247 5 6248
subst 6246 18 268 6249 5864
subst 6243 18 269 6245 6250
intro 6251
gen 6252
gen 6253
gen 6254
gen 6255
mp 275 6242 6256
intro 6257
+ 511 127
+ 6259 255
= 6260 1
+ 248 113
+ 4755 237
= 6263 1
+ 250 113
+ 501 237
= 6266 1
+ 250 18
+ 501 350
= 6269 1
+ 17 3961
+ 5 6271
+ 252 254
= 1 6273
= 6273 1
+ 17 249
+ 5 231
+ 6276 6277
+ 112 247
+ 6279 6276
= 6280 1
+ 5 3961
+ 17 6282
+ 112 25
+ 17 113
= 6284 6285
+ 127 8
+ 5 128
= 6287 6288
all 6289
spec 34 17 910
spec 6290 5 6291
spec 6286 3961 6292
+ 249 6277
+ 17 6294
+ 247 6276
+ 112 6296
= 6297 113
= 6296 1
+ 5 250
+ 17 501
= 6301 25
+ 247 1
+ 1 247
= 6303 6304
spec 15 249 910
spec 6305 231 6306
refl 6300
law 6308
subst 6302 250 3961 6307 6309
+ 247 25
+ 17 6303
= 6311 6312
+ 511 8
+ 511 1
+ 5 6315
= 6314 6316
all 6317
spec 34 249 910
spec 6318 5 6319
spec 6313 231 6320
subst 6299 6300 6282 6310 6321
refl 6295
law 6323
subst 6298 6294 6282 6322 6324
+ 6279 1
+ 112 6303
= 6326 6327
= 2597 6287
all 6329
spec 23 17 910
spec 6330 249 6331
spec 6328 6277 6332
subst 6281 6295 6283 6325 6333
subst 6281 6283 6272 6293 6334
+ 6276 255
+ 6279 254
= 6337 6326
spec 4087 5 4088
refl 6336
law 6340
subst 6338 255 6277 6339 6341
+ 1 254
= 6273 6343
spec 6305 17 6306
refl 256
law 6346
subst 6344 254 6276 6345 6347
subst 6275 6336 6278 6342 6348
subst 6275 6278 6272 6335 6349
subst 6274 256 6272 6350 6347
+ 3961 268
+ 3973 2367
= 6353 1
+ 5 6276
+ 231 6355
+ 17 6279
+ 249 6357
= 6358 1
+ 231 6276
+ 5 6360
+ 249 6279
+ 17 6362
= 6363 25
+ 249 113
+ 112 4085
= 6365 6366
+ 247 8
+ 5 6303
= 6368 6369
all 6370
spec 34 231 910
spec 6371 17 6372
spec 6367 249 6373
refl 6361
law 6375
subst 6364 6360 6271 6374 6376
+ 249 25
+ 17 4085
= 6378 6379
spec 6371 5 6372
spec 6380 6276 6381
subst 6359 6361 6272 6377 6382
+ 249 268
+ 231 6384
+ 247 2367
+ 249 6386
= 6387 4085
= 6386 1
+ 5 254
+ 17 252
= 6391 25
refl 6390
law 6393
subst 6392 254 6276 6345 6394
spec 6313 17 6320
subst 6389 6390 6355 6395 6396
refl 6385
law 6398
subst 6388 6384 6355 6397 6399
+ 3973 1
+ 249 6303
= 6401 6402
+ 247 5
+ 6404 1
= 6405 6368
all 6406
spec 23 231 910
spec 6407 249 6408
spec 6403 268 6409
subst 6354 6385 6356 6400 6410
subst 6354 6356 6272 6383 6411
+ 3961 18
+ 3973 350
= 6414 6401
refl 6413
law 6416
subst 6415 18 268 6249 6417
+ 1 350
= 6269 6419
refl 6268
law 6421
subst 6420 250 3961 6307 6422
subst 6270 6413 6352 6418 6423
subst 6270 6352 6272 6412 6424
subst 6270 6272 256 6351 6425
+ 501 1
= 6427 6269
subst 6428 18 113 5861 6422
subst 6267 6268 256 6426 6429
+ 1 237
= 6431 6266
= 1 4755
refl 248
law 6434
subst 6433 248 250 910 6435
refl 6265
law 6437
subst 6432 250 248 6436 6438
subst 6264 6265 256 6430 6439
+ 127 247
+ 112 6441
+ 1 6442
= 1 6263
+ 6441 269
+ 231 511
+ 5 127
+ 6446 6447
= 6448 1
+ 1 6279
+ 127 6450
+ 127 511
+ 5 6452
+ 231 6453
= 6454 1
+ 127 6279
+ 1 6456
+ 231 6452
+ 5 6458
= 6459 8
+ 231 128
+ 127 236
= 6461 6462
+ 249 8
+ 5 4085
= 6464 6465
all 6466
spec 34 127 910
spec 6467 112 6468
spec 6463 247 6469
refl 6457
law 6471
subst 6460 6456 6442 6470 6472
+ 231 8
+ 5 236
= 6474 6475
spec 6467 1 6468
spec 6476 6279 6477
subst 6455 6457 6443 6473 6478
+ 247 269
+ 127 6480
+ 511 6447
+ 231 6482
= 6483 236
= 6482 1
+ 1 252
+ 5 6259
= 6487 8
+ 1 511
= 6315 6489
spec 15 247 910
spec 6490 112 6491
refl 6486
law 6493
subst 6488 252 6279 6492 6494
+ 500 8
+ 500 1
+ 5 6497
= 6496 6498
all 6499
spec 34 247 910
spec 6500 1 6501
spec 6317 112 6502
subst 6485 6486 6450 6495 6503
refl 6481
law 6505
subst 6484 6480 6450 6504 6506
+ 6446 1
+ 231 6315
= 6508 6509
+ 249 5
+ 6511 1
= 6512 6464
all 6513
spec 23 127 910
spec 6514 247 6515
spec 6510 269 6516
subst 6449 6481 6451 6507 6517
subst 6449 6451 6443 6479 6518
+ 6441 113
+ 6446 237
= 6521 6508
refl 6520
law 6523
subst 6522 113 269 6244 6524
= 6263 6431
spec 6490 127 6491
refl 6262
law 6528
subst 6526 248 6441 6527 6529
subst 6264 6520 6445 6525 6530
subst 6264 6445 6443 6519 6531
subst 6444 6262 6443 6532 6529
+ 6279 2454
+ 6452 6277
= 6535 1
+ 1 6441
+ 112 6537
all 6476
spec 34 112 910
spec 6539 1 6540
spec 6289 6441 6541
+ 247 2454
+ 112 6543
+ 511 6277
+ 127 6545
= 6546 128
= 6545 1
+ 1 248
+ 5 4755
= 6550 8
refl 6549
law 6552
subst 6551 248 6441 6527 6553
spec 6317 127 6502
subst 6548 6549 6537 6554 6555
refl 6544
law 6557
subst 6547 6543 6537 6556 6558
+ 6452 1
+ 127 6315
= 6560 6561
+ 255 1
= 6563 6474
all 6564
spec 23 112 910
spec 6565 247 6566
spec 6562 2454 6567
subst 6536 6544 6538 6559 6568
subst 6536 6538 6443 6542 6569
+ 6279 128
+ 6452 255
= 6572 6560
spec 5610 1 5611
refl 6571
law 6575
subst 6573 128 2454 6574 6576
+ 1 255
= 6260 6578
refl 253
law 6580
subst 6579 252 6279 6492 6581
subst 6261 6571 6534 6577 6582
subst 6261 6534 6443 6570 6583
subst 6261 6443 6262 6533 6584
subst 6261 6262 256 6440 6585
intro 6586
intro 6587
gen 6588
gen 6589
gen 6590
gen 6591
gen 6592
gen 6593
gen 6594
gen 6595
mp 267 6258 6596
intro 6597
+ 236 350
+ 237 350
= 6599 6600
+ 232 1
= 6512 6602
= 6511 232
imp 6603 6604
+ 5165 1
= 6606 8
= 5165 5
imp 6607 6608
all 6609
spec 40 236 910
spec 6610 237 6611
spec 6605 350 6612
mp 6601 6613 910
intro 6614
+ 6511 233
= 6616 1
+ 232 113
+ 5166 237
= 6619 1
+ 233 18
+ 504 350
= 6622 1
+ 17 2369
+ 5 6624
+ 232 233
= 1 6626
= 6626 1
+ 6447 2367
+ 5542 2369
= 6630 1
+ 127 2367
+ 5 6632
+ 231 2369
+ 17 6634
= 6635 25
= 6634 1
+ 17 233
+ 112 504
= 6639 113
refl 6638
law 6641
subst 6640 233 2369 5612 6642
+ 231 113
+ 112 236
= 6644 6645
spec 6467 17 6468
spec 6646 112 6647
subst 6637 6638 6624 6643 6648
refl 6633
law 6650
subst 6636 6632 6624 6649 6651
+ 5542 1
+ 17 236
= 6653 6654
+ 112 8
= 159 6656
all 6657
spec 23 5 910
spec 6658 127 6659
spec 6655 2367 6660
subst 6631 6633 6625 6652 6661
+ 6447 350
+ 5542 233
= 6664 6653
refl 6663
law 6666
subst 6665 350 2367 2457 6667
+ 1 233
= 6626 6669
spec 5610 5 5611
refl 6600
law 6672
subst 6670 237 6447 6671 6673
subst 6628 6663 6629 6668 6674
subst 6628 6629 6625 6662 6675
subst 6627 6600 6625 6676 6673
+ 2369 268
+ 3959 2367
= 6679 1
+ 17 127
+ 5 6681
+ 112 6682
+ 112 231
+ 17 6684
+ 127 6685
= 6686 1
+ 112 6681
+ 5 6688
+ 127 6684
+ 17 6690
= 6691 25
+ 127 113
+ 112 128
= 6693 6694
spec 6539 17 6540
spec 6695 127 6696
refl 6689
law 6698
subst 6692 6688 6624 6697 6699
+ 127 25
+ 17 128
= 6701 6702
spec 6539 5 6540
spec 6703 6681 6704
subst 6687 6689 6625 6700 6705
+ 127 268
+ 112 6707
+ 231 2367
+ 127 6709
= 6710 128
= 6709 1
+ 5 133
+ 17 914
= 6714 25
spec 5610 17 5611
refl 6713
law 6717
subst 6715 133 6681 6716 6718
+ 231 25
= 6720 6654
spec 6467 5 6468
spec 6721 17 6722
subst 6712 6713 6682 6719 6723
refl 6708
law 6725
subst 6711 6707 6682 6724 6726
+ 3959 1
= 6728 6462
spec 6565 127 6566
spec 6729 268 6730
subst 6680 6708 6683 6727 6731
subst 6680 6683 6625 6706 6732
+ 2369 18
+ 3959 350
= 6735 6728
refl 6734
law 6737
subst 6736 18 268 6249 6738
= 6622 6419
refl 6621
law 6741
subst 6740 233 2369 5612 6742
subst 6623 6734 6678 6739 6743
subst 6623 6678 6625 6733 6744
subst 6623 6625 6600 6677 6745
= 6431 6622
+ 504 1
= 6748 6622
subst 6749 18 113 5861 6742
subst 6747 233 232 5628 6750
subst 6620 6621 6600 6746 6751
+ 1 6685
= 1 6619
+ 5542 269
+ 5544 6447
= 6756 1
+ 1 6684
+ 17 6758
+ 5 113
= 6656 6760
spec 6290 1 6291
spec 6761 6684 6762
+ 231 269
+ 17 6764
+ 249 6447
+ 112 6766
= 6767 113
= 6766 1
+ 1 914
+ 249 127
+ 5 6771
= 6772 8
spec 4087 112 4088
refl 6770
law 6775
subst 6773 914 6684 6774 6776
spec 6371 1 6372
spec 6466 112 6778
subst 6769 6770 6758 6777 6779
refl 6765
law 6781
subst 6768 6764 6758 6780 6782
+ 5544 1
= 6784 6366
spec 6330 231 6331
spec 6785 269 6786
subst 6757 6765 6759 6783 6787
subst 6757 6759 6753 6763 6788
+ 5542 113
+ 5544 237
= 6791 6784
refl 6790
law 6793
subst 6792 113 269 6244 6794
= 6619 6431
refl 6618
law 6797
subst 6796 232 5542 5568 6798
subst 6620 6790 6755 6795 6799
subst 6620 6755 6753 6789 6800
subst 6754 6618 6753 6801 6798
+ 5609 2367
+ 5 249
+ 6804 2369
= 6805 1
+ 1 6709
+ 249 2369
+ 5 6808
= 6809 8
= 6808 1
+ 112 6771
= 6812 113
refl 6714
law 6814
subst 6813 914 6684 6774 6815
spec 6367 112 6373
subst 6811 6714 6685 6816 6817
refl 6807
law 6819
subst 6810 6709 6685 6818 6820
+ 6804 1
= 6822 6465
spec 23 1 910
spec 22 231 6824
spec 6823 2367 6825
subst 6806 6807 6753 6821 6826
+ 5609 350
+ 6804 233
= 6829 6822
refl 6828
law 6831
subst 6830 350 2367 2457 6832
= 6616 6669
spec 4087 1 4088
refl 6599
law 6836
subst 6834 236 5609 6835 6837
subst 6617 6828 6803 6833 6838
subst 6617 6803 6753 6827 6839
subst 6617 6753 6618 6802 6840
subst 6617 6618 6600 6752 6841
mp 6601 6615 6842
intro 6843
intro 6844
gen 6845
gen 6846
gen 6847
gen 6848
gen 6849
gen 6850
mp 246 6598 6851
intro 6852
imp 117 89
= 221 220
= 25 112
imp 6856 89
all 6857
imp 6858 89
= 113 127
imp 6860 89
all 6861
imp 6862 89
= 220 2248
= 17 112
imp 6864 6865
imp 6863 6866
= 2248 221
= 112 5
imp 6868 6869
imp 2605 6870
all 6871
spec 226 5 910
spec 6872 17 6873
spec 6867 1 6874
= 128 5
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
= 8 127
imp 6881 89
all 6882
imp 6883 89
imp 6880 6884
spec 206 17 910
spec 6885 5 6886
mp 6854 6887 910
mp 6859 6875 6888
= 1 2262
subst 6890 220 221 910 2275
mp 6855 6889 6891
subst 1513 5 17 6892 1515
mp 37 910 6893
intro 6894
= 2248 220
= 112 17
imp 6896 6897
imp 132 6898
= 236 17
imp 6900 89
all 6901
imp 6902 89
imp 6903 2255
all 6904
spec 226 17 910
spec 6905 5 6906
spec 6899 1 6907
mp 117 6908 910
mp 222 6909 910
mp 37 910 6910
intro 6911
mp 6854 6895 6912
intro 6913
dne 6914
intro 6915
gen 6916
gen 6917
gen 6918
mp 230 6853 6919
intro 6920
* 1 6
= 6922 0
subst 1545 0 1 1521 1552
subst 1544 113 17 910 6924
intro 6925
+ 64 1
= 6927 0
= 3374 0
imp 6929 191
spec 218 64 910
spec 6930 1 6931
+ 2206 5
= 6933 1
* 5 168
= 1 6935
mulS 1 5
law 6937
refl 6922
law 6939
subst 6936 6922 6927 6938 6940
subst 6934 6922 0 910 6941
mp 6928 6932 6942
mp 191 6926 6943
intro 6944
+ 2262 6922
+ 2262 0
= 6946 6947
+ 1 6935
= 6949 2018
= 6935 0
imp 6950 6951
* 17 448
+ 1 6953
= 6954 13
= 6953 5
imp 6955 6956
all 6957
spec 46 6922 910
spec 6958 0 6959
spec 6952 2262 6960
* 127 168
+ 6962 6935
= 6963 1
* 113 6
* 237 168
= 6966 1
* 17 6
* 112 168
= 6969 1
+ 6962 0
= 1 6971
add0 2262
law 6973
refl 6947
law 6975
subst 6972 6947 2262 6974 6976
= 1 6962
refl 2262
law 6979
subst 6978 2262 6968 910 6980
subst 6970 2262 6947 6977 6981
* 1 168
= 6966 6983
refl 6965
law 6985
subst 6984 113 17 910 6986
subst 6967 6968 6947 6982 6987
+ 2923 112
+ 64 6989
+ 1 6990
= 1 6966
* 269 2656
+ 51 17
* 6447 6994
= 6995 1
+ 1 64
+ 6997 6989
+ 5 2206
+ 6999 1
+ 5 3374
= 7000 7001
spec 22 64 6824
spec 7002 6989 7003
* 1 2656
* 112 2656
+ 7005 7006
* 5 6994
* 127 6994
+ 7008 7009
= 7010 1
+ 6997 7006
+ 6999 7009
= 7013 7000
= 7009 1
+ 112 2923
spec 2455 2923 2456
* 112 51
+ 7018 148
* 127 51
+ 7020 146
= 7021 1
+ 112 148
+ 127 146
= 7024 128
refl 7023
law 7026
subst 7025 148 2923 2935 7027
= 7021 3086
spec 53 112 910
refl 7019
law 7031
subst 7029 7018 112 7030 7032
subst 7022 7023 7016 7028 7033
* 127 379
+ 7020 295
= 7035 7036
spec 2415 51 2416
spec 7037 5 7038
subst 7015 7019 7016 7034 7039
subst 7015 7016 6989 7017 7040
refl 7012
law 7042
subst 7014 7006 6989 7041 7043
+ 1 7009
= 7010 7045
= 7008 1
+ 52 64
* 5 51
+ 7049 2206
+ 1 2206
= 7050 7051
spec 53 1 910
refl 7048
law 7054
subst 7052 52 1 7053 7055
* 5 379
+ 7049 59
= 7057 7058
spec 73 51 3487
spec 7059 5 7060
subst 7047 7048 6997 7056 7061
refl 7007
law 7063
subst 7046 7005 6997 7062 7064
subst 7011 7012 6998 7044 7065
* 6447 1
+ 59 295
= 7067 7068
spec 79 112 3497
spec 7069 2656 7070
subst 6996 7007 6998 7066 7071
subst 6996 6998 6991 7004 7072
* 269 6
* 6447 168
= 7075 7067
refl 7074
law 7077
subst 7076 6 2656 2674 7078
subst 6984 113 269 6244 6986
subst 6967 7074 6993 7079 7080
subst 6967 6993 6991 7073 7081
subst 6992 6965 6991 7082 6986
+ 6989 6997
+ 2928 127
+ 7085 6999
= 7086 1
+ 64 112
+ 1 7088
+ 2923 7089
+ 2206 127
+ 5 7091
+ 2928 7092
= 7093 1
+ 2923 7088
+ 1 7095
+ 2928 7091
+ 5 7097
= 7098 8
+ 2928 3374
+ 2206 2929
= 7100 7101
spec 5495 64 5496
spec 7102 112 7103
refl 7096
law 7105
subst 7099 7095 6990 7104 7106
+ 2928 8
+ 5 2929
= 7108 7109
spec 5495 1 5496
spec 7110 7088 7111
subst 7094 7096 6991 7107 7112
+ 112 6997
+ 2923 7114
+ 127 6999
+ 2928 7116
= 7117 2929
= 7116 1
+ 112 64
+ 1 7120
+ 127 2206
+ 5 7122
= 7123 8
spec 2455 64 2456
refl 7121
law 7126
subst 7124 7120 7088 7125 7127
spec 6289 64 6541
subst 7119 7121 7089 7128 7129
refl 7115
law 7131
subst 7118 7114 7089 7130 7132
+ 7085 1
+ 2928 128
= 7134 7135
spec 5532 112 5533
spec 7136 6997 7137
subst 7087 7115 7090 7133 7138
subst 7087 7090 6991 7113 7139
+ 6989 6922
+ 7085 6935
= 7142 7134
= 6935 1
= 6935 59
subst 7145 6 2656 2674 6940
subst 7144 7005 6997 7062 7146
refl 7141
law 7148
subst 7143 6922 6997 7147 7149
= 6963 6949
= 6962 1
= 6962 295
subst 7153 6 2656 2674 6980
subst 7152 7006 6989 7041 7154
refl 6946
law 7156
subst 7151 2262 6989 7155 7157
subst 6964 7141 7084 7150 7158
subst 6964 7084 6991 7140 7159
subst 6964 6991 6965 7083 7160
subst 6964 6965 6947 6988 7161
mp 6948 6961 7162
mp 6923 6945 7163
mp 6897 910 7164
intro 7165
gen 7166
mp 116 910 7167
intro 7168
dne 7169
intro 7170
intro 7171
gen 7172
gen 7173
gen 7174
mp 227 6921 7175
intro 7176
+ 5 193
= 7178 0
= 193 0
imp 7179 7180
imp 217 7181
all 7182
= 2018 0
= 0 0
imp 7184 7185
ind 217
intro 2163
mp 7186 7187 7188
= 9 0
nz 8
law 7191
s 18
= 7193 1
+ 17 6
= 1 7195
addS 5 1
law 7197
refl 7178
law 7199
subst 7196 7178 9 7198 7200
subst 7194 7178 0 910 7201
mp 7190 7192 7202
intro 7203
dne 7204
intro 7205
intro 7206
gen 7207
mp 7183 7189 7208
gen 7209
mp 219 7177 7210
intro 7211
= 169 17
imp 7213 89
all 7214
imp 7215 89
spec 181 5 910
= 449 17
imp 7218 89
all 7219
imp 7220 89
imp 108 2628
imp 7221 7222
spec 2697 1 2698
spec 7223 5 7224
imp 1530 89
imp 7226 2628
imp 121 7227
spec 210 5 910
spec 7228 1 7229
mp 108 7230 910
mp 187 7231 910
mp 186 7225 7232
mp 204 7233 910
mp 7216 7217 7234
intro 7235
dne 7236
intro 7237
intro 7238
gen 7239
gen 7240
mp 215 7212 7241
intro 7242
spec 376 1 910
+ 373 5
= 7245 1
= 1 133
refl 135
law 7248
subst 7247 135 17 910 7249
subst 1508 17 135 7250 1510
= 7245 128
+ 51 269
+ 112 193
+ 127 6
= 1 7255
= 7255 1
+ 112 379
+ 127 2656
= 7259 1
+ 51 113
+ 51 237
= 7262 379
refl 7261
law 7264
subst 7263 113 269 6244 7265
+ 127 379
+ 51 128
= 7267 7268
spec 6539 51 6540
spec 7269 1 7270
subst 7260 7261 7253 7266 7271
= 7255 128
refl 7254
law 7274
subst 7273 193 379 2041 7275
subst 7257 7258 7253 7272 7276
subst 7256 7254 7253 7277 7275
+ 3072 1
+ 3074 5
= 7280 1
+ 3074 1
= 7282 7268
spec 6112 112 6113
spec 7283 1 7284
subst 7281 7261 7253 7266 7285
= 7245 13
refl 449
law 7288
subst 7287 448 3072 3121 7289
subst 7246 7279 7253 7286 7290
subst 7246 7253 7254 7278 7291
subst 7252 193 5 2273 7292
subst 7246 135 17 7251 7293
mp 7218 7244 7294
intro 7295
mp 378 910 7296
intro 7297
gen 7298
mp 196 2245 7299
intro 7300
dne 7301
mp 7221 910 7302
intro 7303
= 112 1
= 112 113
= 1 950
add0 17
law 7308
refl 1532
law 7310
subst 7307 1532 17 7309 7311
subst 7306 0 1 1521 7312
subst 7305 25 5 910 7313
mp 37 910 7314
intro 7315
dne 7316
mp 7221 910 7317
intro 7318
mp 192 7304 7319
intro 7320
dne 7321
mp 7221 910 7322
intro 7323
gen 7324
mp 107 910 7325
intro 7326
dne 7327
intro 7328
intro 7329
gen 7330
gen 7331
mp 211 7243 7332
intro 7333
imp 186 89
= 8 168
imp 7336 89
all 7337
imp 7338 89
imp 7335 7339
all 7340
imp 206 7341
all 7342
imp 97 89
imp 7344 2145
all 7345
ind 206
mp 97 910 2160
intro 7348
dne 7349
intro 7350
gen 7351
mp 7346 7347 7352
= 25 448
imp 7354 89
all 7355
imp 7356 89
= 8 373
imp 7358 89
all 7359
imp 7360 89
spec 175 1 910
spec 174 17 7362
spec 6885 1 910
= 374 6
imp 7365 89
all 7366
imp 7367 89
imp 6879 7368
spec 175 17 910
spec 7369 1 7370
mp 121 7371 910
subst 2090 193 5 2273 7372
mp 7221 910 7373
intro 7374
mp 3198 7364 7375
mp 1561 7363 7376
subst 7361 193 5 2273 7377
mp 7357 910 7378
intro 7379
gen 7380
mp 196 2245 7381
intro 7382
dne 7383
mp 7339 910 7384
intro 7385
= 8 448
imp 7387 89
all 7388
imp 7389 89
spec 97 6 910
subst 7390 0 1 1521 7391
mp 7339 910 7392
intro 7393
mp 192 7386 7394
intro 7395
dne 7396
intro 7397
gen 7398
intro 7399
gen 7400
mp 7343 7353 7401
mp 207 7334 7402
intro 7403
imp 7180 89
= 6 193
imp 7406 89
all 7407
imp 7408 89
imp 7405 7409
imp 198 7410
all 7411
imp 7185 89
= 0 193
imp 7414 89
all 7415
imp 7416 89
imp 7413 7417
ind 198
mp 7185 910 2163
intro 7420
dne 7421
intro 7422
mp 7418 7419 7423
= 193 193
spec 7407 1 910
refl 193
law 7427
mp 7425 7426 7428
intro 7429
intro 7430
intro 7431
gen 7432
mp 7412 7424 7433
mp 199 7404 7434
intro 7435
mp 186 7225 910
spec 109 5 2169
subst 1513 5 1 910 1515
mp 1518 7438 7439
mp 204 7437 7440
mp 7216 7217 7441
intro 7442
intro 7443
gen 7444
gen 7445
mp 190 7436 7446
intro 7447
nz 1
law 7449
= 7178 1534
+ 1 6
= 7452 2018
= 6 0
imp 7453 7454
+ 1 168
= 7456 13
= 168 5
imp 7457 7458
all 7459
spec 46 193 910
spec 7460 0 7461
spec 7455 5 7462
= 7195 1
+ 168 5
= 7465 1
subst 7466 5 1534 1539 910
+ 51 13
= 1 7465
+ 6994 5
= 7470 1
+ 51 18
= 7472 379
refl 6110
law 7474
subst 7473 8 13 3505 7475
+ 6994 1
+ 51 25
= 7477 7478
spec 6112 5 6113
spec 7479 1 7480
subst 7471 6110 7468 7476 7481
= 7465 13
refl 7
law 7484
subst 7483 6 2656 2674 7485
subst 7466 6109 7468 7482 7486
subst 7469 7 7468 7487 7485
+ 5 379
+ 17 2656
= 7490 1
+ 17 379
= 7492 7478
all 6761
spec 34 5 910
spec 7494 51 7495
spec 7493 1 7496
subst 7491 6110 7468 7476 7497
= 7195 25
subst 7499 193 379 2041 7200
subst 7464 7489 7468 7498 7500
subst 7464 7468 7 7488 7501
subst 7464 7 1534 7467 7502
mp 7451 7463 7503
mp 7180 7450 7504
mp 89 910 7505
intro 7506
gen 7507
mp 179 910 7508
intro 7509
dne 7510
intro 7511
gen 7512
mp 182 7448 7513
intro 7514
spec 2686 1 910
+ 448 5
= 7517 193
= 1 135
refl 25
law 7520
subst 7519 25 5 910 7521
subst 1513 5 25 7522 1515
= 7517 1
+ 51 42
s 25
s 135
= 1 7527
= 7527 1
+ 42 51
+ 5 112
+ 7531 51
= 7532 1
+ 1 6994
= 7489 6110
spec 34 1 910
spec 33 51 7536
spec 7535 17 7537
+ 1 2591
+ 5 2619
= 7540 8
spec 6247 51 6248
refl 7539
law 7543
subst 7541 2591 6994 7542 7544
+ 7531 1
= 7546 6760
spec 22 17 6824
spec 7547 51 7548
subst 7533 7539 7534 7545 7549
subst 7533 7534 7525 7538 7550
s 42
= 1 7532
+ 42 0
s 7554
+ 7531 0
s 7556
= 7557 193
add0 42
law 7559
refl 7555
law 7561
subst 7558 7554 42 7560 7562
addS 42 0
law 7564
subst 7533 7555 7552 7563 7565
refl 7530
law 7567
subst 7553 7530 7552 7566 7568
= 7527 193
spec 6247 1 6248
refl 7526
law 7572
subst 7570 25 42 7571 7573
subst 7529 7552 7530 7569 7574
subst 7529 7530 7525 7551 7575
subst 7528 7526 7525 7576 7573
+ 3072 5
= 7578 1
+ 51 135
= 7580 379
refl 7478
law 7582
subst 7581 25 42 7571 7583
= 7279 7261
spec 6112 17 6113
spec 7585 1 7586
subst 7579 7478 7525 7584 7587
= 7517 13
= 448 1
= 1 2619
= 2619 1
= 3109 193
refl 2663
law 7594
subst 7593 1532 17 7309 7595
addS 17 0
law 7597
subst 7592 2663 168 7596 7598
refl 2591
law 7600
subst 7591 2591 168 7599 7601
subst 7590 2591 6994 7542 7602
refl 169
law 7604
subst 7589 168 6994 7603 7605
subst 7524 7477 7525 7588 7606
subst 7524 7525 7526 7577 7607
subst 7518 25 5 7523 7608
mp 170 7516 7609
intro 7610
mp 2688 910 7611
intro 7612
gen 7613
mp 107 910 7614
intro 7615
dne 7616
intro 7617
gen 7618
gen 7619
mp 176 7515 7620
intro 7621
spec 130 1 910
+ 113 5
= 7624 18
= 2597 113
= 237 112
imp 7626 7627
= 6602 8
= 232 5
imp 7629 7630
all 7631
spec 40 113 910
spec 7632 17 7633
spec 7628 5 7634
+ 237 17
= 7636 1
+ 1 7531
+ 133 5
= 1 7639
= 7639 1
+ 6681 5
= 7642 1
+ 5 269
spec 7494 1 7495
spec 32 112 7645
+ 17 237
= 7647 25
refl 6760
law 7649
subst 7648 113 269 6244 7650
+ 6681 1
= 7652 6702
spec 6658 112 6659
spec 7653 1 7654
subst 7643 6760 7644 7651 7655
subst 7643 7644 7638 7646 7656
= 7639 13
spec 2455 5 2456
refl 159
law 7660
subst 7658 135 7531 7659 7661
subst 7641 7546 7638 7657 7662
subst 7640 159 7638 7663 7661
+ 269 5
+ 6447 17
= 7666 1
+ 1 135
= 6713 8
refl 7668
law 7670
subst 7669 135 7531 7659 7671
+ 6447 1
= 7673 6288
spec 22 112 6824
spec 7674 5 7675
subst 7667 7668 7638 7672 7676
= 7636 42
refl 7624
law 7679
subst 7678 113 269 6244 7680
subst 7637 7665 7638 7677 7681
subst 7637 7638 159 7664 7682
subst 7637 159 18 910 7683
mp 7625 7635 7684
mp 114 7623 7685
intro 7686
mp 132 910 7687
intro 7688
gen 7689
mp 162 910 7690
intro 7691
dne 7692
intro 7693
gen 7694
gen 7695
gen 7696
mp 167 7622 7697
intro 7698
= 3013 146
imp 7700 89
all 7701
imp 7702 89
= 3025 2856
imp 7704 89
all 7705
imp 7706 89
+ 2923 295
+ 2856 7708
= 7709 146
spec 7705 7708 910
+ 2928 64
+ 2875 7712
= 7713 5448
= 1 231
= 1 254
refl 255
law 7717
subst 7716 255 127 910 7718
refl 127
law 7720
subst 7715 127 255 7719 7721
* 254 5
+ 2928 7723
+ 2875 7724
* 254 1
= 7725 7726
subst 5860 113 17 910 5859
subst 1508 17 113 7728 1510
= 7725 1
+ 2923 4820
+ 3233 7731
+ 64 7732
* 255 113
* 254 237
= 1 7735
= 7735 1
* 6277 269
* 6276 6447
= 7739 1
+ 64 2923
+ 3233 4820
+ 7741 7742
+ 2206 2928
+ 3262 4832
+ 7744 7745
= 7746 1
+ 2923 7742
+ 64 7748
+ 2928 7745
+ 2206 7750
= 7751 3374
spec 5491 4820 5497
refl 7749
law 7754
subst 7752 7748 7732 7753 7755
+ 7744 1
= 7757 7101
spec 5919 2923 5920
spec 7758 7742 7759
subst 7747 7749 7733 7756 7760
* 5 269
* 231 269
+ 7762 7763
* 17 6447
* 249 6447
+ 7765 7766
= 7767 1
+ 7741 7763
+ 7744 7766
= 7770 7757
= 7766 1
+ 301 2856
+ 3353 2875
= 7774 1
+ 3233 2856
+ 3262 2875
= 7777 5212
refl 7776
law 7779
subst 7778 2856 4820 5055 7780
+ 1 2875
= 7774 7782
refl 7773
law 7784
subst 7783 301 3233 3356 7785
subst 7775 7776 7742 7781 7786
spec 3382 1 3383
spec 4555 112 7788
subst 7772 7773 7742 7787 7789
refl 7769
law 7791
subst 7771 7763 7742 7790 7792
+ 1 7766
= 7767 7794
= 7765 1
+ 59 2923
+ 69 2928
= 7798 2930
refl 7797
law 7800
subst 7799 59 64 2211 7801
spec 72 112 3476
subst 7796 7797 7741 7802 7803
refl 7764
law 7805
subst 7795 7762 7741 7804 7806
subst 7768 7769 7743 7793 7807
* 6276 1
+ 70 2317
= 7809 7810
* 135 1
+ 297 59
= 7812 7813
all 7814
spec 80 5 910
spec 7815 231 7816
spec 7811 269 7817
subst 7740 7764 7743 7808 7818
subst 7740 7743 7733 7761 7819
* 6277 113
* 6276 237
= 7822 7809
refl 7821
law 7824
subst 7823 113 269 6244 7825
* 1 237
= 7735 7827
refl 7734
law 7829
subst 7828 255 6277 6339 7830
subst 7737 7821 7738 7826 7831
subst 7737 7738 7733 7820 7832
subst 7736 7734 7733 7833 7830
+ 3233 2923
+ 64 7835
+ 4820 7836
+ 3262 2928
+ 2206 7838
+ 4832 7839
= 7840 1
+ 4820 7835
+ 64 7842
+ 4832 7838
+ 2206 7844
= 7845 3374
= 7844 1
+ 4820 2923
+ 3233 7848
+ 4832 2928
+ 3262 7850
= 7851 5212
spec 4963 2923 4964
refl 7849
law 7854
subst 7852 7848 7731 7853 7855
+ 4832 5212
+ 3262 4961
= 7857 7858
spec 5023 3233 5024
spec 7859 2923 7860
subst 7847 7849 7732 7856 7861
refl 7843
law 7863
subst 7846 7842 7732 7862 7864
+ 4832 3374
+ 2206 4961
= 7866 7867
spec 5023 64 5024
spec 7868 7835 7869
subst 7841 7843 7733 7865 7870
+ 2923 5600
+ 4820 7872
+ 4832 7724
= 7874 4961
= 7724 1
+ 64 3233
+ 2923 7877
+ 2206 3262
+ 2928 7879
= 7880 1
+ 2923 3233
+ 64 7882
+ 2928 3262
+ 2206 7884
= 7885 3374
spec 2931 3233 2932
refl 7883
law 7888
subst 7886 7882 7835 7887 7889
spec 7102 3233 7103
subst 7881 7883 7836 7890 7891
= 7724 2929
= 7723 1
* 6277 1
* 6276 5
= 7896 1
+ 59 301
+ 69 3353
= 7899 1
+ 64 301
+ 2206 3353
= 7902 3374
refl 7901
law 7904
subst 7903 301 3233 3356 7905
= 7899 5339
refl 7898
law 7908
subst 7907 59 64 2211 7909
subst 7900 7901 7877 7906 7910
spec 7811 1 7817
subst 7897 7898 7877 7911 7912
= 7723 64
refl 5600
law 7915
subst 7914 255 6277 6339 7916
subst 7894 7895 7877 7913 7917
refl 7872
law 7919
subst 7893 5600 7877 7918 7920
subst 7876 7878 7836 7892 7921
refl 7873
law 7923
subst 7875 7872 7836 7922 7924
+ 1 7724
= 7725 7926
+ 2856 7872
refl 7928
law 7929
subst 7927 2856 4820 5055 7930
subst 7730 7873 7837 7925 7931
subst 7730 7837 7733 7871 7932
subst 7730 7733 7734 7834 7933
subst 7727 113 17 7729 7934
subst 7714 255 127 7722 7935
mp 7710 7711 7936
intro 7937
mp 7707 910 7938
intro 7939
gen 7940
mp 116 910 7941
intro 7942
dne 7943
mp 7703 910 7944
intro 7945
gen 7946
mp 131 910 7947
intro 7948
dne 7949
intro 7950
intro 7951
gen 7952
gen 7953
gen 7954
gen 7955
mp 158 7699 7956
intro 7957
+ 914 1
= 7959 133
imp 7960 89
all 7961
imp 7962 89
+ 6771 1
= 7964 914
imp 7965 89
all 7966
imp 7967 89
+ 914 8
= 7969 133
spec 7966 8 910
+ 6771 18
= 7972 269
+ 254 1
= 7972 7974
= 7972 1
+ 5 6684
+ 1 7977
+ 255 113
+ 254 237
= 1 7980
= 7980 1
+ 6277 269
+ 6276 6447
= 7984 1
+ 5 6758
spec 32 6684 7645
+ 5 6764
+ 17 6766
= 7989 25
refl 7988
law 7991
subst 7990 6764 6758 6780 7992
+ 6276 1
= 7994 6379
spec 6658 231 6659
spec 7995 269 7996
subst 7985 7988 7986 7993 7997
subst 7985 7986 7978 7987 7998
+ 6277 113
+ 6276 237
= 8001 7994
refl 8000
law 8003
subst 8002 113 269 6244 8004
= 7980 6431
refl 7979
law 8007
subst 8006 255 6277 6339 8008
subst 7982 8000 7983 8005 8009
subst 7982 7983 7978 7999 8010
subst 7981 7979 7978 8011 8008
+ 6684 13
+ 127 249
+ 8014 268
= 8015 1
+ 1 6277
+ 112 8017
+ 127 6355
= 8019 1
+ 112 6277
+ 1 8021
+ 127 6276
+ 5 8023
= 8024 8
spec 6703 231 6704
refl 8022
law 8027
subst 8025 8021 7977 8026 8028
spec 6289 6277 6541
subst 8020 8022 7978 8029 8030
+ 231 13
+ 112 8032
+ 127 6384
= 8034 128
= 6384 1
= 6390 8
refl 6578
law 8038
subst 8037 255 6277 6339 8039
spec 6466 5 6778
subst 8036 6578 8017 8040 8041
refl 8033
law 8043
subst 8035 8032 8017 8042 8044
+ 8014 1
+ 127 4085
= 8046 8047
spec 6565 231 6566
spec 8048 13 8049
subst 8016 8033 8018 8045 8050
subst 8016 8018 7978 8031 8051
+ 6684 8
+ 8014 18
= 8054 8046
refl 8053
law 8056
subst 8055 8 13 3505 8057
+ 1 18
= 7972 8059
refl 7969
law 8061
subst 8060 914 6684 6774 8062
subst 7976 8053 8013 8058 8063
subst 7976 8013 7978 8052 8064
subst 7976 7978 7979 8012 8065
subst 7975 113 17 7729 8066
subst 7973 255 127 7722 8067
mp 7970 7971 8068
intro 8069
mp 7968 910 8070
intro 8071
gen 8072
mp 116 910 8073
intro 8074
dne 8075
mp 7963 910 8076
intro 8077
gen 8078
mp 131 910 8079
intro 8080
dne 8081
intro 8082
intro 8083
gen 8084
gen 8085
gen 8086
gen 8087
mp 145 7958 8088
intro 8089
= 236 112
imp 8091 89
all 8092
imp 8093 89
= 6287 17
spec 8092 8 910
+ 231 18
= 8097 1
= 8097 13
= 1 232
refl 237
law 8101
subst 8100 237 112 910 8102
subst 1503 112 237 8103 1505
+ 1 6447
+ 232 5
= 1 8106
= 8106 1
+ 5542 5
= 8109 1
+ 5 2454
spec 32 127 7645
+ 17 255
= 8113 25
refl 6288
law 8115
subst 8114 128 2454 6574 8116
spec 6655 1 6660
subst 8110 6288 8111 8117 8118
subst 8110 8111 8105 8112 8119
= 8106 13
refl 2597
law 8122
subst 8121 237 6447 6671 8123
subst 8108 7673 8105 8120 8124
subst 8107 2597 8105 8125 8123
+ 127 13
+ 231 268
= 8128 1
+ 5 232
= 8130 8
refl 6431
law 8132
subst 8131 237 6447 6671 8133
spec 6476 5 6477
subst 8129 6431 8105 8134 8135
= 8097 236
refl 6287
law 8138
subst 8137 8 13 3505 8139
subst 8098 8127 8105 8136 8140
subst 8098 8105 2597 8126 8141
subst 8099 237 112 8104 8142
subst 8098 113 17 7729 8143
mp 8095 8096 8144
intro 8145
mp 8094 910 8146
intro 8147
gen 8148
mp 116 910 8149
intro 8150
dne 8151
mp 2605 910 8152
intro 8153
gen 8154
mp 116 910 8155
intro 8156
dne 8157
intro 8158
intro 8159
gen 8160
gen 8161
gen 8162
mp 126 8090 8163
intro 8164
= 1534 1
spec 106 0 910
= 1532 1
subst 8168 5 1 910 1536
mp 8166 8167 8169
intro 8170
intro 8171
gen 8172
gen 8173
mp 111 8165 8174
intro 8175
= 2012 193
spec 100 51 910
= 1 6
subst 8179 193 379 2041 7428
subst 2017 379 193 8180 2014
mp 8177 8178 8181
intro 8182
gen 8183
mp 103 8176 8184
intro 8185
spec 95 1 910
mp 3 8187 2054
intro 8188
gen 8189
mp 98 8186 8190
intro 8191
= 2018 1
spec 90 0 910
mp 8193 8194 2023
intro 8195
gen 8196
mp 93 8192 8197
intro 8198
* 69 193
* 17 221
= 8200 8201
imp 84 8202
all 8203
* 59 0
* 5 6207
= 8205 8206
ind 84
* 69 0
= 8209 1
* 5 0
* 17 0
= 8212 70
= 1 8211
mul0 1
law 8215
refl 6207
law 8217
subst 8214 6207 0 8216 8218
refl 8211
law 8220
subst 8213 0 6207 8219 8221
= 1 8212
mul0 5
law 8224
subst 8223 8211 0 8225 8221
subst 638 8211 8206 8222 8226
mul0 59
law 8228
subst 8210 0 8206 8227 8229
mp 8207 8208 8230
* 332 6
= 8232 1
+ 82 69
* 332 5
+ 8235 332
= 8236 1
+ 83 69
* 112 69
+ 8239 332
= 8240 1
+ 59 5
* 17 8242
+ 69 17
* 112 8244
= 8245 297
= 1 6968
mulS 5 1
law 8248
refl 221
law 8250
subst 8247 221 8242 8249 8251
refl 8243
law 8253
subst 8246 8242 221 8252 8254
= 1 8245
+ 69 1
* 112 8257
+ 8239 297
= 8258 8259
spec 2431 59 2432
spec 8260 5 8261
subst 8256 8243 8238 8262 8254
subst 8241 8243 8201 8255 8263
+ 1 332
= 8236 8265
refl 8234
law 8267
subst 8266 82 83 910 8268
subst 8237 8238 8201 8264 8269
mulS 69 1
law 8271
subst 8233 8234 8201 8270 8272
intro 8273
gen 8274
mp 8204 8231 8275
gen 8276
gen 8277
mp 87 8199 8278
intro 8279
* 350 5
= 8281 1
* 5 350
= 8283 1
+ 1694 64
+ 2923 2206
= 8286 1
+ 70 64
+ 148 2206
+ 148 1
= 8289 8290
spec 66 1 910
spec 65 5 8292
refl 8288
law 8294
subst 8291 64 59 8293 8295
= 8286 7051
spec 65 17 8292
refl 8285
law 8299
subst 8297 1694 70 8298 8300
subst 8287 8288 77 8296 8301
* 5 113
+ 2923 59
= 8303 8304
spec 73 17 3487
spec 8305 5 8306
subst 8284 8285 77 8302 8307
* 350 1
* 1 350
= 8309 8310
spec 66 18 910
spec 8311 1 8312
subst 8282 3509 77 8308 8313
gen 8314
gen 8315
gen 8316
mp 81 8280 8317
intro 8318
* 17 7178
+ 69 220
= 8320 8321
imp 72 8322
all 8323
* 5 2018
+ 59 8211
= 8325 8326
ind 72
* 17 1534
= 8329 1
= 69 1
+ 59 0
+ 69 0
= 8333 8257
refl 8332
law 8335
subst 8334 0 8211 8226 8336
= 1 8333
add0 59
law 8339
subst 8338 8332 59 8340 8336
subst 8331 8332 8326 8337 8341
= 8329 70
refl 8325
law 8344
subst 8343 2018 1 2023 8345
subst 8330 59 8326 8342 8346
mp 8327 8328 8347
* 112 7195
= 8349 1
* 17 9
* 112 7193
= 8352 1
+ 68 17
* 112 18
+ 8355 112
= 8356 1
+ 71 17
+ 332 148
+ 8359 112
= 8360 1
+ 70 17
+ 69 8362
+ 148 112
+ 332 8364
+ 332 1
= 8365 8366
mulS 17 1
law 8368
subst 6890 220 8362 8369 2275
refl 8363
law 8371
subst 8367 8362 220 8370 8372
+ 8359 1
+ 332 8290
= 8374 8375
+ 1592 5
+ 8377 1
+ 1592 8
= 8378 8379
all 8380
spec 23 69 910
spec 8381 70 8382
spec 8376 17 8383
subst 8361 8363 8321 8373 8384
= 8356 269
refl 8354
law 8387
subst 8386 68 71 910 8388
subst 8357 8358 8321 8385 8389
mulS 17 8
law 8391
subst 8353 8354 8321 8390 8392
= 8349 297
refl 8320
law 8395
subst 8394 7178 9 7198 8396
subst 8350 8351 8321 8393 8397
intro 8398
gen 8399
mp 8324 8348 8400
gen 8401
gen 8402
mp 75 8319 8403
intro 8404
* 193 5
= 221 8406
imp 65 8407
all 8408
= 6207 48
ind 65
= 8211 1
* 0 5
= 1 8413
spec 49 1 910
refl 48
law 8416
subst 8414 48 0 8415 8417
subst 8412 0 48 8418 8216
mp 8410 8411 8419
= 6968 1
= 8244 1
+ 64 5
* 6 17
= 1 8424
spec 62 1 910
spec 61 5 8426
refl 8406
law 8428
subst 8425 8406 8423 8427 8429
= 8244 42
refl 8242
law 8432
subst 8431 59 64 910 8433
subst 8422 8423 8406 8430 8434
subst 8421 8242 8406 8435 8249
intro 8436
gen 8437
mp 8409 8420 8438
gen 8439
mp 67 8405 8440
intro 8441
* 6 193
+ 221 193
= 8443 8444
imp 61 8445
all 8446
* 193 0
+ 6207 0
= 8448 8449
ind 61
* 6 0
= 8452 1
+ 8211 0
= 1 8454
add0 6207
law 8456
refl 8449
law 8458
subst 8455 8449 6207 8457 8459
subst 638 6207 8449 8460 8219
mul0 193
law 8462
subst 8453 0 8449 8461 8463
mp 8450 8451 8464
* 168 6
= 8466 1
+ 58 6
* 168 5
+ 8469 168
= 8470 1
+ 60 6
+ 69 5
+ 8473 168
= 8474 1
+ 60 5
s 8476
+ 8473 17
s 8478
= 8479 1
+ 8242 1
s 8481
+ 8244 5
s 8483
= 8484 1
+ 8242 193
+ 8244 6
= 8487 7452
refl 8486
law 8489
subst 8488 8242 221 8252 8490
= 1 8487
addS 8242 1
law 8493
subst 8492 8486 8482 8494 8490
subst 8485 8486 8444 8491 8495
= 8479 193
+ 8473 1
+ 8257 5
= 8498 8499
+ 332 5
+ 8501 1
+ 8366 5
= 8502 8503
all 8504
spec 29 59 910
spec 8505 1 8506
spec 8500 5 8507
refl 8477
law 8509
subst 8497 8476 8481 8508 8510
subst 8480 8482 8444 8496 8511
addS 60 5
law 8513
subst 8475 8477 8444 8512 8514
= 8470 7456
refl 8468
law 8517
subst 8516 58 60 910 8518
subst 8471 8472 8444 8515 8519
mulS 6 1
law 8521
subst 8467 8468 8444 8520 8522
intro 8523
gen 8524
mp 8447 8465 8525
gen 8526
mp 63 8442 8527
intro 8528
* 51 193
= 8530 193
imp 56 8531
all 8532
* 51 0
= 8534 0
ind 56
mul0 51
law 8537
mp 8535 8536 8538
* 51 6
= 8540 1
+ 55 51
+ 450 51
= 8543 1
+ 55 0
s 8545
+ 450 0
s 8547
= 8548 1
subst 2033 55 1 910 2036
= 8548 193
add0 55
law 8552
refl 8546
law 8554
subst 8551 8545 55 8553 8555
subst 8549 2008 193 8550 8556
addS 55 0
law 8558
subst 8544 8546 193 8557 8559
mulS 51 1
law 8561
subst 8541 8542 193 8560 8562
intro 8563
gen 8564
mp 8533 8539 8565
mp 57 8529 8566
intro 8567
= 7049 1
+ 6207 1
+ 8211 5
= 8571 1
= 8571 13
refl 8570
law 8574
subst 8573 6207 0 8216 8575
subst 8572 2 1 2054 8576
mulS 1 0
law 8578
subst 8569 8570 1 8577 8579
gen 8580
mp 54 8568 8581
intro 8582
= 2246 0
imp 49 8584
all 8585
= 2305 0
ind 49
mp 8587 8588 2320
= 2265 1
+ 48 0
+ 8413 0
= 8592 1
add0 48
law 8594
subst 8593 48 0 910 8595
mulS 0 1
law 8597
subst 8590 8591 0 8596 8598
intro 8599
gen 8600
mp 8586 8589 8601
mp 50 8583 8602
intro 8603
= 113 25
imp 8605 6897
= 128 8
imp 8607 2254
all 8608
spec 40 17 910
spec 8609 5 8610
spec 8606 1 8611
= 135 1
= 7531 1
spec 14 5 2013
subst 8614 13 8 8615 910
subst 8613 42 8 8616 7571
mp 36 8612 8617
intro 8618
gen 8619
gen 8620
gen 8621
mp 47 8604 8622
intro 8623
+ 17 193
= 8625 7178
imp 8626 37
imp 38 8627
all 8628
= 1534 2018
imp 8630 104
ind 38
subst 8168 2018 1 2023 910
subst 1530 1534 1 8633 1539
intro 8634
mp 8631 8632 8635
= 7526 9
inj 25 8
law 8638
+ 112 6
= 8640 1
subst 8641 7178 9 7198 910
= 1 8640
addS 17 1
law 8644
refl 8625
law 8646
subst 8643 8625 7526 8645 8647
subst 7529 8625 9 8642 8648
mp 8637 8639 8649
mp 36 910 8650
intro 8651
intro 8652
gen 8653
mp 8629 8636 8654
gen 8655
gen 8656
mp 41 8624 8657
intro 8658
+ 112 18
= 8660 1
+ 350 5
= 8662 1
+ 268 1
+ 2367 1
= 8665 6285
spec 6658 17 6659
spec 8666 1 8667
= 8662 13
refl 19
law 8670
subst 8669 18 268 6249 8671
subst 8663 8664 31 8668 8672
= 1 8662
+ 350 1
= 8675 6284
spec 6330 5 6331
spec 8676 1 8677
subst 8674 19 20 8678 8671
subst 8661 19 31 8673 8679
gen 8680
gen 8681
gen 8682
mp 35 8659 8683
intro 8684
+ 17 13
+ 135 17
= 1 8687
spec 6330 1 6331
spec 6657 5 8689
refl 26
law 8691
subst 8688 26 8686 8690 8692
= 8660 113
refl 20
law 8695
subst 8694 8 13 3505 8696
subst 8661 8686 26 8693 8697
subst 8663 20 26 8698 8678
gen 8699
gen 8700
gen 8701
mp 30 8685 8702
intro 8703
+ 18 193
+ 17 7178
= 8705 8706
imp 21 8707
all 8708
+ 8 0
+ 5 2018
= 8710 8711
ind 21
+ 18 0
= 8714 1
= 18 25
= 1 1534
refl 2018
law 8718
subst 8717 2018 1 2023 8719
subst 8716 1 2018 8720 2303
add0 8
law 8722
subst 8715 8 8711 8721 8723
mp 8712 8713 8724
+ 350 6
= 8726 1
s 19
s 8662
= 8729 1
s 20
s 8660
= 8732 1
+ 17 9
+ 112 7193
= 8735 113
refl 8734
law 8737
subst 8736 9 7178 7201 8738
= 1 8735
addS 17 8
law 8741
subst 8740 8734 8731 8742 8738
subst 8733 8734 8706 8739 8743
= 8729 193
refl 8728
law 8746
subst 8745 19 20 910 8747
subst 8730 8731 8706 8744 8748
addS 18 1
law 8750
subst 8727 8728 8706 8749 8751
intro 8752
gen 8753
mp 8709 8725 8754
gen 8755
gen 8756
mp 24 8704 8757
intro 8758
+ 193 5
= 7178 8760
imp 14 8761
all 8762
= 2018 2
ind 14
= 1 3976
refl 2
law 8767
subst 8766 2 1 2054 8768
subst 8166 1 2 8769 2023
mp 8764 8765 8770
s 13
+ 6 17
= 1 8773
spec 11 1 910
spec 10 5 8775
refl 8760
law 8777
subst 8774 8760 8772 8776 8778
= 7193 193
refl 9
law 8781
subst 8780 8 13 910 8782
subst 7194 8772 8760 8779 8783
subst 7464 9 8760 8784 7198
intro 8785
gen 8786
mp 8763 8771 8787
gen 8788
mp 16 8759 8789
intro 8790
+ 6 193
s 7178
= 8792 8793
imp 10 8794
all 8795
+ 193 0
= 8797 2019
ind 10
+ 6 0
= 8800 1
subst 7406 1 2018 8720 7428
add0 193
law 8803
subst 8801 193 2019 8802 8804
mp 8798 8799 8805
+ 168 6
= 8807 1
s 7
s 7465
= 8810 1
s 9
s 7193
= 8813 193
refl 8812
law 8815
subst 8814 9 7178 7201 8816
= 8810 193
refl 8809
law 8819
subst 8818 7 9 910 8820
subst 8811 8812 8793 8817 8821
addS 6 1
law 8823
subst 8808 8809 8793 8822 8824
intro 8825
gen 8826
mp 8796 8806 8827
gen 8828
mp 12 8791 8829
intro 8830
+ 0 193
= 8832 193
imp 3 8833
all 8834
= 655 0
ind 3
add0 0
law 8838
mp 8836 8837 8839
+ 0 6
= 8841 1
s 2
s 3976
= 8844 193
refl 8843
law 8846
subst 8845 2 1 910 8847
addS 0 1
law 8849
subst 8842 8843 193 8848 8850
intro 8851
gen 8852
mp 8835 8840 8853
mp 4 8831 8854"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → (((∀ n14 : Nat, ((((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10) → False)) → False) → ((∀ n14 : Nat, ((((n2 + n3) + n14) = (n10 + n11)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((n9 + n10) = n8) → False)) → False) → (((n8 + n9) = 0) → ((∀ n10 : Nat, (((((∀ n11 : Nat, (((n10 + n11) = (n6 + n7)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n13) + n16) = n10) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) → ((((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) → (((((n20 * n21) = 0) → ((((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) → (((((n22 * n23) = 0) → ((((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n10) = n2)) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n4)) ∧ (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n10 * n10) + (n11 * n11)) + ((n1 * ((n12 * n12) + (n13 * n13))) + (n0 * ((n13 * n12) + (n12 * n13))))) + 0) = ((((n11 * n10) + (n10 * n11)) + ((n0 * ((n12 * n12) + (n13 * n13))) + (n1 * ((n13 * n12) + (n12 * n13))))) + (Nat.succ 0))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ 0) + n11)) + n14) = n10)) → (∃ n14 : Nat, (((n2 + n3) + n14) = (n10 + n11))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((((n6 * n6) + (n7 * n7)) + ((n1 * ((n8 * n8) + (n9 * n9))) + (n0 * ((n9 * n8) + (n8 * n9))))) + 0) = ((((n7 * n6) + (n6 * n7)) + ((n0 * ((n8 * n8) + (n9 * n9))) + (n1 * ((n9 * n8) + (n8 * n9))))) + (Nat.succ 0))) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → ((∃ n10 : Nat, ((n9 + n10) = n8)) → (((n8 + n9) = 0) → (∃ n10 : Nat, ((∃ n11 : Nat, ((n10 + n11) = (n6 + n7))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n13 : Nat, (((Nat.succ ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6))) + n13) = (Nat.succ ((Nat.succ n10) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n10) * n12))) + ((((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8)) * ((((n6 + n7) * (n6 + n7)) + n6) + (((n8 + n9) * (n8 + n9)) + n8))) + (((n6 + n7) * (n6 + n7)) + n6)))))) ∧ (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n13) + n16) = n10)) → (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + n15)))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((n14 = ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) ∧ ((n15 = ((((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22)) * ((((n20 + n21) * (n20 + n21)) + n20) + (((n22 + n23) * (n22 + n23)) + n22))) + (((n20 + n21) * (n20 + n21)) + n20))) ∧ (((n20 * n21) = 0) ∧ ((((((n16 * n2) + (n17 * n3)) + ((n0 * ((n18 * n4) + (n19 * n5))) + (n1 * ((n19 * n4) + (n18 * n5))))) + n21) = ((((n17 * n2) + (n16 * n3)) + ((n1 * ((n18 * n4) + (n19 * n5))) + (n0 * ((n19 * n4) + (n18 * n5))))) + n20)) ∧ (((n22 * n23) = 0) ∧ (((((n16 * n4) + (n17 * n5)) + ((n18 * n2) + (n19 * n3))) + n23) = ((((n17 * n4) + (n16 * n5)) + ((n19 * n2) + (n18 * n3))) + n22)))))))))))))))))))))))))))))))))))))))))))))))) :=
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
