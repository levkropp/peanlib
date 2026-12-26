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
= 1 3
s 3
+ 6 3
* 7 7
+ 8 6
+ 3 3
* 10 10
+ 11 3
+ 9 12
* 13 13
+ 14 9
s 15
v n0
+ 16 17
v n1
* 6 19
s 20
= 18 21
bot
imp 22 23
all 24
imp 25 23
v n2
* 17 21
+ 28 15
= 27 29
imp 30 23
all 31
imp 32 23
imp 33 23
imp 26 34
imp 35 23
v n10
+ 37 0
* 38 38
+ 39 37
v n7
+ 1 41
* 42 42
+ 43 1
+ 40 44
* 45 45
+ 46 40
s 47
+ 48 17
v n12
s 50
* 51 19
s 52
= 49 53
imp 54 23
all 55
imp 56 23
* 17 53
+ 58 47
= 27 59
imp 60 23
all 61
imp 62 23
imp 63 23
imp 57 64
imp 65 23
v n3
s 67
+ 68 17
v n15
= 69 70
imp 71 23
all 72
imp 73 23
s 27
+ 75 17
v n4
* 68 77
s 78
= 76 79
imp 80 23
all 81
imp 82 23
v n5
* 17 79
+ 85 27
= 84 86
imp 87 23
all 88
imp 89 23
imp 90 23
imp 83 91
imp 92 23
s 19
+ 94 17
s 68
* 96 77
s 97
= 95 98
imp 99 23
all 100
imp 101 23
* 17 98
+ 103 19
= 84 104
imp 105 23
all 106
imp 107 23
imp 108 23
imp 102 109
imp 110 23
v n6
+ 41 112
* 113 113
+ 114 41
+ 84 77
* 116 116
+ 117 84
+ 115 118
* 119 119
+ 120 115
= 0 121
+ 67 27
* 123 123
+ 124 67
+ 19 17
* 126 126
+ 127 19
+ 125 128
* 129 129
+ 130 125
= 1 131
* 67 27
= 133 3
v n26
* 41 135
v n25
* 112 137
+ 136 138
v n28
v n24
* 84 141
v n23
* 77 143
+ 142 144
* 140 145
v n27
* 77 141
* 84 143
+ 148 149
* 147 150
+ 146 151
+ 139 152
+ 153 27
* 112 135
* 41 137
+ 155 156
* 147 145
* 140 150
+ 158 159
+ 157 160
+ 161 67
= 154 162
* 19 17
= 164 3
* 41 141
* 112 143
+ 166 167
* 84 135
* 77 137
+ 169 170
+ 168 171
+ 172 17
* 112 141
* 41 143
+ 174 175
* 77 135
* 84 137
+ 177 178
+ 176 179
+ 180 19
= 173 181
imp 182 23
imp 165 183
imp 184 23
imp 185 23
imp 163 186
imp 187 23
imp 188 23
imp 134 189
imp 190 23
imp 191 23
imp 132 192
imp 193 23
imp 194 23
imp 122 195
imp 196 23
imp 197 23
all 198
imp 199 23
imp 200 23
all 201
imp 202 23
imp 203 23
all 204
imp 205 23
imp 206 23
all 207
imp 208 23
imp 209 23
all 210
imp 211 23
imp 212 23
all 213
imp 214 23
imp 215 23
all 216
imp 217 23
imp 218 23
all 219
imp 220 23
imp 111 221
imp 93 222
imp 74 223
all 224
all 225
all 226
imp 227 23
imp 66 228
imp 229 23
imp 230 23
imp 36 231
imp 232 23
imp 233 23
all 234
imp 235 23
imp 236 23
all 237
imp 238 23
imp 5 239
= 0 3
+ 6 17
= 242 0
imp 243 23
all 244
imp 245 23
+ 112 84
* 247 247
+ 248 112
+ 77 67
* 250 250
+ 251 77
+ 249 252
* 253 253
+ 254 249
s 255
+ 256 17
s 70
* 258 19
s 259
= 257 260
imp 261 23
all 262
imp 263 23
* 17 260
+ 265 255
= 27 266
imp 267 23
all 268
imp 269 23
imp 270 23
imp 264 271
imp 272 23
v n18
= 69 274
imp 275 23
all 276
imp 277 23
v n30
* 41 279
v n29
* 112 281
+ 280 282
v n32
* 84 140
* 77 147
+ 285 286
* 284 287
v n31
* 77 140
* 84 147
+ 290 291
* 289 292
+ 288 293
+ 283 294
+ 295 27
* 112 279
* 41 281
+ 297 298
* 289 287
* 284 292
+ 300 301
+ 299 302
+ 303 67
= 296 304
* 41 140
* 112 147
+ 306 307
* 84 279
* 77 281
+ 309 310
+ 308 311
+ 312 17
* 112 140
* 41 147
+ 314 315
* 77 279
* 84 281
+ 317 318
+ 316 319
+ 320 19
= 313 321
imp 322 23
imp 165 323
imp 324 23
imp 325 23
imp 305 326
imp 327 23
imp 328 23
imp 134 329
imp 330 23
imp 331 23
imp 132 332
imp 333 23
imp 334 23
imp 122 335
imp 336 23
imp 337 23
all 338
imp 339 23
imp 340 23
all 341
imp 342 23
imp 343 23
all 344
imp 345 23
imp 346 23
all 347
imp 348 23
imp 349 23
all 350
imp 351 23
imp 352 23
all 353
imp 354 23
imp 355 23
all 356
imp 357 23
imp 358 23
all 359
imp 360 23
imp 111 361
imp 93 362
imp 278 363
all 364
all 365
all 366
imp 367 23
imp 273 368
imp 369 23
imp 370 23
imp 36 371
imp 372 23
imp 373 23
all 374
imp 375 23
imp 376 23
all 377
imp 378 23
v n11
= 380 67
= 37 27
= 0 17
= 1 19
imp 384 23
imp 383 385
imp 386 23
imp 387 23
imp 382 388
imp 389 23
imp 390 23
imp 381 391
imp 392 23
imp 379 393
all 394
all 395
all 396
all 397
imp 246 398
imp 241 399
imp 400 23
imp 240 401
imp 402 23
= 257 53
imp 404 23
all 405
imp 406 23
+ 58 255
= 27 408
imp 409 23
all 410
imp 411 23
imp 412 23
imp 407 413
imp 414 23
imp 415 228
imp 416 23
imp 417 23
imp 36 418
imp 419 23
imp 420 23
all 421
imp 422 23
imp 423 23
all 424
imp 425 23
imp 5 426
= 41 67
= 112 27
= 84 17
= 77 19
imp 431 23
imp 430 432
imp 433 23
imp 434 23
imp 429 435
imp 436 23
imp 437 23
imp 428 438
imp 439 23
imp 379 440
all 441
all 442
all 443
all 444
imp 246 445
imp 241 446
imp 447 23
imp 427 448
imp 449 23
= 84 19
= 77 17
imp 452 23
imp 451 453
imp 454 23
imp 455 23
imp 429 456
imp 457 23
imp 458 23
imp 428 459
imp 460 23
imp 450 461
imp 403 462
imp 4 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
all 471
all 472
all 473
all 474
all 475
all 476
all 477
all 478
all 479
v n17
v n16
* 481 482
= 483 3
v n14
* 70 485
= 486 3
v n13
* 488 50
= 489 3
* 70 70
* 485 485
+ 491 492
* 488 488
* 50 50
+ 494 495
* 482 496
* 50 488
+ 498 489
* 481 499
+ 497 500
+ 493 501
+ 502 3
* 485 70
+ 504 486
* 481 496
* 482 499
+ 506 507
+ 505 508
+ 509 6
= 503 510
+ 6 70
s 512
+ 513 17
= 514 482
imp 515 23
all 516
imp 517 23
s 488
+ 519 17
= 520 485
imp 521 23
all 522
imp 523 23
* 67 67
* 27 27
+ 525 526
v n20
* 19 19
* 17 17
+ 529 530
* 528 531
v n21
* 17 19
+ 534 164
* 533 535
+ 532 536
+ 527 537
+ 538 3
* 27 67
+ 540 133
* 533 531
* 528 535
+ 542 543
+ 541 544
+ 545 6
= 539 546
+ 6 67
s 548
+ 549 17
= 550 77
imp 551 23
all 552
imp 553 23
v n19
+ 528 555
+ 556 17
= 557 250
imp 558 23
all 559
imp 560 23
imp 554 561
imp 547 562
imp 165 563
imp 134 564
all 565
all 566
all 567
all 568
imp 569 23
imp 524 570
imp 571 23
imp 572 23
imp 518 573
imp 574 23
* 380 37
= 576 3
= 37 3
s 485
* 579 19
s 580
= 49 581
imp 582 23
all 583
imp 584 23
* 17 581
+ 586 47
= 27 587
imp 588 23
all 589
imp 590 23
imp 591 23
imp 585 592
imp 593 23
= 69 481
imp 595 23
all 596
imp 597 23
* 279 171
* 281 179
+ 599 600
+ 308 601
+ 602 27
* 281 171
* 279 179
+ 604 605
+ 316 606
+ 607 67
= 603 608
+ 139 287
+ 610 17
+ 157 292
+ 612 19
= 611 613
imp 614 23
imp 165 615
imp 616 23
imp 617 23
imp 609 618
imp 619 23
imp 620 23
imp 134 621
imp 622 23
imp 623 23
imp 132 624
imp 625 23
imp 626 23
imp 122 627
imp 628 23
imp 629 23
all 630
imp 631 23
imp 632 23
all 633
imp 634 23
imp 635 23
all 636
imp 637 23
imp 638 23
all 639
imp 640 23
imp 641 23
all 642
imp 643 23
imp 644 23
all 645
imp 646 23
imp 647 23
all 648
imp 649 23
imp 650 23
all 651
imp 652 23
imp 111 653
imp 93 654
imp 598 655
all 656
all 657
all 658
imp 659 23
imp 594 660
imp 661 23
imp 662 23
imp 36 663
imp 664 23
imp 665 23
all 666
imp 667 23
imp 668 23
all 669
imp 670 23
imp 578 671
= 380 3
= 242 380
imp 674 23
all 675
imp 676 23
s 481
* 678 19
s 679
= 257 680
imp 681 23
all 682
imp 683 23
* 17 680
+ 685 255
= 27 686
imp 687 23
all 688
imp 689 23
imp 690 23
imp 684 691
imp 692 23
= 69 528
imp 694 23
all 695
imp 696 23
* 41 284
* 112 289
+ 698 699
v n34
* 701 311
v n33
* 703 319
+ 702 704
+ 700 705
+ 706 27
* 112 284
* 41 289
+ 708 709
* 703 311
* 701 319
+ 711 712
+ 710 713
+ 714 67
= 707 715
* 84 284
* 77 289
+ 717 718
+ 283 719
+ 720 17
* 77 284
* 84 289
+ 722 723
+ 299 724
+ 725 19
= 721 726
imp 727 23
imp 165 728
imp 729 23
imp 730 23
imp 716 731
imp 732 23
imp 733 23
imp 134 734
imp 735 23
imp 736 23
imp 132 737
imp 738 23
imp 739 23
imp 122 740
imp 741 23
imp 742 23
all 743
imp 744 23
imp 745 23
all 746
imp 747 23
imp 748 23
all 749
imp 750 23
imp 751 23
all 752
imp 753 23
imp 754 23
all 755
imp 756 23
imp 757 23
all 758
imp 759 23
imp 760 23
all 761
imp 762 23
imp 763 23
all 764
imp 765 23
imp 111 766
imp 93 767
imp 697 768
all 769
all 770
all 771
imp 772 23
imp 693 773
imp 774 23
imp 775 23
imp 36 776
imp 777 23
imp 778 23
all 779
imp 780 23
imp 781 23
all 782
imp 783 23
imp 784 393
all 785
all 786
all 787
all 788
imp 677 789
imp 673 790
imp 791 23
imp 672 792
imp 793 23
imp 74 655
all 795
all 796
all 797
imp 798 23
imp 415 799
imp 800 23
imp 801 23
imp 36 802
imp 803 23
imp 804 23
all 805
imp 806 23
imp 807 23
all 808
imp 809 23
imp 5 810
imp 278 768
all 812
all 813
all 814
imp 815 23
imp 273 816
imp 817 23
imp 818 23
imp 36 819
imp 820 23
imp 821 23
all 822
imp 823 23
imp 824 23
all 825
imp 826 23
imp 827 440
all 828
all 829
all 830
all 831
imp 246 832
imp 241 833
imp 834 23
imp 811 835
imp 836 23
+ 380 1
= 838 38
+ 112 19
s 840
+ 841 17
+ 84 27
= 842 843
imp 844 23
all 845
imp 846 23
imp 847 23
imp 839 848
imp 837 849
imp 794 850
imp 4 851
imp 577 852
imp 575 853
imp 511 854
imp 490 855
imp 487 856
imp 484 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
all 872
all 873
all 874
all 875
imp 480 876"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
s 20
+ 116 0
= 117 9
imp 118 83
all 119
imp 120 83
imp 97 121
all 122
all 123
= 10 8
imp 125 83
all 126
imp 127 83
imp 128 83
all 129
= 0 1
imp 131 83
s 0
= 8 133
imp 134 83
all 135
imp 136 83
imp 132 137
all 138
imp 97 83
= 11 20
imp 141 83
all 142
imp 143 83
imp 140 144
all 145
all 146
= 11 1
imp 148 131
all 149
all 150
* 20 133
* 8 133
= 152 153
imp 154 40
imp 106 155
all 156
all 157
all 158
all 155
all 160
all 161
= 102 21
+ 8 20
+ 0 101
= 164 165
imp 163 166
all 167
all 168
all 169
all 170
v n5
+ 172 20
v n4
+ 174 101
= 173 175
+ 172 0
+ 174 8
= 177 178
imp 163 179
imp 176 180
all 181
all 182
all 183
all 184
all 185
all 186
= 59 1
= 8 1
imp 132 189
imp 188 190
all 191
all 192
* 101 20
= 194 1
= 101 8
= 20 0
imp 197 83
imp 196 198
imp 199 83
imp 163 200
imp 188 201
imp 195 202
all 203
all 204
all 205
all 206
imp 179 200
imp 176 208
imp 188 209
imp 195 210
all 211
all 212
all 213
all 214
all 215
all 216
v n9
v n8
* 218 219
= 220 1
= 219 1
+ 54 1
* 223 223
+ 224 54
+ 1 1
* 226 226
+ 227 1
+ 225 228
* 229 229
+ 230 225
s 231
+ 232 0
* 54 8
s 234
= 233 235
imp 236 83
all 237
imp 238 83
* 0 235
+ 240 231
= 20 241
imp 242 83
all 243
imp 244 83
imp 245 83
imp 239 246
imp 247 83
v n10
+ 249 218
* 250 250
+ 251 249
v n7
+ 219 253
* 254 254
+ 255 219
+ 252 256
* 257 257
+ 258 252
s 259
+ 260 0
v n12
s 262
* 263 8
s 264
= 261 265
imp 266 83
all 267
imp 268 83
* 0 265
+ 270 259
= 20 271
imp 272 83
all 273
imp 274 83
imp 275 83
imp 269 276
imp 277 83
s 101
+ 279 0
v n15
= 280 281
imp 282 83
all 283
imp 284 83
* 279 174
s 286
= 117 287
imp 288 83
all 289
imp 290 83
* 0 287
+ 292 20
= 172 293
imp 294 83
all 295
imp 296 83
imp 297 83
imp 291 298
imp 299 83
s 279
* 301 174
s 302
= 10 303
imp 304 83
all 305
imp 306 83
* 0 303
+ 308 8
= 172 309
imp 310 83
all 311
imp 312 83
imp 313 83
imp 307 314
imp 315 83
v n6
+ 253 317
* 318 318
+ 319 253
+ 172 174
* 321 321
+ 322 172
+ 320 323
* 324 324
+ 325 320
= 218 326
+ 101 20
* 328 328
+ 329 101
* 11 11
+ 331 8
+ 330 332
* 333 333
+ 334 330
= 219 335
v n26
* 253 337
v n25
* 317 339
+ 338 340
v n28
v n24
* 172 343
v n23
* 174 345
+ 344 346
* 342 347
v n27
* 174 343
* 172 345
+ 350 351
* 349 352
+ 348 353
+ 341 354
+ 355 20
* 317 337
* 253 339
+ 357 358
* 349 347
* 342 352
+ 360 361
+ 359 362
+ 363 101
= 356 364
* 253 343
* 317 345
+ 366 367
* 172 337
* 174 339
+ 369 370
+ 368 371
+ 372 0
* 317 343
* 253 345
+ 374 375
* 174 337
* 172 339
+ 377 378
+ 376 379
+ 380 8
= 373 381
imp 382 83
imp 188 383
imp 384 83
imp 385 83
imp 365 386
imp 387 83
imp 388 83
imp 195 389
imp 390 83
imp 391 83
imp 336 392
imp 393 83
imp 394 83
imp 327 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 400 83
all 401
imp 402 83
imp 403 83
all 404
imp 405 83
imp 406 83
all 407
imp 408 83
imp 409 83
all 410
imp 411 83
imp 412 83
all 413
imp 414 83
imp 415 83
all 416
imp 417 83
imp 418 83
all 419
imp 420 83
imp 316 421
imp 300 422
imp 285 423
all 424
all 425
all 426
imp 427 83
imp 278 428
imp 429 83
imp 430 83
imp 248 431
imp 432 83
imp 433 83
all 434
imp 435 83
imp 436 83
all 437
imp 438 83
imp 222 439
= 218 1
+ 54 0
= 442 218
imp 443 83
all 444
imp 445 83
+ 317 172
* 447 447
+ 448 317
* 175 175
+ 450 174
+ 449 451
* 452 452
+ 453 449
s 454
+ 455 0
s 281
* 457 8
s 458
= 456 459
imp 460 83
all 461
imp 462 83
* 0 459
+ 464 454
= 20 465
imp 466 83
all 467
imp 468 83
imp 469 83
imp 463 470
imp 471 83
v n18
= 280 473
imp 474 83
all 475
imp 476 83
v n30
* 253 478
v n29
* 317 480
+ 479 481
v n32
* 172 342
* 174 349
+ 484 485
* 483 486
v n31
* 174 342
* 172 349
+ 489 490
* 488 491
+ 487 492
+ 482 493
+ 494 20
* 317 478
* 253 480
+ 496 497
* 488 486
* 483 491
+ 499 500
+ 498 501
+ 502 101
= 495 503
* 253 342
* 317 349
+ 505 506
* 172 478
* 174 480
+ 508 509
+ 507 510
+ 511 0
* 317 342
* 253 349
+ 513 514
* 174 478
* 172 480
+ 516 517
+ 515 518
+ 519 8
= 512 520
imp 521 83
imp 188 522
imp 523 83
imp 524 83
imp 504 525
imp 526 83
imp 527 83
imp 195 528
imp 529 83
imp 530 83
imp 336 531
imp 532 83
imp 533 83
imp 327 534
imp 535 83
imp 536 83
all 537
imp 538 83
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 545 83
all 546
imp 547 83
imp 548 83
all 549
imp 550 83
imp 551 83
all 552
imp 553 83
imp 554 83
all 555
imp 556 83
imp 557 83
all 558
imp 559 83
imp 316 560
imp 300 561
imp 477 562
all 563
all 564
all 565
imp 566 83
imp 472 567
imp 568 83
imp 569 83
imp 248 570
imp 571 83
imp 572 83
all 573
imp 574 83
imp 575 83
all 576
imp 577 83
v n11
= 579 101
= 249 20
= 218 0
= 219 8
imp 583 83
imp 582 584
imp 585 83
imp 586 83
imp 581 587
imp 588 83
imp 589 83
imp 580 590
imp 591 83
imp 578 592
all 593
all 594
all 595
all 596
imp 446 597
imp 441 598
imp 599 83
imp 440 600
imp 601 83
= 456 265
imp 603 83
all 604
imp 605 83
+ 270 454
= 20 607
imp 608 83
all 609
imp 610 83
imp 611 83
imp 606 612
imp 613 83
imp 614 428
imp 615 83
imp 616 83
imp 248 617
imp 618 83
imp 619 83
all 620
imp 621 83
imp 622 83
all 623
imp 624 83
imp 222 625
= 253 101
= 317 20
= 172 0
= 174 8
imp 630 83
imp 629 631
imp 632 83
imp 633 83
imp 628 634
imp 635 83
imp 636 83
imp 627 637
imp 638 83
imp 578 639
all 640
all 641
all 642
all 643
imp 446 644
imp 441 645
imp 646 83
imp 626 647
imp 648 83
= 172 8
= 174 0
imp 651 83
imp 650 652
imp 653 83
imp 654 83
imp 628 655
imp 656 83
imp 657 83
imp 627 658
imp 659 83
imp 649 660
imp 602 661
imp 221 662
all 663
all 664
all 665
all 666
all 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
all 678
imp 679 679
= 579 218
= 249 219
imp 682 83
imp 681 683
imp 684 83
= 249 1
v n14
s 687
* 688 8
s 689
= 456 690
imp 691 83
all 692
imp 693 83
* 0 690
+ 695 454
= 20 696
imp 697 83
all 698
imp 699 83
imp 700 83
imp 694 701
imp 702 83
v n17
= 280 704
imp 705 83
all 706
imp 707 83
* 478 371
* 480 379
+ 709 710
+ 507 711
+ 712 20
* 480 371
* 478 379
+ 714 715
+ 515 716
+ 717 101
= 713 718
+ 341 486
+ 720 0
+ 359 491
+ 722 8
= 721 723
imp 724 83
imp 188 725
imp 726 83
imp 727 83
imp 719 728
imp 729 83
imp 730 83
imp 195 731
imp 732 83
imp 733 83
imp 336 734
imp 735 83
imp 736 83
imp 327 737
imp 738 83
imp 739 83
all 740
imp 741 83
imp 742 83
all 743
imp 744 83
imp 745 83
all 746
imp 747 83
imp 748 83
all 749
imp 750 83
imp 751 83
all 752
imp 753 83
imp 754 83
all 755
imp 756 83
imp 757 83
all 758
imp 759 83
imp 760 83
all 761
imp 762 83
imp 316 763
imp 300 764
imp 708 765
all 766
all 767
all 768
imp 769 83
imp 703 770
imp 771 83
imp 772 83
imp 248 773
imp 774 83
imp 775 83
all 776
imp 777 83
imp 778 83
all 779
imp 780 83
imp 686 781
= 579 1
= 442 579
imp 784 83
all 785
imp 786 83
s 704
* 788 8
s 789
= 456 790
imp 791 83
all 792
imp 793 83
* 0 790
+ 795 454
= 20 796
imp 797 83
all 798
imp 799 83
imp 800 83
imp 794 801
imp 802 83
v n20
= 280 804
imp 805 83
all 806
imp 807 83
* 253 483
* 317 488
+ 809 810
v n34
* 812 510
v n33
* 814 518
+ 813 815
+ 811 816
+ 817 20
* 317 483
* 253 488
+ 819 820
* 814 510
* 812 518
+ 822 823
+ 821 824
+ 825 101
= 818 826
* 172 483
* 174 488
+ 828 829
+ 482 830
+ 831 0
* 174 483
* 172 488
+ 833 834
+ 498 835
+ 836 8
= 832 837
imp 838 83
imp 188 839
imp 840 83
imp 841 83
imp 827 842
imp 843 83
imp 844 83
imp 195 845
imp 846 83
imp 847 83
imp 336 848
imp 849 83
imp 850 83
imp 327 851
imp 852 83
imp 853 83
all 854
imp 855 83
imp 856 83
all 857
imp 858 83
imp 859 83
all 860
imp 861 83
imp 862 83
all 863
imp 864 83
imp 865 83
all 866
imp 867 83
imp 868 83
all 869
imp 870 83
imp 871 83
all 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 316 877
imp 300 878
imp 808 879
all 880
all 881
all 882
imp 883 83
imp 803 884
imp 885 83
imp 886 83
imp 248 887
imp 888 83
imp 889 83
all 890
imp 891 83
imp 892 83
all 893
imp 894 83
imp 895 639
all 896
all 897
all 898
all 899
imp 787 900
imp 783 901
imp 902 83
imp 782 903
imp 904 83
+ 317 8
s 906
+ 907 0
= 908 906
imp 909 83
all 910
imp 911 83
hyp
spec 129 177 913
+ 906 0
= 915 906
imp 916 83
all 917
imp 918 83
+ 253 20
s 920
+ 921 0
= 922 920
imp 923 83
all 924
imp 925 83
+ 920 0
= 927 8
imp 928 83
all 929
imp 930 83
= 922 8
imp 932 83
all 933
imp 934 83
imp 931 935
imp 926 936
+ 219 101
s 938
+ 939 0
= 940 20
imp 941 83
all 942
imp 943 83
= 940 8
imp 945 83
all 946
imp 947 83
imp 97 948
imp 944 949
all 950
s 177
spec 114 952 913
spec 951 177 953
spec 937 177 954
= 908 907
imp 956 83
all 957
imp 958 83
= 922 921
imp 960 83
all 961
imp 962 83
imp 935 935
imp 963 964
spec 951 952 953
spec 965 177 966
= 952 952
= 907 0
imp 969 935
spec 99 952 913
spec 970 952 971
refl 952
law 973
mp 968 972 974
mp 959 967 975
+ 173 0
= 977 906
imp 978 83
all 979
imp 980 83
= 908 173
imp 982 83
all 983
imp 984 83
+ 317 101
= 922 986
imp 987 83
all 988
imp 989 83
+ 986 0
= 991 8
imp 992 83
all 993
imp 994 83
imp 995 935
imp 990 996
spec 951 178 953
spec 997 177 998
mp 985 999 913
= 178 177
= 173 0
imp 1002 995
spec 99 178 913
spec 1003 177 1004
+ 317 0
= 173 1006
= 0 8
= 0 172
refl 174
law 1010
subst 1009 174 0 913 1011
refl 0
law 1013
subst 1008 0 174 1012 1014
= 177 447
= 0 20
= 0 317
refl 172
law 1019
subst 1018 172 8 913 1020
refl 8
law 1022
subst 1017 8 172 1021 1023
= 0 447
+ 174 172
+ 0 317
= 1006 1027
spec 18 172 913
spec 1028 174 1029
refl 321
law 1031
subst 1025 321 1026 1030 1032
subst 1016 172 8 1024 1033
subst 1007 174 0 1015 1034
mp 1001 1005 1035
mp 981 1000 1036
mp 912 976 1037
mp 912 955 1038
spec 86 177 913
mp 919 1039 1040
mp 912 914 1041
intro 1042
dne 1043
intro 1044
mp 651 913 913
intro 1046
intro 1047
mp 653 913 1048
intro 1049
dne 1050
mp 651 1045 1051
intro 1052
mp 650 913 913
intro 1054
intro 1055
mp 653 913 1056
intro 1057
dne 1058
mp 650 1053 1059
intro 1060
mp 654 913 913
intro 1062
intro 1063
mp 656 913 1064
intro 1065
dne 1066
mp 654 1061 1067
intro 1068
mp 628 913 913
intro 1070
intro 1071
mp 656 913 1072
intro 1073
dne 1074
mp 628 1069 1075
intro 1076
mp 657 913 913
intro 1078
intro 1079
mp 659 913 1080
intro 1081
dne 1082
mp 657 1077 1083
intro 1084
mp 627 913 913
intro 1086
intro 1087
mp 659 913 1088
intro 1089
dne 1090
mp 627 1085 1091
intro 1092
= 261 690
imp 1094 83
all 1095
imp 1096 83
+ 695 259
= 20 1098
imp 1099 83
all 1100
imp 1101 83
imp 1102 83
imp 1097 1103
imp 1104 83
imp 1105 770
imp 1106 83
imp 1107 83
imp 248 1108
imp 1109 83
imp 1110 83
all 1111
imp 1112 83
imp 1113 83
all 1114
imp 1115 83
imp 686 1116
imp 895 592
all 1118
all 1119
all 1120
all 1121
imp 787 1122
imp 783 1123
imp 1124 83
imp 1117 1125
imp 1126 83
* 579 249
= 1128 1
* 262 579
= 1130 1
+ 579 249
* 1132 1132
+ 1133 579
+ 218 219
* 1135 1135
+ 1136 218
+ 1134 1137
* 1138 1138
+ 1139 1134
s 1140
+ 1141 0
= 1142 459
imp 1143 83
all 1144
imp 1145 83
+ 464 1140
= 20 1147
imp 1148 83
all 1149
imp 1150 83
imp 1151 83
imp 1146 1152
imp 1153 83
+ 497 513
+ 490 377
* 488 1156
+ 485 369
* 478 1158
+ 1157 1159
+ 1155 1160
+ 1161 20
+ 481 505
* 478 1156
* 488 1158
+ 1164 1165
+ 1163 1166
+ 1167 101
= 1162 1168
+ 514 357
+ 517 489
+ 1170 1171
+ 1172 0
+ 506 338
+ 509 484
+ 1174 1175
+ 1176 8
= 1173 1177
imp 1178 83
imp 188 1179
imp 1180 83
imp 1181 83
imp 1169 1182
imp 1183 83
imp 1184 83
imp 195 1185
imp 1186 83
imp 1187 83
imp 336 1188
imp 1189 83
imp 1190 83
imp 327 1191
imp 1192 83
imp 1193 83
all 1194
imp 1195 83
imp 1196 83
all 1197
imp 1198 83
imp 1199 83
all 1200
imp 1201 83
imp 1202 83
all 1203
imp 1204 83
imp 1205 83
all 1206
imp 1207 83
imp 1208 83
all 1209
imp 1210 83
imp 1211 83
all 1212
imp 1213 83
imp 1214 83
all 1215
imp 1216 83
imp 316 1217
imp 300 1218
imp 477 1219
all 1220
all 1221
all 1222
imp 1223 83
imp 1154 1224
imp 1225 83
imp 1226 83
imp 248 1227
imp 1228 83
imp 1229 83
all 1230
imp 1231 83
imp 1232 83
all 1233
imp 1234 83
imp 783 1235
= 262 1
= 442 262
imp 1238 83
all 1239
imp 1240 83
s 473
* 1242 8
s 1243
= 456 1244
imp 1245 83
all 1246
imp 1247 83
* 0 1244
+ 1249 454
= 20 1250
imp 1251 83
all 1252
imp 1253 83
imp 1254 83
imp 1248 1255
imp 1256 83
v n21
= 280 1258
imp 1259 83
all 1260
imp 1261 83
* 253 814
+ 1263 819
v n35
+ 834 516
* 1265 1266
+ 829 508
* 812 1268
+ 1267 1269
+ 1264 1270
+ 1271 20
* 317 814
+ 1273 809
* 812 1266
* 1265 1268
+ 1275 1276
+ 1274 1277
+ 1278 101
= 1272 1279
+ 820 496
* 172 814
+ 1282 833
+ 1281 1283
+ 1284 0
+ 810 479
* 174 814
+ 1287 828
+ 1286 1288
+ 1289 8
= 1285 1290
imp 1291 83
imp 188 1292
imp 1293 83
imp 1294 83
imp 1280 1295
imp 1296 83
imp 1297 83
imp 195 1298
imp 1299 83
imp 1300 83
imp 336 1301
imp 1302 83
imp 1303 83
imp 327 1304
imp 1305 83
imp 1306 83
all 1307
imp 1308 83
imp 1309 83
all 1310
imp 1311 83
imp 1312 83
all 1313
imp 1314 83
imp 1315 83
all 1316
imp 1317 83
imp 1318 83
all 1319
imp 1320 83
imp 1321 83
all 1322
imp 1323 83
imp 1324 83
all 1325
imp 1326 83
imp 1327 83
all 1328
imp 1329 83
imp 316 1330
imp 300 1331
imp 1262 1332
all 1333
all 1334
all 1335
imp 1336 83
imp 1257 1337
imp 1338 83
imp 1339 83
imp 248 1340
imp 1341 83
imp 1342 83
all 1343
imp 1344 83
imp 1345 83
all 1346
imp 1347 83
= 262 101
= 579 20
= 249 0
= 218 8
imp 1352 83
imp 1351 1353
imp 1354 83
imp 1355 83
imp 1350 1356
imp 1357 83
imp 1358 83
imp 1349 1359
imp 1360 83
imp 1348 1361
all 1362
all 1363
all 1364
all 1365
imp 1241 1366
imp 1237 1367
imp 1368 83
imp 1236 1369
imp 1370 83
+ 172 101
* 1372 1372
+ 1373 172
+ 320 1374
* 1375 1375
+ 1376 320
s 1377
+ 1378 0
= 1379 459
imp 1380 83
all 1381
imp 1382 83
+ 464 1377
= 20 1384
imp 1385 83
all 1386
imp 1387 83
imp 1388 83
imp 1383 1389
imp 1390 83
imp 1391 1224
imp 1392 83
imp 1393 83
imp 248 1394
imp 1395 83
imp 1396 83
all 1397
imp 1398 83
imp 1399 83
all 1400
imp 1401 83
imp 783 1402
= 219 101
= 253 20
= 317 0
imp 1406 631
imp 1407 83
imp 1408 83
imp 1405 1409
imp 1410 83
imp 1411 83
imp 1404 1412
imp 1413 83
imp 1348 1414
all 1415
all 1416
all 1417
all 1418
imp 1241 1419
imp 1237 1420
imp 1421 83
imp 1403 1422
imp 1423 83
= 219 174
imp 629 83
imp 628 1426
imp 1427 83
imp 1428 83
imp 627 1429
imp 1430 83
imp 1431 83
imp 1425 1432
imp 1433 83
imp 1424 1434
imp 1371 1435
imp 1131 1436
v n13
* 1438 262
= 1439 1
+ 262 579
* 1441 1441
+ 1442 262
+ 1443 252
* 1444 1444
+ 1445 1443
s 1446
+ 1447 0
v n16
s 1449
* 1450 8
s 1451
= 1448 1452
imp 1453 83
all 1454
imp 1455 83
* 0 1452
+ 1457 1446
= 20 1458
imp 1459 83
all 1460
imp 1461 83
imp 1462 83
imp 1456 1463
imp 1464 83
v n19
= 280 1466
imp 1467 83
all 1468
imp 1469 83
imp 1470 562
all 1471
all 1472
all 1473
imp 1474 83
imp 1465 1475
imp 1476 83
imp 1477 83
imp 248 1478
imp 1479 83
imp 1480 83
all 1481
imp 1482 83
imp 1483 83
all 1484
imp 1485 83
imp 1237 1486
= 1438 1
= 442 1438
imp 1489 83
all 1490
imp 1491 83
s 1466
* 1493 8
s 1494
= 456 1495
imp 1496 83
all 1497
imp 1498 83
* 0 1495
+ 1500 454
= 20 1501
imp 1502 83
all 1503
imp 1504 83
imp 1505 83
imp 1499 1506
imp 1507 83
v n22
= 280 1509
imp 1510 83
all 1511
imp 1512 83
* 253 812
+ 1514 1273
v n36
* 1516 830
* 1265 835
+ 1517 1518
+ 1515 1519
+ 1520 20
* 317 812
+ 1522 1263
* 1265 830
* 1516 835
+ 1524 1525
+ 1523 1526
+ 1527 101
= 1521 1528
* 172 812
+ 1530 1287
+ 811 1531
+ 1532 0
* 174 812
+ 1534 1282
+ 821 1535
+ 1536 8
= 1533 1537
imp 1538 83
imp 188 1539
imp 1540 83
imp 1541 83
imp 1529 1542
imp 1543 83
imp 1544 83
imp 195 1545
imp 1546 83
imp 1547 83
imp 336 1548
imp 1549 83
imp 1550 83
imp 327 1551
imp 1552 83
imp 1553 83
all 1554
imp 1555 83
imp 1556 83
all 1557
imp 1558 83
imp 1559 83
all 1560
imp 1561 83
imp 1562 83
all 1563
imp 1564 83
imp 1565 83
all 1566
imp 1567 83
imp 1568 83
all 1569
imp 1570 83
imp 1571 83
all 1572
imp 1573 83
imp 1574 83
all 1575
imp 1576 83
imp 316 1577
imp 300 1578
imp 1513 1579
all 1580
all 1581
all 1582
imp 1583 83
imp 1508 1584
imp 1585 83
imp 1586 83
imp 248 1587
imp 1588 83
imp 1589 83
all 1590
imp 1591 83
imp 1592 83
all 1593
imp 1594 83
= 1438 101
= 262 20
= 579 0
= 249 8
imp 1599 83
imp 1598 1600
imp 1601 83
imp 1602 83
imp 1597 1603
imp 1604 83
imp 1605 83
imp 1596 1606
imp 1607 83
imp 1595 1608
all 1609
all 1610
all 1611
all 1612
imp 1492 1613
imp 1488 1614
imp 1615 83
imp 1487 1616
imp 1617 83
+ 256 451
* 1619 1619
+ 1620 256
s 1621
+ 1622 0
= 1623 1452
imp 1624 83
all 1625
imp 1626 83
+ 1457 1621
= 20 1628
imp 1629 83
all 1630
imp 1631 83
imp 1632 83
imp 1627 1633
imp 1634 83
imp 1635 1475
imp 1636 83
imp 1637 83
imp 248 1638
imp 1639 83
imp 1640 83
all 1641
imp 1642 83
imp 1643 83
all 1644
imp 1645 83
imp 1237 1646
= 218 101
= 219 20
imp 1649 634
imp 1650 83
imp 1651 83
imp 1648 1652
imp 1653 83
imp 1595 1654
all 1655
all 1656
all 1657
all 1658
imp 1492 1659
imp 1488 1660
imp 1661 83
imp 1647 1662
imp 1663 83
= 218 172
= 253 8
imp 1406 83
imp 1666 1667
imp 1668 83
imp 1669 83
imp 1425 1670
imp 1671 83
imp 1672 83
imp 1665 1673
imp 1674 83
imp 1664 1675
imp 1618 1676
imp 1440 1677
all 1678
* 687 1438
= 1680 1
+ 1438 262
* 1682 1682
+ 1683 1438
+ 1684 1134
* 1685 1685
+ 1686 1684
s 1687
+ 1688 0
= 1689 790
imp 1690 83
all 1691
imp 1692 83
+ 795 1687
= 20 1694
imp 1695 83
all 1696
imp 1697 83
imp 1698 83
imp 1693 1699
imp 1700 83
* 814 1171
* 483 1175
+ 1702 1703
+ 1281 1704
+ 1705 20
* 483 1171
* 814 1175
+ 1707 1708
+ 1286 1709
+ 1710 101
= 1706 1711
+ 1155 1266
+ 1713 0
+ 1163 1268
+ 1715 8
= 1714 1716
imp 1717 83
imp 188 1718
imp 1719 83
imp 1720 83
imp 1712 1721
imp 1722 83
imp 1723 83
imp 195 1724
imp 1725 83
imp 1726 83
imp 336 1727
imp 1728 83
imp 1729 83
imp 327 1730
imp 1731 83
imp 1732 83
all 1733
imp 1734 83
imp 1735 83
all 1736
imp 1737 83
imp 1738 83
all 1739
imp 1740 83
imp 1741 83
all 1742
imp 1743 83
imp 1744 83
all 1745
imp 1746 83
imp 1747 83
all 1748
imp 1749 83
imp 1750 83
all 1751
imp 1752 83
imp 1753 83
all 1754
imp 1755 83
imp 316 1756
imp 300 1757
imp 808 1758
all 1759
all 1760
all 1761
imp 1762 83
imp 1701 1763
imp 1764 83
imp 1765 83
imp 248 1766
imp 1767 83
imp 1768 83
all 1769
imp 1770 83
imp 1771 83
all 1772
imp 1773 83
imp 1488 1774
= 687 1
= 442 687
imp 1777 83
all 1778
imp 1779 83
s 804
* 1781 8
s 1782
= 456 1783
imp 1784 83
all 1785
imp 1786 83
* 0 1783
+ 1788 454
= 20 1789
imp 1790 83
all 1791
imp 1792 83
imp 1793 83
imp 1787 1794
imp 1795 83
= 280 345
imp 1797 83
all 1798
imp 1799 83
* 253 1265
+ 1801 1522
v n37
* 1803 1283
* 1516 1288
+ 1804 1805
+ 1802 1806
+ 1807 20
* 317 1265
+ 1809 1514
* 1516 1283
* 1803 1288
+ 1811 1812
+ 1810 1813
+ 1814 101
= 1808 1815
* 172 1265
+ 1817 1534
+ 1264 1818
+ 1819 0
* 174 1265
+ 1821 1530
+ 1274 1822
+ 1823 8
= 1820 1824
imp 1825 83
imp 188 1826
imp 1827 83
imp 1828 83
imp 1816 1829
imp 1830 83
imp 1831 83
imp 195 1832
imp 1833 83
imp 1834 83
imp 336 1835
imp 1836 83
imp 1837 83
imp 327 1838
imp 1839 83
imp 1840 83
all 1841
imp 1842 83
imp 1843 83
all 1844
imp 1845 83
imp 1846 83
all 1847
imp 1848 83
imp 1849 83
all 1850
imp 1851 83
imp 1852 83
all 1853
imp 1854 83
imp 1855 83
all 1856
imp 1857 83
imp 1858 83
all 1859
imp 1860 83
imp 1861 83
all 1862
imp 1863 83
imp 316 1864
imp 300 1865
imp 1800 1866
all 1867
all 1868
all 1869
imp 1870 83
imp 1796 1871
imp 1872 83
imp 1873 83
imp 248 1874
imp 1875 83
imp 1876 83
all 1877
imp 1878 83
imp 1879 83
all 1880
imp 1881 83
= 687 101
= 1438 20
= 262 0
= 579 8
imp 1886 83
imp 1885 1887
imp 1888 83
imp 1889 83
imp 1884 1890
imp 1891 83
imp 1892 83
imp 1883 1893
imp 1894 83
imp 1882 1895
all 1896
all 1897
all 1898
all 1899
imp 1780 1900
imp 1776 1901
imp 1902 83
imp 1775 1903
imp 1904 83
+ 218 172
* 1906 1906
+ 1907 218
+ 1908 451
* 1909 1909
+ 1910 1908
s 1911
+ 1912 0
= 1913 790
imp 1914 83
all 1915
imp 1916 83
+ 795 1911
= 20 1918
imp 1919 83
all 1920
imp 1921 83
imp 1922 83
imp 1917 1923
imp 1924 83
imp 1925 1763
imp 1926 83
imp 1927 83
imp 248 1928
imp 1929 83
imp 1930 83
all 1931
imp 1932 83
imp 1933 83
all 1934
imp 1935 83
imp 1488 1936
= 249 101
imp 1938 637
imp 1939 83
imp 1882 1940
all 1941
all 1942
all 1943
all 1944
imp 1780 1945
imp 1776 1946
imp 1947 83
imp 1937 1948
imp 1949 83
= 249 317
= 218 20
= 253 0
imp 1953 83
imp 583 1954
imp 1955 83
imp 1956 83
imp 1952 1957
imp 1958 83
imp 1959 83
imp 1951 1960
imp 1961 83
imp 1950 1962
imp 1905 1963
imp 1681 1964
all 1965
all 1966
* 281 687
= 1968 1
+ 687 1438
* 1970 1970
+ 1971 687
+ 1972 1443
* 1973 1973
+ 1974 1972
s 1975
+ 1976 0
= 1977 1244
imp 1978 83
all 1979
imp 1980 83
+ 1249 1975
= 20 1982
imp 1983 83
all 1984
imp 1985 83
imp 1986 83
imp 1981 1987
imp 1988 83
imp 1262 879
all 1990
all 1991
all 1992
imp 1993 83
imp 1989 1994
imp 1995 83
imp 1996 83
imp 248 1997
imp 1998 83
imp 1999 83
all 2000
imp 2001 83
imp 2002 83
all 2003
imp 2004 83
imp 1776 2005
= 281 1
= 442 281
imp 2008 83
all 2009
imp 2010 83
s 1258
* 2012 8
s 2013
= 456 2014
imp 2015 83
all 2016
imp 2017 83
* 0 2014
+ 2019 454
= 20 2020
imp 2021 83
all 2022
imp 2023 83
imp 2024 83
imp 2018 2025
imp 2026 83
= 280 343
imp 2028 83
all 2029
imp 2030 83
* 253 1516
+ 2032 1809
v n38
* 2034 1531
* 1803 1535
+ 2035 2036
+ 2033 2037
+ 2038 20
* 317 1516
+ 2040 1801
* 1803 1531
* 2034 1535
+ 2042 2043
+ 2041 2044
+ 2045 101
= 2039 2046
* 172 1516
+ 2048 1821
+ 1515 2049
+ 2050 0
* 174 1516
+ 2052 1817
+ 1523 2053
+ 2054 8
= 2051 2055
imp 2056 83
imp 188 2057
imp 2058 83
imp 2059 83
imp 2047 2060
imp 2061 83
imp 2062 83
imp 195 2063
imp 2064 83
imp 2065 83
imp 336 2066
imp 2067 83
imp 2068 83
imp 327 2069
imp 2070 83
imp 2071 83
all 2072
imp 2073 83
imp 2074 83
all 2075
imp 2076 83
imp 2077 83
all 2078
imp 2079 83
imp 2080 83
all 2081
imp 2082 83
imp 2083 83
all 2084
imp 2085 83
imp 2086 83
all 2087
imp 2088 83
imp 2089 83
all 2090
imp 2091 83
imp 2092 83
all 2093
imp 2094 83
imp 316 2095
imp 300 2096
imp 2031 2097
all 2098
all 2099
all 2100
imp 2101 83
imp 2027 2102
imp 2103 83
imp 2104 83
imp 248 2105
imp 2106 83
imp 2107 83
all 2108
imp 2109 83
imp 2110 83
all 2111
imp 2112 83
= 281 101
= 687 20
= 1438 0
= 262 8
imp 2117 83
imp 2116 2118
imp 2119 83
imp 2120 83
imp 2115 2121
imp 2122 83
imp 2123 83
imp 2114 2124
imp 2125 83
imp 2113 2126
all 2127
all 2128
all 2129
all 2130
imp 2011 2131
imp 2007 2132
imp 2133 83
imp 2006 2134
imp 2135 83
imp 1257 1994
imp 2137 83
imp 2138 83
imp 248 2139
imp 2140 83
imp 2141 83
all 2142
imp 2143 83
imp 2144 83
all 2145
imp 2146 83
imp 1776 2147
imp 2113 639
all 2149
all 2150
all 2151
all 2152
imp 2011 2153
imp 2007 2154
imp 2155 83
imp 2148 2156
imp 2157 83
= 219 0
imp 2159 83
imp 1352 2160
imp 2161 83
imp 2162 83
imp 581 2163
imp 2164 83
imp 2165 83
imp 580 2166
imp 2167 83
imp 2158 2168
imp 2136 2169
imp 1969 2170
all 2171
all 2172
all 2173
* 1449 281
= 2175 1
+ 281 687
* 2177 2177
+ 2178 281
+ 1438 253
* 2180 2180
+ 2181 1438
+ 2179 2182
* 2183 2183
+ 2184 2179
s 2185
+ 2186 0
= 2187 1495
imp 2188 83
all 2189
imp 2190 83
+ 1500 2185
= 20 2192
imp 2193 83
all 2194
imp 2195 83
imp 2196 83
imp 2191 2197
imp 2198 83
imp 1513 1332
all 2200
all 2201
all 2202
imp 2203 83
imp 2199 2204
imp 2205 83
imp 2206 83
imp 248 2207
imp 2208 83
imp 2209 83
all 2210
imp 2211 83
imp 2212 83
all 2213
imp 2214 83
imp 2007 2215
= 1449 1
= 442 1449
imp 2218 83
all 2219
imp 2220 83
s 1509
* 2222 8
s 2223
= 456 2224
imp 2225 83
all 2226
imp 2227 83
* 0 2224
+ 2229 454
= 20 2230
imp 2231 83
all 2232
imp 2233 83
imp 2234 83
imp 2228 2235
imp 2236 83
= 280 339
imp 2238 83
all 2239
imp 2240 83
* 253 1803
+ 2242 2040
v n39
* 2244 1818
* 2034 1822
+ 2245 2246
+ 2243 2247
+ 2248 20
* 317 1803
+ 2250 2032
* 2034 1818
* 2244 1822
+ 2252 2253
+ 2251 2254
+ 2255 101
= 2249 2256
* 172 1803
+ 2258 2052
+ 1802 2259
+ 2260 0
* 174 1803
+ 2262 2048
+ 1810 2263
+ 2264 8
= 2261 2265
imp 2266 83
imp 188 2267
imp 2268 83
imp 2269 83
imp 2257 2270
imp 2271 83
imp 2272 83
imp 195 2273
imp 2274 83
imp 2275 83
imp 336 2276
imp 2277 83
imp 2278 83
imp 327 2279
imp 2280 83
imp 2281 83
all 2282
imp 2283 83
imp 2284 83
all 2285
imp 2286 83
imp 2287 83
all 2288
imp 2289 83
imp 2290 83
all 2291
imp 2292 83
imp 2293 83
all 2294
imp 2295 83
imp 2296 83
all 2297
imp 2298 83
imp 2299 83
all 2300
imp 2301 83
imp 2302 83
all 2303
imp 2304 83
imp 316 2305
imp 300 2306
imp 2241 2307
all 2308
all 2309
all 2310
imp 2311 83
imp 2237 2312
imp 2313 83
imp 2314 83
imp 248 2315
imp 2316 83
imp 2317 83
all 2318
imp 2319 83
imp 2320 83
all 2321
imp 2322 83
= 1449 101
= 281 20
= 687 0
imp 2326 584
imp 2327 83
imp 2328 83
imp 2325 2329
imp 2330 83
imp 2331 83
imp 2324 2332
imp 2333 83
imp 2323 2334
all 2335
all 2336
all 2337
all 2338
imp 2221 2339
imp 2217 2340
imp 2341 83
imp 2216 2342
imp 2343 83
imp 1508 2204
imp 2345 83
imp 2346 83
imp 248 2347
imp 2348 83
imp 2349 83
all 2350
imp 2351 83
imp 2352 83
all 2353
imp 2354 83
imp 2007 2355
imp 2323 639
all 2357
all 2358
all 2359
all 2360
imp 2221 2361
imp 2217 2362
imp 2363 83
imp 2356 2364
imp 2365 83
imp 1599 652
imp 2367 83
imp 2368 83
imp 1350 2369
imp 2370 83
imp 2371 83
imp 1349 2372
imp 2373 83
imp 2366 2374
imp 2344 2375
imp 2176 2376
all 2377
all 2378
all 2379
all 2380
* 704 1449
= 2382 1
+ 1449 281
* 2384 2384
+ 2385 1449
+ 2386 256
* 2387 2387
+ 2388 2386
s 2389
+ 2390 0
= 2391 1783
imp 2392 83
all 2393
imp 2394 83
+ 1788 2389
= 20 2396
imp 2397 83
all 2398
imp 2399 83
imp 2400 83
imp 2395 2401
imp 2402 83
imp 1800 1579
all 2404
all 2405
all 2406
imp 2407 83
imp 2403 2408
imp 2409 83
imp 2410 83
imp 248 2411
imp 2412 83
imp 2413 83
all 2414
imp 2415 83
imp 2416 83
all 2417
imp 2418 83
imp 2217 2419
= 704 1
= 442 704
imp 2422 83
all 2423
imp 2424 83
s 345
* 2426 8
s 2427
= 456 2428
imp 2429 83
all 2430
imp 2431 83
* 0 2428
+ 2433 454
= 20 2434
imp 2435 83
all 2436
imp 2437 83
imp 2438 83
imp 2432 2439
imp 2440 83
= 280 337
imp 2442 83
all 2443
imp 2444 83
* 253 2034
+ 2446 2250
v n40
* 2448 2049
* 2244 2053
+ 2449 2450
+ 2447 2451
+ 2452 20
* 317 2034
+ 2454 2242
* 2244 2049
* 2448 2053
+ 2456 2457
+ 2455 2458
+ 2459 101
= 2453 2460
* 172 2034
+ 2462 2262
+ 2033 2463
+ 2464 0
* 174 2034
+ 2466 2258
+ 2041 2467
+ 2468 8
= 2465 2469
imp 2470 83
imp 188 2471
imp 2472 83
imp 2473 83
imp 2461 2474
imp 2475 83
imp 2476 83
imp 195 2477
imp 2478 83
imp 2479 83
imp 336 2480
imp 2481 83
imp 2482 83
imp 327 2483
imp 2484 83
imp 2485 83
all 2486
imp 2487 83
imp 2488 83
all 2489
imp 2490 83
imp 2491 83
all 2492
imp 2493 83
imp 2494 83
all 2495
imp 2496 83
imp 2497 83
all 2498
imp 2499 83
imp 2500 83
all 2501
imp 2502 83
imp 2503 83
all 2504
imp 2505 83
imp 2506 83
all 2507
imp 2508 83
imp 316 2509
imp 300 2510
imp 2445 2511
all 2512
all 2513
all 2514
imp 2515 83
imp 2441 2516
imp 2517 83
imp 2518 83
imp 248 2519
imp 2520 83
imp 2521 83
all 2522
imp 2523 83
imp 2524 83
all 2525
imp 2526 83
= 704 101
= 1449 20
imp 2529 587
imp 2530 83
imp 2531 83
imp 2528 2532
imp 2533 83
imp 2527 2534
all 2535
all 2536
all 2537
all 2538
imp 2425 2539
imp 2421 2540
imp 2541 83
imp 2420 2542
imp 2543 83
imp 1796 2408
imp 2545 83
imp 2546 83
imp 248 2547
imp 2548 83
imp 2549 83
all 2550
imp 2551 83
imp 2552 83
all 2553
imp 2554 83
imp 2217 2555
imp 2527 639
all 2557
all 2558
all 2559
all 2560
imp 2425 2561
imp 2421 2562
imp 2563 83
imp 2556 2564
imp 2565 83
imp 1597 655
imp 2567 83
imp 2568 83
imp 1596 2569
imp 2570 83
imp 2566 2571
imp 2544 2572
imp 2383 2573
all 2574
all 2575
all 2576
all 2577
all 2578
* 473 704
= 2580 1
+ 704 218
* 2582 2582
+ 2583 704
+ 2584 256
* 2585 2585
+ 2586 2584
s 2587
+ 2588 0
= 2589 2014
imp 2590 83
all 2591
imp 2592 83
+ 2019 2587
= 20 2594
imp 2595 83
all 2596
imp 2597 83
imp 2598 83
imp 2593 2599
imp 2600 83
imp 2031 1866
all 2602
all 2603
all 2604
imp 2605 83
imp 2601 2606
imp 2607 83
imp 2608 83
imp 248 2609
imp 2610 83
imp 2611 83
all 2612
imp 2613 83
imp 2614 83
all 2615
imp 2616 83
imp 2421 2617
= 473 1
= 442 473
imp 2620 83
all 2621
imp 2622 83
s 343
* 2624 8
s 2625
= 456 2626
imp 2627 83
all 2628
imp 2629 83
* 0 2626
+ 2631 454
= 20 2632
imp 2633 83
all 2634
imp 2635 83
imp 2636 83
imp 2630 2637
imp 2638 83
= 280 349
imp 2640 83
all 2641
imp 2642 83
* 253 2244
+ 2644 2454
v n41
* 2646 2259
* 2448 2263
+ 2647 2648
+ 2645 2649
+ 2650 20
* 317 2244
+ 2652 2446
* 2448 2259
* 2646 2263
+ 2654 2655
+ 2653 2656
+ 2657 101
= 2651 2658
* 172 2244
+ 2660 2466
+ 2243 2661
+ 2662 0
* 174 2244
+ 2664 2462
+ 2251 2665
+ 2666 8
= 2663 2667
imp 2668 83
imp 188 2669
imp 2670 83
imp 2671 83
imp 2659 2672
imp 2673 83
imp 2674 83
imp 195 2675
imp 2676 83
imp 2677 83
imp 336 2678
imp 2679 83
imp 2680 83
imp 327 2681
imp 2682 83
imp 2683 83
all 2684
imp 2685 83
imp 2686 83
all 2687
imp 2688 83
imp 2689 83
all 2690
imp 2691 83
imp 2692 83
all 2693
imp 2694 83
imp 2695 83
all 2696
imp 2697 83
imp 2698 83
all 2699
imp 2700 83
imp 2701 83
all 2702
imp 2703 83
imp 2704 83
all 2705
imp 2706 83
imp 316 2707
imp 300 2708
imp 2643 2709
all 2710
all 2711
all 2712
imp 2713 83
imp 2639 2714
imp 2715 83
imp 2716 83
imp 248 2717
imp 2718 83
imp 2719 83
all 2720
imp 2721 83
imp 2722 83
all 2723
imp 2724 83
= 473 101
imp 2726 590
imp 2727 83
imp 2725 2728
all 2729
all 2730
all 2731
all 2732
imp 2623 2733
imp 2619 2734
imp 2735 83
imp 2618 2736
imp 2737 83
imp 2027 2606
imp 2739 83
imp 2740 83
imp 248 2741
imp 2742 83
imp 2743 83
all 2744
imp 2745 83
imp 2746 83
all 2747
imp 2748 83
imp 2421 2749
imp 2725 639
all 2751
all 2752
all 2753
all 2754
imp 2623 2755
imp 2619 2756
imp 2757 83
imp 2750 2758
imp 2759 83
imp 1883 658
imp 2761 83
imp 2760 2762
imp 2738 2763
imp 2581 2764
all 2765
all 2766
all 2767
all 2768
all 2769
all 2770
* 1466 473
= 2772 1
= 261 2224
imp 2774 83
all 2775
imp 2776 83
+ 2229 259
= 20 2778
imp 2779 83
all 2780
imp 2781 83
imp 2782 83
imp 2777 2783
imp 2784 83
imp 2241 2097
all 2786
all 2787
all 2788
imp 2789 83
imp 2785 2790
imp 2791 83
imp 2792 83
imp 248 2793
imp 2794 83
imp 2795 83
all 2796
imp 2797 83
imp 2798 83
all 2799
imp 2800 83
imp 2619 2801
= 1466 1
= 442 1466
imp 2804 83
all 2805
imp 2806 83
s 339
* 2808 8
s 2809
= 456 2810
imp 2811 83
all 2812
imp 2813 83
* 0 2810
+ 2815 454
= 20 2816
imp 2817 83
all 2818
imp 2819 83
imp 2820 83
imp 2814 2821
imp 2822 83
= 280 342
imp 2824 83
all 2825
imp 2826 83
* 253 2448
+ 2828 2652
v n42
* 2830 2463
* 2646 2467
+ 2831 2832
+ 2829 2833
+ 2834 20
* 317 2448
+ 2836 2644
* 2646 2463
* 2830 2467
+ 2838 2839
+ 2837 2840
+ 2841 101
= 2835 2842
* 172 2448
+ 2844 2664
+ 2447 2845
+ 2846 0
* 174 2448
+ 2848 2660
+ 2455 2849
+ 2850 8
= 2847 2851
imp 2852 83
imp 188 2853
imp 2854 83
imp 2855 83
imp 2843 2856
imp 2857 83
imp 2858 83
imp 195 2859
imp 2860 83
imp 2861 83
imp 336 2862
imp 2863 83
imp 2864 83
imp 327 2865
imp 2866 83
imp 2867 83
all 2868
imp 2869 83
imp 2870 83
all 2871
imp 2872 83
imp 2873 83
all 2874
imp 2875 83
imp 2876 83
all 2877
imp 2878 83
imp 2879 83
all 2880
imp 2881 83
imp 2882 83
all 2883
imp 2884 83
imp 2885 83
all 2886
imp 2887 83
imp 2888 83
all 2889
imp 2890 83
imp 316 2891
imp 300 2892
imp 2827 2893
all 2894
all 2895
all 2896
imp 2897 83
imp 2823 2898
imp 2899 83
imp 2900 83
imp 248 2901
imp 2902 83
imp 2903 83
all 2904
imp 2905 83
imp 2906 83
all 2907
imp 2908 83
imp 2909 592
all 2910
all 2911
all 2912
all 2913
imp 2807 2914
imp 2803 2915
imp 2916 83
imp 2802 2917
imp 2918 83
imp 2237 2790
imp 2920 83
imp 2921 83
imp 248 2922
imp 2923 83
imp 2924 83
all 2925
imp 2926 83
imp 2927 83
all 2928
imp 2929 83
imp 2619 2930
imp 2909 639
all 2932
all 2933
all 2934
all 2935
imp 2807 2936
imp 2803 2937
imp 2938 83
imp 2931 2939
imp 2940 83
imp 2941 660
imp 2919 2942
imp 2773 2943
all 2944
all 2945
all 2946
all 2947
all 2948
all 2949
all 2950
* 804 219
= 2952 1
= 261 2428
imp 2954 83
all 2955
imp 2956 83
+ 2433 259
= 20 2958
imp 2959 83
all 2960
imp 2961 83
imp 2962 83
imp 2957 2963
imp 2964 83
imp 2445 2307
all 2966
all 2967
all 2968
imp 2969 83
imp 2965 2970
imp 2971 83
imp 2972 83
imp 248 2973
imp 2974 83
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
all 2979
imp 2980 83
imp 222 2981
= 804 1
* 253 2646
+ 2984 2836
v n43
* 2986 2661
* 2830 2665
+ 2987 2988
+ 2985 2989
+ 2990 20
* 317 2646
+ 2992 2828
* 2830 2661
* 2986 2665
+ 2994 2995
+ 2993 2996
+ 2997 101
= 2991 2998
* 172 2646
+ 3000 2848
+ 2645 3001
+ 3002 0
* 174 2646
+ 3004 2844
+ 2653 3005
+ 3006 8
= 3003 3007
imp 3008 83
imp 188 3009
imp 3010 83
imp 3011 83
imp 2999 3012
imp 3013 83
imp 3014 83
imp 195 3015
imp 3016 83
imp 3017 83
imp 336 3018
imp 3019 83
imp 3020 83
imp 327 3021
imp 3022 83
imp 3023 83
all 3024
imp 3025 83
imp 3026 83
all 3027
imp 3028 83
imp 3029 83
all 3030
imp 3031 83
imp 3032 83
all 3033
imp 3034 83
imp 3035 83
all 3036
imp 3037 83
imp 3038 83
all 3039
imp 3040 83
imp 3041 83
all 3042
imp 3043 83
imp 3044 83
all 3045
imp 3046 83
imp 316 3047
imp 300 3048
imp 477 3049
all 3050
all 3051
all 3052
imp 3053 83
imp 472 3054
imp 3055 83
imp 3056 83
imp 248 3057
imp 3058 83
imp 3059 83
all 3060
imp 3061 83
imp 3062 83
all 3063
imp 3064 83
imp 3065 592
all 3066
all 3067
all 3068
all 3069
imp 446 3070
imp 2983 3071
imp 3072 83
imp 2982 3073
imp 3074 83
imp 2441 2970
imp 3076 83
imp 3077 83
imp 248 3078
imp 3079 83
imp 3080 83
all 3081
imp 3082 83
imp 3083 83
all 3084
imp 3085 83
imp 222 3086
imp 3065 639
all 3088
all 3089
all 3090
all 3091
imp 446 3092
imp 2983 3093
imp 3094 83
imp 3087 3095
imp 3096 83
imp 3097 660
imp 3075 3098
imp 2953 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
imp 285 2511
all 3109
all 3110
all 3111
imp 3112 83
imp 278 3113
imp 3114 83
imp 3115 83
imp 248 3116
imp 3117 83
imp 3118 83
all 3119
imp 3120 83
imp 3121 83
all 3122
imp 3123 83
imp 222 3124
* 253 2830
+ 3126 2992
v n44
* 3128 2845
* 2986 2849
+ 3129 3130
+ 3127 3131
+ 3132 20
* 317 2830
+ 3134 2984
* 2986 2845
* 3128 2849
+ 3136 3137
+ 3135 3138
+ 3139 101
= 3133 3140
* 172 2830
+ 3142 3004
+ 2829 3143
+ 3144 0
* 174 2830
+ 3146 3000
+ 2837 3147
+ 3148 8
= 3145 3149
imp 3150 83
imp 188 3151
imp 3152 83
imp 3153 83
imp 3141 3154
imp 3155 83
imp 3156 83
imp 195 3157
imp 3158 83
imp 3159 83
imp 336 3160
imp 3161 83
imp 3162 83
imp 327 3163
imp 3164 83
imp 3165 83
all 3166
imp 3167 83
imp 3168 83
all 3169
imp 3170 83
imp 3171 83
all 3172
imp 3173 83
imp 3174 83
all 3175
imp 3176 83
imp 3177 83
all 3178
imp 3179 83
imp 3180 83
all 3181
imp 3182 83
imp 3183 83
all 3184
imp 3185 83
imp 3186 83
all 3187
imp 3188 83
imp 316 3189
imp 300 3190
imp 477 3191
all 3192
all 3193
all 3194
imp 3195 83
imp 472 3196
imp 3197 83
imp 3198 83
imp 248 3199
imp 3200 83
imp 3201 83
all 3202
imp 3203 83
imp 3204 83
all 3205
imp 3206 83
imp 3207 592
all 3208
all 3209
all 3210
all 3211
imp 446 3212
imp 441 3213
imp 3214 83
imp 3125 3215
imp 3216 83
imp 614 3113
imp 3218 83
imp 3219 83
imp 248 3220
imp 3221 83
imp 3222 83
all 3223
imp 3224 83
imp 3225 83
all 3226
imp 3227 83
imp 222 3228
imp 3207 639
all 3230
all 3231
all 3232
all 3233
imp 446 3234
imp 441 3235
imp 3236 83
imp 3229 3237
imp 3238 83
imp 3239 660
imp 3217 3240
imp 221 3241
all 3242
all 3243
all 3244
all 3245
all 3246
all 3247
all 3248
all 3249
all 3250
+ 2258 346
* 2646 3252
+ 2262 351
* 2448 3254
+ 3253 3255
+ 2645 3256
+ 3257 20
* 2448 3252
* 2646 3254
+ 3259 3260
+ 2653 3261
+ 3262 101
= 3258 3263
+ 2242 367
+ 3265 2661
+ 3266 0
+ 2250 375
+ 3268 2665
+ 3269 8
= 3267 3270
imp 3271 83
imp 188 3272
imp 3273 83
imp 3274 83
imp 3264 3275
imp 3276 83
imp 3277 83
imp 195 3278
imp 3279 83
imp 3280 83
imp 336 3281
imp 3282 83
imp 3283 83
imp 327 3284
imp 3285 83
imp 3286 83
all 3287
imp 3288 83
imp 3289 83
all 3290
imp 3291 83
imp 3292 83
all 3293
imp 3294 83
imp 3295 83
all 3296
imp 3297 83
imp 3298 83
all 3299
imp 3300 83
imp 3301 83
all 3302
imp 3303 83
imp 3304 83
all 3305
imp 3306 83
imp 3307 83
all 3308
imp 3309 83
imp 316 3310
imp 300 3311
imp 285 3312
all 3313
all 3314
all 3315
imp 3316 83
imp 278 3317
imp 3318 83
imp 3319 83
imp 248 3320
imp 3321 83
imp 3322 83
all 3323
imp 3324 83
imp 3325 83
all 3326
imp 3327 83
imp 222 3328
* 253 2986
+ 3330 3134
v n45
+ 3000 485
* 3332 3333
+ 3004 490
* 3128 3335
+ 3334 3336
+ 3331 3337
+ 3338 20
* 317 2986
+ 3340 3126
* 3128 3333
* 3332 3335
+ 3342 3343
+ 3341 3344
+ 3345 101
= 3339 3346
+ 2984 506
* 172 2986
+ 3349 3146
+ 3348 3350
+ 3351 0
+ 2992 514
* 174 2986
+ 3354 3142
+ 3353 3355
+ 3356 8
= 3352 3357
imp 3358 83
imp 188 3359
imp 3360 83
imp 3361 83
imp 3347 3362
imp 3363 83
imp 3364 83
imp 195 3365
imp 3366 83
imp 3367 83
imp 336 3368
imp 3369 83
imp 3370 83
imp 327 3371
imp 3372 83
imp 3373 83
all 3374
imp 3375 83
imp 3376 83
all 3377
imp 3378 83
imp 3379 83
all 3380
imp 3381 83
imp 3382 83
all 3383
imp 3384 83
imp 3385 83
all 3386
imp 3387 83
imp 3388 83
all 3389
imp 3390 83
imp 3391 83
all 3392
imp 3393 83
imp 3394 83
all 3395
imp 3396 83
imp 316 3397
imp 300 3398
imp 477 3399
all 3400
all 3401
all 3402
imp 3403 83
imp 472 3404
imp 3405 83
imp 3406 83
imp 248 3407
imp 3408 83
imp 3409 83
all 3410
imp 3411 83
imp 3412 83
all 3413
imp 3414 83
imp 3415 592
all 3416
all 3417
all 3418
all 3419
imp 446 3420
imp 441 3421
imp 3422 83
imp 3329 3423
imp 3424 83
imp 614 3317
imp 3426 83
imp 3427 83
imp 248 3428
imp 3429 83
imp 3430 83
all 3431
imp 3432 83
imp 3433 83
all 3434
imp 3435 83
imp 222 3436
imp 3415 639
all 3438
all 3439
all 3440
all 3441
imp 446 3442
imp 441 3443
imp 3444 83
imp 3437 3445
imp 3446 83
imp 3447 660
imp 3425 3448
imp 221 3449
all 3450
all 3451
all 3452
all 3453
all 3454
all 3455
all 3456
all 3457
all 3458
all 3459
* 2830 347
* 2646 352
+ 3461 3462
+ 2829 3463
+ 3464 20
* 2646 347
* 2830 352
+ 3466 3467
+ 2837 3468
+ 3469 101
= 3465 3470
+ 368 2845
+ 3472 0
+ 376 2849
+ 3474 8
= 3473 3475
imp 3476 83
imp 188 3477
imp 3478 83
imp 3479 83
imp 3471 3480
imp 3481 83
imp 3482 83
imp 195 3483
imp 3484 83
imp 3485 83
imp 336 3486
imp 3487 83
imp 3488 83
imp 327 3489
imp 3490 83
imp 3491 83
all 3492
imp 3493 83
imp 3494 83
all 3495
imp 3496 83
imp 3497 83
all 3498
imp 3499 83
imp 3500 83
all 3501
imp 3502 83
imp 3503 83
all 3504
imp 3505 83
imp 3506 83
all 3507
imp 3508 83
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
all 3513
imp 3514 83
imp 316 3515
imp 300 3516
imp 285 3517
all 3518
all 3519
all 3520
imp 3521 83
imp 278 3522
imp 3523 83
imp 3524 83
imp 248 3525
imp 3526 83
imp 3527 83
all 3528
imp 3529 83
imp 3530 83
all 3531
imp 3532 83
imp 222 3533
* 253 3128
+ 3535 3340
v n46
* 3537 486
* 3332 491
+ 3538 3539
+ 3536 3540
+ 3541 20
* 317 3128
+ 3543 3330
* 3332 486
* 3537 491
+ 3545 3546
+ 3544 3547
+ 3548 101
= 3542 3549
* 172 3128
+ 3551 3354
+ 507 3552
+ 3553 0
* 174 3128
+ 3555 3349
+ 515 3556
+ 3557 8
= 3554 3558
imp 3559 83
imp 188 3560
imp 3561 83
imp 3562 83
imp 3550 3563
imp 3564 83
imp 3565 83
imp 195 3566
imp 3567 83
imp 3568 83
imp 336 3569
imp 3570 83
imp 3571 83
imp 327 3572
imp 3573 83
imp 3574 83
all 3575
imp 3576 83
imp 3577 83
all 3578
imp 3579 83
imp 3580 83
all 3581
imp 3582 83
imp 3583 83
all 3584
imp 3585 83
imp 3586 83
all 3587
imp 3588 83
imp 3589 83
all 3590
imp 3591 83
imp 3592 83
all 3593
imp 3594 83
imp 3595 83
all 3596
imp 3597 83
imp 316 3598
imp 300 3599
imp 477 3600
all 3601
all 3602
all 3603
imp 3604 83
imp 472 3605
imp 3606 83
imp 3607 83
imp 248 3608
imp 3609 83
imp 3610 83
all 3611
imp 3612 83
imp 3613 83
all 3614
imp 3615 83
imp 3616 592
all 3617
all 3618
all 3619
all 3620
imp 446 3621
imp 441 3622
imp 3623 83
imp 3534 3624
imp 3625 83
imp 614 3522
imp 3627 83
imp 3628 83
imp 248 3629
imp 3630 83
imp 3631 83
all 3632
imp 3633 83
imp 3634 83
all 3635
imp 3636 83
imp 222 3637
imp 3616 639
all 3639
all 3640
all 3641
all 3642
imp 446 3643
imp 441 3644
imp 3645 83
imp 3638 3646
imp 3647 83
imp 3648 660
imp 3626 3649
imp 221 3650
all 3651
all 3652
all 3653
all 3654
all 3655
all 3656
all 3657
all 3658
all 3659
all 3660
all 3661
+ 2984 340
* 2986 347
+ 3664 3467
+ 3663 3665
+ 3666 20
+ 2992 358
* 2986 352
+ 3461 3669
+ 3668 3670
+ 3671 101
= 3667 3672
+ 3000 370
+ 368 3674
+ 3675 0
+ 3004 378
+ 376 3677
+ 3678 8
= 3676 3679
imp 3680 83
imp 188 3681
imp 3682 83
imp 3683 83
imp 3673 3684
imp 3685 83
imp 3686 83
imp 195 3687
imp 3688 83
imp 3689 83
imp 336 3690
imp 3691 83
imp 3692 83
imp 327 3693
imp 3694 83
imp 3695 83
all 3696
imp 3697 83
imp 3698 83
all 3699
imp 3700 83
imp 3701 83
all 3702
imp 3703 83
imp 3704 83
all 3705
imp 3706 83
imp 3707 83
all 3708
imp 3709 83
imp 3710 83
all 3711
imp 3712 83
imp 3713 83
all 3714
imp 3715 83
imp 3716 83
all 3717
imp 3718 83
imp 316 3719
imp 300 3720
imp 285 3721
all 3722
all 3723
all 3724
imp 3725 83
imp 278 3726
imp 3727 83
imp 3728 83
imp 248 3729
imp 3730 83
imp 3731 83
all 3732
imp 3733 83
imp 3734 83
all 3735
imp 3736 83
imp 222 3737
* 253 3332
+ 3739 481
v n47
* 3741 486
+ 3742 3546
+ 3740 3743
+ 3744 20
* 317 3332
+ 3746 497
* 3741 491
+ 3538 3748
+ 3747 3749
+ 3750 101
= 3745 3751
* 172 3332
+ 3753 509
+ 507 3754
+ 3755 0
* 174 3332
+ 3757 517
+ 515 3758
+ 3759 8
= 3756 3760
imp 3761 83
imp 188 3762
imp 3763 83
imp 3764 83
imp 3752 3765
imp 3766 83
imp 3767 83
imp 195 3768
imp 3769 83
imp 3770 83
imp 336 3771
imp 3772 83
imp 3773 83
imp 327 3774
imp 3775 83
imp 3776 83
all 3777
imp 3778 83
imp 3779 83
all 3780
imp 3781 83
imp 3782 83
all 3783
imp 3784 83
imp 3785 83
all 3786
imp 3787 83
imp 3788 83
all 3789
imp 3790 83
imp 3791 83
all 3792
imp 3793 83
imp 3794 83
all 3795
imp 3796 83
imp 3797 83
all 3798
imp 3799 83
imp 316 3800
imp 300 3801
imp 477 3802
all 3803
all 3804
all 3805
imp 3806 83
imp 472 3807
imp 3808 83
imp 3809 83
imp 248 3810
imp 3811 83
imp 3812 83
all 3813
imp 3814 83
imp 3815 83
all 3816
imp 3817 83
imp 3818 592
all 3819
all 3820
all 3821
all 3822
imp 446 3823
imp 441 3824
imp 3825 83
imp 3738 3826
imp 3827 83
imp 614 3726
imp 3829 83
imp 3830 83
imp 248 3831
imp 3832 83
imp 3833 83
all 3834
imp 3835 83
imp 3836 83
all 3837
imp 3838 83
imp 222 3839
imp 3818 639
all 3841
all 3842
all 3843
all 3844
imp 446 3845
imp 441 3846
imp 3847 83
imp 3840 3848
imp 3849 83
imp 3850 660
imp 3828 3851
imp 221 3852
all 3853
all 3854
all 3855
all 3856
all 3857
all 3858
all 3859
all 3860
all 3861
all 3862
all 3863
all 3864
* 3128 347
+ 3866 3669
+ 341 3867
+ 3868 20
* 3128 352
+ 3664 3870
+ 359 3871
+ 3872 101
= 3869 3873
imp 3874 386
imp 3875 83
imp 3876 83
imp 195 3877
imp 3878 83
imp 3879 83
imp 336 3880
imp 3881 83
imp 3882 83
imp 327 3883
imp 3884 83
imp 3885 83
all 3886
imp 3887 83
imp 3888 83
all 3889
imp 3890 83
imp 3891 83
all 3892
imp 3893 83
imp 3894 83
all 3895
imp 3896 83
imp 3897 83
all 3898
imp 3899 83
imp 3900 83
all 3901
imp 3902 83
imp 3903 83
all 3904
imp 3905 83
imp 3906 83
all 3907
imp 3908 83
imp 316 3909
imp 300 3910
imp 285 3911
all 3912
all 3913
all 3914
imp 3915 83
imp 278 3916
imp 3917 83
imp 3918 83
imp 248 3919
imp 3920 83
imp 3921 83
all 3922
imp 3923 83
imp 3924 83
all 3925
imp 3926 83
imp 222 3927
v n48
* 3929 486
+ 3930 3748
+ 482 3931
+ 3932 20
* 3929 491
+ 3742 3934
+ 498 3935
+ 3936 101
= 3933 3937
imp 3938 525
imp 3939 83
imp 3940 83
imp 195 3941
imp 3942 83
imp 3943 83
imp 336 3944
imp 3945 83
imp 3946 83
imp 327 3947
imp 3948 83
imp 3949 83
all 3950
imp 3951 83
imp 3952 83
all 3953
imp 3954 83
imp 3955 83
all 3956
imp 3957 83
imp 3958 83
all 3959
imp 3960 83
imp 3961 83
all 3962
imp 3963 83
imp 3964 83
all 3965
imp 3966 83
imp 3967 83
all 3968
imp 3969 83
imp 3970 83
all 3971
imp 3972 83
imp 316 3973
imp 300 3974
imp 477 3975
all 3976
all 3977
all 3978
imp 3979 83
imp 472 3980
imp 3981 83
imp 3982 83
imp 248 3983
imp 3984 83
imp 3985 83
all 3986
imp 3987 83
imp 3988 83
all 3989
imp 3990 83
imp 3991 592
all 3992
all 3993
all 3994
all 3995
imp 446 3996
imp 441 3997
imp 3998 83
imp 3928 3999
imp 4000 83
imp 614 3916
imp 4002 83
imp 4003 83
imp 248 4004
imp 4005 83
imp 4006 83
all 4007
imp 4008 83
imp 4009 83
all 4010
imp 4011 83
imp 222 4012
imp 3991 639
all 4014
all 4015
all 4016
all 4017
imp 446 4018
imp 441 4019
imp 4020 83
imp 4013 4021
imp 4022 83
imp 4023 660
imp 4001 4024
imp 221 4025
all 4026
all 4027
all 4028
all 4029
all 4030
all 4031
all 4032
all 4033
all 4034
all 4035
all 4036
all 4037
all 4038
* 3332 347
+ 4040 353
+ 341 4041
+ 4042 20
* 3332 352
+ 360 4044
+ 359 4045
+ 4046 101
= 4043 4047
imp 4048 386
imp 4049 83
imp 4050 83
imp 195 4051
imp 4052 83
imp 4053 83
imp 336 4054
imp 4055 83
imp 4056 83
imp 327 4057
imp 4058 83
imp 4059 83
all 4060
imp 4061 83
imp 4062 83
all 4063
imp 4064 83
imp 4065 83
all 4066
imp 4067 83
imp 4068 83
all 4069
imp 4070 83
imp 4071 83
all 4072
imp 4073 83
imp 4074 83
all 4075
imp 4076 83
imp 4077 83
all 4078
imp 4079 83
imp 4080 83
all 4081
imp 4082 83
imp 316 4083
imp 300 4084
imp 285 4085
all 4086
all 4087
all 4088
imp 4089 83
imp 278 4090
imp 4091 83
imp 4092 83
imp 248 4093
imp 4094 83
imp 4095 83
all 4096
imp 4097 83
imp 4098 83
all 4099
imp 4100 83
imp 222 4101
v n49
* 4103 486
+ 4104 492
+ 482 4105
+ 4106 20
* 4103 491
+ 499 4108
+ 498 4109
+ 4110 101
= 4107 4111
imp 4112 525
imp 4113 83
imp 4114 83
imp 195 4115
imp 4116 83
imp 4117 83
imp 336 4118
imp 4119 83
imp 4120 83
imp 327 4121
imp 4122 83
imp 4123 83
all 4124
imp 4125 83
imp 4126 83
all 4127
imp 4128 83
imp 4129 83
all 4130
imp 4131 83
imp 4132 83
all 4133
imp 4134 83
imp 4135 83
all 4136
imp 4137 83
imp 4138 83
all 4139
imp 4140 83
imp 4141 83
all 4142
imp 4143 83
imp 4144 83
all 4145
imp 4146 83
imp 316 4147
imp 300 4148
imp 477 4149
all 4150
all 4151
all 4152
imp 4153 83
imp 472 4154
imp 4155 83
imp 4156 83
imp 248 4157
imp 4158 83
imp 4159 83
all 4160
imp 4161 83
imp 4162 83
all 4163
imp 4164 83
imp 4165 592
all 4166
all 4167
all 4168
all 4169
imp 446 4170
imp 441 4171
imp 4172 83
imp 4102 4173
imp 4174 83
imp 614 4090
imp 4176 83
imp 4177 83
imp 248 4178
imp 4179 83
imp 4180 83
all 4181
imp 4182 83
imp 4183 83
all 4184
imp 4185 83
imp 222 4186
imp 4165 639
all 4188
all 4189
all 4190
all 4191
imp 446 4192
imp 441 4193
imp 4194 83
imp 4187 4195
imp 4196 83
imp 4197 660
imp 4175 4198
imp 221 4199
all 4200
all 4201
all 4202
all 4203
all 4204
all 4205
all 4206
all 4207
all 4208
all 4209
all 4210
all 4211
all 4212
all 4213
mp 679 913 913
spec 678 704 4215
spec 4214 1449 4216
spec 4039 281 4217
spec 3865 687 4218
spec 3662 1438 4219
spec 3460 262 4220
spec 3251 579 4221
spec 3108 249 4222
spec 2951 253 4223
spec 2771 317 4224
spec 2579 172 4225
spec 2381 174 4226
spec 2174 101 4227
spec 1967 20 4228
spec 1679 8 4229
spec 1437 0 4230
mp 1129 4231 913
mp 1127 4232 913
mp 905 4233 913
mp 660 1093 4234
intro 4235
s 326
+ 4237 0
= 4238 459
imp 4239 83
all 4240
imp 4241 83
+ 464 326
= 20 4243
imp 4244 83
all 4245
imp 4246 83
imp 4247 83
imp 4242 4248
imp 4249 83
imp 4250 1224
imp 4251 83
imp 4252 83
imp 248 4253
imp 4254 83
imp 4255 83
all 4256
imp 4257 83
imp 4258 83
all 4259
imp 4260 83
imp 131 4261
= 442 8
imp 4263 83
all 4264
imp 4265 83
s 253
* 4267 8
s 4268
= 456 4269
imp 4270 83
all 4271
imp 4272 83
* 0 4269
+ 4274 454
= 20 4275
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
imp 4273 4280
imp 4281 83
= 280 249
imp 4283 83
all 4284
imp 4285 83
imp 4286 1332
all 4287
all 4288
all 4289
imp 4290 83
imp 4282 4291
imp 4292 83
imp 4293 83
imp 248 4294
imp 4295 83
imp 4296 83
all 4297
imp 4298 83
imp 4299 83
all 4300
imp 4301 83
imp 650 83
imp 1406 4303
imp 4304 83
imp 4305 83
imp 1405 4306
imp 4307 83
imp 4308 83
imp 1404 4309
imp 4310 83
imp 4302 4311
all 4312
all 4313
all 4314
all 4315
imp 4266 4316
imp 1237 4317
imp 4318 83
imp 4262 4319
imp 4320 83
= 0 579
refl 249
law 4323
subst 4322 249 219 913 4324
* 279 8
s 4326
= 4238 4327
imp 4328 83
all 4329
imp 4330 83
* 0 4327
+ 4332 326
= 20 4333
imp 4334 83
all 4335
imp 4336 83
imp 4337 83
imp 4331 4338
imp 4339 83
= 280 317
imp 4341 83
all 4342
imp 4343 83
imp 4344 1219
all 4345
all 4346
all 4347
imp 4348 83
imp 4340 4349
imp 4350 83
imp 4351 83
imp 248 4352
imp 4353 83
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
imp 441 4360
= 442 249
imp 4362 83
all 4363
imp 4364 83
= 456 1452
imp 4366 83
all 4367
imp 4368 83
+ 1457 454
= 20 4370
imp 4371 83
all 4372
imp 4373 83
imp 4374 83
imp 4369 4375
imp 4376 83
imp 1470 1332
all 4378
all 4379
all 4380
imp 4381 83
imp 4377 4382
imp 4383 83
imp 4384 83
imp 248 4385
imp 4386 83
imp 4387 83
all 4388
imp 4389 83
imp 4390 83
all 4391
imp 4392 83
imp 4393 4311
all 4394
all 4395
all 4396
all 4397
imp 4365 4398
imp 131 4399
imp 4400 83
imp 4361 4401
imp 4402 83
= 0 262
refl 579
law 4405
subst 4404 579 218 913 4406
subst 4403 218 579 4407 913
subst 4321 219 249 4325 4408
mp 905 4236 4409
intro 4410
mp 682 913 913
intro 4412
intro 4413
mp 684 913 4414
intro 4415
dne 4416
mp 682 4411 4417
intro 4418
mp 681 913 913
intro 4420
intro 4421
mp 684 913 4422
intro 4423
dne 4424
mp 681 4419 4425
intro 4426
+ 579 219
= 4428 250
+ 249 579
= 1132 4430
* 249 0
= 4432 1
+ 579 262
= 1441 4434
+ 262 0
= 4436 1132
= 262 249
imp 1598 83
imp 4438 4439
imp 4440 83
imp 4437 4441
imp 4435 4442
imp 4433 4443
imp 1131 4444
+ 262 1438
= 1682 4446
+ 1438 0
+ 262 8
= 4448 4449
= 1438 8
imp 1885 83
imp 4451 4452
imp 4453 83
imp 4450 4454
imp 4447 4455
imp 188 4456
imp 1440 4457
all 4458
* 687 20
= 4460 1
+ 687 20
+ 1438 687
= 4462 4463
+ 687 0
+ 1438 8
= 4465 4466
= 687 8
imp 4468 198
imp 4469 83
imp 4467 4470
imp 4464 4471
imp 188 4472
imp 4461 4473
all 4474
all 4475
+ 281 20
+ 687 101
= 4477 4478
+ 281 0
+ 687 8
= 4480 4481
imp 4482 200
imp 4479 4483
imp 188 4484
imp 195 4485
all 4486
all 4487
all 4488
+ 1449 20
= 4490 175
+ 1449 0
= 4492 178
imp 4493 200
imp 4491 4494
imp 188 4495
imp 195 4496
all 4497
all 4498
all 4499
all 4500
spec 216 579 913
spec 4501 249 4502
spec 4489 579 4503
spec 4476 249 4504
spec 4459 218 4505
spec 4445 219 4506
mp 1129 4507 913
mp 221 4508 913
+ 0 262
= 4436 4510
spec 18 579 913
spec 4511 249 4512
mp 4431 4509 4513
mp 4429 4514 913
mp 685 4427 4515
intro 4516
intro 4517
intro 4518
intro 4519
intro 4520
intro 4521
intro 4522
intro 4523
intro 4524
intro 4525
intro 4526
gen 4527
gen 4528
gen 4529
gen 4530
gen 4531
gen 4532
gen 4533
gen 4534
gen 4535
gen 4536
gen 4537
gen 4538
gen 4539
gen 4540
gen 4541
gen 4542
gen 4543
gen 4544
intro 4545
intro 4546
intro 913
mp 680 4547 4548
intro 4549
+ 101 174
+ 20 172
= 4551 4552
* 174 101
= 4554 1
= 70 1
+ 174 0
= 4557 328
= 174 20
= 101 0
imp 4560 83
imp 4559 4561
imp 4562 83
imp 4558 4563
imp 4556 4564
imp 4555 4565
* 172 174
= 4567 1
imp 179 654
imp 188 4569
imp 4568 4570
all 4571
* 317 20
= 4573 1
= 1006 21
= 317 8
imp 4576 198
imp 4577 83
imp 4575 4578
imp 188 4579
imp 4574 4580
all 4581
all 4582
spec 206 101 913
spec 4583 20 4584
spec 4572 8 4585
spec 4566 0 4586
mp 195 4587 913
mp 188 4588 913
mp 163 4589 913
intro 4590
+ 101 317
= 1026 4592
= 1006 173
imp 4594 4558
imp 4593 4595
+ 172 317
+ 174 253
= 4597 4598
+ 253 0
= 4600 906
imp 4601 179
imp 4599 4602
all 4603
+ 317 20
+ 172 219
= 4605 4606
+ 219 0
= 4608 21
+ 172 8
= 1006 4610
imp 4609 4611
imp 4607 4612
all 4613
all 4614
= 920 986
imp 163 4601
imp 4616 4617
all 4618
all 4619
all 4620
+ 219 20
= 4622 175
= 4608 178
imp 163 4624
imp 4623 4625
all 4626
all 4627
all 4628
all 4629
spec 186 101 913
spec 4630 20 4631
spec 4621 172 4632
spec 4615 174 4633
spec 4604 8 4634
spec 4596 0 4635
mp 4553 4636 913
mp 179 4637 913
mp 163 4591 4638
intro 4639
= 1006 321
= 1026 1027
imp 4641 4642
+ 8 317
+ 0 253
= 4644 4645
imp 4601 4646
all 4647
+ 0 219
= 164 4649
imp 4609 4650
all 4651
all 4652
spec 170 172 913
spec 4653 174 4654
spec 4648 101 4655
spec 4643 20 4656
mp 176 4657 913
mp 4553 4640 4658
intro 4659
intro 4660
intro 4661
intro 4662
gen 4663
gen 4664
gen 4665
gen 4666
gen 4667
gen 4668
mp 217 4550 4669
intro 4670
= 101 1
imp 4672 83
imp 189 83
= 20 1
= 178 0
= 45 20
= 0 101
refl 20
law 4679
subst 4678 20 1 913 4680
spec 6 8 913
subst 4677 1 20 4681 4682
subst 4676 21 8 4683 913
= 174 4557
subst 1008 0 1 913 1014
+ 174 1
= 0 4687
+ 101 1
spec 3 101 913
refl 4689
law 4691
subst 4688 4689 101 4690 4692
subst 4685 1 0 4686 4693
subst 651 102 8 4684 4694
mp 196 913 4695
subst 4560 1 0 4686 913
mp 197 4696 4697
intro 4698
intro 4699
= 64 1
spec 192 0 913
spec 191 8 4702
mp 4701 4703 913
mp 4674 4704 913
intro 4705
* 8 20
= 4707 0
spec 66 0 913
spec 65 8 4709
subst 4708 59 1 913 4710
mp 4701 4706 4711
mp 131 4700 4712
intro 4713
* 20 101
= 4715 1
* 101 0
= 4717 1
imp 132 4672
imp 4718 4719
spec 192 20 913
spec 4720 101 4721
mp 4716 4722 913
mp 4673 4723 913
intro 4724
* 101 174
= 4726 0
* 0 101
= 4717 4728
spec 66 20 913
spec 4729 101 4730
subst 4727 194 1 913 4731
mp 4716 4725 4732
mp 4675 4714 4733
mp 200 913 4734
intro 4735
= 165 1
spec 150 0 913
spec 149 101 4738
mp 4737 4739 913
mp 4672 913 4740
intro 4741
dne 4742
intro 4743
+ 8 174
= 4745 0
= 45 1
= 5 1
subst 1017 8 1 913 1023
spec 3 1 913
subst 4748 1 8 4749 4750
subst 4747 1 20 4681 4751
subst 4676 21 1 4752 913
spec 18 0 913
spec 17 101 4754
subst 4746 102 1 4753 4755
mp 4737 4744 4756
intro 4757
mp 4675 4758 4733
mp 200 913 4759
intro 4760
mp 4674 4736 4761
intro 4762
dne 4763
mp 200 913 4764
intro 4765
= 21 1
= 102 1
imp 4768 131
spec 150 20 913
spec 4769 8 4770
mp 4767 4771 913
mp 189 913 4772
intro 4773
dne 4774
intro 4775
= 328 0
= 16 1
= 0 174
refl 101
law 4780
subst 4779 101 1 913 4781
subst 4748 1 0 4686 4750
subst 4778 1 101 4782 4783
= 0 178
refl 102
law 4786
subst 4785 102 21 913 4787
subst 4777 102 1 4784 4788
mp 4767 4776 4789
intro 4790
mp 131 4791 4712
mp 200 913 4792
intro 4793
subst 651 1 8 4749 913
mp 196 913 4795
= 16 8
spec 6 0 913
subst 4797 1 101 4782 4798
subst 4777 102 0 4799 4788
= 101 102
= 0 4689
+ 20 1
spec 3 20 913
refl 4803
law 4805
subst 4802 4803 20 4804 4806
subst 4801 1 8 4749 4807
subst 4560 21 0 4800 4808
mp 197 4796 4809
intro 4810
mp 200 913 4811
intro 4812
mp 4674 4794 4813
intro 4814
dne 4815
mp 200 913 4816
intro 4817
mp 4673 4766 4818
intro 4819
dne 4820
intro 4821
intro 4822
intro 4823
gen 4824
gen 4825
gen 4826
gen 4827
mp 207 4671 4828
intro 4829
spec 138 0 913
mp 132 4831 913
* 1 133
= 152 4833
* 101 133
= 4835 4833
imp 4836 4672
* 174 133
= 4838 153
imp 4839 630
all 4840
spec 161 20 913
spec 4841 1 4842
spec 4837 0 4843
mp 4834 4844 913
intro 4845
* 101 9
= 4847 0
= 194 0
* 1 9
= 0 4850
spec 52 133 913
refl 4833
law 4853
subst 4851 4833 1 4852 4854
subst 4849 1 4833 4855 913
= 4847 4717
subst 1017 8 133 913 1023
refl 152
law 4859
subst 4857 133 8 4858 4860
subst 4848 69 4833 4856 4861
mp 4834 4846 4862
mp 4675 913 4863
intro 4864
gen 4865
mp 136 4832 4866
intro 4867
dne 4868
intro 4869
intro 4870
gen 4871
gen 4872
mp 193 4830 4873
intro 4874
+ 177 328
+ 178 328
= 4876 4877
= 915 977
= 906 173
imp 4879 4880
= 927 11
= 920 8
imp 4882 4883
all 4884
spec 43 177 913
spec 4885 178 4886
spec 4881 328 4887
mp 4878 4888 913
intro 4889
+ 906 175
= 4891 0
+ 173 102
+ 986 178
= 4894 0
+ 175 21
+ 321 328
= 4897 0
+ 20 4551
+ 8 4899
+ 173 175
= 0 4901
= 4901 0
+ 20 101
+ 4745 4904
+ 4552 4551
= 4906 0
+ 174 4904
+ 8 4908
+ 172 4551
+ 20 4910
= 4911 28
= 4910 0
+ 20 175
+ 101 321
= 4915 102
+ 0 172
= 177 4917
spec 18 174 913
spec 4918 101 4919
refl 4914
law 4921
subst 4916 175 4551 4920 4922
+ 172 102
+ 101 177
= 4924 4925
+ 317 11
+ 8 1006
= 4927 4928
all 4929
spec 37 174 913
spec 4930 20 4931
spec 4926 101 4932
subst 4913 4914 4899 4923 4933
refl 4909
law 4935
subst 4912 4908 4899 4934 4936
+ 4552 0
+ 20 177
= 4938 4939
+ 101 8
+ 4941 0
+ 101 11
= 4942 4943
all 4944
spec 26 8 913
spec 4945 174 4946
spec 4940 4904 4947
subst 4907 4909 4900 4937 4948
+ 4745 328
+ 4552 175
= 4951 4938
+ 0 174
= 4557 4953
spec 18 101 913
spec 4954 20 4955
refl 4950
law 4957
subst 4952 328 4904 4956 4958
+ 0 175
= 4901 4960
spec 4918 8 4919
refl 4877
law 4963
subst 4961 178 4745 4962 4964
subst 4903 4950 4905 4959 4965
subst 4903 4905 4900 4949 4966
subst 4902 4877 4900 4967 4964
+ 4551 164
+ 1026 4904
= 4970 0
+ 20 174
+ 8 4972
+ 101 4973
+ 101 172
+ 20 4975
+ 174 4976
= 4977 0
+ 101 4972
+ 8 4979
+ 174 4975
+ 20 4981
= 4982 28
+ 174 102
+ 101 4557
= 4984 4985
+ 172 11
+ 8 177
= 4987 4988
all 4989
spec 37 101 913
spec 4990 20 4991
spec 4986 174 4992
refl 4980
law 4994
subst 4983 4979 4899 4993 4995
+ 174 28
+ 20 4557
= 4997 4998
spec 4990 8 4991
spec 4999 4972 5000
subst 4978 4980 4900 4996 5001
+ 174 164
+ 101 5003
+ 172 4904
+ 174 5005
= 5006 4557
= 5005 0
+ 174 20
+ 8 5009
+ 20 1372
= 5011 28
spec 4918 20 4919
refl 5010
law 5014
subst 5012 5009 4972 5013 5015
+ 172 28
= 5017 4939
spec 4930 8 4931
spec 5018 20 5019
subst 5008 5010 4973 5016 5020
refl 5004
law 5022
subst 5007 5003 4973 5021 5023
+ 1026 0
+ 174 177
= 5025 5026
+ 4610 0
= 5028 4987
all 5029
spec 26 101 913
spec 5030 174 5031
spec 5027 164 5032
subst 4971 5004 4974 5024 5033
subst 4971 4974 4900 5002 5034
+ 4551 21
+ 1026 328
= 5037 5025
= 102 165
spec 18 20 913
spec 5039 8 5040
refl 5036
law 5042
subst 5038 21 164 5041 5043
+ 0 328
= 4897 5045
refl 4896
law 5047
subst 5046 175 4551 4920 5048
subst 4898 5036 4969 5044 5049
subst 4898 4969 4900 5035 5050
subst 4898 4900 4877 4968 5051
+ 0 178
= 5053 4897
= 0 986
refl 173
law 5056
subst 5055 173 175 913 5057
+ 321 0
= 5059 4897
subst 5060 21 102 4788 5048
subst 5054 175 173 5058 5061
subst 4895 4896 4877 5052 5062
+ 0 4976
= 0 4894
+ 4552 165
+ 4592 4745
= 5067 0
+ 0 4975
+ 20 5069
+ 8 102
= 4943 5071
+ 174 11
+ 8 4557
= 5073 5074
all 5075
spec 37 20 913
spec 5076 0 5077
spec 5072 4975 5078
+ 172 165
+ 20 5080
+ 317 4745
+ 101 5082
= 5083 102
= 5082 0
+ 0 1372
+ 317 174
+ 8 5087
= 5088 11
spec 1028 101 1029
refl 5086
law 5091
subst 5089 1372 4975 5090 5092
+ 253 11
+ 8 4600
= 5094 5095
all 5096
spec 37 172 913
spec 5097 0 5098
spec 4929 101 5099
subst 5085 5086 5069 5093 5100
refl 5081
law 5102
subst 5084 5080 5069 5101 5103
+ 4592 0
+ 101 1006
= 5105 5106
+ 178 0
= 5108 5073
all 5109
spec 26 20 913
spec 5110 172 5111
spec 5107 165 5112
subst 5068 5081 5070 5104 5113
subst 5068 5070 5064 5079 5114
+ 4552 102
+ 4592 178
= 5117 5105
spec 4954 0 4955
refl 5116
law 5120
subst 5118 102 165 5119 5121
= 4894 5053
spec 1028 20 1029
refl 4893
law 5125
subst 5123 173 4552 5124 5126
subst 4895 5116 5066 5122 5127
subst 4895 5066 5064 5115 5128
subst 5065 4893 5064 5129 5126
+ 4917 4904
+ 4644 4551
= 5132 0
+ 0 5005
+ 317 4551
+ 8 5135
= 5136 11
= 5135 0
+ 101 5087
= 5139 102
refl 5011
law 5141
subst 5140 1372 4975 5090 5142
+ 317 102
= 5144 5106
spec 5097 20 5098
spec 5145 101 5146
subst 5138 5011 4976 5143 5147
refl 5134
law 5149
subst 5137 5005 4976 5148 5150
+ 4644 0
= 5152 4928
spec 26 0 913
spec 25 172 5154
spec 5153 4904 5155
subst 5133 5134 5064 5151 5156
+ 4917 328
+ 4644 175
= 5159 5152
refl 5158
law 5161
subst 5160 328 4904 4956 5162
= 4891 4960
spec 1028 0 1029
refl 4876
law 5166
subst 5164 177 4917 5165 5167
subst 4892 5158 5131 5163 5168
subst 4892 5131 5064 5157 5169
subst 4892 5064 4893 5130 5170
subst 4892 4893 4877 5063 5171
mp 4878 4890 5172
intro 5173
intro 5174
gen 5175
gen 5176
gen 5177
gen 5178
gen 5179
gen 5180
mp 187 4875 5181
intro 5182
= 4904 0
subst 4777 102 165 5119 4788
= 0 328
refl 21
law 5187
subst 5186 21 164 5041 5188
subst 5184 21 165 5185 5189
intro 5190
gen 5191
gen 5192
gen 5193
gen 5194
mp 171 5183 5195
intro 5196
imp 106 83
= 153 152
= 28 101
imp 5200 83
all 5201
imp 5202 83
= 102 174
imp 5204 83
all 5205
imp 5206 83
= 152 4835
= 20 101
imp 5208 5209
imp 5207 5210
= 4557 20
imp 5212 83
all 5213
imp 5214 83
= 4835 153
imp 5216 196
imp 5215 5217
all 5218
spec 158 8 913
spec 5219 20 5220
spec 5211 0 5221
= 4557 8
imp 5223 83
all 5224
imp 5225 83
imp 5226 83
= 11 174
imp 5228 83
all 5229
imp 5230 83
imp 5227 5231
spec 146 20 913
spec 5232 8 5233
mp 5198 5234 913
mp 5203 5222 5235
= 0 4847
subst 5237 152 153 913 4860
mp 5199 5236 5238
subst 1017 8 20 5239 1023
mp 40 913 5240
intro 5241
= 4557 101
imp 5243 83
all 5244
imp 5245 83
= 4835 152
= 101 20
imp 5247 5248
imp 5246 5249
= 177 20
imp 5251 83
all 5252
imp 5253 83
imp 5254 4840
all 5255
spec 158 20 913
spec 5256 8 5257
spec 5250 0 5258
mp 106 5259 913
mp 154 5260 913
mp 40 913 5261
intro 5262
mp 5198 5242 5263
intro 5264
dne 5265
intro 5266
gen 5267
gen 5268
gen 5269
mp 162 5197 5270
intro 5271
* 0 9
= 5273 1
add0 101
law 5275
subst 4688 4689 101 5276 4692
subst 4685 1 0 4686 5277
subst 651 102 20 913 5278
intro 5279
+ 64 0
= 5281 1
+ 4707 0
= 5283 1
imp 5284 131
spec 150 64 913
spec 5285 0 5286
+ 4707 8
= 5288 0
* 8 116
= 0 5290
mulS 0 8
law 5292
refl 5273
law 5294
subst 5291 5273 5281 5293 5295
subst 5289 5273 1 913 5296
mp 5282 5287 5297
mp 131 5280 5298
intro 5299
+ 4847 5273
+ 4847 1
= 5301 5302
+ 0 5290
= 5304 2
= 5290 1
imp 5305 5306
* 20 279
+ 0 5308
= 5309 16
= 5308 8
imp 5310 5311
all 5312
spec 49 5273 913
spec 5313 1 5314
spec 5307 4847 5315
* 174 116
+ 5317 5290
= 5318 0
* 102 9
* 178 116
= 5321 0
* 20 9
* 101 116
= 5324 0
+ 5317 1
= 0 5326
add0 4847
law 5328
refl 5302
law 5330
subst 5327 5302 4847 5329 5331
= 0 5317
refl 4847
law 5334
subst 5333 4847 5323 913 5335
subst 5325 4847 5302 5332 5336
* 0 116
= 5321 5338
refl 5320
law 5340
subst 5339 102 20 913 5341
subst 5322 5323 5302 5337 5342
* 8 101
+ 5344 101
+ 64 5345
+ 0 5346
= 0 5321
+ 54 8
* 165 5349
+ 54 20
* 4745 5351
= 5352 0
+ 0 64
+ 5354 5345
+ 8 4707
+ 5356 0
+ 8 5283
= 5357 5358
spec 25 64 5154
spec 5359 5345 5360
* 0 5349
* 101 5349
+ 5362 5363
* 8 5351
* 174 5351
+ 5365 5366
= 5367 0
+ 5354 5363
+ 5356 5366
= 5370 5357
= 5366 0
+ 101 5344
spec 4954 5344 4955
* 101 54
* 101 8
+ 5375 5376
* 174 54
* 174 20
+ 5378 5379
= 5380 0
+ 101 5376
+ 174 5379
= 5383 4557
* 174 0
* 0 174
= 5385 5386
spec 66 101 913
spec 5387 8 5388
refl 5382
law 5390
subst 5384 5376 5344 5389 5391
+ 0 5379
= 5380 5393
spec 56 101 913
refl 5377
law 5396
subst 5394 5375 101 5395 5397
subst 5381 5382 5373 5392 5398
* 174 442
+ 5378 5385
= 5400 5401
* 172 11
* 172 8
* 172 0
+ 5404 5405
= 5403 5406
all 5407
spec 74 101 913
spec 5408 54 5409
spec 5402 8 5410
subst 5372 5377 5373 5399 5411
subst 5372 5373 5345 5374 5412
refl 5369
law 5414
subst 5371 5363 5345 5413 5415
+ 0 5366
= 5367 5417
= 5365 0
+ 55 64
* 8 54
+ 5421 4707
+ 0 4707
= 5422 5423
spec 56 0 913
refl 5420
law 5426
subst 5424 55 0 5425 5427
* 8 442
+ 5421 59
= 5429 5430
spec 74 0 913
spec 73 54 5432
spec 5431 8 5433
subst 5419 5420 5354 5428 5434
refl 5364
law 5436
subst 5418 5362 5354 5435 5437
subst 5368 5369 5355 5416 5438
* 4745 0
+ 59 5385
= 5440 5441
spec 80 0 913
spec 79 101 5443
spec 5442 5349 5444
subst 5353 5364 5355 5439 5445
subst 5353 5355 5347 5361 5446
* 165 9
* 4745 116
= 5449 5440
= 116 0
+ 8 54
= 28 45
spec 18 8 913
spec 5453 54 5454
+ 20 54
= 0 5456
= 5456 0
+ 8 1
s 5459
s 4803
= 5461 133
add0 8
law 5463
refl 5460
law 5465
subst 5462 5459 8 5464 5466
addS 8 1
law 5468
subst 5458 5460 9 5467 5469
refl 5452
law 5471
subst 5457 5452 9 5470 5472
subst 5451 5452 5349 5455 5473
refl 5448
law 5475
subst 5450 9 5349 5474 5476
subst 5339 102 165 5119 5341
subst 5322 5448 5350 5477 5478
subst 5322 5350 5347 5447 5479
subst 5348 5320 5347 5480 5341
+ 5345 5354
* 20 174
+ 5483 174
+ 5484 5356
= 5485 0
+ 64 101
+ 0 5487
+ 5344 5488
+ 4707 174
+ 8 5490
+ 5483 5491
= 5492 0
+ 5344 5487
+ 0 5494
+ 5483 5490
+ 8 5496
= 5497 11
+ 5483 5283
+ 5483 0
+ 4707 5500
= 5499 5501
* 101 172
+ 5503 11
+ 5503 0
+ 8 5505
= 5504 5506
all 5507
spec 37 5344 913
spec 5508 64 5509
spec 5502 101 5510
refl 5495
law 5512
subst 5498 5494 5346 5511 5513
+ 5483 11
+ 8 5500
= 5515 5516
spec 5508 0 5509
spec 5517 5487 5518
subst 5493 5495 5347 5514 5519
+ 101 5354
+ 5344 5521
+ 174 5356
+ 5483 5523
= 5524 5500
= 5523 0
+ 101 64
+ 0 5527
+ 174 4707
+ 8 5529
= 5530 11
spec 4954 64 4955
refl 5528
law 5533
subst 5531 5527 5487 5532 5534
spec 4990 0 4991
spec 5075 64 5536
subst 5526 5528 5488 5535 5537
refl 5522
law 5539
subst 5525 5521 5488 5538 5540
+ 5484 0
+ 5483 4557
= 5542 5543
+ 5503 8
+ 5545 0
= 5546 5504
all 5547
spec 26 5344 913
spec 5548 101 5549
spec 5544 5354 5550
subst 5486 5522 5489 5541 5551
subst 5486 5489 5347 5520 5552
+ 5345 5273
+ 5484 5290
= 5555 5542
= 5290 0
= 5290 59
subst 5558 9 5349 5474 5295
subst 5557 5362 5354 5435 5559
refl 5554
law 5561
subst 5556 5273 5354 5560 5562
= 5318 5304
= 5317 0
= 5317 5385
subst 5566 9 5349 5474 5335
subst 5565 5363 5345 5413 5567
refl 5301
law 5569
subst 5564 4847 5345 5568 5570
subst 5319 5554 5482 5563 5571
subst 5319 5482 5347 5553 5572
subst 5319 5347 5320 5481 5573
subst 5319 5320 5302 5343 5574
mp 5303 5316 5575
mp 5274 5300 5576
mp 5248 913 5577
intro 5578
gen 5579
mp 105 913 5580
intro 5581
dne 5582
intro 5583
intro 5584
gen 5585
gen 5586
gen 5587
mp 159 5272 5588
intro 5589
+ 8 133
= 5591 1
= 133 1
imp 5592 5593
imp 149 5594
all 5595
= 2 1
= 1 1
imp 5597 5598
ind 149
refl 1
law 5601
intro 5602
mp 5599 5600 5603
= 12 1
nz 11
law 5606
s 21
= 5608 0
+ 20 9
= 0 5610
addS 8 0
law 5612
refl 5591
law 5614
subst 5611 5591 12 5613 5615
subst 5609 5591 1 913 5616
mp 5605 5607 5617
intro 5618
dne 5619
intro 5620
intro 5621
gen 5622
mp 5596 5604 5623
gen 5624
mp 151 5590 5625
intro 5626
= 117 8
imp 5628 83
all 5629
imp 5630 83
imp 5631 83
= 11 116
imp 5633 83
all 5634
imp 5635 83
imp 5632 5636
all 5637
imp 146 5638
all 5639
imp 91 83
imp 148 83
all 5642
imp 5643 83
imp 5641 5644
all 5645
ind 146
spec 91 0 913
mp 91 913 5648
intro 5649
dne 5650
intro 5651
gen 5652
mp 5646 5647 5653
= 28 279
imp 5655 83
all 5656
imp 5657 83
s 174
= 11 5659
imp 5660 83
all 5661
imp 5662 83
= 11 101
imp 5664 83
all 5665
imp 5666 83
spec 123 0 913
spec 122 20 5668
imp 110 83
spec 5232 0 913
= 280 20
imp 5672 83
all 5673
imp 5674 83
+ 5659 0
= 5676 8
imp 5677 83
all 5678
imp 5679 83
= 5676 9
imp 5681 83
all 5682
imp 5683 83
imp 5226 5684
spec 123 20 913
spec 5685 0 5686
mp 110 5687 913
subst 5680 133 8 4858 5688
mp 5675 913 5689
intro 5690
mp 5670 5671 5691
mp 5667 5669 5692
subst 5663 133 8 4858 5693
mp 5658 913 5694
intro 5695
gen 5696
mp 136 4832 5697
intro 5698
dne 5699
mp 5636 913 5700
intro 5701
= 11 279
imp 5703 83
all 5704
imp 5705 83
spec 91 9 913
subst 5706 1 0 4686 5707
mp 5636 913 5708
intro 5709
mp 132 5702 5710
intro 5711
dne 5712
intro 5713
gen 5714
intro 5715
gen 5716
mp 5640 5654 5717
mp 147 5627 5718
intro 5719
imp 5593 83
= 9 133
imp 5722 83
all 5723
imp 5724 83
imp 5721 5725
imp 138 5726
all 5727
imp 5598 83
= 1 133
imp 5730 83
all 5731
imp 5732 83
imp 5729 5733
ind 138
mp 5598 913 5602
intro 5736
dne 5737
intro 5738
mp 5734 5735 5739
= 133 133
spec 5723 0 913
refl 133
law 5743
mp 5741 5742 5744
intro 5745
intro 5746
intro 5747
gen 5748
mp 5728 5740 5749
mp 139 5720 5750
intro 5751
nz 0
law 5753
= 5591 5459
+ 0 9
= 5756 2
= 9 1
imp 5757 5758
+ 0 116
= 5760 16
= 116 8
imp 5761 5762
all 5763
spec 49 133 913
spec 5764 1 5765
spec 5759 8 5766
= 5610 0
+ 116 8
= 5769 0
= 0 4803
refl 5459
law 5772
subst 5771 5459 8 5464 5773
subst 5770 8 5459 5774 913
+ 54 16
= 0 5769
+ 5349 0
+ 5351 8
= 5779 0
+ 54 11
+ 54 21
= 5782 442
spec 5453 0 5454
refl 5781
law 5785
subst 5783 11 16 5784 5786
+ 5351 0
+ 54 28
= 5788 5789
= 5778 5781
all 5791
spec 26 54 913
spec 5792 8 5793
spec 5790 0 5794
subst 5780 5781 5776 5787 5795
= 5769 16
refl 10
law 5798
subst 5797 9 5349 5474 5799
subst 5770 5778 5776 5796 5800
subst 5777 10 5776 5801 5799
+ 8 442
+ 20 5349
= 5804 0
+ 20 442
= 5806 5789
all 5072
spec 37 8 913
spec 5808 54 5809
spec 5807 0 5810
subst 5805 5781 5776 5787 5811
= 5610 28
= 9 0
+ 0 54
spec 17 54 4754
= 0 5452
= 5452 0
s 2
= 5460 133
add0 0
law 5821
refl 5819
law 5823
subst 5820 2 0 5822 5824
addS 0 1
law 5826
subst 5818 5819 133 5825 5827
refl 5815
law 5829
subst 5817 5815 133 5828 5830
subst 5814 5815 442 5816 5831
subst 5813 133 442 5832 5615
subst 5768 5803 5776 5812 5833
subst 5768 5776 10 5802 5834
subst 5768 10 5459 5775 5835
mp 5755 5767 5836
mp 5593 5754 5837
mp 83 913 5838
intro 5839
gen 5840
mp 127 913 5841
intro 5842
dne 5843
intro 5844
gen 5845
mp 130 5752 5846
intro 5847
= 280 116
imp 5849 83
all 5850
imp 5851 83
spec 5850 0 913
+ 279 8
= 5854 133
= 0 4941
refl 28
law 5857
subst 5856 28 8 913 5858
subst 1017 8 28 5859 1023
= 5854 0
+ 54 45
s 28
s 4941
= 0 5864
= 5864 0
+ 45 54
+ 8 101
+ 5868 54
= 5869 0
+ 0 5351
= 5803 5781
spec 37 0 913
spec 36 54 5873
spec 5872 20 5874
+ 0 5456
+ 101 54
+ 8 5877
= 5878 11
spec 5039 54 5040
refl 5876
law 5881
subst 5879 5456 5351 5880 5882
+ 5868 0
= 5884 5071
spec 25 20 5154
spec 5885 54 5886
subst 5870 5876 5871 5883 5887
subst 5870 5871 5862 5875 5888
s 45
= 0 5869
+ 45 1
s 5892
+ 5868 1
s 5894
= 5895 133
add0 45
law 5897
refl 5893
law 5899
subst 5896 5892 45 5898 5900
addS 45 1
law 5902
subst 5870 5893 5890 5901 5903
refl 5867
law 5905
subst 5891 5867 5890 5904 5906
= 5864 133
spec 5039 0 5040
refl 5863
law 5910
subst 5908 28 45 5909 5911
subst 5866 5890 5867 5907 5912
subst 5866 5867 5862 5889 5913
subst 5865 5863 5862 5914 5911
+ 54 101
+ 5916 8
= 5917 0
+ 54 4941
= 5919 442
refl 5789
law 5921
subst 5920 28 45 5909 5922
+ 5916 0
+ 54 102
= 5924 5925
spec 5792 20 5793
spec 5926 0 5927
subst 5918 5789 5862 5923 5928
= 5854 16
= 279 0
= 0 5877
= 5877 0
s 4689
= 5934 133
add0 20
law 5936
refl 5461
law 5938
subst 5935 4803 20 5937 5939
addS 20 1
law 5941
subst 5933 5461 116 5940 5942
refl 5456
law 5944
subst 5932 5456 116 5943 5945
subst 5931 5456 5351 5880 5946
refl 117
law 5948
subst 5930 116 5351 5947 5949
subst 5861 5788 5862 5929 5950
subst 5861 5862 5863 5915 5951
subst 5855 28 8 5860 5952
mp 118 5853 5953
intro 5954
mp 5852 913 5955
intro 5956
gen 5957
mp 96 913 5958
intro 5959
dne 5960
intro 5961
gen 5962
gen 5963
mp 124 5848 5964
intro 5965
= 177 101
imp 5967 83
all 5968
imp 5969 83
= 5073 20
spec 5968 11 913
+ 172 21
= 5973 0
subst 4785 102 20 913 4787
subst 4678 20 102 5975 4680
= 5973 16
= 0 173
refl 178
law 5979
subst 5978 178 101 913 5980
subst 4779 101 178 5981 4781
+ 0 4745
+ 173 8
= 0 5984
= 5984 0
+ 4745 0
+ 4552 8
= 5988 0
+ 8 4953
spec 5808 0 5809
spec 35 174 5991
+ 20 4610
= 5993 28
spec 4918 0 4919
refl 5074
law 5996
subst 5994 4557 4953 5995 5997
spec 4940 0 4947
subst 5989 5074 5990 5998 5999
subst 5989 5990 5983 5992 6000
= 5984 16
refl 5108
law 6003
subst 6002 178 4745 4962 6004
subst 5986 5987 5983 6001 6005
subst 5985 5108 5983 6006 6004
+ 174 16
+ 172 164
= 6009 0
+ 8 173
= 6011 11
refl 5053
law 6013
subst 6012 178 4745 4962 6014
spec 4930 0 4931
spec 4989 8 6016
subst 6010 5053 5983 6015 6017
= 5973 177
refl 5073
law 6020
subst 6019 11 16 5784 6021
subst 5974 6008 5983 6018 6022
subst 5974 5983 5108 6007 6023
subst 5977 178 101 5982 6024
subst 5974 102 20 5976 6025
mp 5971 5972 6026
intro 6027
mp 5970 913 6028
intro 6029
gen 6030
mp 105 913 6031
intro 6032
dne 6033
mp 5215 913 6034
intro 6035
gen 6036
mp 105 913 6037
intro 6038
dne 6039
intro 6040
intro 6041
gen 6042
gen 6043
gen 6044
mp 115 5966 6045
intro 6046
= 5459 0
spec 95 1 913
= 4803 0
subst 6050 8 0 913 5464
mp 6048 6049 6051
intro 6052
intro 6053
gen 6054
gen 6055
mp 100 6047 6056
intro 6057
spec 89 0 913
mp 6 6059 4798
intro 6060
gen 6061
mp 92 6058 6062
intro 6063
spec 84 1 913
mp 3 6065 5822
intro 6066
gen 6067
mp 87 6064 6068
intro 6069
* 328 8
= 6071 0
* 0 21
* 8 328
= 6074 0
* 0 20
+ 6076 64
+ 5344 4707
= 6078 0
+ 70 64
+ 5376 4707
+ 5376 0
= 6081 6082
refl 6080
law 6084
subst 6083 64 59 4710 6085
= 6078 5423
spec 65 20 4709
refl 6077
law 6089
subst 6087 6076 70 6088 6090
subst 6079 6080 77 6086 6091
* 8 102
+ 5344 59
= 6093 6094
spec 73 20 5432
spec 6095 8 6096
subst 6075 6077 77 6092 6097
* 328 0
* 0 328
= 6099 6100
spec 66 21 913
spec 6101 0 6102
subst 6072 6073 77 6098 6103
gen 6104
gen 6105
gen 6106
mp 81 6070 6107
intro 6108
* 20 5591
+ 69 152
= 6110 6111
imp 72 6112
all 6113
* 8 2
* 8 1
+ 59 6116
= 6115 6117
ind 72
* 20 5459
= 6120 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6124 6125
* 20 1
= 0 6127
mul0 8
law 6129
refl 6116
law 6131
subst 6128 6116 1 6130 6132
refl 6123
law 6134
subst 6126 1 6116 6133 6135
= 0 6124
add0 59
law 6138
subst 6137 6123 59 6139 6135
subst 6122 6123 6117 6136 6140
= 6120 70
refl 6115
law 6143
subst 6142 2 0 5822 6144
subst 6121 59 6117 6141 6145
mp 6118 6119 6146
* 101 5610
= 6148 0
* 20 12
* 101 5608
= 6151 0
+ 68 20
* 101 21
+ 6154 101
= 6155 0
+ 71 20
+ 194 5376
+ 6158 101
= 6159 0
+ 70 20
+ 69 6161
+ 5376 101
+ 194 6163
+ 194 0
= 6164 6165
mulS 20 0
law 6167
subst 5237 152 6161 6168 4860
refl 6162
law 6170
subst 6166 6161 152 6169 6171
+ 6158 0
+ 194 6082
= 6173 6174
+ 4554 8
+ 6176 0
+ 4554 11
= 6177 6178
all 6179
spec 26 69 913
spec 6180 70 6181
spec 6175 20 6182
subst 6160 6162 6111 6172 6183
= 6155 165
refl 6153
law 6186
subst 6185 68 71 913 6187
subst 6156 6157 6111 6184 6188
mulS 20 11
law 6190
subst 6152 6153 6111 6189 6191
= 6148 4717
refl 6110
law 6194
subst 6193 5591 12 5613 6195
subst 6149 6150 6111 6192 6196
intro 6197
gen 6198
mp 6114 6147 6199
gen 6200
gen 6201
mp 75 6109 6202
intro 6203
* 133 8
= 153 6205
imp 65 6206
all 6207
* 0 1
= 6209 51
ind 65
= 6116 0
* 1 8
= 0 6213
spec 52 0 913
refl 51
law 6216
subst 6214 51 1 6215 6217
mul0 0
law 6219
subst 6212 1 51 6218 6220
mp 6210 6211 6221
= 5323 0
+ 59 8
+ 69 20
= 6225 0
+ 64 8
* 9 20
= 0 6228
spec 62 0 913
spec 61 8 6230
refl 6205
law 6232
subst 6229 6205 6227 6231 6233
= 6225 45
refl 6224
law 6236
subst 6235 59 64 913 6237
subst 6226 6227 6205 6234 6238
mulS 8 0
law 6240
subst 6223 6224 6205 6239 6241
intro 6242
gen 6243
mp 6208 6222 6244
gen 6245
mp 67 6204 6246
intro 6247
* 9 133
+ 153 133
= 6249 6250
imp 61 6251
all 6252
* 133 1
+ 6209 1
= 6254 6255
ind 61
* 9 1
= 6258 0
= 1 0
+ 6116 1
= 0 6261
add0 6209
law 6263
refl 6255
law 6265
subst 6262 6255 6209 6264 6266
= 0 6116
refl 6209
law 6269
subst 6268 6209 1 6220 6270
subst 6260 6209 6255 6267 6271
mul0 133
law 6273
subst 6259 1 6255 6272 6274
mp 6256 6257 6275
* 116 9
= 6277 0
+ 58 9
* 116 8
+ 6280 116
= 6281 0
+ 60 9
+ 69 8
+ 6284 116
= 6285 0
+ 60 8
s 6287
+ 6284 20
s 6289
= 6290 0
+ 6224 0
s 6292
+ 6225 8
s 6294
= 6295 0
+ 6224 133
+ 6225 9
= 6298 5756
= 0 5323
refl 153
law 6301
subst 6300 153 6224 6241 6302
refl 6297
law 6304
subst 6299 6224 153 6303 6305
= 0 6298
addS 6224 0
law 6308
subst 6307 6297 6293 6309 6305
subst 6296 6297 6250 6306 6310
= 6290 133
+ 6284 0
+ 6125 8
= 6313 6314
+ 194 8
+ 6316 0
+ 6165 8
= 6317 6318
all 6319
spec 32 59 913
spec 6320 0 6321
spec 6315 8 6322
refl 6288
law 6324
subst 6312 6287 6292 6323 6325
subst 6291 6293 6250 6311 6326
addS 60 8
law 6328
subst 6286 6288 6250 6327 6329
= 6281 5760
refl 6279
law 6332
subst 6331 58 60 913 6333
subst 6282 6283 6250 6330 6334
mulS 9 0
law 6336
subst 6278 6279 6250 6335 6337
intro 6338
gen 6339
mp 6253 6276 6340
gen 6341
mp 63 6248 6342
intro 6343
= 5421 0
+ 6209 0
+ 6116 8
= 6347 0
= 6347 16
refl 6346
law 6350
subst 6349 6209 1 6220 6351
subst 6348 5 0 4798 6352
mulS 0 1
law 6354
subst 6345 6346 0 6353 6355
gen 6356
mp 57 6344 6357
intro 6358
= 4833 1
imp 52 6360
all 6361
* 1 1
= 6363 1
ind 52
mul0 1
law 6366
mp 6364 6365 6367
= 4850 0
+ 51 1
+ 6213 1
= 6371 0
add0 51
law 6373
subst 6372 51 1 913 6374
mulS 1 0
law 6376
subst 6369 6370 1 6375 6377
intro 6378
gen 6379
mp 6362 6368 6380
mp 53 6359 6381
intro 6382
= 102 28
imp 6384 5248
= 4557 11
imp 6386 630
all 6387
spec 43 20 913
spec 6388 8 6389
spec 6385 0 6390
= 4941 0
= 5868 0
spec 17 8 4754
subst 6393 16 11 6394 913
subst 6392 45 11 6395 5909
mp 39 6391 6396
intro 6397
gen 6398
gen 6399
gen 6400
mp 50 6383 6401
intro 6402
+ 20 133
= 6404 5591
imp 6405 40
imp 41 6406
all 6407
= 5459 2
imp 6409 93
ind 41
subst 6050 2 0 5822 913
subst 197 5459 0 6412 5774
intro 6413
mp 6410 6411 6414
= 5863 12
inj 28 11
law 6417
+ 101 9
= 6419 0
subst 6420 5591 12 5613 913
= 0 6419
addS 20 0
law 6423
refl 6404
law 6425
subst 6422 6404 5863 6424 6426
subst 5866 6404 12 6421 6427
mp 6416 6418 6428
mp 39 913 6429
intro 6430
intro 6431
gen 6432
mp 6408 6415 6433
gen 6434
gen 6435
mp 44 6403 6436
intro 6437
+ 101 21
= 6439 0
+ 328 8
= 6441 0
+ 164 0
+ 4904 0
+ 20 102
= 6444 6445
spec 4945 20 4946
spec 6446 0 6447
= 6441 16
refl 22
law 6450
subst 6449 21 164 5041 6451
subst 6442 6443 34 6448 6452
= 0 6441
+ 328 0
+ 101 28
= 6455 6456
spec 5110 8 5111
spec 6457 0 6458
subst 6454 22 23 6459 6451
subst 6440 22 34 6453 6460
gen 6461
gen 6462
gen 6463
mp 38 6438 6464
intro 6465
+ 20 16
+ 4941 20
= 0 6468
spec 5110 0 5111
spec 4944 8 6470
refl 29
law 6472
subst 6469 29 6467 6471 6473
= 6439 102
refl 23
law 6476
subst 6475 11 16 5784 6477
subst 6440 6467 29 6474 6478
subst 6442 23 29 6479 6459
gen 6480
gen 6481
gen 6482
mp 33 6466 6483
intro 6484
+ 21 133
+ 20 5591
= 6486 6487
imp 24 6488
all 6489
+ 11 1
+ 8 2
= 6491 6492
ind 24
+ 21 1
= 6495 0
= 21 28
= 0 5459
refl 2
law 6499
subst 6498 2 0 5822 6500
refl 11
law 6502
subst 6497 0 2 6501 6503
add0 11
law 6505
subst 6496 11 6492 6504 6506
mp 6493 6494 6507
+ 328 9
= 6509 0
s 22
s 6441
= 6512 0
s 23
s 6439
= 6515 0
+ 20 12
+ 101 5608
= 6518 102
refl 6517
law 6520
subst 6519 12 5591 5616 6521
= 0 6518
addS 20 11
law 6524
subst 6523 6517 6514 6525 6521
subst 6516 6517 6487 6522 6526
= 6512 133
refl 6511
law 6529
subst 6528 22 23 913 6530
subst 6513 6514 6487 6527 6531
addS 21 0
law 6533
subst 6510 6511 6487 6532 6534
intro 6535
gen 6536
mp 6490 6508 6537
gen 6538
gen 6539
mp 27 6485 6540
intro 6541
+ 133 8
= 5591 6543
imp 17 6544
all 6545
= 2 5
ind 17
+ 1 8
= 0 6549
refl 5
law 6551
subst 6550 5 0 4798 6552
subst 6048 0 5 6553 5822
mp 6547 6548 6554
s 16
+ 9 20
= 0 6557
spec 14 0 913
spec 13 8 6559
refl 6543
law 6561
subst 6558 6543 6556 6560 6562
= 5608 133
refl 12
law 6565
subst 6564 11 16 913 6566
subst 5609 6556 6543 6563 6567
subst 5768 12 6543 6568 5613
intro 6569
gen 6570
mp 6546 6555 6571
gen 6572
mp 19 6542 6573
intro 6574
+ 9 133
s 5591
= 6576 6577
imp 13 6578
all 6579
+ 133 1
= 6581 5819
ind 13
+ 9 1
= 6584 0
subst 5722 0 2 6501 5744
add0 133
law 6587
subst 6585 133 5819 6586 6588
mp 6582 6583 6589
+ 116 9
= 6591 0
s 10
s 5769
= 6594 0
s 12
s 5608
= 6597 133
refl 6596
law 6599
subst 6598 12 5591 5616 6600
= 6594 133
refl 6593
law 6603
subst 6602 10 12 913 6604
subst 6595 6596 6577 6601 6605
addS 9 0
law 6607
subst 6592 6593 6577 6606 6608
intro 6609
gen 6610
mp 6580 6590 6611
gen 6612
mp 15 6575 6613
intro 6614
+ 1 133
= 6616 133
imp 6 6617
all 6618
= 226 1
ind 6
add0 1
law 6622
mp 6620 6621 6623
+ 1 9
= 6625 0
s 5
s 6549
= 6628 133
refl 6627
law 6630
subst 6629 5 0 913 6631
addS 1 0
law 6633
subst 6626 6627 133 6632 6634
intro 6635
gen 6636
mp 6619 6624 6637
mp 7 6615 6638
intro 6639
gen 5822
mp 4 6640 6641"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n6 * n7) = 0) → (((((n7 = 0) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n7) → False)) → False) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n7) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n7) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 = n16) → ((((n9 = n17) → ((((n10 = n19) → ((n11 = n18) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n7 = 0) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n18) + n21) = n6) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)) → False)) → False) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, ((((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) → ((((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → (((((n25 * n26) = 0) → ((((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) → (((((n27 * n28) = 0) → ((((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n7) → False)) → False) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n7) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))) → False)) → False) → False)) → False) → ((∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n22) + n25) = n7) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n25 : Nat, ((n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)) → False)) → False) → False)) → False) → ((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, ((((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) → ((((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) → (((((n29 * n30) = 0) → ((((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) → (((((n31 * n32) = 0) → ((((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n12 = n16) → ((((n13 = n17) → ((((n14 = n19) → ((n15 = n18) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((n8 = n12) → ((((n9 = n13) → ((((n10 = n14) → ((n11 = n15) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n5) + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → (((∀ n22 : Nat, ((((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18) → False)) → False) → ((∀ n22 : Nat, ((((n2 + n3) + n22) = (n18 + n19)) → False)) → False))))))))) → False)) → False) → False)) → False) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((((n7 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n6) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n6 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n7) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n7) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 = n18) → ((((n11 = n19) → ((((n12 = n21) → ((n13 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((((n9 = 0) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))) → False)) → False) → False)) → False) → ((∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n20) + n23) = n8) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n23 : Nat, ((n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)) → False)) → False) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, ((((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) → ((((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → (((((n27 * n28) = 0) → ((((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) → (((((n29 * n30) = 0) → ((((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((n8 = 0) → (((∀ n18 : Nat, ((((Nat.succ 0) + n18) = n9) → False)) → False) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))) → False)) → False) → False)) → False) → ((∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n24) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n27 : Nat, ((n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)) → False)) → False) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((∀ n31 : Nat, (((∀ n32 : Nat, (((∀ n33 : Nat, (((∀ n34 : Nat, ((((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) → ((((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) → (((((n31 * n32) = 0) → ((((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) → (((((n33 * n34) = 0) → ((((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n14 = n18) → ((((n15 = n19) → ((((n16 = n21) → ((n17 = n20) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) → (((n6 + n9) = (n7 + n8)) → (((∀ n18 : Nat, ((((Nat.succ (n12 + n17)) + n18) = (n13 + n16)) → False)) → False) → False)))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((n6 * n7) = 0) → ((((n7 = 0) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10)) * ((((n8 + n9) * (n8 + n9)) + n8) + (((n10 + n11) * (n10 + n11)) + n10))) + (((n8 + n9) * (n8 + n9)) + n8)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n7)) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n7) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n7)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31))))))))))))))))))))))))) → ((n8 = n16) ∧ ((n9 = n17) ∧ ((n10 = n19) ∧ (n11 = n18)))))))))))) → ((((n7 = 0) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n18 : Nat, (((Nat.succ ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12))) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + ((((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14)) * ((((n12 + n13) * (n12 + n13)) + n12) + (((n14 + n15) * (n14 + n15)) + n14))) + (((n12 + n13) * (n12 + n13)) + n12)))))) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n18) + n21) = n6)) → (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + n20)))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, ((n19 = ((((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23)) * ((((n21 + n22) * (n21 + n22)) + n21) + (((n23 + n24) * (n23 + n24)) + n23))) + (((n21 + n22) * (n21 + n22)) + n21))) ∧ ((n20 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ (((n25 * n26) = 0) ∧ ((((((n21 * n2) + (n22 * n3)) + ((n0 * ((n23 * n4) + (n24 * n5))) + (n1 * ((n24 * n4) + (n23 * n5))))) + n26) = ((((n22 * n2) + (n21 * n3)) + ((n1 * ((n23 * n4) + (n24 * n5))) + (n0 * ((n24 * n4) + (n23 * n5))))) + n25)) ∧ (((n27 * n28) = 0) ∧ (((((n21 * n4) + (n22 * n5)) + ((n23 * n2) + (n24 * n3))) + n28) = ((((n22 * n4) + (n21 * n5)) + ((n24 * n2) + (n23 * n3))) + n27)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n7)) → (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n22 : Nat, (((Nat.succ ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16))) + n22) = (Nat.succ ((Nat.succ n7) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + ((((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18)) * ((((n16 + n17) * (n16 + n17)) + n16) + (((n18 + n19) * (n18 + n19)) + n18))) + (((n16 + n17) * (n16 + n17)) + n16)))))) ∧ (∀ n22 : Nat, (∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n22) + n25) = n7)) → (((∃ n25 : Nat, (((Nat.succ n23) + n25) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n25 : Nat, (n20 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + n24)))) → (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, ((n23 = ((((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27)) * ((((n25 + n26) * (n25 + n26)) + n25) + (((n27 + n28) * (n27 + n28)) + n27))) + (((n25 + n26) * (n25 + n26)) + n25))) ∧ ((n24 = ((((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31)) * ((((n29 + n30) * (n29 + n30)) + n29) + (((n31 + n32) * (n31 + n32)) + n31))) + (((n29 + n30) * (n29 + n30)) + n29))) ∧ (((n29 * n30) = 0) ∧ ((((((n25 * n2) + (n26 * n3)) + ((n0 * ((n27 * n4) + (n28 * n5))) + (n1 * ((n28 * n4) + (n27 * n5))))) + n30) = ((((n26 * n2) + (n25 * n3)) + ((n1 * ((n27 * n4) + (n28 * n5))) + (n0 * ((n28 * n4) + (n27 * n5))))) + n29)) ∧ (((n31 * n32) = 0) ∧ (((((n25 * n4) + (n26 * n5)) + ((n27 * n2) + (n28 * n3))) + n32) = ((((n26 * n4) + (n25 * n5)) + ((n28 * n2) + (n27 * n3))) + n31))))))))))))))))))))))))) → ((n12 = n16) ∧ ((n13 = n17) ∧ ((n14 = n19) ∧ (n15 = n18)))))))))))) → ((n8 = n12) ∧ ((n9 = n13) ∧ ((n10 = n14) ∧ (n11 = n15))))))))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((((n2 * n2) + (n3 * n3)) + ((n1 * ((n4 * n4) + (n5 * n5))) + (n0 * ((n5 * n4) + (n4 * n5))))) + 0) = ((((n3 * n2) + (n2 * n3)) + ((n0 * ((n4 * n4) + (n5 * n5))) + (n1 * ((n5 * n4) + (n4 * n5))))) + (Nat.succ 0))) → (((∃ n18 : Nat, (((Nat.succ ((Nat.succ 0) + n3)) + n18) = n2)) ∧ ((∃ n18 : Nat, (((Nat.succ n5) + n18) = n4)) ∧ (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, (((n18 * n19) = 0) → (((n20 * n21) = 0) → ((((((n18 * n18) + (n19 * n19)) + ((n1 * ((n20 * n20) + (n21 * n21))) + (n0 * ((n21 * n20) + (n20 * n21))))) + 0) = ((((n19 * n18) + (n18 * n19)) + ((n0 * ((n20 * n20) + (n21 * n21))) + (n1 * ((n21 * n20) + (n20 * n21))))) + (Nat.succ 0))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ 0) + n19)) + n22) = n18)) → (∃ n22 : Nat, (((n2 + n3) + n22) = (n18 + n19))))))))))))) → (((n6 * n7) = 0) → (((n8 * n9) = 0) → ((((n7 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) + n20) = (Nat.succ ((Nat.succ n6) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n6) * n19))) + ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n6)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n6 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n7)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n7) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n7) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n7)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n10 = n18) ∧ ((n11 = n19) ∧ ((n12 = n21) ∧ (n13 = n20)))))))))))) → ((((n9 = 0) → (∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n20 : Nat, (((Nat.succ ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14)))))) ∧ (∀ n20 : Nat, (∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n20) + n23) = n8)) → (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n23 : Nat, (n18 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + n22)))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, ((n21 = ((((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25)) * ((((n23 + n24) * (n23 + n24)) + n23) + (((n25 + n26) * (n25 + n26)) + n25))) + (((n23 + n24) * (n23 + n24)) + n23))) ∧ ((n22 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ (((n27 * n28) = 0) ∧ ((((((n23 * n2) + (n24 * n3)) + ((n0 * ((n25 * n4) + (n26 * n5))) + (n1 * ((n26 * n4) + (n25 * n5))))) + n28) = ((((n24 * n2) + (n23 * n3)) + ((n1 * ((n25 * n4) + (n26 * n5))) + (n0 * ((n26 * n4) + (n25 * n5))))) + n27)) ∧ (((n29 * n30) = 0) ∧ (((((n23 * n4) + (n24 * n5)) + ((n25 * n2) + (n26 * n3))) + n30) = ((((n24 * n4) + (n23 * n5)) + ((n26 * n2) + (n25 * n3))) + n29)))))))))))))))))))))))))) ∧ ((n8 = 0) → ((∃ n18 : Nat, (((Nat.succ 0) + n18) = n9)) → (∀ n18 : Nat, (∀ n19 : Nat, (∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)))) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (((((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0)) * (((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0)) + (((0 + 0) * (0 + 0)) + 0))) + ((((Nat.succ 0) + 0) * ((Nat.succ 0) + 0)) + (Nat.succ 0))))))) ∧ (((∃ n24 : Nat, (((Nat.succ ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18))) + n24) = (Nat.succ ((Nat.succ n9) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n9) * n23))) + ((((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20)) * ((((n18 + n19) * (n18 + n19)) + n18) + (((n20 + n21) * (n20 + n21)) + n20))) + (((n18 + n19) * (n18 + n19)) + n18)))))) ∧ (∀ n24 : Nat, (∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n24) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n27 : Nat, (n22 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + n26)))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (∃ n31 : Nat, (∃ n32 : Nat, (∃ n33 : Nat, (∃ n34 : Nat, ((n25 = ((((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29)) * ((((n27 + n28) * (n27 + n28)) + n27) + (((n29 + n30) * (n29 + n30)) + n29))) + (((n27 + n28) * (n27 + n28)) + n27))) ∧ ((n26 = ((((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33)) * ((((n31 + n32) * (n31 + n32)) + n31) + (((n33 + n34) * (n33 + n34)) + n33))) + (((n31 + n32) * (n31 + n32)) + n31))) ∧ (((n31 * n32) = 0) ∧ ((((((n27 * n2) + (n28 * n3)) + ((n0 * ((n29 * n4) + (n30 * n5))) + (n1 * ((n30 * n4) + (n29 * n5))))) + n32) = ((((n28 * n2) + (n27 * n3)) + ((n1 * ((n29 * n4) + (n30 * n5))) + (n0 * ((n30 * n4) + (n29 * n5))))) + n31)) ∧ (((n33 * n34) = 0) ∧ (((((n27 * n4) + (n28 * n5)) + ((n29 * n2) + (n30 * n3))) + n34) = ((((n28 * n4) + (n27 * n5)) + ((n30 * n2) + (n29 * n3))) + n33))))))))))))))))))))))))) → ((n14 = n18) ∧ ((n15 = n19) ∧ ((n16 = n21) ∧ (n17 = n20)))))))))))) → (((n6 + n9) = (n7 + n8)) → ((∃ n18 : Nat, (((Nat.succ (n12 + n17)) + n18) = (n13 + n16))) → False)))))))))))))))))))))))))))))) :=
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
