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
  peanis_table% "v n1
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
* 11 0
s 14
= 13 15
imp 16 6
all 17
imp 18 6
* 2 15
+ 20 11
= 4 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 19 26
imp 27 6
s 4
+ 29 2
v n17
= 30 31
imp 32 6
all 33
imp 34 6
v n3
* 29 36
s 37
= 3 38
imp 39 6
all 40
imp 41 6
v n4
* 2 38
+ 44 0
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
s 12
* 0 53
s 54
+ 55 2
s 29
* 57 36
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 43 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 52 72
imp 35 73
all 74
all 75
s 36
+ 77 2
v n15
s 79
* 80 0
s 81
= 78 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 36
= 4 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 76 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
v n5
= 30 108
imp 109 6
all 110
imp 111 6
s 53
v n19
* 113 114
s 113
+ 115 116
* 0 117
s 118
+ 119 2
= 120 59
imp 121 6
all 122
imp 123 6
+ 64 118
= 43 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 124 130
imp 131 6
imp 52 132
imp 112 133
all 134
all 135
v n13
s 137
+ 138 2
* 77 0
s 140
= 139 141
imp 142 6
all 143
imp 144 6
* 2 141
+ 146 137
= 4 147
imp 148 6
all 149
imp 150 6
imp 151 6
imp 145 152
imp 153 6
imp 154 6
imp 136 155
imp 156 6
imp 157 6
imp 28 158
imp 159 6
imp 160 6
all 161
imp 162 6
imp 163 6
all 164
imp 165 6
imp 166 6
imp 107 167
imp 168 6
imp 169 6
all 170
imp 171 6
s 31
= 30 173
imp 174 6
all 175
imp 176 6
imp 177 73
all 178
all 179
s 80
* 181 0
s 182
= 78 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 36
= 4 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
imp 196 6
imp 180 197
imp 198 6
imp 199 6
imp 28 200
imp 201 6
imp 202 6
all 203
imp 204 6
imp 205 6
all 206
imp 207 6
v n12
s 209
+ 210 2
= 211 141
imp 212 6
all 213
imp 214 6
+ 146 209
= 4 216
imp 217 6
all 218
imp 219 6
imp 220 6
imp 215 221
imp 222 6
imp 223 6
imp 136 224
imp 225 6
imp 226 6
imp 28 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 232 6
all 233
imp 234 6
imp 235 6
imp 208 236
imp 237 6
imp 238 6
all 239
imp 240 6
v n10
s 242
+ 243 2
v n7
= 244 245
imp 246 6
all 247
imp 248 6
+ 245 2
v n9
= 250 251
imp 252 6
all 253
imp 254 6
v n8
+ 256 2
v n14
* 258 245
= 257 259
imp 260 6
all 261
imp 262 6
* 108 43
= 264 10
* 245 245
+ 266 43
v n6
* 268 268
* 137 269
+ 270 108
= 267 271
+ 11 2
+ 268 108
= 273 274
imp 275 6
all 276
imp 277 6
s 274
+ 279 2
* 113 258
+ 281 12
= 280 282
imp 283 6
all 284
imp 285 6
imp 286 6
imp 278 287
imp 288 6
imp 289 6
imp 272 290
imp 291 6
imp 292 6
imp 265 293
imp 294 6
s 43
+ 296 2
= 297 274
imp 298 6
all 299
imp 300 6
+ 108 43
* 302 0
+ 303 36
= 304 245
imp 305 6
imp 301 306
imp 307 6
= 78 274
imp 309 6
all 310
imp 311 6
* 302 2
+ 313 4
= 314 268
imp 315 6
imp 312 316
imp 317 6
s 268
+ 319 2
= 320 282
imp 321 6
all 322
imp 323 6
s 108
+ 325 2
= 326 282
imp 327 6
all 328
imp 329 6
= 297 282
imp 331 6
all 332
imp 333 6
= 78 282
imp 335 6
all 336
imp 337 6
* 113 137
+ 339 12
* 340 108
+ 341 43
* 340 342
+ 343 36
* 340 344
+ 345 4
= 242 346
imp 347 6
imp 338 348
imp 349 6
imp 350 6
imp 334 351
imp 352 6
imp 353 6
imp 330 354
imp 355 6
imp 356 6
imp 324 357
imp 358 6
imp 359 6
imp 318 360
imp 361 6
imp 362 6
imp 308 363
imp 364 6
imp 365 6
imp 295 366
imp 367 6
imp 368 6
imp 263 369
imp 370 6
imp 371 6
imp 255 372
imp 373 6
imp 374 6
imp 249 375
imp 376 6
imp 377 6
imp 241 378
imp 379 6
imp 380 6
imp 172 381
imp 382 6
imp 383 6
all 384
imp 385 6
imp 386 6
all 387
imp 388 6
imp 389 6
all 390
imp 391 6
imp 392 6
all 393
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 9 416
all 417
v n21
* 113 419
+ 420 116
* 0 421
s 422
+ 423 2
= 424 59
imp 425 6
all 426
imp 427 6
+ 64 422
= 43 429
imp 430 6
all 431
imp 432 6
imp 433 6
imp 428 434
imp 435 6
imp 52 436
imp 112 437
all 438
all 439
imp 440 155
imp 441 6
imp 442 6
imp 28 443
imp 444 6
imp 445 6
all 446
imp 447 6
imp 448 6
all 449
imp 450 6
imp 451 6
imp 107 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 440 224
imp 458 6
imp 459 6
imp 28 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 465 6
all 466
imp 467 6
imp 468 6
imp 208 469
imp 470 6
imp 471 6
all 472
imp 473 6
v n16
* 475 245
= 257 476
imp 477 6
all 478
imp 479 6
* 79 269
+ 481 108
= 267 482
* 113 475
+ 484 12
= 280 485
imp 486 6
all 487
imp 488 6
imp 489 6
imp 278 490
imp 491 6
imp 492 6
imp 483 493
imp 494 6
imp 495 6
imp 265 496
imp 497 6
= 320 485
imp 499 6
all 500
imp 501 6
= 326 485
imp 503 6
all 504
imp 505 6
= 297 485
imp 507 6
all 508
imp 509 6
= 78 485
imp 511 6
all 512
imp 513 6
* 113 79
+ 515 12
* 516 108
+ 517 43
* 516 518
+ 519 36
* 516 520
+ 521 4
= 242 522
imp 523 6
imp 514 524
imp 525 6
imp 526 6
imp 510 527
imp 528 6
imp 529 6
imp 506 530
imp 531 6
imp 532 6
imp 502 533
imp 534 6
imp 535 6
imp 318 536
imp 537 6
imp 538 6
imp 308 539
imp 540 6
imp 541 6
imp 498 542
imp 543 6
imp 544 6
imp 480 545
imp 546 6
imp 547 6
imp 255 548
imp 549 6
imp 550 6
imp 249 551
imp 552 6
imp 553 6
imp 474 554
imp 555 6
imp 556 6
imp 457 557
imp 558 6
imp 559 6
all 560
imp 561 6
imp 562 6
all 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
imp 571 6
all 572
imp 573 6
imp 574 6
all 575
imp 576 6
imp 577 6
all 578
imp 579 6
imp 580 6
all 581
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 52 589
imp 112 590
all 591
all 592
imp 593 6
all 594
imp 595 6
imp 596 6
all 597
imp 598 6
imp 418 599
all 600
all 601"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
s 51
+ 758 1
* 51 5
s 760
= 759 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 51
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
v n17
= 169 775
imp 776 89
all 777
imp 778 89
s 758
* 5 780
s 781
+ 782 1
s 168
* 784 112
s 785
= 783 786
imp 787 89
all 788
imp 789 89
* 1 786
+ 791 781
= 127 792
imp 793 89
all 794
imp 795 89
imp 796 89
imp 790 797
imp 798 89
imp 325 799
imp 779 800
all 801
all 802
v n15
s 804
* 805 5
s 806
= 665 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 112
= 17 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
imp 820 89
imp 803 821
imp 822 89
imp 823 89
imp 774 824
imp 825 89
imp 826 89
all 827
imp 828 89
imp 829 89
all 830
imp 831 89
s 780
v n19
* 833 834
s 833
+ 835 836
* 5 837
s 838
+ 839 1
= 840 786
imp 841 89
all 842
imp 843 89
+ 791 838
= 127 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 325 852
imp 511 853
all 854
all 855
v n13
s 857
+ 858 1
* 283 5
s 860
= 859 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 857
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 856 875
imp 876 89
imp 877 89
imp 774 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 886 89
imp 832 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 775
= 169 893
imp 894 89
all 895
imp 896 89
imp 897 800
all 898
all 899
s 805
* 901 5
s 902
= 665 903
imp 904 89
all 905
imp 906 89
* 1 903
+ 908 112
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 907 914
imp 915 89
imp 916 89
imp 900 917
imp 918 89
imp 919 89
imp 774 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
v n12
s 929
+ 930 1
= 931 861
imp 932 89
all 933
imp 934 89
+ 866 929
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 935 941
imp 942 89
imp 943 89
imp 856 944
imp 945 89
imp 946 89
imp 774 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
imp 928 956
imp 957 89
imp 958 89
all 959
imp 960 89
v n10
s 962
+ 963 1
= 964 519
imp 965 89
all 966
imp 967 89
+ 519 1
= 969 723
imp 970 89
all 971
imp 972 89
+ 690 1
v n14
* 975 519
= 974 976
imp 977 89
all 978
imp 979 89
* 364 127
= 981 0
* 519 519
+ 983 127
* 512 512
* 857 985
+ 986 364
= 984 987
+ 512 364
= 216 989
imp 990 89
all 991
imp 992 89
s 989
+ 994 1
* 833 975
+ 996 758
= 995 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 993 1002
imp 1003 89
imp 1004 89
imp 988 1005
imp 1006 89
imp 1007 89
imp 982 1008
imp 1009 89
= 562 989
imp 1011 89
all 1012
imp 1013 89
+ 364 127
* 1015 5
+ 1016 112
= 1017 519
imp 1018 89
imp 1014 1019
imp 1020 89
= 665 989
imp 1022 89
all 1023
imp 1024 89
* 1015 1
+ 1026 17
= 1027 512
imp 1028 89
imp 1025 1029
imp 1030 89
s 512
+ 1032 1
= 1033 997
imp 1034 89
all 1035
imp 1036 89
+ 563 1
= 1038 997
imp 1039 89
all 1040
imp 1041 89
= 562 997
imp 1043 89
all 1044
imp 1045 89
= 665 997
imp 1047 89
all 1048
imp 1049 89
* 833 857
+ 1051 758
* 1052 364
+ 1053 127
* 1052 1054
+ 1055 112
* 1052 1056
+ 1057 17
= 962 1058
imp 1059 89
imp 1050 1060
imp 1061 89
imp 1062 89
imp 1046 1063
imp 1064 89
imp 1065 89
imp 1042 1066
imp 1067 89
imp 1068 89
imp 1037 1069
imp 1070 89
imp 1071 89
imp 1031 1072
imp 1073 89
imp 1074 89
imp 1021 1075
imp 1076 89
imp 1077 89
imp 1010 1078
imp 1079 89
imp 1080 89
imp 980 1081
imp 1082 89
imp 1083 89
imp 973 1084
imp 1085 89
imp 1086 89
imp 968 1087
imp 1088 89
imp 1089 89
imp 961 1090
imp 1091 89
imp 1092 89
imp 892 1093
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
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 379 1128
all 1129
v n21
* 833 1131
+ 1132 836
* 5 1133
s 1134
+ 1135 1
= 1136 786
imp 1137 89
all 1138
imp 1139 89
+ 791 1134
= 127 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1140 1146
imp 1147 89
imp 325 1148
imp 511 1149
all 1150
all 1151
imp 1152 875
imp 1153 89
imp 1154 89
imp 774 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 832 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1152 944
imp 1170 89
imp 1171 89
imp 774 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 928 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
v n16
* 1187 519
= 974 1188
imp 1189 89
all 1190
imp 1191 89
* 804 985
+ 1193 364
= 984 1194
* 833 1187
+ 1196 758
= 995 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 993 1202
imp 1203 89
imp 1204 89
imp 1195 1205
imp 1206 89
imp 1207 89
imp 982 1208
imp 1209 89
= 1033 1197
imp 1211 89
all 1212
imp 1213 89
= 1038 1197
imp 1215 89
all 1216
imp 1217 89
= 562 1197
imp 1219 89
all 1220
imp 1221 89
= 665 1197
imp 1223 89
all 1224
imp 1225 89
* 833 804
+ 1227 758
* 1228 364
+ 1229 127
* 1228 1230
+ 1231 112
* 1228 1232
+ 1233 17
= 962 1234
imp 1235 89
imp 1226 1236
imp 1237 89
imp 1238 89
imp 1222 1239
imp 1240 89
imp 1241 89
imp 1218 1242
imp 1243 89
imp 1244 89
imp 1214 1245
imp 1246 89
imp 1247 89
imp 1031 1248
imp 1249 89
imp 1250 89
imp 1021 1251
imp 1252 89
imp 1253 89
imp 1210 1254
imp 1255 89
imp 1256 89
imp 1192 1257
imp 1258 89
imp 1259 89
imp 973 1260
imp 1261 89
imp 1262 89
imp 968 1263
imp 1264 89
imp 1265 89
imp 1186 1266
imp 1267 89
imp 1268 89
imp 1169 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 325 1301
imp 511 1302
all 1303
all 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1130 1311
= 7 168
imp 1313 89
all 1314
imp 1315 89
imp 1316 1128
all 1317
= 169 563
imp 1319 89
all 1320
imp 1321 89
imp 1322 1302
all 1323
all 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1318 1331
imp 1312 1332
all 1333
= 7 0
imp 1335 89
all 1336
imp 1337 89
v n18
* 833 1339
+ 1340 836
* 5 1341
s 1342
+ 1343 1
= 1344 786
imp 1345 89
all 1346
imp 1347 89
+ 791 1342
= 127 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 325 1356
imp 511 1357
all 1358
all 1359
imp 1360 875
imp 1361 89
imp 1362 89
imp 774 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 832 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1360 944
imp 1378 89
imp 1379 89
imp 774 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 928 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
* 857 519
= 974 1395
imp 1396 89
all 1397
imp 1398 89
* 929 985
+ 1400 364
= 984 1401
= 995 1052
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 993 1407
imp 1408 89
imp 1409 89
imp 1402 1410
imp 1411 89
imp 1412 89
imp 982 1413
imp 1414 89
= 1033 1052
imp 1416 89
all 1417
imp 1418 89
= 1038 1052
imp 1420 89
all 1421
imp 1422 89
= 562 1052
imp 1424 89
all 1425
imp 1426 89
= 665 1052
imp 1428 89
all 1429
imp 1430 89
* 833 929
+ 1432 758
* 1433 364
+ 1434 127
* 1433 1435
+ 1436 112
* 1433 1437
+ 1438 17
= 962 1439
imp 1440 89
imp 1431 1441
imp 1442 89
imp 1443 89
imp 1427 1444
imp 1445 89
imp 1446 89
imp 1423 1447
imp 1448 89
imp 1449 89
imp 1419 1450
imp 1451 89
imp 1452 89
imp 1031 1453
imp 1454 89
imp 1455 89
imp 1021 1456
imp 1457 89
imp 1458 89
imp 1415 1459
imp 1460 89
imp 1461 89
imp 1399 1462
imp 1463 89
imp 1464 89
imp 973 1465
imp 1466 89
imp 1467 89
imp 968 1468
imp 1469 89
imp 1470 89
imp 1394 1471
imp 1472 89
imp 1473 89
imp 1377 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1338 1509
all 1510
= 169 0
imp 1512 89
all 1513
imp 1514 89
v n20
* 833 1516
+ 1517 836
* 5 1518
s 1519
+ 1520 1
= 1521 786
imp 1522 89
all 1523
imp 1524 89
+ 791 1519
= 127 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1525 1531
imp 1532 89
imp 325 1533
imp 511 1534
all 1535
all 1536
imp 1537 875
imp 1538 89
imp 1539 89
imp 774 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 832 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1537 944
imp 1555 89
imp 1556 89
imp 774 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 928 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
* 804 519
= 974 1572
imp 1573 89
all 1574
imp 1575 89
* 975 985
+ 1577 364
= 984 1578
= 995 1228
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 993 1584
imp 1585 89
imp 1586 89
imp 1579 1587
imp 1588 89
imp 1589 89
imp 982 1590
imp 1591 89
= 1033 1228
imp 1593 89
all 1594
imp 1595 89
= 1038 1228
imp 1597 89
all 1598
imp 1599 89
= 562 1228
imp 1601 89
all 1602
imp 1603 89
= 665 1228
imp 1605 89
all 1606
imp 1607 89
* 997 364
+ 1609 127
* 997 1610
+ 1611 112
* 997 1612
+ 1613 17
= 962 1614
imp 1615 89
imp 1608 1616
imp 1617 89
imp 1618 89
imp 1604 1619
imp 1620 89
imp 1621 89
imp 1600 1622
imp 1623 89
imp 1624 89
imp 1596 1625
imp 1626 89
imp 1627 89
imp 1031 1628
imp 1629 89
imp 1630 89
imp 1021 1631
imp 1632 89
imp 1633 89
imp 1592 1634
imp 1635 89
imp 1636 89
imp 1576 1637
imp 1638 89
imp 1639 89
imp 973 1640
imp 1641 89
imp 1642 89
imp 968 1643
imp 1644 89
imp 1645 89
imp 1571 1646
imp 1647 89
imp 1648 89
imp 1554 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 325 1681
imp 1515 1682
all 1683
all 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1511 1691
ind 1312
= 0 318
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 307 1698
imp 1699 89
imp 1700 1125
imp 1515 1701
all 1702
all 1703
imp 1704 89
all 1705
imp 1706 89
hyp
spec 1689 0 1708
* 168 0
s 1710
= 7 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 5
= 0 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 1506
imp 1515 1725
all 1726
all 1727
spec 1705 0 1708
= 169 17
imp 1730 89
all 1731
imp 1732 89
spec 181 5 1708
= 2 17
imp 1735 89
all 1736
imp 1737 89
= 665 0
imp 1739 89
all 1740
imp 1741 89
= 665 5
imp 1743 89
all 1744
imp 1745 89
imp 97 1746
imp 1742 1747
= 562 17
imp 1749 89
all 1750
imp 1751 89
= 562 5
imp 1753 89
all 1754
imp 1755 89
imp 108 1756
imp 1752 1757
all 1758
spec 125 6 1708
spec 1759 0 1760
spec 1748 5 1761
mp 1515 1762 1708
spec 97 5 1708
mp 1738 1763 1764
mp 1733 1734 1765
intro 1766
dne 1767
intro 1768
intro 1769
gen 1770
gen 1771
mp 1728 1729 1772
intro 1773
mp 1707 1709 1774
intro 1775
intro 1776
mp 1692 1693 1777
imp 1681 89
all 1779
imp 1780 89
imp 287 1781
spec 1782 1 1708
= 25 168
imp 1784 89
all 1785
imp 1786 89
imp 121 186
imp 740 1788
= 665 17
imp 1790 89
all 1791
imp 1792 89
imp 108 1746
imp 1793 1794
all 1795
spec 125 193 1708
spec 1796 5 1797
spec 1789 6 1798
mp 379 1799 1708
spec 102 5 1708
mp 1787 1800 1801
mp 1316 1783 1802
intro 1803
gen 1804
mp 1130 1708 1805
= 169 1032
imp 1807 89
all 1808
imp 1809 89
v n22
* 833 1811
+ 1812 836
* 5 1813
s 1814
+ 1815 1
= 1816 786
imp 1817 89
all 1818
imp 1819 89
+ 791 1814
= 127 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 325 1828
imp 511 1829
all 1830
all 1831
imp 1832 875
imp 1833 89
imp 1834 89
imp 774 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 832 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1832 944
imp 1850 89
imp 1851 89
imp 774 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 928 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
* 775 519
= 974 1867
imp 1868 89
all 1869
imp 1870 89
* 1187 985
+ 1872 364
= 984 1873
* 833 775
+ 1875 758
= 995 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 993 1881
imp 1882 89
imp 1883 89
imp 1874 1884
imp 1885 89
imp 1886 89
imp 982 1887
imp 1888 89
= 1033 1876
imp 1890 89
all 1891
imp 1892 89
= 1038 1876
imp 1894 89
all 1895
imp 1896 89
= 562 1876
imp 1898 89
all 1899
imp 1900 89
= 665 1876
imp 1902 89
all 1903
imp 1904 89
* 1197 364
+ 1906 127
* 1197 1907
+ 1908 112
* 1197 1909
+ 1910 17
= 962 1911
imp 1912 89
imp 1905 1913
imp 1914 89
imp 1915 89
imp 1901 1916
imp 1917 89
imp 1918 89
imp 1897 1919
imp 1920 89
imp 1921 89
imp 1893 1922
imp 1923 89
imp 1924 89
imp 1031 1925
imp 1926 89
imp 1927 89
imp 1021 1928
imp 1929 89
imp 1930 89
imp 1889 1931
imp 1932 89
imp 1933 89
imp 1871 1934
imp 1935 89
imp 1936 89
imp 973 1937
imp 1938 89
imp 1939 89
imp 968 1940
imp 1941 89
imp 1942 89
imp 1866 1943
imp 1944 89
imp 1945 89
imp 1849 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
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
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 325 1978
imp 1810 1979
all 1980
all 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
s 519
= 169 1989
imp 1990 89
all 1991
imp 1992 89
v n23
* 833 1994
+ 1995 836
* 5 1996
s 1997
+ 1998 1
= 1999 786
imp 2000 89
all 2001
imp 2002 89
+ 791 1997
= 127 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
imp 325 2011
imp 511 2012
all 2013
all 2014
imp 2015 875
imp 2016 89
imp 2017 89
imp 774 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 832 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2015 944
imp 2033 89
imp 2034 89
imp 774 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 928 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
* 1339 519
= 974 2050
imp 2051 89
all 2052
imp 2053 89
* 775 985
+ 2055 364
= 984 2056
+ 1340 758
= 995 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 993 2063
imp 2064 89
imp 2065 89
imp 2057 2066
imp 2067 89
imp 2068 89
imp 982 2069
imp 2070 89
= 1033 2058
imp 2072 89
all 2073
imp 2074 89
= 1038 2058
imp 2076 89
all 2077
imp 2078 89
= 562 2058
imp 2080 89
all 2081
imp 2082 89
= 665 2058
imp 2084 89
all 2085
imp 2086 89
* 1876 364
+ 2088 127
* 1876 2089
+ 2090 112
* 1876 2091
+ 2092 17
= 962 2093
imp 2094 89
imp 2087 2095
imp 2096 89
imp 2097 89
imp 2083 2098
imp 2099 89
imp 2100 89
imp 2079 2101
imp 2102 89
imp 2103 89
imp 2075 2104
imp 2105 89
imp 2106 89
imp 1031 2107
imp 2108 89
imp 2109 89
imp 1021 2110
imp 2111 89
imp 2112 89
imp 2071 2113
imp 2114 89
imp 2115 89
imp 2054 2116
imp 2117 89
imp 2118 89
imp 973 2119
imp 2120 89
imp 2121 89
imp 968 2122
imp 2123 89
imp 2124 89
imp 2049 2125
imp 2126 89
imp 2127 89
imp 2032 2128
imp 2129 89
imp 2130 89
all 2131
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
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 325 2160
imp 1993 2161
all 2162
all 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
= 169 834
imp 2171 89
all 2172
imp 2173 89
imp 2174 800
all 2175
all 2176
* 893 5
s 2178
= 665 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 112
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 2192 89
imp 2177 2193
imp 2194 89
imp 2195 89
imp 774 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 1549
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
s 834
= 169 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 800
all 2215
all 2216
s 893
* 2218 5
s 2219
= 665 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 112
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2217 2234
imp 2235 89
imp 2236 89
imp 774 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 1566
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 1646
imp 2251 89
imp 2252 89
imp 2209 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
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
imp 2285 89
all 2286
= 665 283
imp 2288 89
all 2289
imp 2290 89
= 7 561
imp 2292 89
all 2293
imp 2294 89
imp 1301 89
all 2296
imp 2297 89
imp 2295 2298
spec 2299 17 1708
spec 92 168 1708
mp 2291 2300 2301
s 690
= 169 2303
imp 2304 89
all 2305
imp 2306 89
v n24
* 833 2308
+ 2309 836
* 5 2310
s 2311
+ 2312 1
= 2313 786
imp 2314 89
all 2315
imp 2316 89
+ 791 2311
= 127 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 325 2325
imp 511 2326
all 2327
all 2328
imp 2329 875
imp 2330 89
imp 2331 89
imp 774 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 832 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2329 944
imp 2347 89
imp 2348 89
imp 774 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 928 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
* 834 519
= 974 2364
imp 2365 89
all 2366
imp 2367 89
* 1339 985
+ 2369 364
= 984 2370
+ 835 758
= 995 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 993 2377
imp 2378 89
imp 2379 89
imp 2371 2380
imp 2381 89
imp 2382 89
imp 982 2383
imp 2384 89
= 1033 2372
imp 2386 89
all 2387
imp 2388 89
= 1038 2372
imp 2390 89
all 2391
imp 2392 89
= 562 2372
imp 2394 89
all 2395
imp 2396 89
= 665 2372
imp 2398 89
all 2399
imp 2400 89
* 2058 364
+ 2402 127
* 2058 2403
+ 2404 112
* 2058 2405
+ 2406 17
= 962 2407
imp 2408 89
imp 2401 2409
imp 2410 89
imp 2411 89
imp 2397 2412
imp 2413 89
imp 2414 89
imp 2393 2415
imp 2416 89
imp 2417 89
imp 2389 2418
imp 2419 89
imp 2420 89
imp 1031 2421
imp 2422 89
imp 2423 89
imp 1021 2424
imp 2425 89
imp 2426 89
imp 2385 2427
imp 2428 89
imp 2429 89
imp 2368 2430
imp 2431 89
imp 2432 89
imp 973 2433
imp 2434 89
imp 2435 89
imp 968 2436
imp 2437 89
imp 2438 89
imp 2363 2439
imp 2440 89
imp 2441 89
imp 2346 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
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
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 325 2474
imp 2307 2475
all 2476
all 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
* 1032 5
s 2485
= 665 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 112
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
= 169 690
imp 2500 89
all 2501
imp 2502 89
imp 528 325
imp 2503 2504
all 2505
all 2506
imp 2507 89
imp 2499 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
* 1989 5
s 2516
= 665 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 112
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
= 169 723
imp 2531 89
all 2532
imp 2533 89
imp 2534 700
all 2535
all 2536
imp 2537 89
imp 2530 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 732 325
imp 683 2547
all 2548
all 2549
imp 2550 89
imp 679 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
all 2559
= 962 692
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 689 2565
imp 2566 89
imp 2567 325
imp 683 2568
all 2569
all 2570
imp 2571 89
imp 679 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
all 2580
all 2581
spec 715 17 1708
spec 2582 5 2583
spec 2560 112 2584
spec 2546 1 2585
s 723
= 169 2587
imp 2588 89
all 2589
imp 2590 89
v n25
* 833 2592
+ 2593 836
* 5 2594
s 2595
+ 2596 1
= 2597 786
imp 2598 89
all 2599
imp 2600 89
+ 791 2595
= 127 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 325 2609
imp 511 2610
all 2611
all 2612
imp 2613 875
imp 2614 89
imp 2615 89
imp 774 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 832 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2613 944
imp 2631 89
imp 2632 89
imp 774 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 928 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 1516 519
= 974 2648
imp 2649 89
all 2650
imp 2651 89
* 834 985
+ 2653 364
= 984 2654
+ 1517 758
= 995 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 993 2661
imp 2662 89
imp 2663 89
imp 2655 2664
imp 2665 89
imp 2666 89
imp 982 2667
imp 2668 89
= 1033 2656
imp 2670 89
all 2671
imp 2672 89
= 1038 2656
imp 2674 89
all 2675
imp 2676 89
= 562 2656
imp 2678 89
all 2679
imp 2680 89
= 665 2656
imp 2682 89
all 2683
imp 2684 89
* 2372 364
+ 2686 127
* 2372 2687
+ 2688 112
* 2372 2689
+ 2690 17
= 962 2691
imp 2692 89
imp 2685 2693
imp 2694 89
imp 2695 89
imp 2681 2696
imp 2697 89
imp 2698 89
imp 2677 2699
imp 2700 89
imp 2701 89
imp 2673 2702
imp 2703 89
imp 2704 89
imp 1031 2705
imp 2706 89
imp 2707 89
imp 1021 2708
imp 2709 89
imp 2710 89
imp 2669 2711
imp 2712 89
imp 2713 89
imp 2652 2714
imp 2715 89
imp 2716 89
imp 973 2717
imp 2718 89
imp 2719 89
imp 968 2720
imp 2721 89
imp 2722 89
imp 2647 2723
imp 2724 89
imp 2725 89
imp 2630 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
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
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 325 2758
imp 2591 2759
all 2760
all 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 169 963
imp 2769 89
all 2770
imp 2771 89
v n26
* 833 2773
+ 2774 836
* 5 2775
s 2776
+ 2777 1
= 2778 786
imp 2779 89
all 2780
imp 2781 89
+ 791 2776
= 127 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 325 2790
imp 511 2791
all 2792
all 2793
imp 2794 875
imp 2795 89
imp 2796 89
imp 774 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 832 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2794 944
imp 2812 89
imp 2813 89
imp 774 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 928 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
* 1131 519
= 974 2829
imp 2830 89
all 2831
imp 2832 89
* 1516 985
+ 2834 364
= 984 2835
+ 1132 758
= 995 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 993 2842
imp 2843 89
imp 2844 89
imp 2836 2845
imp 2846 89
imp 2847 89
imp 982 2848
imp 2849 89
= 1033 2837
imp 2851 89
all 2852
imp 2853 89
= 1038 2837
imp 2855 89
all 2856
imp 2857 89
= 562 2837
imp 2859 89
all 2860
imp 2861 89
= 665 2837
imp 2863 89
all 2864
imp 2865 89
* 2656 364
+ 2867 127
* 2656 2868
+ 2869 112
* 2656 2870
+ 2871 17
= 962 2872
imp 2873 89
imp 2866 2874
imp 2875 89
imp 2876 89
imp 2862 2877
imp 2878 89
imp 2879 89
imp 2858 2880
imp 2881 89
imp 2882 89
imp 2854 2883
imp 2884 89
imp 2885 89
imp 1031 2886
imp 2887 89
imp 2888 89
imp 1021 2889
imp 2890 89
imp 2891 89
imp 2850 2892
imp 2893 89
imp 2894 89
imp 2833 2895
imp 2896 89
imp 2897 89
imp 973 2898
imp 2899 89
imp 2900 89
imp 968 2901
imp 2902 89
imp 2903 89
imp 2828 2904
imp 2905 89
imp 2906 89
imp 2811 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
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
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 325 2939
imp 2772 2940
all 2941
all 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 364 318
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 307 2954
imp 2955 89
imp 2956 2758
imp 2591 2957
all 2958
all 2959
imp 2960 89
all 2961
imp 2962 89
spec 2947 5 1708
spec 2961 1 1708
= 5 519
imp 2966 89
= 665 723
imp 2968 89
all 2969
imp 2970 89
* 283 519
s 2972
= 7 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 5
= 690 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
= 169 1339
imp 2987 89
all 2988
imp 2989 89
imp 2990 800
all 2991
all 2992
s 1187
* 2994 5
s 2995
= 665 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 112
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 3009 89
imp 2993 3010
imp 3011 89
imp 3012 89
imp 774 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 2625
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
s 1339
= 169 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 800
all 3032
all 3033
s 2994
* 3035 5
s 3036
= 665 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 112
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 89
imp 3034 3051
imp 3052 89
imp 3053 89
imp 774 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 2642
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 2723
imp 3068 89
imp 3069 89
imp 3026 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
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
imp 3101 89
imp 2986 3102
imp 2971 3103
= 169 962
imp 3105 89
all 3106
imp 3107 89
imp 732 2939
imp 3108 3109
all 3110
spec 3111 5 1708
spec 3104 1 3112
mp 2503 3113 1708
= 7 381
imp 3115 89
all 3116
imp 3117 89
* 1 381
+ 3119 5
= 512 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 732 3127
imp 3108 3128
all 3129
all 3130
v n11
= 169 3132
imp 3133 89
all 3134
imp 3135 89
* 168 723
s 3137
= 7 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 5
= 962 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 528
imp 3136 3152
all 3153
all 3154
imp 624 2986
imp 2971 3156
imp 3155 3157
= 169 929
imp 3159 89
all 3160
imp 3161 89
* 168 962
s 3163
= 7 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 5
= 3132 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
imp 3177 699
imp 3162 3178
all 3179
all 3180
imp 3127 732
imp 3108 3182
imp 3181 3183
all 3184
* 168 3132
s 3186
= 7 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 5
= 929 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 732
imp 511 3201
all 3202
all 3203
imp 528 3151
imp 740 3205
imp 3204 3206
all 3207
all 3208
* 168 929
s 3210
= 7 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 5
= 857 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
= 962 521
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 518 3229
imp 3230 89
imp 3224 3231
imp 511 3232
all 3233
all 3234
= 690 643
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 641 3240
imp 3241 89
imp 3242 3177
imp 740 3243
imp 3235 3244
all 3245
all 3246
all 3247
* 168 857
s 3249
= 7 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 5
= 975 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
imp 3263 528
imp 511 3264
all 3265
all 3266
imp 747 3200
imp 740 3268
imp 3267 3269
all 3270
all 3271
all 3272
all 3273
= 804 725
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 722 3279
imp 3280 89
imp 3281 528
imp 511 3282
all 3283
all 3284
= 857 521
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 518 3290
imp 3291 89
imp 747 3292
imp 740 3293
imp 3285 3294
all 3295
all 3296
all 3297
all 3298
all 3299
spec 756 512 1708
spec 3300 364 3301
spec 3274 112 3302
spec 3248 17 3303
spec 3209 519 3304
spec 3185 5 3305
spec 3158 1 3306
mp 3131 3307 1708
mp 2503 3308 1708
mp 325 3309 1708
mp 528 3114 3310
intro 3311
= 25 690
imp 3313 89
all 3314
imp 3315 89
= 17 1
imp 3317 89
imp 3318 1746
imp 121 3319
spec 210 5 1708
spec 3320 519 3321
= 665 6
imp 3323 89
all 3324
imp 3325 89
imp 3326 121
spec 252 5 1708
spec 3327 519 3328
mp 2307 3329 1708
mp 3316 3322 3330
mp 2967 3331 1708
mp 2503 3312 3332
mp 2474 1708 3333
intro 3334
= 169 1187
imp 3336 89
all 3337
imp 3338 89
imp 3339 800
all 3340
all 3341
s 975
* 3343 5
s 3344
= 665 3345
imp 3346 89
all 3347
imp 3348 89
* 1 3345
+ 3350 112
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3349 3356
imp 3357 89
imp 3358 89
imp 3342 3359
imp 3360 89
imp 3361 89
imp 774 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 2625
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
= 169 2994
imp 3376 89
all 3377
imp 3378 89
imp 3379 800
all 3380
all 3381
s 3343
* 3383 5
s 3384
= 665 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 112
= 17 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
imp 3398 89
imp 3382 3399
imp 3400 89
imp 3401 89
imp 774 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 2642
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
= 3132 2691
imp 3416 89
imp 2685 3417
imp 3418 89
imp 3419 89
imp 2681 3420
imp 3421 89
imp 3422 89
imp 2677 3423
imp 3424 89
imp 3425 89
imp 2673 3426
imp 3427 89
imp 3428 89
imp 1031 3429
imp 3430 89
imp 3431 89
imp 1021 3432
imp 3433 89
imp 3434 89
imp 2669 3435
imp 3436 89
imp 3437 89
imp 2652 3438
imp 3439 89
imp 3440 89
imp 973 3441
imp 3442 89
imp 3443 89
imp 968 3444
imp 3445 89
imp 3446 89
imp 3415 3447
imp 3448 89
imp 3449 89
imp 3375 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 1 17
refl 5
law 3484
subst 3483 5 519 1708 3485
= 169 2308
imp 3487 89
all 3488
imp 3489 89
imp 3490 800
all 3491
all 3492
s 1811
* 3494 5
s 3495
= 665 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 112
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
imp 3509 89
imp 3493 3510
imp 3511 89
imp 3512 89
imp 774 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 2625
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
s 2308
= 169 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 800
all 3532
all 3533
s 3494
* 3535 5
s 3536
= 665 3537
imp 3538 89
all 3539
imp 3540 89
* 1 3537
+ 3542 112
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3541 3548
imp 3549 89
imp 3550 89
imp 3534 3551
imp 3552 89
imp 3553 89
imp 774 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 2642
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 2723
imp 3568 89
imp 3569 89
imp 3526 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
* 2303 112
s 3603
= 7 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 5
= 127 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
= 1038 3604
imp 3618 89
all 3619
imp 3620 89
+ 3609 364
= 127 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
* 2587 127
s 3630
= 1033 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 512
= 364 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
= 7 3631
imp 3645 89
all 3646
imp 3647 89
+ 3636 5
= 364 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3648 3654
imp 3655 89
= 364 1
imp 3656 3657
imp 3644 3658
* 963 364
s 3660
= 169 3661
imp 3662 89
all 3663
imp 3664 89
* 1 3661
+ 3666 17
= 512 3667
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
imp 3665 3672
imp 3673 89
= 7 3661
imp 3675 89
all 3676
imp 3677 89
+ 3666 5
= 512 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3678 3684
imp 3685 89
imp 3686 104
imp 3674 3687
all 3688
* 283 512
s 3690
= 169 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 17
= 519 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
= 7 3691
imp 3705 89
all 3706
imp 3707 89
+ 3696 5
= 519 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
imp 3716 104
imp 3704 3717
all 3718
all 3719
= 690 462
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 460 3725
imp 3726 89
= 690 617
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 616 3732
imp 3733 89
imp 3734 104
imp 3727 3735
all 3736
all 3737
all 3738
spec 630 112 1708
spec 3739 17 3740
spec 3720 519 3741
spec 3689 127 3742
spec 3659 1 3743
mp 3629 3744 1708
= 169 425
imp 3746 89
all 3747
imp 3748 89
* 1 425
+ 3750 17
= 364 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
subst 3758 5 519 1708 1708
mp 3617 3745 3759
subst 3602 127 1 3760 1708
subst 3482 519 5 3486 3761
mp 2474 1708 3762
intro 3763
mp 2967 3335 3764
intro 3765
dne 3766
intro 3767
intro 3768
gen 3769
gen 3770
mp 2478 2965 3771
intro 3772
mp 2963 2964 3773
intro 3774
intro 3775
mp 2507 1708 1708
intro 3777
intro 3778
mp 2509 1708 3779
intro 3780
dne 3781
mp 2507 3776 3782
intro 3783
mp 2499 1708 1708
intro 3785
intro 3786
mp 2509 1708 3787
intro 3788
dne 3789
mp 2499 3784 3790
intro 3791
mp 2510 3792 1708
mp 2949 1708 3793
intro 3794
gen 3795
mp 2512 1708 3796
intro 3797
dne 3798
mp 2768 1708 3799
intro 3800
gen 3801
mp 2515 2586 3802
intro 3803
dne 3804
mp 2484 1708 3805
intro 3806
gen 3807
mp 2287 2302 3808
intro 3809
dne 3810
mp 2170 1708 3811
intro 3812
gen 3813
mp 1307 1708 3814
intro 3815
dne 3816
mp 1988 1708 3817
intro 3818
gen 3819
mp 1310 1806 3820
intro 3821
dne 3822
intro 3823
intro 3824
gen 3825
mp 1334 1778 3826
gen 3827
intro 3828
imp 2986 89
all 3830
imp 732 89
all 3832
imp 3833 89
= 962 318
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 307 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
all 3844
spec 335 512 1708
spec 3845 364 3846
spec 3834 5 3847
= 169 2973
imp 3849 89
all 3850
imp 3851 89
+ 2978 17
= 690 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3852 3858
imp 3859 89
* 561 690
s 3861
= 7 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 5
= 723 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
= 169 384
imp 3876 89
all 3877
imp 3878 89
* 1 384
+ 3880 17
= 512 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
= 7 384
imp 3889 89
all 3890
imp 3891 89
+ 3880 5
= 512 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
imp 3892 3898
imp 3899 89
* 561 512
s 3901
= 169 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 17
= 519 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
= 7 3902
imp 3916 89
all 3917
imp 3918 89
+ 3907 5
= 519 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3919 3925
imp 3926 89
imp 3927 104
imp 3915 3928
* 563 519
s 3930
= 169 3931
imp 3932 89
all 3933
imp 3934 89
* 1 3931
+ 3936 17
= 690 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3935 3942
imp 3943 89
= 7 3931
imp 3945 89
all 3946
imp 3947 89
+ 3936 5
= 690 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3956 104
imp 3944 3957
all 3958
* 283 690
s 3960
= 169 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 17
= 723 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
= 7 3961
imp 3975 89
all 3976
imp 3977 89
+ 3966 5
= 723 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3978 3984
imp 3985 89
imp 3986 104
imp 3974 3987
all 3988
all 3989
= 962 462
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 460 3995
imp 3996 89
= 962 617
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 616 4002
imp 4003 89
imp 4004 104
imp 3997 4005
all 4006
all 4007
all 4008
spec 630 364 1708
spec 4009 127 4010
spec 3990 17 4011
spec 3959 1 4012
spec 3929 5 4013
= 665 127
imp 4015 89
all 4016
imp 4017 89
= 562 364
imp 4019 89
all 4020
imp 4021 89
imp 3875 3927
imp 4022 4023
imp 3151 699
imp 683 4025
all 4026
spec 4027 17 1708
spec 4024 1 4028
mp 4018 4029 1708
mp 2986 4030 1708
mp 3900 4014 4031
mp 3888 4032 1708
subst 3875 1 5 4033 1708
mp 3860 1708 4034
intro 4035
gen 4036
mp 3831 3848 4037
intro 4038
dne 4039
intro 4040
intro 4041
intro 4042
gen 4043
gen 4044
gen 4045
gen 4046
gen 4047
gen 4048
gen 4049
mp 757 3829 4050
intro 4051
imp 363 268
imp 229 4053
all 4054
+ 364 17
+ 4056 1
= 4057 5
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
imp 4064 89
imp 229 4065
imp 4066 89
imp 4067 89
all 4068
+ 512 112
+ 4070 1
= 4071 5
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 271 4076
imp 4077 89
imp 4078 89
imp 229 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
spec 281 113 1708
spec 4084 5 4085
* 563 5
s 4087
= 562 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 127
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
= 169 519
imp 4102 89
all 4103
imp 4104 89
imp 4105 2547
all 4106
all 4107
imp 4108 89
imp 4101 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 699 650
imp 683 4118
all 4119
all 4120
imp 4121 89
all 4122
+ 364 1
= 4124 5
imp 4125 89
all 4126
imp 4127 89
= 8 364
imp 4129 89
all 4130
imp 4131 89
imp 4132 268
imp 229 4133
all 4134
+ 512 1
= 4136 5
imp 4137 89
all 4138
imp 4139 89
imp 732 650
imp 4105 4141
all 4142
all 4143
imp 4144 89
all 4145
imp 4146 89
imp 4140 4147
imp 4135 4148
imp 229 4149
= 969 5
imp 4151 89
all 4152
imp 4153 89
imp 3151 650
imp 511 4155
all 4156
all 4157
imp 4158 89
all 4159
imp 4160 89
imp 4154 4161
imp 271 4162
imp 229 4163
all 4164
= 974 5
imp 4166 89
all 4167
imp 4168 89
= 3132 521
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 518 4174
imp 4175 89
imp 4176 650
imp 511 4177
all 4178
all 4179
imp 4180 89
all 4181
imp 4182 89
imp 4169 4183
imp 271 4184
imp 229 4185
all 4186
all 4187
spec 663 127 1708
spec 4188 112 4189
spec 4165 17 4190
spec 4150 1 4191
mp 229 4192 1708
mp 4055 4193 1708
= 4124 4056
imp 4195 89
all 4196
imp 4197 89
= 4136 4070
imp 4199 89
all 4200
imp 4201 89
imp 4075 4140
imp 4202 4203
= 969 17
imp 4205 89
all 4206
imp 4207 89
imp 108 4154
imp 4208 4209
all 4210
+ 127 5
spec 125 127 1708
spec 4211 4212 4213
spec 4204 1 4214
= 4212 4212
spec 4196 5 1708
refl 4212
law 4218
mp 4216 4217 4219
intro 4220
mp 4198 4215 4221
mp 4061 4222 1708
mp 4128 4194 4223
= 1038 2486
imp 4225 89
all 4226
imp 4227 89
+ 2491 364
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4228 4234
imp 4235 89
imp 3151 325
imp 2503 4237
all 4238
all 4239
imp 4240 89
imp 4236 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
* 563 112
s 4250
= 562 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 127
= 5 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
= 127 3120
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 3118 4269
imp 4270 89
= 112 3120
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 3118 4276
imp 4277 89
imp 4271 4278
imp 4105 4279
all 4280
all 4281
imp 4282 89
imp 4264 4283
imp 4284 89
imp 4285 89
all 4286
imp 4132 416
imp 229 4288
all 4289
= 8 512
imp 4291 89
all 4292
imp 4293 89
imp 4294 497
imp 229 4295
all 4296
* 1032 127
s 4298
= 169 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 17
= 5 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
= 364 521
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 518 4317
imp 4318 89
imp 4319 535
imp 2503 4320
all 4321
all 4322
imp 4323 89
imp 4312 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 264 4329
imp 4297 4330
imp 493 4331
imp 264 368
imp 229 4333
all 4334
= 5 3881
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 3879 4340
imp 4341 89
= 512 692
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 689 4347
imp 4348 89
= 112 692
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 689 4354
imp 4355 89
imp 4349 4356
imp 511 4357
all 4358
all 4359
imp 4360 89
imp 4342 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 363 4366
imp 4335 4367
imp 359 4368
all 4369
spec 551 1 1708
spec 550 5 4371
spec 4370 112 4372
spec 4332 17 4373
mp 225 4374 1708
mp 4290 4375 1708
= 4071 17
imp 4377 89
all 4378
imp 4379 89
= 113 4070
imp 4381 89
all 4382
imp 4383 89
+ 519 127
= 128 4385
imp 4386 89
all 4387
imp 4388 89
+ 4385 1
= 4390 5
imp 4391 89
all 4392
imp 4393 89
imp 4394 635
imp 4389 4395
= 4124 17
imp 4397 89
all 4398
imp 4399 89
imp 108 4128
imp 4400 4401
all 4402
spec 125 17 1708
spec 4403 4056 4404
spec 4396 5 4405
+ 17 364
= 4407 4056
spec 4382 364 1708
+ 1 112
= 113 4410
spec 15 17 1708
spec 4411 364 4412
mp 4408 4409 4413
intro 4414
mp 4384 4406 4415
mp 4380 4416 1708
mp 117 4376 4417
= 1033 2517
imp 4419 89
all 4420
imp 4421 89
+ 2522 512
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 3177 325
imp 2534 4431
all 4432
all 4433
imp 4434 89
imp 4430 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
spec 4441 1 1708
imp 732 4278
imp 4105 4445
all 4446
all 4447
imp 4448 89
imp 4264 4449
imp 4450 89
spec 4244 17 1708
mp 4264 1708 1708
= 665 690
imp 4454 89
all 4455
imp 4456 89
= 364 3709
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 3708 4462
imp 4463 89
= 127 3709
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 3708 4469
imp 4470 89
imp 4464 4471
imp 4457 4472
= 364 692
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 689 4478
imp 4479 89
imp 4349 4480
imp 2534 4481
all 4482
spec 4483 5 1708
spec 4473 1 4484
mp 4105 4485 1708
* 283 723
s 4487
= 7 4488
imp 4489 89
all 4490
imp 4491 89
* 1 4488
+ 4493 5
= 962 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4492 4499
imp 4500 89
imp 4501 4464
imp 4457 4502
imp 3177 4349
imp 2534 4504
all 4505
spec 4506 5 1708
spec 4503 1 4507
mp 4105 4508 1708
mp 732 4509 1708
mp 4271 4486 4510
intro 4511
intro 4512
gen 4513
gen 4514
mp 4448 4453 4515
intro 4516
mp 4451 4452 4517
intro 4518
mp 4246 4444 4519
intro 4520
intro 4521
mp 4282 1708 1708
intro 4523
intro 4524
mp 4284 1708 4525
intro 4526
dne 4527
mp 4282 4522 4528
intro 4529
intro 4453
intro 4531
mp 4284 1708 4532
intro 4533
dne 4534
mp 4264 4530 4535
intro 4536
mp 4285 4537 1708
mp 4443 1708 4538
intro 4539
gen 4540
mp 4287 4418 4541
intro 4542
dne 4543
mp 4249 1708 4544
intro 4545
gen 4546
mp 4123 4224 4547
intro 4548
dne 4549
intro 4550
mp 4061 1708 1708
intro 4552
intro 4553
mp 4063 1708 4554
intro 4555
dne 4556
mp 4061 4551 4557
intro 4558
mp 4055 1708 1708
intro 4560
intro 4561
mp 4063 1708 4562
intro 4563
dne 4564
mp 4055 4559 4565
intro 4566
mp 4064 1708 1708
intro 4568
intro 4569
mp 4066 1708 4570
intro 4571
dne 4572
mp 4064 4567 4573
intro 4574
mp 229 1708 1708
intro 4576
intro 4577
mp 4066 1708 4578
intro 4579
dne 4580
mp 229 4575 4581
intro 4582
mp 4067 4583 1708
mp 4117 1708 4584
intro 4585
gen 4586
mp 4069 4086 4587
intro 4588
dne 4589
gen 4590
gen 4591
gen 4592
gen 4593
mp 716 4052 4594
intro 4595
= 169 127
imp 4597 89
all 4598
imp 4599 89
imp 699 4278
imp 4600 4601
all 4602
all 4603
imp 4604 89
all 4605
imp 4606 89
imp 264 4607
all 4608
= 25 17
imp 4610 89
all 4611
imp 4612 89
spec 4608 5 1708
spec 92 5 1708
mp 4613 4614 4615
intro 4616
= 169 561
imp 4618 89
all 4619
imp 4620 89
imp 4621 4601
all 4622
all 4623
imp 4624 89
all 4625
imp 4626 89
imp 423 4627
imp 4608 4628
all 4629
imp 1515 651
all 4631
all 4632
imp 4633 89
all 4634
imp 4635 89
imp 1738 4636
ind 4608
imp 3127 1700
imp 1515 4639
all 4640
all 4641
spec 4634 0 1708
mp 4642 4643 1772
intro 4644
intro 4645
mp 4637 4638 4646
mp 264 1708 1708
imp 732 535
imp 1322 4649
all 4650
all 4651
imp 4652 89
all 4653
imp 4654 89
imp 3716 89
all 4656
imp 699 89
all 4658
imp 4659 89
= 723 318
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 307 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
all 4670
spec 335 364 1708
spec 4671 127 4672
spec 4660 5 4673
imp 3151 4356
imp 1810 4675
all 4676
all 4677
imp 4678 89
all 4679
imp 4680 89
* 561 364
s 4682
= 169 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 17
= 5 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
imp 4480 4356
imp 683 4697
all 4698
all 4699
imp 4700 89
imp 4696 4701
imp 4702 89
imp 4703 89
all 4704
= 216 364
imp 4706 89
all 4707
imp 4708 89
= 59 512
imp 4710 89
all 4711
imp 4712 89
imp 4132 4713
imp 229 4714
all 4715
* 563 512
s 4717
= 169 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 17
= 5 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
= 512 725
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 722 4736
imp 4737 89
= 112 725
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 722 4743
imp 4744 89
imp 4738 4745
imp 4105 4746
all 4747
all 4748
imp 4749 89
imp 4731 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4132 4755
imp 4716 4756
imp 4709 4757
= 216 512
imp 4759 89
all 4760
imp 4761 89
= 59 519
imp 4763 89
all 4764
imp 4765 89
imp 264 4766
imp 229 4767
all 4768
= 5 3853
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 3852 4774
imp 4775 89
= 519 3144
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 3142 4781
imp 4782 89
= 112 3144
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 3142 4788
imp 4789 89
imp 4783 4790
imp 511 4791
all 4792
all 4793
imp 4794 89
imp 4776 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4294 4800
imp 4769 4801
imp 4762 4802
all 4803
= 690 521
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 518 4809
imp 4810 89
imp 4811 535
imp 511 4812
all 4813
all 4814
imp 4815 89
imp 507 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 264 4821
imp 500 4822
imp 493 4823
all 4824
all 4825
spec 551 5 1708
spec 4826 112 4827
spec 4804 17 4828
spec 4758 1 4829
mp 359 4830 1708
= 8 519
imp 4832 89
all 4833
imp 4834 89
imp 4835 4713
imp 229 4836
spec 4837 1 1708
mp 229 4838 1708
= 128 512
imp 4840 89
all 4841
imp 4842 89
= 25 364
imp 4844 89
all 4845
imp 4846 89
imp 4128 108
imp 4847 4848
spec 125 1 1708
spec 124 112 4850
spec 4849 364 4851
mp 363 4852 1708
mp 4843 4853 1708
mp 4294 4839 4854
intro 4855
intro 4856
gen 4857
mp 371 4831 4858
= 969 127
imp 4860 89
all 4861
imp 4862 89
imp 4169 108
imp 3316 4864
spec 124 512 4850
spec 4865 112 4866
* 561 519
s 4868
= 7 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 5
= 690 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
= 8 690
imp 4883 89
all 4884
imp 4885 89
imp 4882 4886
= 8 723
imp 4888 89
all 4889
imp 4890 89
imp 732 4891
all 4892
= 8 962
imp 4894 89
all 4895
imp 4896 89
imp 3841 4897
all 4898
all 4899
spec 556 512 1708
spec 4900 364 4901
spec 4893 17 4902
spec 4887 1 4903
mp 3716 4904 1708
mp 4835 4867 4905
mp 4863 4906 1708
mp 363 4859 4907
imp 3177 4745
imp 1993 4909
all 4910
all 4911
imp 4912 89
all 4913
imp 4914 89
spec 4913 1 1708
= 5 364
imp 4917 89
= 665 519
imp 4919 89
all 4920
imp 4921 89
= 512 3979
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 3978 4927
imp 4928 89
= 127 3979
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 3978 4934
imp 4935 89
imp 4929 4936
imp 4922 4937
= 364 3144
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 3142 4943
imp 4944 89
imp 4783 4945
imp 2503 4946
all 4947
spec 4948 5 1708
spec 4938 1 4949
mp 683 4950 1708
* 283 962
s 4952
= 7 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 5
= 3132 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
imp 4966 4929
imp 4922 4967
imp 3200 4783
imp 2503 4969
all 4970
spec 4971 5 1708
spec 4968 1 4972
mp 683 4973 1708
mp 3151 4974 1708
mp 4480 4951 4975
intro 4976
= 25 512
imp 4978 89
all 4979
imp 4980 89
spec 3320 364 3321
spec 3327 364 3328
mp 1810 4983 1708
mp 4981 4982 4984
mp 4918 4985 1708
mp 683 4977 4986
mp 4356 1708 4987
intro 4988
* 6 690
s 4990
= 169 4991
imp 4992 89
all 4993
imp 4994 89
* 1 4991
+ 4996 17
= 127 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4995 5002
imp 5003 89
subst 3483 5 364 1708 3485
* 1032 723
s 5006
= 7 5007
imp 5008 89
all 5009
imp 5010 89
* 1 5007
+ 5012 5
= 962 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5011 5018
imp 5019 89
* 1989 690
s 5021
= 7 5022
imp 5023 89
all 5024
imp 5025 89
* 1 5022
+ 5027 5
= 127 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5026 5033
imp 5034 89
= 562 5007
imp 5036 89
all 5037
imp 5038 89
+ 5012 127
= 962 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5039 5045
imp 5046 89
* 1989 962
s 5048
= 1038 5049
imp 5050 89
all 5051
imp 5052 89
* 1 5049
+ 5054 364
= 3132 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5053 5060
imp 5061 89
= 7 5049
imp 5063 89
all 5064
imp 5065 89
+ 5054 5
= 3132 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5066 5072
imp 5073 89
= 127 1
imp 5074 5075
imp 5062 5076
* 2303 3132
s 5078
= 169 5079
imp 5080 89
all 5081
imp 5082 89
* 1 5079
+ 5084 17
= 929 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5083 5090
imp 5091 89
= 7 5079
imp 5093 89
all 5094
imp 5095 89
+ 5084 5
= 929 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 104
imp 5092 5105
all 5106
* 283 929
s 5108
= 169 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 17
= 857 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
= 7 5109
imp 5123 89
all 5124
imp 5125 89
+ 5114 5
= 857 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 104
imp 5122 5135
all 5136
all 5137
= 975 462
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 460 5143
imp 5144 89
= 975 617
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 616 5150
imp 5151 89
imp 5152 104
imp 5145 5153
all 5154
all 5155
all 5156
spec 630 723 1708
spec 5157 690 5158
spec 5138 364 5159
spec 5107 112 5160
spec 5077 1 5161
mp 5047 5162 1708
mp 5020 5163 1708
subst 5035 112 1 5164 1708
intro 5165
* 6 962
s 5167
= 169 5168
imp 5169 89
all 5170
imp 5171 89
* 1 5168
+ 5173 17
= 3132 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5172 5179
imp 5180 89
= 1 512
refl 364
law 5183
subst 5182 364 5 5005 5184
subst 5181 5 364 5185 1708
mp 5020 5166 5186
subst 5004 364 5 5005 5187
mp 4356 1708 5188
intro 5189
mp 4918 4989 5190
intro 5191
dne 5192
intro 5193
intro 5194
gen 5195
gen 5196
mp 4678 4916 5197
intro 5198
intro 5199
mp 4700 1708 1708
intro 5201
intro 5202
mp 4702 1708 5203
intro 5204
dne 5205
mp 4700 5200 5206
intro 5207
mp 4696 1708 1708
intro 5209
intro 5210
mp 4702 1708 5211
intro 5212
dne 5213
mp 4696 5208 5214
intro 5215
mp 4703 5216 1708
mp 4915 1708 5217
intro 5218
gen 5219
mp 4705 4908 5220
intro 5221
dne 5222
mp 4681 1708 5223
intro 5224
gen 5225
mp 4657 4674 5226
intro 5227
dne 5228
mp 4655 1708 5229
intro 5230
gen 5231
mp 4606 4648 5232
intro 5233
dne 5234
intro 5235
imp 186 108
imp 1787 5237
spec 124 193 4850
spec 5238 17 5239
spec 102 1 1708
mp 102 5240 5241
mp 423 5242 1708
mp 264 5236 5243
intro 5244
intro 5245
gen 5246
mp 4630 4647 5247
mp 4609 4617 5248
intro 5249
intro 5250
intro 5251
gen 5252
gen 5253
gen 5254
gen 5255
mp 664 4596 5256
intro 5257
+ 470 5
= 5259 364
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
imp 616 5264
imp 5265 89
+ 470 17
= 5267 364
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 460 5272
imp 5273 89
= 665 4683
imp 5275 89
all 5276
imp 5277 89
* 4683 1
+ 5279 112
= 5280 512
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5278 5285
imp 5286 89
= 7 4683
imp 5288 89
all 5289
imp 5290 89
+ 5279 5
= 5292 512
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5291 5297
imp 5298 89
imp 5299 3317
imp 5287 5300
* 4718 1
+ 5302 17
= 5303 519
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 4722 5308
imp 5309 89
= 7 4718
imp 5311 89
all 5312
imp 5313 89
+ 5302 5
= 5315 519
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 5314 5320
imp 5321 89
imp 5322 104
imp 5310 5323
all 5324
= 587 690
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 586 5330
imp 5331 89
= 289 690
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 287 5337
imp 5338 89
imp 5339 104
imp 5332 5340
all 5341
all 5342
spec 606 127 1708
spec 5343 302 5344
spec 5325 5 5345
spec 5301 1 5346
+ 4688 5
= 512 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5291 5353
imp 5354 89
imp 5355 5299
* 514 1
+ 5357 5
= 5358 519
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 518 5363
imp 5364 89
imp 528 5365
all 5366
= 690 318
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 307 5372
imp 5373 89
= 309 690
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 307 5379
imp 5380 89
imp 5374 5381
all 5382
all 5383
spec 611 127 1708
spec 5384 112 5385
spec 5367 17 5386
spec 5356 5 5387
mp 469 5388 1708
mp 5274 5347 5389
spec 5356 1 5387
mp 624 5391 1708
mp 5266 5390 5392
intro 5393
intro 5394
gen 5395
gen 5396
gen 5397
gen 5398
gen 5399
mp 631 5258 5400
intro 5401
mp 307 1708 1708
intro 5403
intro 5404
mp 324 1708 5405
intro 5406
dne 5407
mp 307 1708 5408
mp 322 1708 1708
intro 5410
intro 5411
mp 324 1708 5412
intro 5413
dne 5414
spec 5269 1 1708
* 428 5
+ 5417 17
= 5418 1
= 1 364
refl 127
law 5421
subst 5420 127 318 1708 5422
= 5418 42
= 470 461
spec 66 303 1708
spec 5425 1 5426
refl 309
law 5428
subst 5424 308 317 5427 5429
subst 5419 318 127 5423 5430
mp 310 5416 5431
intro 5432
mp 5271 1708 5433
intro 5434
gen 5435
mp 321 5415 5436
intro 5437
dne 5438
mp 313 5409 5439
intro 5440
intro 5441
gen 5442
gen 5443
gen 5444
gen 5445
mp 612 5402 5446
intro 5447
imp 573 89
all 5449
= 112 17
+ 568 17
= 569 5452
+ 1 127
= 5454 4410
= 127 112
imp 5455 5456
+ 1 364
= 5458 13
= 364 5
imp 5459 5460
all 5461
spec 46 112 1708
spec 5462 17 5463
spec 5457 568 5464
* 563 17
+ 5466 127
= 5467 1
= 512 1
* 563 1
+ 5470 112
+ 5466 112
= 5471 5472
= 1 5
imp 264 3317
imp 121 5475
spec 214 5 1708
spec 5476 1 5477
= 665 563
imp 5479 89
all 5480
imp 5481 89
= 562 1032
imp 5483 89
all 5484
imp 5485 89
+ 4087 112
= 5487 512
+ 5470 127
= 5489 512
imp 5490 204
imp 5488 5491
imp 5486 5492
= 1038 1989
imp 5494 89
all 5495
imp 5496 89
+ 2485 127
= 5498 519
* 1032 1
+ 5500 364
= 5501 519
imp 5502 204
imp 5499 5503
imp 5497 5504
all 5505
= 1033 2303
imp 5507 89
all 5508
imp 5509 89
+ 2516 364
= 5511 690
* 1989 1
+ 5513 17
= 5514 690
imp 5515 204
imp 5512 5516
imp 5510 5517
all 5518
all 5519
= 562 2587
imp 5521 89
all 5522
imp 5523 89
* 2303 5
+ 5525 112
= 5526 723
* 2303 1
+ 5528 17
= 5529 723
imp 5530 204
imp 5527 5531
imp 5524 5532
all 5533
all 5534
all 5535
= 569 962
= 572 962
imp 5538 204
imp 5537 5539
imp 567 5540
all 5541
all 5542
all 5543
all 5544
spec 581 364 1708
spec 5545 127 5546
spec 5536 17 5547
spec 5520 112 5548
spec 5506 1 5549
spec 5493 5 5550
mp 5482 5551 1708
mp 573 5552 1708
mp 570 5553 1708
mp 108 5478 5554
= 1038 1032
imp 5556 89
all 5557
imp 5558 89
= 5467 512
= 5471 512
imp 5561 264
imp 5560 5562
imp 5559 5563
= 1033 1989
imp 5565 89
all 5566
imp 5567 89
+ 2485 364
= 5569 519
+ 5500 127
= 5571 519
imp 5572 204
imp 5570 5573
imp 5568 5574
all 5575
+ 1989 1
= 5577 2303
imp 5578 89
all 5579
imp 5580 89
+ 2516 512
= 5582 690
imp 5583 5516
imp 5581 5584
all 5585
all 5586
spec 5536 112 5547
spec 5587 17 5588
spec 5576 5 5589
spec 5564 1 5590
mp 567 5591 1708
mp 570 5592 1708
mp 573 5593 1708
mp 204 5555 5594
subst 3483 5 1 5595 3485
refl 1
law 5597
subst 5474 1 5 5596 5598
refl 5452
law 5600
subst 5473 5 1 5599 5601
= 1 5487
refl 572
law 5604
subst 5603 572 364 1708 5605
subst 5469 572 5452 5602 5606
subst 5468 364 5452 5607 1708
mp 5453 5465 5608
mp 5451 1708 5609
intro 5610
gen 5611
mp 5450 1708 5612
intro 5613
dne 5614
mp 37 1708 5615
intro 5616
gen 5617
mp 590 1708 5618
intro 5619
dne 5620
intro 5621
mp 598 1708 1708
intro 5623
intro 5624
mp 600 1708 5625
intro 5626
dne 5627
mp 598 5622 5628
intro 5629
mp 287 1708 1708
intro 5631
intro 5632
mp 600 1708 5633
intro 5634
dne 5635
mp 287 5630 5636
intro 5637
mp 601 5638 1708
intro 5639
mp 591 1708 1708
intro 5641
intro 5642
mp 593 1708 5643
intro 5644
dne 5645
mp 591 5640 5646
intro 5647
mp 586 1708 1708
intro 5649
intro 5650
mp 593 1708 5651
intro 5652
dne 5653
mp 586 5648 5654
intro 5655
mp 594 5656 1708
intro 5657
intro 5658
gen 5659
gen 5660
gen 5661
gen 5662
mp 607 5448 5663
intro 5664
s 5467
+ 5666 1
= 5667 5467
imp 5668 89
all 5669
imp 5670 89
spec 181 569 1708
+ 5487 1
= 5673 5467
imp 5674 89
all 5675
imp 5676 89
= 5667 5487
imp 5678 89
all 5679
imp 5680 89
* 1032 112
+ 5682 364
s 5683
+ 5684 1
* 1032 17
+ 5686 127
= 5685 5687
imp 5688 89
all 5689
imp 5690 89
+ 5687 1
= 5692 5
imp 5693 89
all 5694
imp 5695 89
= 5685 5
imp 5697 89
all 5698
imp 5699 89
imp 5696 5700
imp 5691 5701
* 1989 127
+ 5703 512
s 5704
+ 5705 1
= 5706 17
imp 5707 89
all 5708
imp 5709 89
= 5706 5
imp 5711 89
all 5712
imp 5713 89
imp 108 5714
imp 5710 5715
all 5716
s 569
spec 125 5718 1708
spec 5717 572 5719
spec 5702 569 5720
+ 5466 563
+ 5722 1
= 5723 5487
imp 5724 89
all 5725
imp 5726 89
= 5667 5722
imp 5728 89
all 5729
imp 5730 89
+ 5682 1032
= 5685 5732
imp 5733 89
all 5734
imp 5735 89
+ 5732 1
= 5737 5
imp 5738 89
all 5739
imp 5740 89
imp 5741 5700
imp 5736 5742
+ 568 561
spec 5717 5744 5719
spec 5743 572 5745
+ 5466 561
+ 5747 1
= 5748 5722
imp 5749 89
all 5750
imp 5751 89
= 5667 5747
imp 5753 89
all 5754
imp 5755 89
+ 5682 563
= 5685 5757
imp 5758 89
all 5759
imp 5760 89
+ 5757 1
= 5762 5
imp 5763 89
all 5764
imp 5765 89
imp 5766 5700
imp 5761 5767
+ 568 283
spec 5717 5769 5719
spec 5768 5744 5770
= 5718 5769
= 5666 1
imp 5773 5700
spec 110 5718 1708
spec 5774 5769 5775
= 1 5747
addS 568 112
law 5778
refl 5769
law 5780
subst 5777 5769 5718 5779 5781
mp 5772 5776 5782
mp 5756 5771 5783
+ 5466 1
= 5785 5466
imp 5786 89
all 5787
imp 5788 89
+ 5682 1
= 5790 5682
imp 5791 89
all 5792
imp 5793 89
= 1038 5
imp 5795 89
all 5796
imp 5797 89
+ 5682 5
= 5762 5799
imp 5800 89
all 5801
imp 5802 89
imp 5798 5803
imp 5794 5804
+ 5703 1
= 5806 5703
imp 5807 89
all 5808
imp 5809 89
+ 5703 17
+ 5811 1
+ 5703 5
= 5812 5813
imp 5814 89
all 5815
imp 5816 89
imp 108 5817
imp 5810 5818
all 5819
* 2303 364
+ 5821 1
= 5822 112
imp 5823 89
all 5824
imp 5825 89
+ 5821 17
+ 5827 1
= 5828 135
imp 5829 89
all 5830
imp 5831 89
imp 108 5832
imp 5826 5833
all 5834
all 5835
spec 144 568 1708
spec 5836 568 5837
spec 5820 283 5838
spec 5805 561 5839
spec 92 568 1708
mp 5789 5840 5841
mp 567 5842 1708
mp 5752 5784 5843
mp 5731 5746 5844
+ 4087 1
= 5846 5487
imp 5847 89
all 5848
imp 5849 89
= 5723 4087
imp 5851 89
all 5852
imp 5853 89
= 5737 5686
imp 5855 89
all 5856
imp 5857 89
+ 5686 1
= 5859 5
imp 5860 89
all 5861
imp 5862 89
imp 5863 5741
imp 5858 5864
+ 5703 1989
+ 5866 1
= 5867 17
imp 5868 89
all 5869
imp 5870 89
= 5867 5
imp 5872 89
all 5873
imp 5874 89
imp 108 5875
imp 5871 5876
all 5877
spec 125 5744 1708
spec 5878 571 5879
spec 5865 572 5880
* 563 168
+ 5882 1
= 5883 4087
imp 5884 89
all 5885
imp 5886 89
= 5723 5882
imp 5888 89
all 5889
imp 5890 89
* 1032 283
= 5737 5892
imp 5893 89
all 5894
imp 5895 89
+ 5892 1
= 5897 5
imp 5898 89
all 5899
imp 5900 89
imp 5901 5741
imp 5896 5902
* 561 6
spec 5878 5904 5879
spec 5903 571 5905
= 5744 5904
= 5722 1
imp 5908 5741
spec 110 5744 1708
spec 5909 5904 5910
= 1 5882
mulS 561 5
law 5913
refl 5904
law 5915
subst 5912 5904 5744 5914 5916
mp 5907 5911 5917
mp 5891 5906 5918
= 1038 563
imp 5920 89
all 5921
imp 5922 89
= 1033 1032
imp 5924 89
all 5925
imp 5926 89
= 5897 2485
imp 5928 89
all 5929
imp 5930 89
imp 1746 5931
imp 5927 5932
= 5577 1989
imp 5934 89
all 5935
imp 5936 89
* 1989 17
+ 5938 1
= 5939 2516
imp 5940 89
all 5941
imp 5942 89
imp 108 5943
imp 5937 5944
all 5945
+ 2303 1
= 5947 112
imp 5948 89
all 5949
imp 5950 89
* 2303 17
+ 5952 1
= 5953 148
imp 5954 89
all 5955
imp 5956 89
imp 108 5957
imp 5951 5958
all 5959
all 5960
spec 157 561 1708
spec 5961 561 5962
spec 5946 6 5963
spec 5933 1 5964
spec 92 561 1708
mp 5923 5965 5966
mp 186 5967 1708
mp 5887 5919 5968
mp 5854 5881 5969
= 572 572
spec 5848 17 1708
mp 5971 5972 5605
intro 5973
mp 5850 5970 5974
mp 5727 5845 5975
mp 5681 5721 5976
= 572 569
= 5487 1
imp 5979 5696
spec 110 572 1708
spec 5980 569 5981
= 1 5467
refl 569
law 5984
subst 5983 569 364 1708 5985
subst 5979 364 569 5986 1708
mp 5978 5982 5987
mp 5677 5977 5988
mp 5671 5672 5989
intro 5990
imp 204 89
spec 559 1 1708
spec 558 5 5993
mp 5992 5994 1708
mp 186 5991 5995
intro 5996
dne 5997
intro 5998
intro 5999
intro 6000
gen 6001
gen 6002
gen 6003
gen 6004
gen 6005
gen 6006
mp 582 5665 6007
intro 6008
imp 5474 89
spec 210 1 1708
spec 209 5 6011
imp 272 264
spec 206 5 1708
spec 6013 1 6014
mp 200 6015 1708
mp 204 6012 6016
imp 3317 121
spec 110 5 1708
spec 6018 1 6019
subst 5474 1 5 1708 5598
mp 104 6020 6021
mp 108 1708 6022
intro 6023
mp 6010 6017 6024
intro 6025
gen 6026
gen 6027
mp 560 6009 6028
intro 6029
+ 5 317
= 6031 127
spec 4845 317 1708
* 5 428
+ 17 6034
= 6035 1
= 25 42
spec 15 5 1708
spec 6037 317 6038
subst 6036 318 127 5423 6039
mp 6032 6033 6040
intro 6041
mp 4847 1708 6042
intro 6043
gen 6044
mp 321 5415 6045
intro 6046
dne 6047
intro 6048
gen 6049
gen 6050
gen 6051
gen 6052
mp 557 6030 6053
intro 6054
= 7 127
imp 6056 89
all 6057
imp 6058 89
* 6 364
s 6060
* 6061 1
* 4683 17
s 6063
= 6062 6064
imp 6065 89
all 6066
imp 6067 89
imp 6059 6068
all 6069
imp 6070 89
all 6071
imp 204 368
imp 229 6073
all 6074
* 6 512
s 6076
* 6077 1
* 3691 17
s 6079
= 6078 6080
imp 6081 89
all 6082
imp 6083 89
imp 423 6084
all 6085
imp 6086 89
all 6087
imp 6088 89
imp 6075 6089
imp 359 6090
spec 442 17 1708
spec 6091 5 6092
mp 493 6093 1708
mp 500 6094 1708
+ 4688 112
= 5 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 5278 6101
imp 6102 89
imp 699 4356
imp 683 6104
all 6105
all 6106
imp 6107 89
imp 6103 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
s 5417
* 427 364
+ 6115 17
* 6114 6116
+ 364 6117
= 6118 462
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 460 6123
imp 6124 89
* 4718 112
s 6126
* 4717 519
+ 6128 127
* 6127 6129
+ 519 6130
= 6131 521
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 518 6136
imp 6137 89
imp 528 6138
imp 511 6139
all 6140
all 6141
imp 6142 89
imp 6125 6143
imp 6144 89
s 308
* 302 127
+ 6147 5
* 6146 6148
+ 127 6149
spec 6111 6150 1708
= 25 427
imp 6152 89
all 6153
imp 6154 89
imp 121 3326
spec 175 5 1708
spec 6156 302 6157
= 128 427
imp 6159 89
all 6160
imp 6161 89
= 25 127
imp 6163 89
all 6164
imp 6165 89
= 113 364
imp 6167 89
all 6168
imp 6169 89
imp 4128 121
imp 6170 6171
= 128 17
imp 6173 89
all 6174
imp 6175 89
imp 108 635
imp 6176 6177
all 6178
spec 125 5 1708
spec 6179 112 6180
spec 6172 302 6181
mp 6166 6182 1708
* 51 127
+ 6184 1
= 6185 427
imp 6186 89
all 6187
imp 6188 89
= 128 6184
imp 6190 89
all 6191
imp 6192 89
* 51 364
= 4124 6194
imp 6195 89
all 6196
imp 6197 89
+ 6194 1
= 6199 5
imp 6200 89
all 6201
imp 6202 89
imp 6203 4128
imp 6198 6204
= 4136 17
imp 6206 89
all 6207
imp 6208 89
imp 108 4140
imp 6209 6210
all 6211
* 51 112
spec 125 112 1708
spec 6212 6213 6214
spec 6205 302 6215
= 112 6213
imp 5075 4128
spec 110 112 1708
spec 6218 6213 6219
= 1 6184
spec 56 112 1708
refl 6213
law 6223
subst 6221 6213 112 6222 6224
mp 6217 6220 6225
mp 6193 6216 6226
= 128 127
imp 6228 89
all 6229
imp 6230 89
= 216 283
imp 6232 89
all 6233
imp 6234 89
= 216 561
imp 6236 89
all 6237
imp 6238 89
= 6199 568
imp 6240 89
all 6241
imp 6242 89
imp 4128 6243
imp 6239 6244
= 216 563
imp 6246 89
all 6247
imp 6248 89
* 51 17
+ 6250 1
= 6251 4087
imp 6252 89
all 6253
imp 6254 89
imp 108 6255
imp 6249 6256
all 6257
= 6251 148
imp 6259 89
all 6260
imp 6261 89
imp 108 6262
imp 493 6263
all 6264
all 6265
spec 157 51 1708
spec 6266 168 6267
spec 6258 112 6268
spec 6245 112 6269
spec 220 17 1708
mp 6235 6270 6271
spec 92 112 1708
mp 6231 6272 6273
mp 6189 6227 6274
mp 6162 6183 6275
mp 6155 6158 6276
mp 460 1708 6277
* 1 6148
+ 6279 127
* 6280 303
+ 6281 5
= 6150 6282
spec 6120 6280 1708
s 470
* 6285 6116
+ 364 6286
* 1 6116
+ 6288 364
* 6289 428
+ 6290 17
= 6287 6291
s 5279
* 4682 512
+ 6294 5
* 6293 6295
+ 512 6296
* 1 6295
+ 6298 512
* 6299 4683
+ 6300 5
= 6297 6301
all 6302
s 5302
* 4717 17
+ 6305 5
* 6304 6306
+ 17 6307
* 1 6306
+ 6309 17
* 6310 4718
+ 6311 5
= 6308 6312
all 6313
all 6314
spec 455 302 1708
spec 6315 127 6316
spec 6303 5 6317
spec 6292 1 6318
mp 6283 6284 6319
intro 6320
mp 6122 6278 6321
intro 6322
mp 6125 1708 6323
= 5357 6130
imp 6325 89
all 6326
imp 6327 89
* 2973 1
= 6329 5
imp 6330 89
all 6331
imp 6332 89
+ 690 5
= 6334 3853
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 3852 6339
imp 6340 89
imp 6333 6341
imp 3860 6342
+ 6294 112
* 6064 6344
= 169 3862
imp 6346 89
all 6347
imp 6348 89
+ 3867 17
= 723 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
* 3862 1
= 6358 5
imp 6359 89
all 6360
imp 6361 89
+ 723 5
= 6363 6350
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6349 6368
imp 6369 89
imp 6362 6370
imp 6357 6371
all 6372
= 169 4488
imp 6374 89
all 6375
imp 6376 89
+ 4493 17
= 962 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
* 4488 1
= 6386 5
imp 6387 89
all 6388
imp 6389 89
+ 962 5
= 6391 6378
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
imp 6377 6396
imp 6397 89
imp 6390 6398
imp 6385 6399
all 6400
all 6401
= 3132 462
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 460 6407
imp 6408 89
+ 3132 5
= 6410 462
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 460 6415
imp 6416 89
imp 474 6417
imp 6409 6418
all 6419
all 6420
all 6421
spec 488 512 1708
spec 6422 364 6423
spec 6402 5 6424
spec 6373 1 6425
spec 6343 6345 6426
mp 528 6427 1708
= 5357 6127
imp 6429 89
all 6430
imp 6431 89
* 1032 519
s 6433
* 6434 127
s 6435
= 6329 6436
imp 6437 89
all 6438
imp 6439 89
* 6436 5
= 6329 6441
imp 6442 89
all 6443
imp 6444 89
imp 6440 6445
= 6358 17
imp 6447 89
all 6448
imp 6449 89
= 6358 69
imp 6451 89
all 6452
imp 6453 89
imp 6450 6454
all 6455
spec 249 6061 1708
spec 6456 6064 6457
spec 6446 6344 6458
= 7 512
imp 6460 89
all 6461
imp 6462 89
* 6 519
s 6464
* 6465 1
= 6466 6436
imp 6467 89
all 6468
imp 6469 89
imp 6463 6470
spec 6471 5 1708
mp 511 6472 1708
mp 6432 6459 6473
mp 6328 6428 6474
intro 6475
intro 6476
gen 6477
gen 6478
mp 6142 6324 6479
intro 6480
mp 6145 6151 6481
intro 6482
mp 6113 1708 6483
intro 6484
gen 6485
mp 6072 6095 6486
intro 6487
dne 6488
intro 6489
intro 6490
intro 6491
gen 6492
gen 6493
gen 6494
gen 6495
mp 552 6055 6496
intro 6497
mp 460 1708 1708
intro 6499
intro 6500
mp 468 1708 6501
intro 6502
dne 6503
mp 460 1708 6504
mp 466 1708 1708
intro 6506
intro 6507
mp 468 1708 6508
intro 6509
dne 6510
+ 512 17
= 6512 6096
imp 6513 89
all 6514
imp 6515 89
= 5279 17
imp 6517 89
all 6518
+ 519 112
+ 4723 127
= 6520 6521
imp 6522 89
all 6523
imp 6524 89
* 8 4683
+ 6526 112
= 6512 6527
spec 6523 8 1708
* 18 4718
+ 6530 127
= 4410 6531
* 5 4683
+ 6533 112
= 1 519
refl 512
law 6536
subst 6535 512 6534 1708 6537
* 17 4718
+ 6539 127
+ 6540 1
= 6541 6531
= 1 112
* 4718 5
= 1 6544
refl 5279
law 6546
subst 6545 5279 17 1708 6547
refl 17
law 6549
subst 6543 17 5279 6548 6550
+ 6540 6544
= 6552 1
* 127 364
* 1 6554
* 1 364
* 5 6554
* 5 364
+ 6558 112
+ 6557 6559
+ 5 6560
+ 6556 6561
+ 6555 6562
+ 1 6563
= 1 6531
= 6531 1
+ 6557 6558
+ 5 6567
+ 6556 6568
+ 6555 6569
+ 1 6570
+ 6571 112
* 364 512
* 5 6573
* 5 512
* 17 6573
* 17 512
+ 6576 6577
+ 17 6578
+ 6575 6579
+ 6574 6580
+ 5 6581
+ 6582 127
= 6583 1
+ 6570 112
+ 1 6585
+ 6581 127
+ 5 6587
= 6588 8
= 6587 1
+ 6569 112
+ 6555 6591
+ 6580 127
+ 6574 6593
+ 6574 1
= 6594 6595
= 6593 1
+ 6568 112
+ 6556 6598
+ 6579 127
+ 6575 6600
+ 6575 1
= 6601 6602
= 6600 1
+ 6567 112
+ 5 6605
+ 6578 127
+ 17 6607
= 6608 25
+ 6578 1
+ 6577 1
+ 6576 6611
= 6610 6612
* 512 519
* 112 6614
+ 6615 5
+ 6616 1
+ 6615 8
= 6617 6618
all 6619
spec 23 6557 1708
spec 6620 6558 6621
spec 6613 112 6622
refl 6606
law 6624
subst 6609 6605 6560 6623 6625
+ 6579 1
+ 17 6610
= 6627 6628
+ 112 8
= 159 6630
all 6631
spec 23 5 1708
spec 6632 6567 6633
spec 6629 112 6634
subst 6604 6606 6561 6626 6635
refl 6599
law 6637
subst 6603 6598 6561 6636 6638
+ 6580 1
+ 6575 6627
= 6640 6641
* 17 519
+ 6643 5
+ 6644 1
+ 6643 8
= 6645 6646
all 6647
spec 23 6556 1708
spec 6648 6568 6649
spec 6642 112 6650
subst 6597 6599 6562 6639 6651
refl 6592
law 6653
subst 6596 6591 6562 6652 6654
+ 6581 1
+ 6574 6640
= 6656 6657
* 17 6614
+ 6659 5
+ 6660 1
+ 6659 8
= 6661 6662
all 6663
spec 23 6555 1708
spec 6664 6569 6665
spec 6658 112 6666
subst 6590 6592 6563 6655 6667
refl 6586
law 6669
subst 6589 6585 6563 6668 6670
+ 6582 1
+ 5 6656
= 6672 6673
spec 23 1 1708
spec 22 6570 6675
spec 6674 112 6676
subst 6584 6586 6564 6671 6677
= 6531 5454
= 6530 1
+ 6554 364
+ 51 6681
* 13 6682
+ 5 17
+ 6573 512
+ 51 6685
* 6684 6686
= 6687 1
+ 6555 6556
+ 1 6689
+ 6690 6568
+ 6574 6575
+ 5 6692
+ 6693 6579
= 6694 1
+ 6689 6568
+ 1 6696
+ 6692 6579
+ 5 6698
= 6699 8
+ 6692 1
+ 6574 6602
= 6701 6702
spec 6664 6556 6665
spec 6703 6568 6704
refl 6697
law 6706
subst 6700 6696 6570 6705 6707
+ 6693 1
+ 5 6701
= 6709 6710
spec 22 6689 6675
spec 6711 6568 6712
subst 6695 6697 6571 6708 6713
* 1 6682
* 5 6682
+ 6715 6716
* 5 6686
* 17 6686
+ 6718 6719
= 6720 1
+ 6690 6716
+ 6693 6719
= 6723 6709
= 6719 1
* 5 51
* 5 6681
+ 6726 6727
* 17 51
* 17 6685
+ 6729 6730
= 6731 1
+ 5 6727
+ 17 6730
= 6734 25
+ 6573 1
* 17 6736
+ 6576 70
= 6737 6738
* 112 8
+ 148 238
= 6740 6741
all 6742
spec 74 5 1708
spec 6743 6554 6744
spec 6739 364 6745
refl 6733
law 6747
subst 6735 6727 6567 6746 6748
+ 1 6730
= 6731 6750
spec 53 5 1708
refl 6728
law 6753
subst 6751 6726 5 6752 6754
subst 6732 6733 6568 6749 6755
* 17 216
+ 6729 70
= 6757 6758
spec 6743 51 6744
spec 6759 6681 6760
subst 6725 6728 6568 6756 6761
refl 6722
law 6763
subst 6724 6716 6568 6762 6764
+ 1 6719
= 6720 6766
= 6718 1
* 1 6681
+ 52 6769
* 5 6685
+ 6726 6771
= 6772 1
+ 1 6769
+ 5 6771
= 6775 8
* 5 6736
+ 6574 59
= 6777 6778
spec 74 1 1708
spec 73 6554 6780
spec 6779 364 6781
refl 6774
law 6783
subst 6776 6769 6689 6782 6784
+ 1 6771
= 6772 6786
spec 53 1 1708
refl 6770
law 6789
subst 6787 52 1 6788 6790
subst 6773 6774 6690 6785 6791
* 5 216
+ 6726 59
= 6793 6794
spec 73 51 6780
spec 6795 6681 6796
subst 6768 6770 6690 6792 6797
refl 6717
law 6799
subst 6767 6715 6690 6798 6800
subst 6721 6722 6691 6765 6801
* 6684 1
+ 59 70
= 6803 6804
spec 80 1 1708
spec 79 5 6806
spec 6805 6682 6807
subst 6688 6717 6691 6802 6808
subst 6688 6691 6571 6714 6809
* 13 4683
* 6684 4718
= 6812 6803
= 4718 1
+ 6681 51
+ 6685 51
= 6816 1
+ 51 364
+ 6554 6818
+ 6573 216
+ 51 6736
= 6820 6821
+ 6614 8
+ 6614 1
+ 5 6824
= 6823 6825
all 6826
spec 34 6554 1708
spec 6827 51 6828
spec 6822 364 6829
+ 364 51
+ 6554 6831
+ 512 51
+ 6573 6833
= 6834 6736
+ 1 512
= 4136 6836
spec 15 364 1708
spec 6837 51 6838
refl 6832
law 6840
subst 6835 6831 6818 6839 6841
+ 6685 1
+ 6573 4136
= 6843 6844
+ 6614 5
+ 6846 1
= 6847 6823
all 6848
spec 23 6554 1708
spec 6849 364 6850
spec 6845 51 6851
subst 6817 6832 6819 6842 6852
subst 6817 6819 6682 6830 6853
s 6681
= 1 6816
+ 6681 0
s 6857
+ 6685 0
s 6859
= 6860 193
add0 6681
law 6862
refl 6858
law 6864
subst 6861 6857 6681 6863 6865
addS 6681 0
law 6867
subst 6817 6858 6855 6866 6868
refl 6815
law 6870
subst 6856 6815 6855 6869 6871
= 4718 193
= 4717 1
+ 51 127
* 6875 364
* 6818 512
= 6877 1
+ 364 6554
spec 6837 6554 6838
+ 6194 6554
* 51 512
+ 6882 6573
+ 1 6573
= 6883 6884
spec 56 364 1708
refl 6881
law 6887
subst 6885 6194 364 6886 6888
* 6818 1
* 364 1
+ 55 6891
= 6890 6892
+ 51 5
* 6894 1
+ 55 59
= 6895 6896
all 6897
spec 80 51 1708
spec 6898 127 6899
spec 6893 364 6900
subst 6878 6881 6879 6889 6901
subst 6878 6879 6681 6880 6902
* 1 512
= 4717 6904
= 563 1
+ 127 51
= 4124 5458
spec 15 127 1708
spec 6908 51 6909
= 1 6831
= 6831 1
+ 127 0
s 6913
+ 364 0
s 6915
= 6916 193
add0 127
law 6918
refl 6914
law 6920
subst 6917 6913 127 6919 6921
addS 127 0
law 6923
subst 6912 6914 561 6922 6924
refl 6907
law 6926
subst 6911 6907 561 6925 6927
subst 6906 6907 6875 6910 6928
refl 4682
law 6930
subst 6905 561 6875 6929 6931
subst 6874 6876 6681 6903 6932
refl 4683
law 6934
subst 6873 4682 6681 6933 6935
subst 6814 6855 6815 6872 6936
subst 6814 6815 6682 6854 6937
refl 6811
law 6939
subst 6813 4683 6682 6938 6940
= 6530 4723
spec 6037 1 6038
refl 6526
law 6944
subst 6942 8 13 6943 6945
subst 6680 6811 6683 6941 6946
subst 6680 6683 6571 6810 6947
refl 6527
law 6949
subst 6679 6526 6571 6948 6950
subst 6566 6572 6564 6678 6951
subst 6565 6527 6564 6952 6950
+ 6561 6690
+ 6577 127
+ 6576 6955
+ 17 6956
+ 6957 6693
= 6958 1
+ 6556 6560
+ 6555 6960
+ 1 6961
+ 5 6962
+ 6575 6956
+ 6574 6964
+ 5 6965
+ 17 6966
= 6967 1
+ 5 6961
+ 1 6969
+ 17 6965
+ 5 6971
= 6972 8
= 6971 1
+ 5 6960
+ 6555 6975
+ 17 6964
+ 6574 6977
= 6978 6595
+ 17 6602
+ 6575 25
= 6980 6981
+ 5 113
= 6630 6983
all 6984
spec 34 5 1708
spec 6985 6556 6986
spec 6982 6560 6987
refl 6976
law 6989
subst 6979 6975 6562 6988 6990
+ 17 6595
+ 6574 25
= 6992 6993
spec 6985 6555 6986
spec 6994 6960 6995
subst 6974 6976 6563 6991 6996
refl 6970
law 6998
subst 6973 6969 6563 6997 6999
spec 6985 1 6986
spec 32 6961 7001
subst 6968 6970 6564 7000 7002
+ 6560 6690
+ 5 7004
+ 6956 6693
+ 17 7006
= 7007 25
= 7006 1
+ 6556 6559
+ 6555 7010
+ 1 7011
+ 6557 7012
+ 6575 6955
+ 6574 7014
+ 5 7015
+ 6576 7016
= 7017 1
+ 6557 7011
+ 1 7019
+ 6576 7015
+ 5 7021
= 7022 8
= 7021 1
+ 6557 7010
+ 6555 7025
+ 6576 7014
+ 6574 7027
= 7028 6595
+ 6576 6602
+ 6576 1
+ 6575 7031
= 7030 7032
+ 6615 1
+ 5 7034
= 6618 7035
all 7036
spec 34 6557 1708
spec 7037 6556 7038
spec 7033 6559 7039
refl 7026
law 7041
subst 7029 7025 6960 7040 7042
+ 6576 6595
+ 6574 7031
= 7044 7045
spec 7037 6555 7038
spec 7046 7010 7047
subst 7024 7026 6961 7043 7048
refl 7020
law 7050
subst 7023 7019 6961 7049 7051
+ 6576 8
+ 5 7031
= 7053 7054
spec 7037 1 7038
spec 7055 7011 7056
subst 7018 7020 6962 7052 7057
+ 6559 6690
+ 6557 7059
+ 6955 6693
+ 6576 7061
= 7062 7031
= 7061 1
+ 6556 112
+ 6555 7065
+ 1 7066
+ 6558 7067
+ 6575 127
+ 6574 7069
+ 5 7070
+ 6577 7071
= 7072 1
+ 6558 7066
+ 1 7074
+ 6577 7070
+ 5 7076
= 7077 8
= 7076 1
+ 6558 7065
+ 6555 7080
+ 6577 7069
+ 6574 7082
= 7083 6595
+ 6577 6602
+ 6575 6611
= 7085 7086
* 112 519
+ 7088 8
+ 7088 1
+ 5 7090
= 7089 7091
all 7092
spec 34 6558 1708
spec 7093 6556 7094
spec 7087 112 7095
refl 7081
law 7097
subst 7084 7080 7010 7096 7098
+ 6577 6595
+ 6574 6611
= 7100 7101
spec 7093 6555 7094
spec 7102 7065 7103
subst 7079 7081 7011 7099 7104
refl 7075
law 7106
subst 7078 7074 7011 7105 7107
+ 6577 8
+ 5 6611
= 7109 7110
spec 7093 1 7094
spec 7111 7066 7112
subst 7073 7075 7012 7108 7113
+ 112 6690
+ 6558 7115
+ 127 6693
+ 6577 7117
= 7118 6611
= 7117 1
+ 112 6689
+ 1 7121
+ 127 6692
+ 5 7123
= 7124 8
= 7123 1
+ 112 6556
+ 6555 7127
+ 127 6575
+ 6574 7129
= 7130 6595
= 128 5454
spec 15 112 1708
spec 7132 6556 7133
refl 7128
law 7135
subst 7131 7127 7065 7134 7136
+ 127 6595
+ 6574 128
= 7138 7139
+ 364 8
+ 5 4124
= 7141 7142
all 7143
spec 34 112 1708
spec 7144 6555 7145
spec 7140 6556 7146
subst 7126 7128 7066 7137 7147
refl 7122
law 7149
subst 7125 7121 7066 7148 7150
+ 127 8
+ 5 128
= 7152 7153
spec 7144 1 7145
spec 7154 6689 7155
subst 7120 7122 7067 7151 7156
refl 7116
law 7158
subst 7119 7115 7067 7157 7159
+ 6955 1
+ 6577 128
= 7161 7162
+ 7088 5
+ 7164 1
= 7165 7089
all 7166
spec 23 6558 1708
spec 7167 112 7168
spec 7163 6690 7169
subst 7064 7116 7068 7160 7170
subst 7064 7068 7012 7114 7171
refl 7060
law 7173
subst 7063 7059 7012 7172 7174
+ 6956 1
+ 6576 7161
= 7176 7177
spec 6620 6559 6621
spec 7178 6690 7179
subst 7009 7060 7013 7175 7180
subst 7009 7013 6962 7058 7181
refl 7005
law 7183
subst 7008 7004 6962 7182 7184
+ 6957 1
+ 17 7176
= 7186 7187
spec 6632 6560 6633
spec 7188 6690 7189
subst 6959 7005 6963 7185 7190
subst 6959 6963 6564 7003 7191
+ 6561 5279
+ 6957 6544
= 7194 7186
= 6544 1
* 6682 1
* 6686 5
= 7198 1
* 6681 1
+ 55 7200
* 6685 5
+ 760 7202
= 7203 1
+ 1 7200
+ 5 7202
= 7206 8
= 7202 1
* 6554 1
+ 7209 6891
* 6573 5
* 512 5
+ 7211 7212
= 7213 1
+ 6555 6891
+ 6574 7212
= 7216 6595
* 512 1
= 7218 6904
spec 66 364 1708
spec 7219 1 7220
refl 7215
law 7222
subst 7217 6891 6556 7221 7223
+ 1 7212
= 7213 7225
= 7211 1
* 127 6556
* 364 6575
= 7229 1
* 1 127
* 7231 364
* 6558 1
* 5 6891
= 7233 7234
spec 86 1 1708
spec 85 127 7236
spec 7235 364 7237
* 127 1
* 7239 364
* 364 5
* 7241 512
= 7242 6904
= 6891 6556
spec 66 127 1708
spec 7244 1 7245
refl 7240
law 7247
subst 7243 7239 7231 7246 7248
= 1 7242
* 7241 1
* 364 59
= 7251 7252
* 7212 1
* 512 59
= 7254 7255
all 7256
spec 86 127 1708
spec 7257 1 7258
spec 7253 364 7259
subst 7250 7240 7228 7260 7248
subst 7230 7240 7232 7249 7261
subst 7230 7232 6555 7238 7262
* 127 6891
* 364 7212
= 7265 6891
refl 7264
law 7267
subst 7266 6891 6556 7221 7268
* 6573 1
* 364 7218
= 7270 7271
spec 7257 364 7258
spec 7272 1 7273
subst 7227 7264 7228 7269 7274
subst 7227 7228 6555 7263 7275
refl 7210
law 7277
subst 7226 7209 6555 7276 7278
subst 7214 7215 6689 7224 7279
* 6685 1
+ 7270 7218
= 7281 7282
* 6846 1
* 6614 1
+ 7285 59
= 7284 7286
all 7287
spec 80 6554 1708
spec 7288 364 7289
spec 7283 1 7290
subst 7208 7210 6689 7280 7291
refl 7205
law 7293
subst 7207 7200 6689 7292 7294
+ 1 7202
= 7203 7296
spec 56 1 1708
refl 7201
law 7299
subst 7297 55 1 7298 7300
subst 7204 7205 6690 7295 7301
* 6686 1
+ 55 7281
= 7303 7304
spec 6898 6681 6899
spec 7305 1 7306
subst 7199 7201 6690 7302 7307
= 6544 64
subst 7309 4683 6682 6938 6547
subst 7196 7197 6690 7308 7310
refl 7193
law 7312
subst 7195 5279 6690 7311 7313
+ 1 6544
= 6552 7315
= 6540 1
= 6540 5454
= 6539 1
= 6539 70
refl 6533
law 7321
subst 7320 4683 6682 6938 7322
subst 7319 6716 6568 6762 7323
refl 6534
law 7325
subst 7318 6533 6568 7324 7326
subst 7317 6598 6561 6636 7327
+ 6534 5279
refl 7329
law 7330
subst 7316 6534 6561 7328 7331
subst 6553 7193 6954 7314 7332
subst 6553 6954 6564 7192 7333
subst 6553 6564 6527 6953 7334
subst 6542 5279 17 6551 7335
subst 6532 6534 512 6538 7336
mp 6528 6529 7337
intro 7338
mp 6525 1708 7339
intro 7340
gen 7341
mp 6519 1708 7342
intro 7343
dne 7344
mp 6516 1708 7345
intro 7346
gen 7347
mp 465 6511 7348
intro 7349
dne 7350
mp 479 6505 7351
intro 7352
intro 7353
intro 7354
gen 7355
gen 7356
gen 7357
gen 7358
gen 7359
mp 489 6498 7360
intro 7361
* 127 112
+ 7363 17
* 666 7364
+ 112 7365
= 7366 1
* 5 112
* 1 7368
* 17 112
* 1 7370
* 112 112
* 17 7372
* 1 7373
+ 17 7370
+ 5 7375
+ 7374 7376
+ 7371 7377
+ 7369 7378
+ 64 7379
* 5 7364
+ 7381 112
* 7382 561
+ 7383 17
= 1 7384
= 7384 1
+ 7374 7375
+ 7371 7387
+ 7369 7388
+ 64 7389
+ 7390 5
* 5 17
* 17 127
* 5 7393
* 112 127
* 5 7395
* 127 127
* 112 7397
* 5 7398
+ 112 7395
+ 7399 7400
+ 7396 7401
+ 7394 7402
+ 7392 7403
+ 7404 17
= 7405 1
+ 7389 5
+ 64 7407
+ 7403 17
+ 7392 7409
+ 7392 1
= 7410 7411
= 7409 1
+ 7388 5
+ 7369 7414
+ 7402 17
+ 7394 7416
+ 7394 1
= 7417 7418
= 7416 1
+ 7387 5
+ 7371 7421
+ 7401 17
+ 7396 7423
+ 7396 1
= 7424 7425
= 7423 1
+ 7375 5
+ 7374 7428
+ 7400 17
+ 7399 7430
+ 7399 1
= 7431 7432
= 7430 1
+ 5 7370
+ 17 7435
+ 112 25
+ 17 113
= 7437 7438
all 7154
spec 34 17 1708
spec 7440 5 7441
spec 7439 7370 7442
+ 7370 5
+ 17 7444
+ 7395 17
+ 112 7446
= 7447 113
+ 7395 1
+ 1 7395
= 7449 7450
spec 15 7370 1708
spec 7451 5 7452
refl 7445
law 7454
subst 7448 7444 7435 7453 7455
+ 7400 1
+ 112 7449
= 7457 7458
+ 4212 1
= 7460 7152
all 7461
spec 23 17 1708
spec 7462 7370 7463
spec 7459 5 7464
subst 7434 7445 7436 7456 7465
subst 7434 7436 7376 7443 7466
refl 7429
law 7468
subst 7433 7428 7376 7467 7469
+ 7401 1
+ 7399 7457
= 7471 7472
* 364 364
* 127 7474
* 17 7475
+ 7476 5
+ 7477 1
+ 7476 8
= 7478 7479
all 7480
spec 23 7374 1708
spec 7481 7375 7482
spec 7473 5 7483
subst 7427 7429 7377 7470 7484
refl 7422
law 7486
subst 7426 7421 7377 7485 7487
+ 7402 1
+ 7396 7471
= 7489 7490
* 17 6554
+ 7492 5
+ 7493 1
+ 7492 8
= 7494 7495
all 7496
spec 23 7371 1708
spec 7497 7387 7498
spec 7491 5 7499
subst 7420 7422 7378 7488 7500
refl 7415
law 7502
subst 7419 7414 7378 7501 7503
+ 7403 1
+ 7394 7489
= 7505 7506
* 112 364
* 17 7508
+ 7509 5
+ 7510 1
+ 7509 8
= 7511 7512
all 7513
spec 23 7369 1708
spec 7514 7388 7515
spec 7507 5 7516
subst 7413 7415 7379 7504 7517
refl 7408
law 7519
subst 7412 7407 7379 7518 7520
+ 7404 1
+ 7392 7505
= 7522 7523
+ 7444 1
+ 7370 8
= 7525 7526
all 7527
spec 23 64 1708
spec 7528 7389 7529
spec 7524 5 7530
subst 7406 7408 7380 7521 7531
= 7384 42
= 7383 1
+ 7371 17
+ 64 7535
+ 51 112
* 7536 7537
+ 7396 112
+ 7392 7539
* 7540 6875
= 7541 1
+ 64 7369
+ 7543 7388
+ 7392 7394
+ 7545 1
+ 7392 7418
= 7546 7547
spec 7528 7369 7529
spec 7548 7388 7549
* 64 7537
* 7535 7537
+ 7551 7552
* 7392 6875
* 7539 6875
+ 7554 7555
= 7556 1
+ 7543 7552
+ 7545 7555
= 7559 7546
= 7555 1
+ 7371 7374
+ 7562 7375
+ 7396 7399
+ 7564 1
+ 7396 7432
= 7565 7566
spec 7497 7374 7498
spec 7567 7375 7568
* 7371 7537
* 17 7537
+ 7570 7571
* 7396 6875
* 112 6875
+ 7573 7574
= 7575 1
+ 7562 7571
+ 7564 7574
= 7578 7565
= 7574 1
+ 6729 7370
* 112 51
+ 7582 7395
= 7583 7450
spec 53 17 1708
refl 7581
law 7586
subst 7584 6729 17 7585 7587
* 112 216
+ 7582 238
= 7589 7590
* 127 8
* 127 5
+ 7593 7239
= 7592 7594
all 7595
spec 74 17 1708
spec 7596 51 7597
spec 7591 112 7598
subst 7580 7581 7375 7588 7599
refl 7577
law 7601
subst 7579 7571 7375 7600 7602
+ 1 7574
= 7575 7604
= 7573 1
* 7371 51
* 7371 112
+ 7607 7608
* 7396 51
* 7396 127
+ 7610 7611
= 7612 1
+ 7371 7608
+ 7396 7611
= 7615 7425
= 7611 1
* 7370 112
* 1 7618
* 7395 127
* 5 7620
= 7621 59
* 7395 1
* 112 7239
= 7623 7624
* 7593 1
* 127 59
= 7626 7627
all 7628
spec 86 17 1708
spec 7629 112 7630
spec 7625 112 7631
refl 7619
law 7633
subst 7622 7618 7373 7632 7634
* 7396 1
* 5 7623
= 7636 7637
spec 85 7370 7236
spec 7638 112 7639
subst 7617 7619 7374 7635 7640
refl 7614
law 7642
subst 7616 7608 7374 7641 7643
+ 1 7611
= 7612 7645
spec 53 7371 1708
refl 7609
law 7648
subst 7646 7607 7371 7647 7649
subst 7613 7614 7562 7644 7650
* 7396 216
+ 7610 7636
= 7652 7653
* 7492 8
* 7492 5
* 7492 1
+ 7656 7657
= 7655 7658
all 7659
spec 74 7371 1708
spec 7660 51 7661
spec 7654 112 7662
subst 7606 7609 7562 7651 7663
refl 7572
law 7665
subst 7605 7570 7562 7664 7666
subst 7576 7577 7563 7603 7667
* 7539 1
+ 7636 238
= 7669 7670
* 7493 1
+ 7657 59
= 7672 7673
all 7674
spec 80 7371 1708
spec 7675 17 7676
spec 7671 7537 7677
subst 7561 7572 7563 7668 7678
subst 7561 7563 7388 7569 7679
refl 7558
law 7681
subst 7560 7552 7388 7680 7682
+ 1 7555
= 7556 7684
= 7554 1
* 64 51
* 64 112
+ 7687 7688
* 7392 51
* 7392 127
+ 7690 7691
= 7692 1
+ 64 7688
+ 7392 7691
= 7695 7411
* 7392 1
* 5 70
= 7697 7698
spec 85 5 7236
spec 7699 112 7700
refl 7694
law 7702
subst 7696 7688 7369 7701 7703
+ 1 7691
= 7692 7705
spec 53 64 1708
refl 7689
law 7708
subst 7706 7687 64 7707 7709
subst 7693 7694 7543 7704 7710
* 7392 216
+ 7690 7697
= 7712 7713
* 7370 8
* 7370 5
* 7370 1
+ 7716 7717
= 7715 7718
all 7719
spec 74 64 1708
spec 7720 51 7721
spec 7714 112 7722
subst 7686 7689 7543 7711 7723
refl 7553
law 7725
subst 7685 7551 7543 7724 7726
subst 7557 7558 7544 7683 7727
* 7540 1
+ 7697 7669
= 7729 7730
* 7444 1
+ 7717 59
= 7732 7733
all 7734
spec 80 64 1708
spec 7735 7535 7736
spec 7731 7537 7737
subst 7542 7553 7544 7728 7738
subst 7542 7544 7390 7550 7739
* 7536 283
* 7540 561
= 7742 7729
= 561 1
+ 112 51
spec 7132 51 7133
= 1 6907
= 6907 1
+ 112 0
s 7749
= 6914 193
add0 112
law 7752
refl 7750
law 7754
subst 7751 7749 112 7753 7755
addS 112 0
law 7757
subst 7748 7750 283 7756 7758
refl 7745
law 7760
subst 7747 7745 283 7759 7761
subst 7744 7745 7537 7746 7762
refl 7741
law 7764
subst 7743 283 7537 7763 7765
* 1 561
= 7383 7767
= 7382 1
+ 64 7371
+ 7770 17
+ 7392 7396
+ 7772 1
+ 7392 7425
= 7773 7774
spec 7528 7371 7529
spec 7775 17 7776
= 7382 4410
= 7381 1
* 1 7435
* 5 25
+ 7392 59
= 7781 7782
spec 73 5 6780
spec 7783 7370 7784
= 7381 59
= 7364 1
= 7364 42
= 7239 7231
spec 66 112 1708
spec 7789 17 7790
refl 445
law 7792
subst 7788 348 7370 7791 7793
subst 7787 7444 7435 7453 7794
refl 448
law 7796
subst 7786 445 7435 7795 7797
subst 7779 7780 7770 7785 7798
refl 449
law 7800
subst 7778 448 7770 7799 7801
subst 7769 7771 7536 7777 7802
refl 450
law 7804
subst 7768 449 7536 7803 7805
subst 7534 7741 7538 7766 7806
subst 7534 7538 7390 7740 7807
refl 451
law 7809
subst 7533 450 7390 7808 7810
subst 7386 7391 7380 7532 7811
subst 7385 451 7380 7812 7810
+ 7374 7435
+ 7371 7814
+ 7369 7815
+ 64 7816
+ 17 7817
+ 17 7395
+ 7399 7819
+ 7396 7820
+ 7394 7821
+ 7392 7822
+ 112 7823
= 7824 1
+ 17 7816
+ 64 7826
+ 112 7822
+ 7392 7828
= 7829 7411
= 7828 1
+ 17 7815
+ 7369 7832
+ 112 7821
+ 7394 7834
= 7835 7418
= 7834 1
+ 17 7814
+ 7371 7838
+ 112 7820
+ 7396 7840
= 7841 7425
= 7840 1
+ 7374 7436
+ 112 7819
+ 7399 7845
= 7846 7432
refl 7844
law 7848
subst 7847 7436 7376 7443 7849
+ 112 7432
+ 7399 113
= 7851 7852
spec 7440 7374 7441
spec 7853 7435 7854
subst 7843 7844 7377 7850 7855
refl 7839
law 7857
subst 7842 7838 7377 7856 7858
+ 112 7425
+ 7396 113
= 7860 7861
spec 7440 7371 7441
spec 7862 7814 7863
subst 7837 7839 7378 7859 7864
refl 7833
law 7866
subst 7836 7832 7378 7865 7867
+ 112 7418
+ 7394 113
= 7869 7870
spec 7440 7369 7441
spec 7871 7815 7872
subst 7831 7833 7379 7868 7873
refl 7827
law 7875
subst 7830 7826 7379 7874 7876
+ 112 7411
+ 7392 113
= 7878 7879
spec 7440 64 7441
spec 7880 7816 7881
subst 7825 7827 7380 7877 7882
= 7366 113
= 7365 1
* 1 112
+ 1 7886
+ 51 7887
* 7888 7435
* 5 127
+ 5 7890
+ 51 7891
* 7892 7819
= 7893 1
+ 7369 7562
+ 64 7895
+ 7435 7896
+ 7394 7564
+ 7392 7898
+ 7819 7899
= 7900 1
+ 7374 7370
+ 7371 7902
+ 7369 7903
+ 64 7904
+ 5 7905
+ 7399 7395
+ 7396 7907
+ 7394 7908
+ 7392 7909
+ 17 7910
= 7911 1
+ 5 7904
+ 64 7913
+ 17 7909
+ 7392 7915
= 7916 7411
= 7915 1
+ 5 7903
+ 7369 7919
+ 17 7908
+ 7394 7921
= 7922 7418
= 7921 1
+ 5 7902
+ 7371 7925
+ 17 7907
+ 7396 7927
= 7928 7425
+ 17 7432
+ 7399 25
= 7930 7931
spec 6985 7374 6986
spec 7932 7370 7933
refl 7926
law 7935
subst 7929 7925 7814 7934 7936
+ 17 7425
+ 7396 25
= 7938 7939
spec 6985 7371 6986
spec 7940 7902 7941
subst 7924 7926 7815 7937 7942
refl 7920
law 7944
subst 7923 7919 7815 7943 7945
+ 17 7418
+ 7394 25
= 7947 7948
spec 6985 7369 6986
spec 7949 7903 7950
subst 7918 7920 7816 7946 7951
refl 7914
law 7953
subst 7917 7913 7816 7952 7954
+ 17 7411
+ 7392 25
= 7956 7957
spec 6985 64 6986
spec 7958 7904 7959
subst 7912 7914 7817 7955 7960
+ 7370 7896
+ 5 7962
+ 7395 7899
+ 17 7964
= 7965 25
= 7964 1
+ 7370 7895
+ 64 7968
+ 7395 7898
+ 7392 7970
= 7971 7411
= 7970 1
+ 7370 7562
+ 7369 7974
+ 7395 7564
+ 7394 7976
= 7977 7418
= 7976 1
+ 7370 7374
+ 7371 7980
+ 7395 7399
+ 7396 7982
= 7983 7425
spec 7451 7374 7452
refl 7981
law 7986
subst 7984 7980 7902 7985 7987
+ 7395 7425
+ 7396 7449
= 7989 7990
+ 6554 8
+ 6554 1
+ 5 7993
= 7992 7994
all 7995
spec 34 7370 1708
spec 7996 7371 7997
spec 7991 7374 7998
subst 7979 7981 7903 7988 7999
refl 7975
law 8001
subst 7978 7974 7903 8000 8002
+ 7395 7418
+ 7394 7449
= 8004 8005
spec 7996 7369 7997
spec 8006 7562 8007
subst 7973 7975 7904 8003 8008
refl 7969
law 8010
subst 7972 7968 7904 8009 8011
+ 7395 7411
+ 7392 7449
= 8013 8014
spec 7996 64 7997
spec 8015 7895 8016
subst 7967 7969 7905 8012 8017
refl 7963
law 8019
subst 7966 7962 7905 8018 8020
+ 7819 1
+ 17 7449
= 8022 8023
spec 6632 7370 6633
spec 8024 7896 8025
subst 7901 7963 7906 8021 8026
subst 7901 7906 7817 7961 8027
* 51 7435
* 7887 7435
+ 8029 8030
* 51 7819
* 7891 7819
+ 8032 8033
= 8034 1
+ 7435 8030
+ 7819 8033
= 8037 8022
= 8033 1
+ 7369 7374
+ 7770 8040
+ 7394 7399
+ 7772 8042
= 8043 1
+ 7371 8040
+ 64 8045
+ 7396 8042
+ 7392 8047
= 8048 7411
+ 7396 7418
+ 7394 7425
= 8050 8051
+ 7492 1
+ 5 8053
= 7495 8054
all 8055
spec 34 7371 1708
spec 8056 7369 8057
spec 8052 7374 8058
refl 8046
law 8060
subst 8049 8045 7895 8059 8061
spec 7775 8040 7776
subst 8044 8046 7896 8062 8063
* 7886 7435
+ 7780 8065
* 5 7819
* 7890 7819
+ 8067 8068
= 8069 1
+ 7770 8065
+ 7772 8068
= 8072 7773
= 8068 1
* 7886 5
* 7886 7370
+ 8075 8076
* 7890 17
* 7890 7395
+ 8078 8079
= 8080 1
+ 7369 8076
+ 7394 8079
= 8083 7418
= 8079 1
* 112 7370
* 1 8086
* 127 7395
* 5 8088
= 8089 59
= 8088 1
* 348 112
* 7363 127
= 8093 7231
refl 8092
law 8095
subst 8094 348 7370 7791 8096
= 1 8093
* 7363 1
* 127 238
= 8099 8100
all 7253
spec 86 112 1708
spec 8102 17 8103
spec 8101 112 8104
subst 8098 8092 8086 8105 8096
subst 8091 8092 7618 8097 8106
subst 8091 7618 7373 7632 8107
refl 8087
law 8109
subst 8090 8086 7373 8108 8110
* 7890 1
* 5 7239
= 8112 8113
spec 85 112 7236
spec 8114 7370 8115
subst 8085 8087 7374 8111 8116
refl 8082
law 8118
subst 8084 8076 7374 8117 8119
+ 1 8079
= 8080 8121
= 8078 1
* 1 148
* 5 146
= 8125 59
spec 7789 5 7790
refl 8124
law 8128
subst 8126 148 7368 8127 8129
spec 8114 5 8115
subst 8123 8124 7369 8130 8131
refl 8077
law 8133
subst 8122 8075 7369 8132 8134
subst 8081 8082 8040 8120 8135
* 7890 25
+ 8078 8112
= 8137 8138
* 17 364
* 8140 8
* 8140 5
* 8140 1
+ 8142 8143
= 8141 8144
all 8145
spec 74 7886 1708
spec 8146 5 8147
spec 8139 7370 8148
subst 8074 8077 8040 8136 8149
refl 8071
law 8151
subst 8073 8065 8040 8150 8152
+ 1 8068
= 8069 8154
refl 8066
law 8156
subst 8155 7780 7770 7785 8157
subst 8070 8071 8041 8153 8158
* 7891 1
+ 59 8112
= 8160 8161
spec 79 7886 6806
spec 8162 7435 8163
subst 8039 8066 8041 8159 8164
subst 8039 8041 7896 8064 8165
refl 8036
law 8167
subst 8038 8030 7896 8166 8168
+ 1 8033
= 8034 8170
= 8032 1
* 51 7370
+ 760 8173
* 51 7395
+ 6250 8175
= 8176 1
+ 5 8173
+ 17 8175
= 8179 25
spec 56 7370 1708
refl 8178
law 8182
subst 8180 8173 7370 8181 8183
+ 1 8175
= 8176 8185
spec 56 5 1708
refl 8174
law 8188
subst 8186 760 5 8187 8189
subst 8177 8178 7435 8184 8190
* 51 25
+ 6250 55
= 8192 8193
* 51 8
+ 760 55
= 8195 8196
all 8197
spec 74 51 1708
spec 8198 5 8199
spec 8194 7370 8200
subst 8172 8174 7435 8191 8201
refl 8031
law 8203
subst 8171 8029 7435 8202 8204
subst 8035 8036 7897 8169 8205
* 7892 1
+ 55 8160
= 8207 8208
spec 6898 7887 6899
spec 8209 7435 8210
subst 7894 8031 7897 8206 8211
subst 7894 7897 7817 8028 8212
* 7888 445
* 7892 7364
= 8215 8207
refl 8214
law 8217
subst 8216 445 7435 7795 8218
* 1 7364
= 7365 8220
= 666 1
+ 7887 51
+ 7891 51
= 8224 1
+ 51 7886
+ 1 8226
+ 5 216
+ 51 8
= 8228 8229
spec 34 1 1708
spec 33 51 8231
spec 8230 7886 8232
+ 7886 51
+ 1 8234
+ 7890 51
+ 5 8236
= 8237 8
+ 7890 1
+ 1 7890
= 8239 8240
spec 15 7886 1708
spec 8241 51 8242
refl 8235
law 8244
subst 8238 8234 8226 8243 8245
+ 7891 1
+ 5 8239
= 8247 8248
spec 22 7886 6675
spec 8249 51 8250
subst 8225 8235 8227 8246 8251
subst 8225 8227 7888 8233 8252
s 7887
= 1 8224
+ 7887 0
s 8256
+ 7891 0
s 8258
= 8259 193
add0 7887
law 8261
refl 8257
law 8263
subst 8260 8256 7887 8262 8264
addS 7887 0
law 8266
subst 8225 8257 8254 8265 8267
refl 8223
law 8269
subst 8255 8223 8254 8268 8270
= 666 193
= 568 1
* 7537 1
* 6875 5
= 8275 1
+ 55 238
+ 760 7593
= 8278 1
+ 1 238
+ 5 7593
= 8281 8
spec 7789 1 7790
refl 8280
law 8284
subst 8282 238 7886 8283 8285
+ 1 7593
= 8278 8287
refl 8277
law 8289
subst 8288 55 1 7298 8290
subst 8279 8280 7887 8286 8291
* 6875 1
+ 55 7239
= 8293 8294
spec 6898 112 6899
spec 8295 1 8296
subst 8276 8277 7887 8292 8297
= 568 64
refl 288
law 8300
subst 8299 283 7537 7763 8301
subst 8273 8274 7887 8298 8302
refl 444
law 8304
subst 8272 288 7887 8303 8305
subst 8222 8254 8223 8271 8306
subst 8222 8223 7888 8253 8307
refl 446
law 8309
subst 8221 444 7888 8308 8310
subst 7885 8214 7889 8219 8311
subst 7885 7889 7817 8213 8312
refl 447
law 8314
subst 7884 446 7817 8313 8315
subst 7367 7818 7380 7883 8316
subst 7367 7380 451 7813 8317
gen 8318
gen 8319
gen 8320
gen 8321
mp 456 7362 8322
intro 8323
imp 423 6068
all 8325
imp 8326 89
all 8327
imp 8328 89
imp 204 8329
all 8330
spec 8330 1 1708
spec 92 1 1708
mp 92 8332 8333
intro 8334
imp 287 6068
all 8336
imp 8337 89
all 8338
imp 8339 89
imp 379 8340
imp 8330 8341
all 8342
imp 1338 434
all 8344
imp 8345 89
all 8346
imp 8347 89
imp 97 8348
ind 8330
* 6 112
s 8351
* 8352 1
* 303 0
s 8354
= 8353 8355
imp 8356 89
all 8357
imp 8358 89
imp 1338 8359
all 8360
spec 8346 0 1708
spec 181 1 1708
imp 97 186
imp 1515 8364
spec 1796 0 1797
spec 8365 1 8366
mp 1338 8367 1708
spec 97 1 1708
mp 97 8368 8369
mp 180 8363 8370
intro 8371
dne 8372
intro 8373
gen 8374
mp 8361 8362 8375
intro 8376
intro 8377
mp 8349 8350 8378
spec 5238 5 5239
mp 102 8380 5241
mp 379 8381 1708
mp 204 1708 8382
* 4718 17
s 8384
= 6078 8385
imp 8386 89
all 8387
imp 8388 89
imp 2295 8389
all 8390
imp 8391 89
all 8392
imp 8393 89
* 384 5
= 8395 6293
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
= 113 112
imp 8402 89
all 8403
imp 8404 89
* 514 5
= 8406 6304
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 6059 8413
imp 6231 8414
imp 4716 8415
imp 4709 8416
imp 4294 4766
imp 229 8418
all 8419
* 685 5
s 6329
= 8421 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 379 8429
imp 4847 8430
imp 8420 8431
imp 4762 8432
all 8433
= 216 519
imp 8435 89
all 8436
imp 8437 89
= 59 690
imp 8439 89
all 8440
imp 8441 89
imp 363 8442
imp 229 8443
all 8444
* 718 5
* 3961 1
s 8447
= 8446 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 379 8455
imp 375 8456
imp 8445 8457
imp 8438 8458
all 8459
all 8460
spec 400 112 1708
spec 8461 17 8462
spec 8434 17 8463
spec 8417 5 8464
mp 359 8465 1708
mp 371 8466 1708
spec 92 17 1708
mp 8405 8467 8468
mp 740 8469 1708
= 7 563
imp 8471 89
all 8472
imp 8473 89
* 6434 17
s 8475
= 6466 8476
imp 8477 89
all 8478
imp 8479 89
imp 8474 8480
all 8481
imp 8482 89
all 8483
imp 8484 89
= 7 1032
imp 8486 89
all 8487
imp 8488 89
* 4991 1
* 5022 17
s 8491
= 8490 8492
imp 8493 89
all 8494
imp 8495 89
imp 8489 8496
all 8497
imp 8498 89
all 8499
imp 8500 89
* 127 8476
+ 8502 17
* 6434 8503
s 8504
= 6466 8505
imp 8506 89
all 8507
imp 8508 89
imp 8474 8509
all 8510
* 17 6293
+ 8512 1
spec 8499 8513 1708
* 718 1
= 8515 5
imp 8516 89
all 8517
imp 8518 89
s 6544
* 6127 8520
* 112 8520
+ 8522 5
* 4718 8523
s 8524
= 1 8505
* 6434 1
s 8527
* 127 8528
+ 8529 1
* 6434 8530
s 8531
* 6436 8528
= 8532 8533
* 5022 1
s 8535
* 5 8536
+ 8537 1
* 5022 8538
s 8539
* 5022 5
s 8541
* 8542 8536
= 8540 8543
all 8544
spec 411 4718 1708
spec 8545 112 8546
spec 8534 5 8547
refl 8525
law 8549
subst 8526 8525 8521 8548 8550
= 1 127
imp 8552 89
* 6436 8476
= 6466 8554
imp 8555 89
all 8556
imp 8557 89
* 5022 364
s 8559
= 8515 8560
imp 8561 89
all 8562
imp 8563 89
* 8560 5
= 8515 8565
imp 8566 89
all 8567
imp 8568 89
imp 8564 8569
= 6386 17
imp 8571 89
all 8572
imp 8573 89
= 6386 69
imp 8575 89
all 8576
imp 8577 89
imp 8574 8578
all 8579
* 193 512
s 8581
spec 249 8582 1708
spec 8580 6127 8583
spec 8570 8520 8584
= 7 364
imp 8586 89
all 8587
imp 8588 89
= 8490 8560
imp 8590 89
all 8591
imp 8592 89
imp 6463 8593
spec 8594 1 1708
spec 209 127 6011
spec 252 1 1708
spec 251 127 8597
mp 8474 8598 1708
mp 4132 8596 8599
mp 8553 8600 1708
mp 8589 8595 8601
mp 6470 8585 8602
mp 8558 1708 8603
intro 8604
* 5022 112
s 8606
* 8560 8607
= 8490 8608
imp 8609 89
all 8610
imp 8611 89
subst 5474 1 127 1708 5598
* 1032 690
s 8614
* 8615 1
= 8616 5
imp 8617 89
all 8618
imp 8619 89
* 8520 6127
= 1 8554
* 6436 1
* 1 6436
= 8623 8624
spec 66 6127 1708
spec 8625 8520 8626
refl 8521
law 8628
subst 8622 8521 8621 8627 8629
* 3931 1
= 8631 8476
imp 8632 89
all 8633
imp 8634 89
= 8616 8607
imp 8636 89
all 8637
imp 8638 89
* 8607 5
= 8616 8640
imp 8641 89
all 8642
imp 8643 89
imp 8639 8644
* 1989 723
s 8646
* 8647 1
= 8648 17
imp 8649 89
all 8650
imp 8651 89
= 8648 69
imp 8653 89
all 8654
imp 8655 89
imp 8652 8656
all 8657
spec 249 3902 1708
spec 8658 8520 8659
spec 8645 6127 8660
* 3902 17
= 8662 8520
spec 8633 17 1708
mp 8663 8664 1708
intro 8665
mp 8635 8661 8666
subst 8620 8621 8521 8630 8667
subst 8612 127 1 8613 8668
mp 8558 1708 8669
intro 8670
mp 8553 8605 8671
intro 8672
dne 8673
subst 8519 8521 8525 8551 8674
intro 8675
gen 8676
mp 8511 8514 8677
intro 8678
mp 8501 1708 8679
intro 8680
gen 8681
mp 8398 1708 8682
intro 8683
dne 8684
mp 8485 1708 8685
intro 8686
gen 8687
mp 8401 8470 8688
intro 8689
dne 8690
mp 8394 1708 8691
intro 8692
gen 8693
mp 8328 8383 8694
intro 8695
dne 8696
intro 8697
intro 8698
gen 8699
mp 8343 8379 8700
mp 8331 8335 8701
intro 8702
intro 8703
gen 8704
gen 8705
mp 443 8324 8706
intro 8707
s 148
* 17 8709
+ 8710 5
* 112 8711
s 8712
= 8713 1
* 17 17
* 5 8715
* 1 8716
* 1 17
+ 8718 7392
+ 8717 8719
+ 51 8720
s 348
* 8722 8709
= 1 8723
= 8723 1
+ 51 7392
+ 51 8718
* 8726 8727
+ 51 7370
+ 51 7368
* 8729 8730
= 8731 1
+ 8717 7392
+ 8727 8733
* 5 7373
+ 8735 7370
+ 8730 8736
= 8737 1
+ 8718 8733
+ 51 8739
+ 7368 8736
+ 51 8741
= 8742 216
+ 8735 1
+ 7368 8744
+ 7368 1
+ 8735 8746
= 8745 8747
+ 7393 8
+ 7393 1
+ 5 8750
= 8749 8751
all 8752
spec 34 8718 1708
spec 8753 8717 8754
spec 8748 7392 8755
refl 8740
law 8757
subst 8743 8739 8720 8756 8758
+ 8730 1
+ 51 8746
= 8760 8761
+ 6894 1
= 8763 8229
all 8764
spec 23 51 1708
spec 8765 8718 8766
spec 8762 8733 8767
subst 8738 8740 8721 8759 8768
* 51 8727
* 7392 8727
+ 8770 8771
* 51 8730
* 7370 8730
+ 8773 8774
= 8775 1
+ 8727 8771
+ 8730 8774
= 8778 8760
= 8774 1
+ 7392 8717
+ 7370 1
+ 1 7370
= 8782 8783
spec 15 7392 1708
spec 8784 8717 8785
* 7392 8718
+ 7690 8787
* 7370 51
* 7370 7368
+ 8789 8790
= 8791 1
+ 7392 8787
+ 7370 8790
= 8794 8782
= 8790 1
* 1 8715
* 5 8797
* 5 7372
* 17 8799
= 8800 1
* 64 8715
spec 7699 8715 7700
* 59 8715
* 69 7372
* 1 7372
= 8805 8806
= 70 8718
spec 66 5 1708
spec 8808 1 8809
refl 8804
law 8811
subst 8807 59 64 8810 8812
= 1 8805
* 148 1
* 112 59
= 8815 8816
all 8817
spec 86 5 1708
spec 8818 1 8819
spec 84 8715 8820
subst 8814 8804 8798 8821 8812
subst 8801 8804 8802 8813 8822
subst 8801 8802 8717 8803 8823
* 17 8718
* 5 8825
* 112 7368
* 17 8827
= 8828 70
= 8827 1
* 8718 17
* 7368 1
* 5 238
= 8832 8833
spec 85 17 7236
spec 8834 17 8835
* 70 17
* 148 112
= 8838 7886
= 238 7886
spec 66 17 1708
spec 8840 1 8841
refl 8837
law 8843
subst 8839 70 8718 8842 8844
= 1 8838
spec 7629 1 7630
spec 8817 17 8847
subst 8846 8837 8825 8848 8844
subst 8830 8837 8831 8845 8849
subst 8830 8831 8797 8836 8850
refl 8826
law 8852
subst 8829 8825 8797 8851 8853
* 17 238
= 7717 8855
spec 8818 17 8819
spec 8856 8718 8857
subst 8796 8826 8798 8854 8858
subst 8796 8798 8717 8824 8859
refl 8793
law 8861
subst 8795 8787 8717 8860 8862
+ 1 8790
= 8791 8864
spec 53 7392 1708
refl 8788
law 8867
subst 8865 7690 7392 8866 8868
subst 8792 8793 8781 8863 8869
* 7370 216
+ 8789 7717
= 8871 8872
* 7395 8
* 7395 5
+ 8875 7623
= 8874 8876
all 8877
spec 74 7392 1708
spec 8878 51 8879
spec 8873 8718 8880
subst 8780 8788 8781 8870 8881
subst 8780 8781 8733 8786 8882
refl 8777
law 8884
subst 8779 8771 8733 8883 8885
+ 1 8774
= 8775 8887
= 8773 1
* 51 51
* 51 8718
+ 8890 8891
* 51 7368
+ 8890 8893
= 8894 1
+ 51 8891
+ 51 8893
= 8897 216
spec 56 8718 1708
refl 8896
law 8900
subst 8898 8891 8718 8899 8901
+ 1 8893
= 8894 8903
spec 56 51 1708
refl 8892
law 8906
subst 8904 8890 51 8905 8907
subst 8895 8896 8727 8902 8908
* 51 216
+ 8890 55
= 8910 8911
spec 8198 51 8199
spec 8912 8718 8913
subst 8889 8892 8727 8909 8914
refl 8772
law 8916
subst 8888 8770 8727 8915 8917
subst 8776 8777 8734 8886 8918
* 8729 1
+ 55 7717
= 8920 8921
spec 6898 7392 6899
spec 8922 8727 8923
subst 8732 8772 8734 8919 8924
subst 8732 8734 8721 8769 8925
* 8726 402
* 8729 8709
= 8928 8920
= 8709 1
+ 8718 51
+ 1 7368
= 8746 8932
spec 15 8718 1708
spec 8933 51 8934
s 8718
+ 7368 51
= 1 8937
= 8937 1
+ 8718 0
s 8940
+ 7368 0
s 8942
= 8943 193
add0 8718
law 8945
refl 8941
law 8947
subst 8944 8940 8718 8946 8948
addS 8718 0
law 8950
subst 8939 8941 8936 8949 8951
refl 8931
law 8953
subst 8938 8931 8936 8952 8954
= 8709 193
refl 402
law 8957
subst 8956 70 8718 8842 8958
subst 8930 8936 8931 8955 8959
subst 8930 8931 8727 8935 8960
refl 8927
law 8962
subst 8929 402 8727 8961 8963
* 1 8709
= 8723 8965
= 8722 1
+ 7392 51
spec 8784 51 8785
s 7392
+ 7370 51
= 1 8971
= 8971 1
+ 7392 0
s 8974
+ 7370 0
s 8976
= 8977 193
add0 7392
law 8979
refl 8975
law 8981
subst 8978 8974 7392 8980 8982
addS 7392 0
law 8984
subst 8973 8975 8970 8983 8985
refl 8968
law 8987
subst 8972 8968 8970 8986 8988
= 8722 193
spec 8840 5 8841
refl 407
law 8992
subst 8990 69 7392 8991 8993
subst 8967 8970 8968 8989 8994
subst 8967 8968 8726 8969 8995
refl 408
law 8997
subst 8966 407 8726 8996 8998
subst 8725 8927 8728 8964 8999
subst 8725 8728 8721 8926 9000
subst 8724 408 8721 9001 8998
+ 8720 51
+ 7368 7370
+ 8735 9004
+ 9005 51
= 9006 1
+ 51 8719
+ 8717 9008
+ 8735 216
+ 51 8744
= 9010 9011
* 17 7398
+ 9013 8
+ 9013 1
+ 5 9015
= 9014 9016
all 9017
spec 34 8717 1708
spec 9018 51 9019
spec 9012 8719 9020
+ 8719 51
+ 8717 9022
+ 9004 51
+ 8735 9024
= 9025 8744
= 9024 1
+ 8718 8726
+ 7368 216
= 9029 8761
spec 8753 51 8754
spec 9030 7392 9031
+ 8718 8968
+ 7368 8971
= 9034 8746
refl 9033
law 9036
subst 9035 8968 8726 8969 9037
+ 9004 1
+ 7368 8782
= 9039 9040
+ 7393 5
+ 9042 1
= 9043 8749
all 9044
spec 23 8718 1708
spec 9045 7392 9046
spec 9041 51 9047
subst 9027 9033 9028 9038 9048
subst 9027 9028 9008 9032 9049
refl 9023
law 9051
subst 9026 9022 9008 9050 9052
+ 9005 1
+ 8735 9039
= 9054 9055
+ 9013 5
+ 9057 1
= 9058 9014
all 9059
spec 23 8717 1708
spec 9060 8719 9061
spec 9056 51 9062
subst 9007 9023 9009 9053 9063
subst 9007 9009 8721 9021 9064
s 8720
= 1 9006
+ 8720 0
s 9068
+ 9005 0
s 9070
= 9071 193
add0 8720
law 9073
refl 9069
law 9075
subst 9072 9068 8720 9074 9076
addS 8720 0
law 9078
subst 9007 9069 9066 9077 9079
refl 9003
law 9081
subst 9067 9003 9066 9080 9082
= 8713 193
= 8712 1
* 1 7392
+ 9086 5
+ 1 9087
* 17 9088
* 5 7370
+ 9090 17
+ 5 9091
* 112 9092
= 9093 1
* 17 9087
+ 70 9095
* 112 9091
+ 148 9097
= 9098 1
+ 8718 9095
+ 7368 9097
= 9101 8746
= 9097 1
* 17 9086
+ 9104 69
* 112 9090
+ 9106 348
= 9107 1
+ 8717 69
+ 8735 348
= 9110 8744
refl 9109
law 9112
subst 9111 69 7392 8991 9113
+ 1 348
= 9107 9115
= 9106 1
* 17 7392
* 1 9118
* 5 8086
= 9120 59
= 8086 1
* 7392 17
spec 8856 17 8857
* 69 17
= 8092 7886
refl 9125
law 9127
subst 9126 69 7392 8991 9128
= 1 8092
* 348 1
* 112 70
= 9131 9132
spec 7629 5 7630
spec 9133 17 9134
subst 9130 9125 9118 9135 9128
subst 9122 9125 9123 9129 9136
subst 9122 9123 8716 9124 9137
refl 9119
law 9139
subst 9121 9118 8716 9138 9140
* 8718 7392
spec 8834 7392 8835
* 70 7392
* 148 7370
= 9145 7371
refl 9144
law 9147
subst 9146 70 8718 8842 9148
= 1 9145
spec 8817 7392 8847
subst 9150 9144 9104 9151 9148
subst 9117 9144 9142 9149 9152
subst 9117 9142 9119 9143 9153
subst 9117 9119 8717 9141 9154
refl 9105
law 9156
subst 9116 9104 8717 9155 9157
subst 9108 9109 8733 9114 9158
+ 9090 1
* 112 9160
+ 9106 238
= 9161 9162
spec 7596 9086 7597
spec 9163 5 9164
subst 9103 9105 8733 9159 9165
refl 9100
law 9167
subst 9102 9095 8733 9166 9168
+ 1 9097
= 9098 9170
refl 9096
law 9172
subst 9171 70 8718 8842 9173
subst 9099 9100 8739 9169 9174
spec 7596 1 7597
spec 6742 9087 9176
subst 9094 9096 8739 9175 9177
subst 9094 8739 8720 8756 9178
= 8712 238
= 8711 1
+ 9087 1
+ 9091 5
= 9183 1
+ 9086 13
+ 9090 8
+ 5 9160
= 9186 9187
* 17 7395
+ 9189 8
+ 9189 1
+ 5 9191
= 9190 9192
all 9193
spec 34 9086 1708
spec 9194 1 9195
spec 9188 5 9196
+ 9086 8
+ 9090 18
= 9199 9160
refl 9198
law 9201
subst 9200 8 13 6943 9202
+ 9091 1
+ 9090 25
= 9204 9205
+ 9189 5
+ 9207 1
= 9208 9190
all 9209
spec 23 9086 1708
spec 9210 5 9211
spec 9206 1 9212
subst 9184 9198 9185 9203 9213
subst 9184 9185 9088 9197 9214
= 8711 13
= 8710 1
* 5 8727
* 17 8730
= 9219 1
+ 5 9086
spec 6037 9086 6038
* 5 8718
+ 6726 9223
* 17 7368
+ 6729 9225
= 9226 1
+ 5 9223
+ 17 9225
= 9229 25
= 9225 1
* 64 17
spec 7699 17 7700
* 59 17
* 69 112
= 9235 7886
refl 9234
law 9237
subst 9236 59 64 8810 9238
= 1 9235
spec 84 17 8820
subst 9240 9234 9223 9241 9238
subst 9231 9234 9232 9239 9242
subst 9231 9232 9086 9233 9243
refl 9228
law 9245
subst 9230 9223 9086 9244 9246
+ 1 9225
= 9226 9248
refl 9224
law 9250
subst 9249 6726 5 6752 9251
subst 9227 9228 9221 9247 9252
spec 6759 8718 6760
subst 9220 9224 9221 9253 9254
subst 9220 9221 9087 9222 9255
= 8710 70
refl 403
law 9258
subst 9257 402 8727 8961 9259
subst 9217 9218 9087 9256 9260
refl 404
law 9262
subst 9216 403 9087 9261 9263
subst 9181 9182 9088 9215 9264
refl 405
law 9266
subst 9180 404 9088 9265 9267
subst 9085 9089 8720 9179 9268
refl 406
law 9270
subst 9084 405 8720 9269 9271
subst 8714 9066 9003 9083 9272
subst 8714 9003 8721 9065 9273
subst 8714 8721 408 9002 9274
gen 9275
gen 9276
gen 9277
mp 412 8708 9278
intro 9279
* 3691 5
* 3902 1
s 9282
= 9281 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
= 58 364
imp 9291 89
all 9292
spec 4715 193 1708
spec 220 1 1708
mp 220 9294 9295
= 113 127
imp 9297 89
all 9298
imp 9299 89
imp 635 186
imp 4600 9301
spec 1796 17 1797
spec 9302 112 9303
+ 193 5
= 9305 17
spec 421 5 1708
+ 6 17
= 9308 1
+ 51 13
+ 168 5
= 1 9311
= 9311 1
+ 51 17
+ 9314 5
= 9315 1
+ 51 18
= 9317 216
refl 8229
law 9319
subst 9318 8 13 6943 9320
+ 9314 1
+ 51 25
= 9322 9323
spec 8765 5 8766
spec 9324 1 9325
subst 9316 8229 9310 9321 9326
= 9311 13
= 168 1
+ 5 51
spec 6037 51 6038
+ 17 51
= 1 9332
= 9332 1
+ 5 0
s 9335
+ 17 0
s 9337
= 9338 193
add0 5
law 9340
refl 9336
law 9342
subst 9339 9335 5 9341 9343
addS 5 0
law 9345
subst 9334 9336 6 9344 9346
refl 9330
law 9348
subst 9333 9330 6 9347 9349
subst 9329 9330 6894 9331 9350
refl 7
law 9352
subst 9328 6 6894 9351 9353
subst 9313 8763 9310 9327 9354
subst 9312 7 9310 9355 9353
+ 216 5
spec 8765 1 8766
spec 8764 5 9358
= 9308 42
= 6 1
+ 1 51
spec 15 1 1708
spec 14 51 9363
= 1 9330
= 9330 1
+ 1 0
s 9367
= 9336 193
add0 1
law 9370
refl 9368
law 9372
subst 9369 9367 1 9371 9373
addS 1 0
law 9375
subst 9366 9368 193 9374 9376
refl 9362
law 9378
subst 9365 9362 193 9377 9379
subst 9361 9362 216 9364 9380
refl 9305
law 9382
subst 9360 193 216 9381 9383
subst 9309 9357 9310 9359 9384
subst 9309 9310 7 9356 9385
subst 9309 7 17 1708 9386
mp 9306 9307 9387
intro 9388
mp 423 9304 9389
mp 9300 9390 1708
mp 6059 9296 9391
* 4869 5
s 8631
= 9393 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
* 3691 1
* 3690 3690
* 3690 9403
s 9404
= 9402 9405
imp 9406 89
all 9407
= 216 3690
imp 9409 89
all 9410
imp 9411 89
spec 346 380 1708
= 216 568
imp 9414 89
all 9415
imp 9416 89
imp 229 9417
imp 6239 9418
spec 236 168 1708
spec 9419 364 9420
mp 6235 9421 6271
mp 4762 9422 1708
mp 9412 9413 9423
* 563 690
s 9425
* 9426 5
s 8616
= 9427 9428
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
* 561 17
* 561 4868
* 9436 9437
+ 9438 5
* 4869 9439
= 9440 9394
imp 9441 89
all 9442
imp 9443 89
* 283 3690
* 860 9445
+ 9446 1
spec 9433 9447 1708
* 3691 9447
* 3902 9446
s 9450
= 9449 9451
spec 9442 9446 1708
= 9440 1
* 3691 9446
+ 9455 9402
* 4869 9438
+ 9457 9393
= 9458 1
+ 9455 9405
* 4868 4868
* 4868 9461
s 9462
+ 9457 9463
= 9464 1
* 513 9446
s 9466
+ 9455 9467
* 2972 9438
s 9469
+ 9457 9470
= 9471 1
+ 3691 513
* 9473 9446
s 9474
+ 4869 2972
* 9476 9438
s 9477
* 1 9438
s 9479
= 9478 9480
= 1 3931
= 3931 1
+ 283 168
* 9484 512
s 9485
+ 561 283
* 9487 519
s 9488
= 9489 1
+ 3690 513
s 9491
= 1 9476
+ 4869 1
+ 4868 1
s 9495
= 9494 9496
spec 11 3690 1708
spec 9497 513 9498
refl 9473
law 9500
subst 9493 9473 9492 9499 9501
= 9489 193
* 9487 1
+ 571 288
= 9504 9505
+ 563 5
* 9507 1
+ 5470 59
= 9508 9509
all 9510
spec 80 283 1708
spec 9511 168 9512
spec 9506 512 9513
refl 9486
law 9515
subst 9503 9485 9491 9514 9516
subst 9490 9492 9473 9502 9517
* 1 519
s 9519
= 3931 9520
+ 283 17
s 9522
= 1 9487
addS 283 17
law 9525
refl 9484
law 9527
subst 9524 9484 9523 9526 9528
= 563 193
+ 561 112
= 1 9531
refl 9522
law 9533
subst 9532 9522 127 1708 9534
refl 561
law 9536
subst 9530 127 9522 9535 9537
subst 6906 9523 9484 9529 9538
refl 3902
law 9540
subst 9521 561 9484 9539 9541
subst 9483 9486 9473 9518 9542
subst 9482 3902 9473 9543 9541
refl 9475
law 9545
subst 9481 9473 3902 9544 9546
+ 9455 9466
s 9548
+ 9457 9469
s 9550
= 9551 193
= 1 9477
* 9476 1
* 4869 1
* 2972 1
+ 9555 9556
= 9554 9557
+ 9426 5
* 9559 1
* 9426 1
+ 9561 59
= 9560 9562
all 9563
spec 80 3691 1708
spec 9564 513 9565
spec 9558 9446 9566
refl 9474
law 9568
subst 9553 9474 9548 9567 9569
refl 9549
law 9571
subst 9552 9548 9474 9570 9572
addS 9455 9466
law 9574
subst 9472 9549 9475 9573 9575
subst 9472 9475 9451 9547 9576
+ 9457 193
= 9464 9578
= 1 9469
= 9469 1
* 168 860
* 512 9445
* 9582 9583
* 519 9437
* 1 9585
= 9586 9462
* 283 9436
= 1 9588
= 9588 1
* 168 5
* 283 9591
* 283 17
* 561 9593
= 9594 571
refl 9592
law 9596
subst 9595 9591 512 1708 9597
+ 9090 7368
+ 7392 9599
+ 5 9600
= 1 9594
= 9594 1
+ 5 7392
* 7537 9604
* 6875 7375
= 9606 1
+ 9604 9599
+ 7375 1
+ 17 8782
= 9609 9610
spec 6632 7392 6633
spec 9611 9599 9612
* 51 9604
* 112 9604
+ 9614 9615
* 51 7375
* 127 7375
+ 9617 9618
= 9619 1
+ 9604 9615
+ 7375 9618
= 9622 9609
= 9618 1
+ 7368 9090
+ 1 7393
= 8750 9626
spec 15 7368 1708
spec 9627 9090 9628
* 112 7392
+ 148 9630
* 127 7370
+ 146 9632
= 9633 1
+ 7368 9630
+ 7393 9632
= 9636 8750
= 9632 1
* 5 348
* 17 7363
= 9640 70
refl 9639
law 9642
subst 9641 348 7370 7791 9643
* 7368 17
* 7393 1
* 17 7239
= 9646 9647
spec 8818 112 8819
spec 9648 17 9649
* 148 17
* 146 112
= 9652 7886
refl 9651
law 9654
subst 9653 148 7368 8127 9655
= 1 9652
* 146 1
* 127 70
= 9658 9659
spec 8102 5 8103
spec 9660 17 9661
subst 9657 9651 9630 9662 9655
subst 9638 9651 9645 9656 9663
subst 9638 9645 9639 9650 9664
subst 9638 9639 9090 9644 9665
refl 9635
law 9667
subst 9637 9630 9090 9666 9668
+ 1 9632
= 9633 9670
refl 9631
law 9672
subst 9671 148 7368 8127 9673
subst 9634 9635 9625 9669 9674
* 127 25
+ 146 7239
= 9676 9677
* 364 8
+ 7241 6891
= 9679 9680
all 9681
spec 74 112 1708
spec 9682 5 9683
spec 9678 7392 9684
subst 9624 9631 9625 9675 9685
subst 9624 9625 9599 9629 9686
refl 9621
law 9688
subst 9623 9615 9599 9687 9689
+ 1 9618
= 9619 9691
= 9617 1
* 51 7392
+ 760 9694
+ 6250 8173
= 9696 1
+ 5 9694
+ 17 8173
= 9699 25
spec 56 7392 1708
refl 9698
law 9702
subst 9700 9694 7392 9701 9703
+ 1 8173
= 9696 9705
refl 9695
law 9707
subst 9706 760 5 8187 9708
subst 9697 9698 9604 9704 9709
spec 8194 7392 8200
subst 9693 9695 9604 9710 9711
refl 9616
law 9713
subst 9692 9614 9604 9712 9714
subst 9620 9621 9608 9690 9715
spec 8295 9604 8296
subst 9607 9616 9608 9716 9717
subst 9607 9608 9601 9613 9718
* 7537 9591
* 6875 9593
= 9721 8293
= 9593 1
* 9314 5
* 7537 17
= 9725 1
+ 760 69
+ 6250 348
= 9728 1
+ 5 69
+ 17 348
= 9731 25
refl 9730
law 9733
subst 9732 69 7392 8991 9734
= 9728 9115
refl 9727
law 9737
subst 9736 760 5 8187 9738
subst 9729 9730 9604 9735 9739
= 8274 8277
spec 6898 17 6899
spec 9741 5 9742
subst 9726 9727 9604 9740 9743
= 9593 8718
= 283 1
spec 4411 51 4412
= 1 7745
= 7745 1
= 7750 193
add0 17
law 9751
refl 9338
law 9753
subst 9750 9337 17 9752 9754
addS 17 0
law 9756
subst 9749 9338 168 9755 9757
refl 9332
law 9759
subst 9748 9332 168 9758 9760
subst 9746 9332 9314 9747 9761
refl 9591
law 9763
subst 9745 168 9314 9762 9764
subst 9723 9724 9604 9744 9765
refl 9720
law 9767
subst 9722 9591 9604 9766 9768
* 1 9593
= 9594 9770
subst 9771 283 7537 7763 9597
subst 9603 9720 9605 9769 9772
subst 9603 9605 9601 9719 9773
subst 9602 9592 9601 9774 9597
+ 5 7368
* 9314 9776
+ 17 7393
* 7537 9778
= 9779 1
+ 7392 9090
+ 9776 9781
+ 7370 9189
+ 9778 9783
= 9784 1
+ 7368 9781
+ 5 9786
+ 7393 9783
+ 17 9788
= 9789 25
= 9788 1
+ 7392 9625
+ 7393 9189
+ 7370 9793
= 9794 8782
refl 9792
law 9796
subst 9795 9625 9599 9629 9797
+ 7393 8782
+ 7370 8750
= 9799 9800
+ 7508 8
+ 7508 1
+ 5 9803
= 9802 9804
all 9805
spec 34 7368 1708
spec 9806 7392 9807
spec 9801 9090 9808
subst 9791 9792 9600 9798 9809
refl 9787
law 9811
subst 9790 9786 9600 9810 9812
+ 9778 1
+ 17 8750
= 9814 9815
spec 6632 7368 6633
spec 9816 9781 9817
subst 9785 9787 9601 9813 9818
* 51 9776
* 17 9776
+ 9820 9821
* 51 9778
* 112 9778
+ 9823 9824
= 9825 1
+ 9776 9821
+ 9778 9824
= 9828 9814
= 9824 1
+ 69 9225
* 112 7393
+ 348 9832
= 9833 1
+ 7392 9225
+ 7370 9832
= 9836 8782
= 9832 1
* 7392 112
spec 8856 112 8857
* 348 127
= 9841 7231
refl 9235
law 9843
subst 9842 69 7392 8991 9844
= 1 9841
spec 9133 112 9134
subst 9846 9235 9225 9847 9844
subst 9838 9235 9839 9845 9848
subst 9838 9839 9090 9840 9849
refl 9835
law 9851
subst 9837 9225 9090 9850 9852
+ 1 9832
= 9833 9854
refl 9831
law 9856
subst 9855 69 7392 8991 9857
subst 9834 9835 9781 9853 9858
* 112 25
+ 348 238
= 9860 9861
spec 7596 5 7597
spec 9862 7368 9863
subst 9830 9831 9781 9859 9864
refl 9827
law 9866
subst 9829 9821 9781 9865 9867
+ 1 9824
= 9825 9869
= 9823 1
+ 760 8893
* 51 7393
+ 6250 9873
= 9874 1
+ 5 8893
+ 17 9873
= 9877 25
spec 56 7368 1708
refl 9876
law 9880
subst 9878 8893 7368 9879 9881
+ 1 9873
= 9874 9883
refl 9872
law 9885
subst 9884 760 5 8187 9886
subst 9875 9876 9776 9882 9887
spec 8194 7368 8200
subst 9871 9872 9776 9888 9889
refl 9822
law 9891
subst 9870 9820 9776 9890 9892
subst 9826 9827 9782 9868 9893
spec 9741 9776 9742
subst 9780 9822 9782 9894 9895
subst 9780 9782 9601 9819 9896
* 9314 860
* 7537 9436
= 9899 8274
= 9436 1
* 7537 5
* 6875 17
= 9903 1
+ 760 148
+ 6250 146
= 9906 1
+ 5 148
+ 17 146
= 9909 25
refl 9908
law 9911
subst 9910 148 7368 8127 9912
+ 1 146
= 9906 9914
refl 9905
law 9916
subst 9915 760 5 8187 9917
subst 9907 9908 9776 9913 9918
spec 8295 5 8296
subst 9904 9905 9776 9919 9920
= 9436 8718
refl 860
law 9923
subst 9922 283 7537 7763 9924
subst 9901 9902 9776 9921 9925
refl 9898
law 9927
subst 9900 860 9776 9926 9928
* 1 9436
= 9588 9930
refl 9582
law 9932
subst 9931 168 9314 9762 9933
subst 9590 9898 9777 9929 9934
subst 9590 9777 9601 9897 9935
subst 9590 9601 9592 9775 9936
subst 9590 9592 3690 9598 9937
subst 9589 9582 3690 9938 9933
* 4868 1
= 9940 9462
= 1 9585
= 9585 1
* 512 283
* 9944 3690
* 519 561
* 9946 4868
* 1 4868
= 9947 9948
* 519 1
= 9950 9519
spec 66 512 1708
spec 9951 283 9952
refl 9945
law 9954
subst 9949 9944 3690 9953 9955
= 1 9947
* 9946 1
* 519 571
= 9958 9959
* 690 5
* 9961 1
* 690 59
= 9962 9963
all 9964
spec 86 512 1708
spec 9965 283 9966
spec 9960 3690 9967
subst 9957 9945 9583 9968 9955
subst 9943 9945 9403 9956 9969
refl 9583
law 9971
subst 9942 9583 9403 9970 9972
refl 9404
law 9974
subst 9941 9403 9583 9973 9975
subst 9587 3690 9582 9939 9976
* 9436 1
* 2972 9978
* 9588 9950
= 9979 9980
* 3861 59
* 690 1
* 568 9983
= 9982 9984
all 9985
* 5466 59
* 4087 70
= 9987 9988
all 9989
all 9990
spec 354 168 1708
spec 9991 512 9992
spec 9986 860 9993
spec 9981 9445 9994
subst 9581 9584 9404 9977 9995
refl 9466
law 9997
subst 9580 9466 9404 9996 9998
refl 9460
law 10000
subst 9579 9404 9466 9999 10001
subst 9465 9468 9451 9577 10002
+ 9457 1
= 9458 10004
refl 9456
law 10006
subst 10005 9402 9405 1708 10007
subst 9459 9460 9451 10003 10008
+ 9438 1
* 4869 10010
+ 9457 9555
= 10011 10012
* 9426 8
+ 9427 9561
= 10014 10015
all 10016
spec 74 3691 1708
spec 10017 9446 10018
spec 10013 1 10019
subst 9454 9456 9451 10009 10020
mp 9452 9453 10021
intro 10022
mp 9444 9448 10023
intro 10024
mp 9435 1708 10025
intro 10026
gen 10027
mp 9408 9424 10028
intro 10029
dne 10030
mp 9401 1708 10031
intro 10032
gen 10033
mp 9293 9392 10034
intro 10035
dne 10036
mp 9290 1708 10037
intro 10038
gen 10039
mp 378 1708 10040
intro 10041
dne 10042
intro 10043
intro 10044
intro 10045
intro 10046
gen 10047
gen 10048
gen 10049
gen 10050
mp 401 9280 10051
intro 10052
* 7363 69
= 10054 1
* 112 83
* 112 69
* 127 10057
= 10058 1
* 112 7698
* 146 148
= 1 10061
spec 9660 70 9661
refl 350
law 10064
subst 10062 350 10060 10063 10065
= 10058 7239
= 10057 1
* 17 148
= 1 10069
= 10069 1
= 10069 70
refl 7698
law 10073
subst 10072 70 8718 8842 10074
subst 10071 9223 9086 9244 10075
subst 10070 7698 9086 10076 10074
* 17 64
= 9630 1
* 1 69
= 9639 59
refl 10080
law 10082
subst 10081 69 7392 8991 10083
* 8718 5
spec 8834 5 8835
* 70 5
= 9651 8718
refl 10087
law 10089
subst 10088 70 8718 8842 10090
= 1 9651
spec 8817 5 8847
subst 10092 10087 10078 10093 10090
subst 10079 10087 10085 10091 10094
subst 10079 10085 10080 10086 10095
subst 10079 10080 9086 10084 10096
= 10057 238
refl 83
law 10099
subst 10098 59 64 8810 10100
subst 10068 10078 9086 10097 10101
subst 10068 9086 7698 10077 10102
refl 10056
law 10104
subst 10067 83 7698 10103 10105
subst 10059 10060 350 10066 10106
spec 8101 59 8104
subst 10055 10056 350 10107 10108
gen 10109
gen 10110
gen 10111
gen 10112
mp 355 10053 10113
intro 10114
spec 337 1 1708
mp 229 10116 1708
* 168 1
* 17 8715
s 10119
= 10118 10120
imp 10121 89
all 10122
imp 10123 89
s 59
* 6 10125
= 10126 341
spec 10122 10125 1708
s 64
* 193 10129
* 1 1
* 1 10131
s 10132
= 10130 10133
subst 3483 5 193 1708 3485
s 6
* 6 5
s 10137
* 10136 10138
= 10139 1
+ 10131 10132
+ 10131 10141
+ 10131 10142
+ 1 10143
+ 1 10144
+ 1 10145
+ 51 10146
+ 51 10147
* 193 193
* 193 10149
s 10150
* 6 6
* 6 10152
s 10153
= 1 10154
= 10154 1
+ 10147 51
+ 339 340
+ 339 10158
+ 339 10159
+ 5 10160
+ 5 10161
+ 5 10162
+ 51 10163
+ 10164 51
= 10165 1
+ 10146 51
+ 51 10167
+ 10163 51
+ 51 10169
= 10170 216
= 10169 1
+ 51 10145
+ 1 10173
spec 8230 10145 8232
+ 10145 51
+ 1 10176
+ 10162 51
+ 5 10178
= 10179 8
= 10178 1
+ 51 10144
+ 1 10182
spec 8230 10144 8232
+ 10144 51
+ 1 10185
+ 10161 51
+ 5 10187
= 10188 8
= 10187 1
+ 51 10143
+ 1 10191
spec 8230 10143 8232
+ 10143 51
+ 1 10194
+ 10160 51
+ 5 10196
= 10197 8
= 10196 1
+ 51 10142
+ 10131 10200
+ 339 216
+ 339 1
+ 51 10203
= 10202 10204
+ 8715 8
+ 8715 1
+ 5 10207
= 10206 10208
all 10209
spec 34 10131 1708
spec 10210 51 10211
spec 10205 10142 10212
+ 10142 51
+ 10131 10214
+ 10159 51
+ 339 10216
= 10217 10203
= 10216 1
+ 51 10141
+ 10131 10220
spec 10205 10141 10212
+ 10141 51
+ 10131 10223
+ 10158 51
+ 339 10225
= 10226 10203
= 10225 1
+ 51 10132
+ 10131 10229
spec 10205 10132 10212
+ 10132 51
+ 10131 10232
+ 340 51
+ 339 10234
= 10235 10203
+ 340 1
+ 1 340
= 10237 10238
spec 15 10132 1708
spec 10239 51 10240
refl 10233
law 10242
subst 10236 10232 10229 10241 10243
+ 10158 1
+ 339 10237
= 10245 10246
+ 8715 5
+ 10248 1
= 10249 10206
all 10250
spec 23 10131 1708
spec 10251 10132 10252
spec 10247 51 10253
subst 10228 10233 10230 10244 10254
subst 10228 10230 10220 10231 10255
refl 10224
law 10257
subst 10227 10223 10220 10256 10258
+ 10159 1
+ 339 10245
= 10260 10261
spec 10251 10141 10252
spec 10262 51 10263
subst 10219 10224 10221 10259 10264
subst 10219 10221 10200 10222 10265
refl 10215
law 10267
subst 10218 10214 10200 10266 10268
+ 10160 1
+ 339 10260
= 10270 10271
spec 10251 10142 10252
spec 10272 51 10273
subst 10199 10215 10201 10269 10274
subst 10199 10201 10191 10213 10275
refl 10195
law 10277
subst 10198 10194 10191 10276 10278
+ 10161 1
+ 5 10270
= 10280 10281
spec 22 10143 6675
spec 10282 51 10283
subst 10190 10195 10192 10279 10284
subst 10190 10192 10182 10193 10285
refl 10186
law 10287
subst 10189 10185 10182 10286 10288
+ 10162 1
+ 5 10280
= 10290 10291
spec 22 10144 6675
spec 10292 51 10293
subst 10181 10186 10183 10289 10294
subst 10181 10183 10173 10184 10295
refl 10177
law 10297
subst 10180 10176 10173 10296 10298
+ 10163 1
+ 5 10290
= 10300 10301
spec 22 10145 6675
spec 10302 51 10303
subst 10172 10177 10174 10299 10304
subst 10172 10174 10147 10175 10305
refl 10168
law 10307
subst 10171 10167 10147 10306 10308
+ 10164 1
+ 51 10300
= 10310 10311
spec 8765 10146 8766
spec 10312 51 10313
subst 10166 10168 10148 10309 10314
s 10147
= 1 10165
+ 10147 0
s 10318
+ 10164 0
s 10320
= 10321 193
add0 10147
law 10323
refl 10319
law 10325
subst 10322 10318 10147 10324 10326
addS 10147 0
law 10328
subst 10166 10319 10316 10327 10329
refl 10157
law 10331
subst 10317 10157 10316 10330 10332
= 10154 193
= 10153 1
+ 1 10131
+ 1 10336
+ 51 10337
* 216 10338
+ 5 339
+ 5 10340
+ 51 10341
* 6894 10342
= 10343 1
+ 1 10142
+ 10338 10345
+ 5 10159
+ 10342 10347
= 10348 1
+ 10337 10345
+ 51 10350
+ 10341 10347
+ 51 10352
= 10353 216
= 10352 1
+ 10336 10345
+ 1 10356
+ 10340 10347
+ 5 10358
= 10359 8
= 10358 1
+ 10131 10345
+ 1 10362
+ 339 10347
+ 5 10364
= 10365 8
+ 339 8
+ 5 10203
= 10367 10368
spec 10210 1 10211
spec 10369 10142 10370
refl 10363
law 10372
subst 10366 10362 10144 10371 10373
+ 10340 1
= 10375 10368
spec 22 10131 6675
spec 10376 10345 10377
subst 10361 10363 10145 10374 10378
refl 10357
law 10380
subst 10360 10356 10145 10379 10381
+ 10341 1
+ 5 10375
= 10383 10384
spec 22 10336 6675
spec 10385 10345 10386
subst 10355 10357 10146 10382 10387
refl 10351
law 10389
subst 10354 10350 10146 10388 10390
+ 10342 1
+ 51 10383
= 10392 10393
spec 8765 10337 8766
spec 10394 10345 10395
subst 10349 10351 10147 10391 10396
* 51 10338
* 1 10338
+ 10398 10399
* 51 10342
* 5 10342
+ 10401 10402
= 10403 1
+ 10338 10399
+ 10342 10402
= 10406 10392
= 10402 1
* 1 10337
+ 52 10409
* 5 10341
+ 6726 10411
= 10412 1
+ 1 10409
+ 5 10411
= 10415 8
= 10411 1
* 1 10336
+ 10131 10418
* 5 10340
+ 339 10420
= 10421 10203
* 5 8
+ 339 59
= 10423 10424
spec 73 1 6780
spec 10425 10131 10426
refl 10419
law 10428
subst 10422 10418 10141 10427 10429
spec 10425 10336 10426
subst 10417 10419 10142 10430 10431
refl 10414
law 10433
subst 10416 10409 10142 10432 10434
+ 1 10411
= 10412 10436
refl 10410
law 10438
subst 10437 52 1 6788 10439
subst 10413 10414 10345 10435 10440
spec 6795 10337 6796
subst 10408 10410 10345 10441 10442
refl 10405
law 10444
subst 10407 10399 10345 10443 10445
+ 1 10402
= 10403 10447
= 10401 1
* 51 10337
+ 8890 10450
* 51 10341
+ 8890 10452
= 10453 1
+ 51 10450
+ 51 10452
= 10456 216
= 10452 1
* 51 10336
+ 55 10459
* 51 10340
+ 760 10461
= 10462 1
+ 1 10459
+ 5 10461
= 10465 8
= 10461 1
* 51 10131
+ 55 10468
* 51 339
+ 760 10470
= 10471 1
+ 1 10468
+ 5 10470
= 10474 8
spec 56 10131 1708
refl 10473
law 10477
subst 10475 10468 10131 10476 10478
+ 1 10470
= 10471 10480
refl 10469
law 10482
subst 10481 55 1 7298 10483
subst 10472 10473 10336 10479 10484
spec 8198 1 8199
spec 8197 10131 10486
subst 10467 10469 10336 10485 10487
refl 10464
law 10489
subst 10466 10459 10336 10488 10490
+ 1 10461
= 10462 10492
refl 10460
law 10494
subst 10493 55 1 7298 10495
subst 10463 10464 10337 10491 10496
spec 8197 10336 10486
subst 10458 10460 10337 10497 10498
refl 10455
law 10500
subst 10457 10450 10337 10499 10501
+ 1 10452
= 10453 10503
refl 10451
law 10505
subst 10504 8890 51 8905 10506
subst 10454 10455 10338 10502 10507
spec 8912 10337 8913
subst 10449 10451 10338 10508 10509
refl 10400
law 10511
subst 10448 10398 10338 10510 10512
subst 10404 10405 10346 10446 10513
spec 6898 1 6899
spec 6897 10338 10515
subst 10344 10400 10346 10514 10516
subst 10344 10346 10147 10397 10517
* 216 10149
* 6894 10152
= 10520 6895
= 10152 1
* 216 216
* 6894 6894
= 10524 1
+ 216 10336
spec 8764 10336 9358
* 1 216
+ 8910 10528
* 51 6894
* 5 6894
+ 10530 10531
= 10532 1
+ 216 10528
+ 6894 10531
= 10535 8763
= 10531 1
+ 52 10131
+ 6726 339
+ 1 339
= 10539 10540
refl 10538
law 10542
subst 10541 52 1 6788 10543
spec 6795 1 6796
subst 10537 10538 10336 10544 10545
refl 10534
law 10547
subst 10536 10528 10336 10546 10548
+ 1 10531
= 10532 10550
= 10530 1
+ 8890 760
= 10553 1
+ 51 55
+ 51 760
= 10556 216
refl 10555
law 10558
subst 10557 55 1 7298 10559
+ 1 760
= 10553 10561
refl 8911
law 10563
subst 10562 8890 51 8905 10564
subst 10554 10555 216 10560 10565
spec 8912 1 8913
subst 10552 8911 216 10566 10567
refl 10529
law 10569
subst 10551 8910 216 10568 10570
subst 10533 10534 10526 10549 10571
spec 6897 216 10515
subst 10525 10529 10526 10572 10573
subst 10525 10526 10338 10527 10574
* 216 193
* 6894 6
= 10577 6895
refl 10576
law 10579
subst 10578 193 216 9381 10580
* 1 6
= 10152 10582
refl 10149
law 10584
subst 10583 193 216 9381 10585
subst 10522 10576 10523 10581 10586
subst 10522 10523 10338 10575 10587
refl 10519
law 10589
subst 10521 10149 10338 10588 10590
* 1 10152
= 10153 10592
refl 10150
law 10594
subst 10593 193 216 9381 10595
subst 10335 10519 10339 10591 10596
subst 10335 10339 10147 10518 10597
refl 10151
law 10599
subst 10334 10150 10147 10598 10600
subst 10156 10316 10157 10333 10601
subst 10156 10157 10148 10315 10602
subst 10155 10151 10148 10603 10600
+ 51 216
+ 51 10336
* 10605 10606
+ 51 6894
+ 51 10340
* 10608 10609
= 10610 1
+ 1 10345
+ 51 10612
+ 10606 10613
+ 5 10347
+ 51 10615
+ 10609 10616
= 10617 1
+ 10336 10613
+ 51 10619
+ 10340 10616
+ 51 10621
= 10622 216
= 10621 1
+ 10131 10613
+ 1 10625
+ 339 10616
+ 5 10627
= 10628 8
= 10627 1
+ 10131 10612
+ 51 10631
+ 339 10615
+ 51 10633
= 10634 216
= 10633 1
spec 10369 10345 10370
subst 10636 10363 10145 10374 10637
refl 10632
law 10639
subst 10635 10631 10145 10638 10640
spec 10205 10612 10212
subst 10630 10632 10173 10641 10642
refl 10626
law 10644
subst 10629 10625 10173 10643 10645
spec 10376 10613 10377
subst 10624 10626 10174 10646 10647
subst 10624 10174 10147 10175 10648
refl 10620
law 10650
subst 10623 10619 10147 10649 10651
+ 10609 1
+ 51 10375
= 10653 10654
spec 8765 10336 8766
spec 10655 10613 10656
subst 10618 10620 10148 10652 10657
* 51 10606
* 216 10606
+ 10659 10660
* 51 10609
* 6894 10609
+ 10662 10663
= 10664 1
+ 10606 10660
+ 10609 10663
= 10667 10653
= 10663 1
+ 1 10141
+ 10606 10670
+ 5 10158
+ 10609 10672
= 10673 1
+ 10336 10670
+ 51 10675
+ 10340 10672
+ 51 10677
= 10678 216
= 10677 1
+ 10131 10670
+ 1 10681
+ 339 10672
+ 5 10683
= 10684 8
spec 10369 10141 10370
refl 10682
law 10687
subst 10685 10681 10345 10686 10688
spec 10376 10670 10377
subst 10680 10682 10612 10689 10690
refl 10676
law 10692
subst 10679 10675 10612 10691 10693
spec 10655 10670 10656
subst 10674 10676 10613 10694 10695
* 1 10606
+ 10659 10697
* 5 10609
+ 10662 10699
= 10700 1
+ 10606 10697
+ 10609 10699
= 10703 10653
= 10699 1
+ 52 10418
+ 6726 10420
= 10707 1
+ 1 10418
+ 5 10420
= 10710 8
refl 10709
law 10712
subst 10711 10418 10141 10427 10713
+ 1 10420
= 10707 10715
refl 10706
law 10717
subst 10716 52 1 6788 10718
subst 10708 10709 10670 10714 10719
spec 6795 10336 6796
subst 10705 10706 10670 10720 10721
refl 10702
law 10723
subst 10704 10697 10670 10722 10724
+ 1 10699
= 10700 10726
= 10662 1
+ 8890 10459
+ 8890 10461
= 10730 1
+ 51 10459
+ 51 10461
= 10733 216
refl 10732
law 10735
subst 10734 10459 10336 10488 10736
= 10730 10492
refl 10729
law 10739
subst 10738 8890 51 8905 10740
subst 10731 10732 10606 10737 10741
spec 8912 10336 8913
subst 10728 10729 10606 10742 10743
refl 10698
law 10745
subst 10727 10659 10606 10744 10746
subst 10701 10702 10671 10725 10747
spec 6897 10606 10515
subst 10669 10698 10671 10748 10749
subst 10669 10671 10613 10696 10750
refl 10666
law 10752
subst 10668 10660 10613 10751 10753
+ 1 10663
= 10664 10755
refl 10661
law 10757
subst 10756 10659 10606 10744 10758
subst 10665 10666 10614 10754 10759
* 10608 1
+ 55 6895
= 10761 10762
spec 6898 216 6899
spec 10763 10606 10764
subst 10611 10661 10614 10760 10765
subst 10611 10614 10148 10658 10766
* 193 1
s 10768
* 10605 10769
* 10608 10138
= 10771 10761
= 10138 1
+ 10336 51
+ 10340 51
= 10775 1
+ 51 10131
+ 1 10777
spec 8230 10131 8232
+ 10131 51
+ 1 10780
+ 339 51
+ 5 10782
= 10783 8
= 10203 10540
spec 15 10131 1708
spec 10785 51 10786
refl 10781
law 10788
subst 10784 10780 10777 10787 10789
spec 10376 51 10377
subst 10776 10781 10778 10790 10791
subst 10776 10778 10606 10779 10792
s 10336
= 1 10775
+ 10336 0
s 10796
+ 10340 0
s 10798
= 10799 193
add0 10336
law 10801
refl 10797
law 10803
subst 10800 10796 10336 10802 10804
addS 10336 0
law 10806
subst 10776 10797 10794 10805 10807
refl 10774
law 10809
subst 10795 10774 10794 10808 10810
= 10138 193
= 10137 1
* 216 1
* 6894 5
= 10815 1
+ 55 10131
+ 760 339
= 10818 10540
refl 10817
law 10820
subst 10819 55 1 7298 10821
spec 6897 1 10515
subst 10816 10817 10336 10822 10823
= 10137 64
refl 10768
law 10826
subst 10825 193 216 9381 10827
subst 10813 10814 10336 10824 10828
refl 10769
law 10830
subst 10812 10768 10336 10829 10831
subst 10773 10794 10774 10811 10832
subst 10773 10774 10606 10793 10833
refl 10770
law 10835
subst 10772 10769 10606 10834 10836
* 1 10138
= 10139 10838
s 193
= 10136 1
+ 216 51
+ 6894 51
= 10843 1
+ 51 9362
+ 51 9330
= 10846 216
refl 10845
law 10848
subst 10847 9362 216 9364 10849
spec 8764 51 9358
subst 10844 10845 10605 10850 10851
s 216
= 1 10843
+ 216 0
s 10855
+ 6894 0
s 10857
= 10858 193
add0 216
law 10860
refl 10856
law 10862
subst 10859 10855 216 10861 10863
addS 216 0
law 10865
subst 10844 10856 10853 10864 10866
refl 10842
law 10868
subst 10854 10842 10853 10867 10869
= 10136 193
refl 10840
law 10872
subst 10871 193 216 9381 10873
subst 10841 10853 10842 10870 10874
subst 10841 10842 10605 10852 10875
* 10840 10769
refl 10877
law 10878
subst 10839 10840 10605 10876 10879
subst 10140 10770 10607 10837 10880
subst 10140 10607 10148 10767 10881
subst 10140 10148 10151 10604 10882
subst 10134 193 5 10135 10883
mp 10127 10128 10884
intro 10885
mp 10124 1708 10886
intro 10887
gen 10888
mp 196 10117 10889
intro 10890
dne 10891
intro 10892
gen 10893
mp 347 10115 10894
intro 10895
spec 198 1 1708
= 0 1
imp 10898 89
imp 229 10899
spec 189 0 1708
spec 10900 1 10901
mp 229 10902 1708
subst 5474 1 0 1708 5598
mp 10898 10903 10904
intro 10905
mp 192 10897 10906
intro 10907
gen 10908
mp 338 10896 10909
intro 10910
imp 316 89
all 10912
= 5259 17
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 616 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
* 193 5
spec 300 10924 1708
spec 10923 17 10925
imp 624 89
all 10927
imp 10928 89
spec 10927 1 1708
imp 5266 624
* 381 1
+ 10932 5
= 10933 512
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 3118 10938
imp 10939 89
imp 10940 3127
all 10941
= 309 519
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 307 10947
imp 10948 89
= 519 318
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 307 10954
imp 10955 89
imp 10949 10956
all 10957
all 10958
spec 329 112 1708
spec 10959 17 10960
spec 10942 5 10961
spec 10931 1 10962
mp 316 10963 1708
mp 325 10930 10964
intro 10965
mp 10929 1708 10966
intro 10967
gen 10968
mp 10913 10926 10969
intro 10970
dne 10971
gen 10972
gen 10973
gen 10974
mp 336 10911 10975
intro 10976
mp 315 1708 5405
intro 10978
dne 10979
mp 307 1708 10980
mp 313 1708 1708
intro 10982
intro 10983
mp 315 1708 10984
intro 10985
dne 10986
spec 464 1 1708
= 1 5418
subst 10989 309 127 1708 5429
subst 3657 309 318 5430 10990
mp 319 10988 10991
intro 10992
mp 466 1708 10993
intro 10994
gen 10995
mp 312 10987 10996
intro 10997
dne 10998
mp 322 10981 10999
intro 11000
intro 11001
gen 11002
gen 11003
gen 11004
gen 11005
mp 330 10977 11006
intro 11007
= 289 168
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 287 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 299 11018
all 11019
+ 10118 5
= 11021 0
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 1316 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
ind 299
+ 58 0
= 11033 0
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 220 11038
imp 11039 89
spec 11029 0 1708
mp 220 1708 9295
* 193 0
+ 11043 0
= 11044 0
spec 11035 0 1708
* 6 0
+ 11047 0
= 11048 1
mul0 193
law 11050
add0 11043
law 11052
subst 11049 11043 0 11051 11053
mp 11045 11046 11054
intro 11055
mp 11037 11042 11056
intro 11057
mp 11040 11041 11058
intro 11059
mp 11031 11032 11060
+ 571 5
= 11062 283
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
imp 2295 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
mp 293 1708 1708
intro 11073
intro 11074
mp 295 1708 11075
intro 11076
dne 11077
+ 5470 5
= 11079 561
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 8474 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
= 6 283
imp 11090 89
+ 784 1
= 11092 561
imp 11093 89
all 11094
imp 11095 89
+ 571 168
= 11097 283
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
spec 11087 6 1708
imp 9329 89
s 283
+ 11107 1
= 11108 5
imp 11109 89
all 11110
imp 11111 89
imp 11106 11112
imp 1746 11113
spec 210 6 1708
spec 11114 283 11115
mp 4621 11116 1708
mp 11091 11117 1708
mp 11096 1708 11118
+ 288 6
= 11120 168
spec 11099 1 1708
+ 568 168
= 11123 1
s 289
s 5452
= 11126 193
refl 11125
law 11128
subst 11127 289 17 1708 11129
addS 288 5
law 11131
subst 11124 11125 168 11130 11132
mp 11121 11122 11133
intro 11134
mp 11101 11119 11135
intro 11136
mp 11104 11105 11137
intro 11138
mp 11089 1708 11139
intro 11140
+ 571 0
= 11142 283
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 6239 11147
imp 11148 89
spec 11087 0 1708
spec 220 112 1708
mp 6239 1708 11151
* 283 193
+ 11153 0
= 11154 168
spec 11144 193 1708
+ 5904 0
= 11157 1
+ 288 283
= 5744 1
+ 64 1
+ 64 168
= 11161 11162
= 1 561
= 1 168
refl 6
law 11166
subst 11165 6 283 1708 11167
refl 283
law 11169
subst 11164 283 6 11168 11170
+ 58 6
refl 11172
law 11173
subst 11163 6 283 11171 11174
subst 11160 11120 168 11133 11175
mulS 283 1
law 11177
add0 11153
law 11179
subst 11158 11153 11159 11178 11180
subst 11158 11159 168 11176 11181
mp 11155 11156 11182
intro 11183
mp 11146 11152 11184
intro 11185
mp 11149 11150 11186
intro 11187
mp 11089 1708 11188
intro 11189
mp 11091 11141 11190
intro 11191
dne 11192
mp 11089 1708 11193
intro 11194
gen 11195
mp 292 11078 11196
intro 11197
dne 11198
intro 11199
mp 295 1708 5633
intro 11201
dne 11202
mp 287 11200 11203
mp 11072 1708 11204
intro 11205
gen 11206
mp 298 1708 11207
intro 11208
dne 11209
intro 11210
gen 11211
mp 11020 11061 11212
gen 11213
mp 301 11008 11214
intro 11215
= 8 283
imp 11217 89
all 11218
imp 11219 89
imp 11220 268
imp 229 11221
all 11222
imp 11223 272
imp 11224 89
imp 11225 89
imp 229 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 280 11231
all 11232
= 8 0
imp 11234 89
all 11235
imp 11236 89
imp 11237 268
imp 229 11238
all 11239
imp 11240 200
imp 11241 89
imp 11242 89
imp 229 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
ind 280
= 59 168
imp 11250 89
all 11251
imp 11252 89
imp 11237 11253
imp 229 11254
all 11255
imp 102 89
imp 11256 11257
imp 11258 89
imp 11259 89
imp 220 11260
imp 11261 89
spec 11246 193 1708
= 216 0
imp 11264 89
all 11265
imp 11266 89
spec 181 0 1708
imp 108 229
imp 225 11269
all 11270
spec 125 51 1708
spec 11271 1 11272
spec 11270 0 11273
mp 229 11274 1708
mp 11237 11275 1708
mp 11267 11268 11276
intro 11277
dne 11278
intro 11279
intro 11280
gen 11281
mp 11256 1708 11282
mp 102 11283 5241
intro 11284
mp 11259 11042 11285
intro 11286
mp 11262 11263 11287
intro 11288
mp 11248 11249 11289
= 8 561
imp 11291 89
all 11292
imp 11293 89
imp 11294 268
imp 229 11295
all 11296
imp 635 89
imp 11297 11298
imp 11299 89
imp 11300 89
imp 229 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
* 5 168
= 216 11307
imp 11308 89
all 11309
imp 11310 89
* 17 283
= 59 11312
imp 11313 89
all 11314
imp 11315 89
imp 11220 11316
imp 229 11317
all 11318
= 113 11307
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11319 11324
imp 11325 89
imp 11326 89
imp 11311 11327
imp 11328 89
spec 11304 10582 1708
= 216 168
imp 11331 89
all 11332
imp 11333 89
spec 236 1 1708
spec 235 6 11335
mp 229 11336 1708
spec 220 5 1708
mp 11334 11337 11338
mp 11311 1708 11339
imp 11165 89
= 70 112
imp 11342 89
all 11343
imp 11344 89
= 70 148
imp 11346 89
all 11347
imp 11348 89
imp 11345 11349
spec 249 1 1708
spec 248 5 11351
spec 11350 168 11352
imp 363 416
imp 229 11354
spec 11355 1 1708
mp 229 11356 1708
spec 251 17 8597
spec 209 168 6011
mp 11220 11359 1708
mp 11341 11360 1708
mp 287 11358 11361
mp 264 11357 11362
mp 268 11353 11363
mp 11316 1708 11364
intro 11365
= 64 11307
spec 11314 5 1708
= 8718 11312
subst 5474 1 168 1708 5598
* 1 283
= 288 11371
spec 66 168 1708
spec 11372 5 11373
subst 11369 168 1 11370 11374
mp 11367 11368 11375
intro 11376
mp 11316 1708 11377
intro 11378
mp 11341 11366 11379
intro 11380
dne 11381
intro 11382
intro 11383
gen 11384
mp 11319 1708 11385
= 8 11307
imp 11387 89
all 11388
imp 11389 89
spec 4403 1 4404
spec 6178 10582 11391
mp 121 11392 1708
spec 259 1 1708
spec 258 6 11394
mp 11334 11395 11338
mp 11390 11393 11396
mp 11323 11386 11397
intro 11398
mp 11326 11340 11399
intro 11400
mp 11329 11330 11401
intro 11402
intro 11403
mp 121 1708 1708
intro 11405
intro 11406
mp 273 1708 11407
intro 11408
dne 11409
mp 121 11404 11410
intro 11411
mp 271 1708 1708
intro 11413
intro 11414
mp 273 1708 11415
intro 11416
dne 11417
mp 271 11412 11418
intro 11419
mp 274 1708 1708
intro 11421
intro 11422
mp 276 1708 11423
intro 11424
dne 11425
mp 274 11420 11426
intro 11427
mp 276 1708 4578
intro 11429
dne 11430
mp 229 11428 11431
intro 11432
mp 277 11433 1708
mp 11306 1708 11434
intro 11435
gen 11436
mp 279 1708 11437
intro 11438
dne 11439
intro 11440
gen 11441
mp 11233 11290 11442
gen 11443
mp 282 11216 11444
intro 11445
+ 6729 1
= 11447 69
imp 11448 89
all 11449
imp 11450 89
= 25 6729
imp 11452 89
all 11453
imp 11454 89
= 113 7582
imp 11456 89
all 11457
imp 11458 89
+ 7582 1
= 11460 5
imp 11461 89
all 11462
imp 11463 89
imp 11464 121
imp 11459 11465
spec 6179 6726 6180
spec 11466 59 11467
= 5 6726
spec 6018 6726 6019
= 1 6729
refl 6726
law 11472
subst 11471 6726 5 6752 11473
mp 11469 11470 11474
mp 11455 11468 11475
= 11460 148
imp 11477 89
all 11478
imp 11479 89
imp 229 11480
imp 8405 11481
= 147 7593
imp 11483 89
all 11484
imp 11485 89
imp 108 11486
imp 6231 11487
all 11488
= 4124 112
imp 11490 89
all 11491
imp 11492 89
* 364 17
+ 11494 1
= 11495 148
imp 11496 89
all 11497
imp 11498 89
imp 108 11499
imp 11493 11500
all 11501
all 11502
spec 157 5 1708
spec 11503 5 11504
spec 11489 51 11505
spec 11482 1 11506
mp 4613 11507 4615
mp 229 11508 1708
mp 11451 11476 11509
intro 11510
gen 11511
gen 11512
mp 260 11446 11513
intro 11514
+ 9332 1
= 11516 9330
imp 11517 89
all 11518
imp 11519 89
= 7460 18
imp 11521 89
all 11522
imp 11523 89
imp 11524 6176
all 11525
spec 166 5 1708
spec 11526 1 11527
spec 164 51 11528
= 169 9330
imp 11530 89
all 11531
imp 11532 89
= 11516 168
imp 11534 89
all 11535
imp 11536 89
+ 7745 1
= 11538 283
imp 11539 89
all 11540
imp 11541 89
= 11538 5
imp 11543 89
all 11544
imp 11545 89
imp 1746 11546
imp 11542 11547
+ 6907 1
= 11549 17
imp 11550 89
all 11551
imp 11552 89
= 11549 5
imp 11554 89
all 11555
imp 11556 89
imp 108 11557
imp 11553 11558
all 11559
spec 125 9330 1708
spec 11560 6 11561
spec 11548 9362 11562
= 9330 6
imp 9334 11546
spec 110 9330 1708
spec 11565 6 11566
subst 11165 6 6894 9351 11167
subst 9334 6894 6 11568 9331
mp 11564 11567 11569
mp 11537 11563 11570
= 7 9330
imp 11572 89
all 11573
imp 11574 89
= 665 168
imp 11576 89
all 11577
imp 11578 89
imp 186 1746
imp 11579 11580
spec 1759 193 1760
spec 11581 9362 11582
mp 173 11583 1708
= 193 9362
imp 9361 186
spec 110 193 1708
spec 11586 9362 11587
subst 9365 9362 216 9364 9379
subst 9361 216 9362 11589 9381
mp 11585 11588 11590
mp 11575 11584 11591
mp 11533 11571 11592
mp 11520 11529 11593
intro 11594
gen 11595
gen 11596
mp 253 11515 11597
intro 11598
= 7239 348
imp 11600 89
all 11601
imp 11602 89
* 112 64
= 11604 69
spec 11601 64 1708
* 127 7392
= 11607 1
* 238 5
* 7593 17
= 11610 8718
refl 11609
law 11612
subst 11611 238 17 1708 11613
= 1 11610
spec 8102 1 8103
spec 7628 5 11616
subst 11615 11609 11604 11617 11613
subst 11608 11609 69 11614 11618
mp 11605 11606 11619
intro 11620
mp 11603 1708 11621
intro 11622
gen 11623
mp 241 1708 11624
intro 11625
dne 11626
intro 11627
gen 11628
gen 11629
gen 11630
mp 250 11599 11631
intro 11632
+ 8890 1
= 11634 69
imp 11635 89
all 11636
imp 11637 89
= 216 8890
imp 11639 89
all 11640
imp 11641 89
= 11634 5
imp 11643 89
all 11644
imp 11645 89
imp 11646 229
imp 11642 11647
spec 11271 8890 11272
spec 11648 59 11649
= 51 8890
= 51 1
imp 11652 229
spec 110 51 1708
spec 11653 8890 11654
= 1 8890
refl 8890
law 11657
subst 11656 8890 51 8905 11658
mp 11651 11655 11659
mp 11642 11650 11660
= 11634 148
imp 11662 89
all 11663
imp 11664 89
imp 229 11665
imp 493 11666
= 6251 7593
imp 11668 89
all 11669
imp 11670 89
imp 108 11671
imp 359 11672
all 11673
spec 6266 5 6267
spec 11674 51 11675
spec 11667 1 11676
mp 225 11677 1708
mp 229 11678 1708
mp 11638 11661 11679
intro 11680
intro 11681
gen 11682
gen 11683
mp 237 11633 11684
intro 11685
imp 97 220
spec 175 0 1708
spec 11687 1 11688
mp 97 11689 8369
gen 11690
mp 221 11686 11691
intro 11692
spec 1759 1 1760
spec 1795 5 11694
spec 3320 1 3321
mp 108 11696 1708
mp 187 11697 1708
mp 186 11695 11698
mp 204 11699 1708
mp 1733 1734 11700
intro 11701
dne 11702
intro 11703
intro 11704
gen 11705
gen 11706
mp 215 11693 11707
intro 11708
mp 192 10897 1708
= 562 112
imp 11711 89
all 11712
imp 11713 89
spec 11712 1 1708
+ 561 5
= 11716 1
= 1 133
refl 135
law 11719
subst 11718 135 17 1708 11720
subst 6543 17 135 11721 6550
= 11716 128
+ 51 4410
+ 112 193
+ 127 6
= 1 11726
= 11726 1
+ 112 216
+ 127 6894
= 11730 1
+ 51 113
+ 51 4212
= 11733 216
spec 7132 1 7133
refl 11732
law 11736
subst 11734 113 4410 11735 11737
+ 127 216
+ 51 128
= 11739 11740
spec 7144 51 7145
spec 11741 1 11742
subst 11731 11732 11724 11738 11743
= 11726 128
refl 11725
law 11746
subst 11745 193 216 9381 11747
subst 11728 11729 11724 11744 11748
subst 11727 11725 11724 11749 11747
+ 7537 1
+ 6875 5
= 11752 1
+ 6875 1
= 11754 11740
spec 8765 112 8766
spec 11755 1 11756
subst 11753 11732 11724 11738 11757
= 11716 13
refl 665
law 11760
subst 11759 283 7537 7763 11761
subst 11717 11751 11724 11758 11762
subst 11717 11724 11725 11750 11763
subst 11723 193 5 10135 11764
subst 11717 135 17 11722 11765
mp 1790 11715 11766
intro 11767
mp 11714 1708 11768
intro 11769
gen 11770
mp 196 11710 11771
intro 11772
dne 11773
mp 1793 1708 11774
intro 11775
= 112 1
= 112 113
= 1 7749
refl 9337
law 11780
subst 11779 9337 17 9752 11781
subst 11778 0 1 10904 11782
subst 11777 25 5 1708 11783
mp 37 1708 11784
intro 11785
dne 11786
mp 1793 1708 11787
intro 11788
mp 192 11776 11789
intro 11790
dne 11791
mp 1793 1708 11792
intro 11793
gen 11794
mp 107 1708 11795
intro 11796
dne 11797
intro 11798
intro 11799
gen 11800
gen 11801
mp 211 11709 11802
intro 11803
imp 186 89
= 8 168
imp 11806 89
all 11807
imp 11808 89
imp 11805 11809
all 11810
imp 206 11811
all 11812
imp 97 89
imp 11814 11237
all 11815
ind 206
mp 97 1708 8369
intro 11818
dne 11819
intro 11820
gen 11821
mp 11816 11817 11822
= 25 283
imp 11824 89
all 11825
imp 11826 89
spec 175 1 1708
spec 174 17 11828
imp 11298 363
spec 11830 1 1708
= 562 6
imp 11832 89
all 11833
imp 11834 89
imp 635 11835
spec 175 17 1708
spec 11836 1 11837
mp 121 11838 1708
subst 1756 193 5 10135 11839
mp 1793 1708 11840
intro 11841
mp 272 11831 11842
mp 264 11829 11843
subst 11294 193 5 10135 11844
mp 11827 1708 11845
intro 11846
gen 11847
mp 196 11710 11848
intro 11849
dne 11850
mp 11809 1708 11851
intro 11852
spec 97 6 1708
subst 11220 0 1 10904 11854
mp 11809 1708 11855
intro 11856
mp 192 11853 11857
intro 11858
dne 11859
intro 11860
gen 11861
intro 11862
gen 11863
mp 11813 11823 11864
mp 207 11804 11865
intro 11866
= 193 0
imp 11868 89
= 6 193
imp 11870 89
all 11871
imp 11872 89
imp 11869 11873
imp 198 11874
all 11875
= 0 0
imp 11877 89
= 0 193
imp 11879 89
all 11880
imp 11881 89
imp 11878 11882
ind 198
refl 0
law 11885
mp 11877 1708 11886
intro 11887
dne 11888
intro 11889
mp 11883 11884 11890
= 193 193
spec 11871 1 1708
refl 193
law 11894
mp 11892 11893 11895
intro 11896
intro 11897
intro 11898
gen 11899
mp 11876 11891 11900
mp 199 11867 11901
intro 11902
mp 186 11695 1708
spec 110 1 1708
spec 109 5 11905
subst 3483 5 1 1708 3485
mp 5474 11906 11907
mp 204 11904 11908
mp 1733 1734 11909
intro 11910
intro 11911
gen 11912
gen 11913
mp 190 11903 11914
intro 11915
nz 1
law 11917
+ 5 193
= 11919 9335
+ 1 6
= 11921 9367
= 6 0
imp 11922 11923
+ 1 168
= 11925 13
= 168 5
imp 11926 11927
all 11928
spec 46 193 1708
spec 11929 0 11930
spec 11924 5 11931
+ 17 6
= 11933 1
= 1 9337
refl 9335
law 11936
subst 11935 9335 5 9341 11937
subst 9313 5 9335 11938 1708
+ 17 6894
= 11940 1
+ 17 216
= 11942 9323
spec 6985 51 6986
spec 11943 1 11944
subst 11941 8229 9310 9321 11945
= 11933 25
refl 11919
law 11948
subst 11947 193 216 9381 11949
subst 11934 8228 9310 11946 11950
subst 11934 9310 7 9356 11951
subst 11934 7 9335 11939 11952
mp 11920 11932 11953
mp 11868 11918 11954
mp 89 1708 11955
intro 11956
gen 11957
mp 179 1708 11958
intro 11959
dne 11960
intro 11961
gen 11962
mp 182 11916 11963
intro 11964
spec 11577 1 1708
+ 283 5
= 11967 193
= 1 135
refl 25
law 11970
subst 11969 25 5 1708 11971
subst 3483 5 25 11972 3485
= 11967 1
+ 51 42
s 25
s 135
= 1 11977
= 11977 1
+ 42 51
+ 5 112
+ 11981 51
= 11982 1
+ 1 9314
spec 8230 17 8232
+ 1 9332
+ 5 7745
= 11987 8
refl 11986
law 11989
subst 11988 9332 9314 9747 11990
+ 11981 1
= 11992 6983
spec 22 17 6675
spec 11993 51 11994
subst 11983 11986 11984 11991 11995
subst 11983 11984 11975 11985 11996
s 42
= 1 11982
+ 42 0
s 12000
+ 11981 0
s 12002
= 12003 193
add0 42
law 12005
refl 12001
law 12007
subst 12004 12000 42 12006 12008
addS 42 0
law 12010
subst 11983 12001 11998 12009 12011
refl 11980
law 12013
subst 11999 11980 11998 12012 12014
= 11977 193
spec 4411 1 4412
refl 11976
law 12018
subst 12016 25 42 12017 12019
subst 11979 11998 11980 12015 12020
subst 11979 11980 11975 11997 12021
subst 11978 11976 11975 12022 12019
+ 7537 5
= 12024 1
+ 51 135
= 12026 216
refl 9323
law 12028
subst 12027 25 42 12017 12029
= 11751 11732
spec 8765 17 8766
spec 12031 1 12032
subst 12025 9323 11975 12030 12033
= 11967 13
refl 169
law 12036
subst 12035 168 9314 9762 12037
subst 11974 9322 11975 12034 12038
subst 11974 11975 11976 12023 12039
subst 11968 25 5 11973 12040
mp 170 11966 12041
intro 12042
mp 11579 1708 12043
intro 12044
gen 12045
mp 107 1708 12046
intro 12047
dne 12048
intro 12049
gen 12050
gen 12051
mp 176 11965 12052
intro 12053
spec 130 1 1708
+ 113 5
= 12056 18
= 7460 113
= 4212 112
imp 12058 12059
= 4057 8
= 4056 5
imp 12061 12062
all 12063
spec 40 113 1708
spec 12064 17 12065
spec 12060 5 12066
+ 4212 17
= 12068 1
+ 1 11981
+ 133 5
= 1 12071
= 12071 1
+ 17 127
+ 12074 5
= 12075 1
+ 5 4410
spec 32 112 7001
+ 17 4212
= 12079 25
refl 6983
law 12081
subst 12080 113 4410 11735 12082
+ 12074 1
+ 17 128
= 12084 12085
spec 6632 112 6633
spec 12086 1 12087
subst 12076 6983 12077 12083 12088
subst 12076 12077 12070 12078 12089
= 12071 13
spec 7132 5 7133
refl 159
law 12093
subst 12091 135 11981 12092 12094
subst 12073 11992 12070 12090 12095
subst 12072 159 12070 12096 12094
+ 4410 5
+ 5 127
+ 12099 17
= 12100 1
+ 1 135
+ 5 133
= 12103 8
refl 12102
law 12105
subst 12104 135 11981 12092 12106
+ 12099 1
= 12108 7153
spec 22 112 6675
spec 12109 5 12110
subst 12101 12102 12070 12107 12111
= 12068 42
refl 12056
law 12114
subst 12113 113 4410 11735 12115
subst 12069 12098 12070 12112 12116
subst 12069 12070 159 12097 12117
subst 12069 159 18 1708 12118
mp 12057 12067 12119
mp 114 12055 12120
intro 12121
mp 132 1708 12122
intro 12123
gen 12124
mp 162 1708 12125
intro 12126
dne 12127
intro 12128
gen 12129
gen 12130
gen 12131
mp 167 12054 12132
intro 12133
* 364 112
+ 12135 1
= 12136 146
imp 12137 89
all 12138
imp 12139 89
* 512 127
+ 12141 1
= 12142 12135
imp 12143 89
all 12144
imp 12145 89
+ 7368 7239
+ 12135 12147
= 12148 146
spec 12144 12147 1708
+ 7393 64
+ 12141 12151
= 12152 7886
= 1 6512
refl 475
law 12155
subst 12154 475 127 1708 12156
subst 5420 127 475 12157 5422
* 6512 5
+ 7393 12159
+ 12141 12160
* 6512 1
= 12161 12162
= 1 4212
refl 113
law 12165
subst 12164 113 17 1708 12166
subst 6543 17 113 12167 6550
= 12161 1
+ 7368 7508
+ 6556 12170
+ 64 12171
* 475 113
* 6512 4212
= 1 12174
= 12174 1
+ 5 364
* 12177 4410
+ 17 512
* 12179 12099
= 12180 1
+ 64 7368
+ 6556 7508
+ 12182 12183
+ 7392 7393
* 127 512
+ 6575 12186
+ 12185 12187
= 12188 1
+ 7368 12183
+ 64 12190
+ 7393 12187
+ 7392 12192
= 12193 7411
+ 7393 6602
+ 6575 8750
= 12195 12196
spec 9806 6556 9807
spec 12197 7508 12198
refl 12191
law 12200
subst 12194 12190 12171 12199 12201
+ 12185 1
+ 7392 8750
= 12203 12204
spec 7528 7368 7529
spec 12205 12183 12206
subst 12189 12191 12172 12202 12207
* 5 4410
* 364 4410
+ 12209 12210
* 17 12099
* 512 12099
+ 12212 12213
= 12214 1
+ 12182 12210
+ 12185 12213
= 12217 12203
= 12213 1
+ 6891 12135
+ 7212 12141
= 12221 1
+ 6556 12135
+ 6575 12141
= 12224 6602
spec 7219 112 7220
refl 12223
law 12227
subst 12225 12135 7508 12226 12228
+ 1 12141
= 12221 12230
refl 12220
law 12232
subst 12231 6891 6556 7221 12233
subst 12222 12223 12183 12229 12234
* 512 8
+ 7212 7218
= 12236 12237
* 519 8
* 519 5
+ 12240 9950
= 12239 12241
all 12242
spec 74 364 1708
spec 12243 1 12244
spec 12238 112 12245
subst 12219 12220 12183 12235 12246
refl 12216
law 12248
subst 12218 12210 12183 12247 12249
+ 1 12213
= 12214 12251
= 12212 1
+ 59 7368
+ 69 7393
= 12255 9626
refl 12254
law 12257
subst 12256 59 64 8810 12258
spec 6743 1 6744
spec 72 112 12260
subst 12253 12254 12182 12259 12261
refl 12211
law 12263
subst 12252 12209 12182 12262 12264
subst 12215 12216 12184 12250 12265
* 12179 1
+ 70 7218
= 12267 12268
* 135 1
+ 238 59
= 12270 12271
all 12272
spec 80 5 1708
spec 12273 364 12274
spec 12269 4410 12275
subst 12181 12211 12184 12266 12276
subst 12181 12184 12172 12208 12277
* 12177 113
* 12179 4212
= 12280 12267
refl 12279
law 12282
subst 12281 113 4410 11735 12283
* 1 4212
= 12174 12285
spec 6837 5 6838
refl 12173
law 12288
subst 12286 475 12177 12287 12289
subst 12176 12279 12178 12284 12290
subst 12176 12178 12172 12278 12291
subst 12175 12173 12172 12292 12289
+ 6556 7368
+ 64 12294
+ 7508 12295
+ 6575 7393
+ 7392 12297
+ 12186 12298
= 12299 1
+ 7508 12294
+ 64 12301
+ 12186 12297
+ 7392 12303
= 12304 7411
= 12303 1
+ 7508 7368
+ 6556 12307
+ 12186 7393
+ 6575 12309
= 12310 6602
+ 12186 1
+ 1 12186
= 12312 12313
spec 15 7508 1708
spec 12314 7368 12315
refl 12308
law 12317
subst 12311 12307 12170 12316 12318
+ 12186 6602
+ 6575 12312
= 12320 12321
* 364 519
+ 12323 8
+ 12323 1
+ 5 12325
= 12324 12326
all 12327
spec 34 7508 1708
spec 12328 6556 12329
spec 12322 7368 12330
subst 12306 12308 12171 12319 12331
refl 12302
law 12333
subst 12305 12301 12171 12332 12334
+ 12186 7411
+ 7392 12312
= 12336 12337
spec 12328 64 12329
spec 12338 12294 12339
subst 12300 12302 12172 12335 12340
* 475 1
+ 7368 12342
+ 7508 12343
+ 12186 12160
= 12345 12312
= 12160 1
+ 64 6556
+ 7368 12348
+ 7392 6575
+ 7393 12350
= 12351 1
+ 7368 6556
+ 64 12353
+ 7393 6575
+ 7392 12355
= 12356 7411
spec 9627 6556 9628
refl 12354
law 12359
subst 12357 12353 12294 12358 12360
+ 7393 7411
= 12362 12204
spec 9806 64 9807
spec 12363 6556 12364
subst 12352 12354 12295 12361 12365
= 12160 8750
= 12159 1
* 12177 1
* 12179 5
= 12370 1
+ 59 6891
+ 69 7212
= 12373 1
+ 64 6891
+ 7392 7212
= 12376 7411
refl 12375
law 12378
subst 12377 6891 6556 7221 12379
= 12373 7225
refl 12372
law 12382
subst 12381 59 64 8810 12383
subst 12374 12375 12348 12380 12384
spec 12269 1 12275
subst 12371 12372 12348 12385 12386
= 12159 64
refl 12342
law 12389
subst 12388 475 12177 12287 12390
subst 12368 12369 12348 12387 12391
refl 12343
law 12393
subst 12367 12342 12348 12392 12394
subst 12347 12349 12295 12366 12395
refl 12344
law 12397
subst 12346 12343 12295 12396 12398
+ 1 12160
= 12161 12400
+ 12135 12343
refl 12402
law 12403
subst 12401 12135 7508 12226 12404
subst 12169 12344 12296 12399 12405
subst 12169 12296 12172 12341 12406
subst 12169 12172 12173 12293 12407
subst 12163 113 17 12168 12408
subst 12153 475 127 12158 12409
mp 12149 12150 12410
intro 12411
mp 12146 1708 12412
intro 12413
gen 12414
mp 116 1708 12415
intro 12416
dne 12417
mp 12140 1708 12418
intro 12419
gen 12420
mp 131 1708 12421
intro 12422
dne 12423
intro 12424
intro 12425
gen 12426
gen 12427
gen 12428
gen 12429
mp 158 12134 12430
intro 12431
+ 364 112
+ 12433 1
= 12434 133
imp 12435 89
all 12436
imp 12437 89
+ 512 127
+ 12439 1
= 12440 12433
imp 12441 89
all 12442
imp 12443 89
+ 12433 8
= 12445 133
spec 12442 8 1708
+ 12439 18
= 12448 4410
+ 6512 1
= 12448 12450
= 12448 1
+ 112 364
+ 5 12453
+ 1 12454
+ 475 113
+ 6512 4212
= 1 12457
= 12457 1
+ 12177 4410
+ 12179 12099
= 12461 1
+ 1 12453
+ 5 12463
spec 32 12453 7001
+ 364 4410
+ 5 12466
+ 512 12099
+ 17 12468
= 12469 25
= 12468 1
+ 1 12433
+ 5 12439
= 12473 8
spec 6837 112 6838
refl 12472
law 12476
subst 12474 12433 12453 12475 12477
+ 512 8
+ 5 4136
= 12479 12480
+ 519 8
+ 5 969
= 12482 12483
all 12484
spec 34 364 1708
spec 12485 1 12486
spec 12481 112 12487
subst 12471 12472 12463 12478 12488
refl 12467
law 12490
subst 12470 12466 12463 12489 12491
+ 12179 1
+ 17 4136
= 12493 12494
spec 6632 364 6633
spec 12495 4410 12496
subst 12462 12467 12464 12492 12497
subst 12462 12464 12455 12465 12498
+ 12177 113
+ 12179 4212
= 12501 12493
refl 12500
law 12503
subst 12502 113 4410 11735 12504
+ 1 4212
= 12457 12506
refl 12456
law 12508
subst 12507 475 12177 12287 12509
subst 12459 12500 12460 12505 12510
subst 12459 12460 12455 12499 12511
subst 12458 12456 12455 12512 12509
+ 12453 13
+ 127 512
+ 12515 6684
= 12516 1
+ 1 12177
+ 112 12518
+ 5 12179
+ 127 12520
= 12521 1
+ 112 12177
+ 1 12523
+ 127 12179
+ 5 12525
= 12526 8
+ 127 25
= 12528 12085
spec 7144 5 7145
spec 12529 364 12530
refl 12524
law 12532
subst 12527 12523 12454 12531 12533
spec 7154 12177 7155
subst 12522 12524 12455 12534 12535
+ 364 13
+ 112 12537
+ 512 6684
+ 127 12539
= 12540 128
= 12539 1
+ 1 475
+ 5 6512
= 12544 8
refl 12543
law 12546
subst 12545 475 12177 12287 12547
spec 12481 5 12487
subst 12542 12543 12518 12548 12549
refl 12538
law 12551
subst 12541 12537 12518 12550 12552
+ 12515 1
+ 127 4136
= 12554 12555
+ 475 1
= 12557 7141
all 12558
spec 23 112 1708
spec 12559 364 12560
spec 12556 13 12561
subst 12517 12538 12519 12553 12562
subst 12517 12519 12455 12536 12563
+ 12453 8
+ 12515 18
= 12566 12554
refl 12565
law 12568
subst 12567 8 13 6943 12569
+ 1 18
= 12448 12571
refl 12445
law 12573
subst 12572 12433 12453 12475 12574
subst 12452 12565 12514 12570 12575
subst 12452 12514 12455 12564 12576
subst 12452 12455 12456 12513 12577
subst 12451 113 17 12168 12578
subst 12449 475 127 12158 12579
mp 12446 12447 12580
intro 12581
mp 12444 1708 12582
intro 12583
gen 12584
mp 116 1708 12585
intro 12586
dne 12587
mp 12438 1708 12588
intro 12589
gen 12590
mp 131 1708 12591
intro 12592
dne 12593
intro 12594
intro 12595
gen 12596
gen 12597
gen 12598
gen 12599
mp 145 12432 12600
intro 12601
= 7152 17
spec 11491 8 1708
+ 364 18
= 12605 1
= 12605 13
= 1 4056
subst 12608 4212 112 1708 4219
refl 112
law 12610
subst 8552 112 4212 12609 12611
+ 1 12099
+ 4056 5
= 1 12614
= 12614 1
+ 4407 5
= 12617 1
+ 5 5454
spec 32 127 7001
+ 17 475
= 12621 25
spec 6908 1 6909
refl 7153
law 12624
subst 12622 128 5454 12623 12625
+ 4407 1
+ 17 4124
= 12627 12628
spec 6632 127 6633
spec 12629 1 12630
subst 12618 7153 12619 12626 12631
subst 12618 12619 12613 12620 12632
= 12614 13
spec 6908 5 6909
refl 7460
law 12636
subst 12634 4212 12099 12635 12637
subst 12616 12108 12613 12633 12638
subst 12615 7460 12613 12639 12637
+ 127 13
+ 364 6684
= 12642 1
+ 5 4056
= 12644 8
refl 12506
law 12646
subst 12645 4212 12099 12635 12647
all 12481
spec 34 127 1708
spec 12649 1 12650
spec 7143 5 12651
subst 12643 12506 12613 12648 12652
= 12605 4124
refl 7152
law 12655
subst 12654 8 13 6943 12656
subst 12606 12641 12613 12653 12657
subst 12606 12613 7460 12640 12658
subst 12607 4212 112 12612 12659
subst 12606 113 17 12168 12660
mp 12603 12604 12661
intro 12662
mp 11493 1708 12663
intro 12664
gen 12665
mp 116 1708 12666
intro 12667
dne 12668
mp 6176 1708 12669
intro 12670
gen 12671
mp 116 1708 12672
intro 12673
dne 12674
intro 12675
intro 12676
gen 12677
gen 12678
gen 12679
mp 126 12602 12680
intro 12681
= 9335 1
spec 106 0 1708
= 9337 1
subst 12685 5 1 1708 9341
mp 12683 12684 12686
intro 12687
intro 12688
gen 12689
gen 12690
mp 111 12682 12691
intro 12692
= 9362 193
spec 100 51 1708
= 1 6
subst 12696 193 216 9381 11895
subst 9366 216 193 12697 9364
mp 12694 12695 12698
intro 12699
gen 12700
mp 103 12693 12701
intro 12702
spec 95 1 1708
spec 3 1 1708
mp 3 12704 12705
intro 12706
gen 12707
mp 98 12703 12708
intro 12709
= 9367 1
spec 90 0 1708
mp 12711 12712 9371
intro 12713
gen 12714
mp 93 12710 12715
intro 12716
* 69 193
* 5 193
* 17 12719
= 12718 12720
imp 84 12721
all 12722
* 59 0
* 1 0
* 5 12725
= 12724 12726
ind 84
* 69 0
= 12729 1
* 5 0
* 17 0
= 12732 70
= 1 12731
mul0 1
law 12735
refl 12725
law 12737
subst 12734 12725 0 12736 12738
refl 12731
law 12740
subst 12733 0 12725 12739 12741
= 1 12732
mul0 5
law 12744
subst 12743 12731 0 12745 12741
subst 10898 12731 12726 12742 12746
mul0 59
law 12748
subst 12730 0 12726 12747 12749
mp 12727 12728 12750
* 348 6
= 12752 1
+ 82 69
* 348 5
+ 12755 348
= 12756 1
+ 83 69
+ 10057 348
= 12759 1
+ 59 5
* 17 12761
+ 69 17
* 112 12763
= 12764 238
* 17 6
= 1 12766
mulS 5 1
law 12768
refl 12719
law 12770
subst 12767 12719 12761 12769 12771
refl 12762
law 12773
subst 12765 12761 12719 12772 12774
= 1 12764
+ 69 1
* 112 12777
+ 10057 238
= 12778 12779
spec 7596 59 7597
spec 12780 5 12781
subst 12776 12762 12758 12782 12774
subst 12760 12762 12720 12775 12783
= 12756 9115
refl 12754
law 12786
subst 12785 82 83 1708 12787
subst 12757 12758 12720 12784 12788
mulS 69 1
law 12790
subst 12753 12754 12720 12789 12791
intro 12792
gen 12793
mp 12723 12751 12794
gen 12795
gen 12796
mp 87 12717 12797
intro 12798
+ 112 17
* 12800 5
= 12801 1
* 1 18
* 5 12800
= 12804 1
+ 8718 64
+ 7368 7392
= 12807 1
+ 70 64
+ 148 7392
+ 148 1
= 12810 12811
spec 66 1 1708
spec 65 5 12813
refl 12809
law 12815
subst 12812 64 59 12814 12816
+ 1 7392
= 12807 12818
spec 65 17 12813
refl 12806
law 12821
subst 12819 8718 70 12820 12822
subst 12808 12809 77 12817 12823
* 5 113
+ 7368 59
= 12825 12826
spec 73 17 6780
spec 12827 5 12828
subst 12805 12806 77 12824 12829
* 12800 1
* 1 12800
= 12831 12832
spec 66 18 1708
spec 12833 1 12834
subst 12802 12803 77 12830 12835
gen 12836
gen 12837
gen 12838
mp 81 12799 12839
intro 12840
* 17 11919
* 17 193
+ 69 12843
= 12842 12844
imp 72 12845
all 12846
* 5 9367
+ 59 12731
= 12848 12849
ind 72
* 17 9335
= 12852 1
= 69 1
+ 59 0
+ 69 0
= 12856 12777
refl 12855
law 12858
subst 12857 0 12731 12746 12859
= 1 12856
add0 59
law 12862
subst 12861 12855 59 12863 12859
subst 12854 12855 12849 12860 12864
= 12852 70
refl 12848
law 12867
subst 12866 9367 1 9371 12868
subst 12853 59 12849 12865 12869
mp 12850 12851 12870
* 112 11933
= 12872 1
* 17 9
s 18
* 112 12875
= 12876 1
+ 68 17
* 112 18
+ 12879 112
= 12880 1
+ 71 17
+ 348 148
+ 12883 112
= 12884 1
+ 70 17
+ 69 12886
+ 148 112
+ 348 12888
+ 348 1
= 12889 12890
* 112 6
= 1 12892
mulS 17 1
law 12894
refl 12843
law 12896
subst 12893 12843 12886 12895 12897
refl 12887
law 12899
subst 12891 12886 12843 12898 12900
+ 12883 1
+ 348 12811
= 12902 12903
+ 7363 5
+ 12905 1
+ 7363 8
= 12906 12907
all 12908
spec 23 69 1708
spec 12909 70 12910
spec 12904 17 12911
subst 12885 12887 12844 12901 12912
= 12880 4410
refl 12878
law 12915
subst 12914 68 71 1708 12916
subst 12881 12882 12844 12913 12917
mulS 17 8
law 12919
subst 12877 12878 12844 12918 12920
= 12872 238
addS 5 1
law 12923
refl 12842
law 12925
subst 12922 11919 9 12924 12926
subst 12873 12874 12844 12921 12927
intro 12928
gen 12929
mp 12847 12871 12930
gen 12931
gen 12932
mp 75 12841 12933
intro 12934
= 12719 10924
imp 65 12936
all 12937
= 12725 48
ind 65
= 12731 1
* 0 5
= 1 12942
spec 49 1 1708
refl 48
law 12945
subst 12943 48 0 12944 12946
subst 12941 0 48 12947 12736
mp 12939 12940 12948
= 12766 1
= 12763 1
+ 64 5
* 6 17
= 1 12953
spec 62 1 1708
spec 61 5 12955
refl 10924
law 12957
subst 12954 10924 12952 12956 12958
= 12763 42
refl 12761
law 12961
subst 12960 59 64 1708 12962
subst 12951 12952 10924 12959 12963
subst 12950 12761 10924 12964 12769
intro 12965
gen 12966
mp 12938 12949 12967
gen 12968
mp 67 12935 12969
intro 12970
* 6 193
+ 12719 193
= 12972 12973
imp 61 12974
all 12975
+ 12725 0
= 11043 12977
ind 61
= 11047 1
+ 12731 0
= 1 12981
add0 12725
law 12983
refl 12977
law 12985
subst 12982 12977 12725 12984 12986
subst 10898 12725 12977 12987 12739
subst 12980 0 12977 12988 11051
mp 12978 12979 12989
* 168 6
= 12991 1
+ 9591 168
= 12993 1
+ 60 6
+ 69 5
+ 12996 168
= 12997 1
+ 60 5
s 12999
+ 12996 17
s 13001
= 13002 1
+ 12761 1
s 13004
+ 12763 5
s 13006
= 13007 1
+ 12761 193
+ 12763 6
= 13010 11921
refl 13009
law 13012
subst 13011 12761 12719 12772 13013
= 1 13010
addS 12761 1
law 13016
subst 13015 13009 13005 13017 13013
subst 13008 13009 12973 13014 13018
= 13002 193
+ 12996 1
+ 12777 5
= 13021 13022
+ 445 1
+ 12890 5
= 13024 13025
all 13026
spec 29 59 1708
spec 13027 1 13028
spec 13023 5 13029
refl 13000
law 13031
subst 13020 12999 13004 13030 13032
subst 13003 13005 12973 13019 13033
addS 60 5
law 13035
subst 12998 13000 12973 13034 13036
= 12993 11925
subst 13038 58 60 1708 11174
subst 12994 12995 12973 13037 13039
mulS 6 1
law 13041
subst 12992 11172 12973 13040 13042
intro 13043
gen 13044
mp 12976 12990 13045
gen 13046
mp 63 12971 13047
intro 13048
* 51 193
= 13050 193
imp 56 13051
all 13052
* 51 0
= 13054 0
ind 56
mul0 51
law 13057
mp 13055 13056 13058
* 51 6
= 13060 1
+ 55 51
+ 760 51
= 13063 1
+ 55 0
s 13065
+ 760 0
s 13067
= 13068 1
s 55
= 761 193
refl 13070
law 13072
subst 13071 55 1 1708 13073
= 13068 193
add0 55
law 13076
refl 13066
law 13078
subst 13075 13065 55 13077 13079
subst 13069 13070 193 13074 13080
addS 55 0
law 13082
subst 13064 13066 193 13081 13083
mulS 51 1
law 13085
subst 13061 13062 193 13084 13086
intro 13087
gen 13088
mp 13053 13059 13089
mp 57 13049 13090
intro 13091
= 6726 1
+ 12725 1
+ 12731 5
= 13095 1
= 13095 13
refl 13094
law 13098
subst 13097 12725 0 12736 13099
subst 13096 2 1 12705 13100
mulS 1 0
law 13102
subst 13093 13094 1 13101 13103
gen 13104
mp 54 13092 13105
intro 13106
* 0 193
= 13108 0
imp 49 13109
all 13110
* 0 0
= 13112 0
ind 49
mul0 0
law 13115
mp 13113 13114 13116
* 0 6
= 13118 1
+ 48 0
+ 12942 0
= 13121 1
add0 48
law 13123
subst 13122 48 0 1708 13124
mulS 0 1
law 13126
subst 13119 13120 0 13125 13127
intro 13128
gen 13129
mp 13111 13117 13130
mp 50 13107 13131
intro 13132
= 113 25
imp 13134 5451
= 128 8
= 127 5
imp 13136 13137
all 13138
spec 40 17 1708
spec 13139 5 13140
spec 13135 1 13141
= 135 1
= 11981 1
spec 14 5 9363
subst 13144 13 8 13145 1708
subst 13143 42 8 13146 12017
mp 36 13142 13147
intro 13148
gen 13149
gen 13150
gen 13151
mp 47 13133 13152
intro 13153
+ 17 193
= 13155 11919
imp 13156 37
imp 38 13157
all 13158
= 9335 9367
imp 13160 104
ind 38
subst 12685 9367 1 9371 1708
subst 3317 9335 1 13163 11938
intro 13164
mp 13161 13162 13165
= 11976 9
inj 25 8
law 13168
+ 112 6
= 13170 1
subst 13171 11919 9 12924 1708
= 1 13170
addS 17 1
law 13174
refl 13155
law 13176
subst 13173 13155 11976 13175 13177
subst 11979 13155 9 13172 13178
mp 13167 13169 13179
mp 36 1708 13180
intro 13181
intro 13182
gen 13183
mp 13159 13166 13184
gen 13185
gen 13186
mp 41 13154 13187
intro 13188
+ 112 18
= 13190 1
+ 12800 5
= 13192 1
+ 6684 1
+ 17 112
+ 13195 1
= 13196 7438
spec 6632 17 6633
spec 13197 1 13198
= 13192 13
spec 4411 5 4412
refl 19
law 13202
subst 13200 18 6684 13201 13203
subst 13193 13194 31 13199 13204
= 1 13192
+ 12800 1
= 13207 7437
spec 7462 5 7463
spec 13208 1 13209
subst 13206 19 20 13210 13203
subst 13191 19 31 13205 13211
gen 13212
gen 13213
gen 13214
mp 35 13189 13215
intro 13216
+ 17 13
+ 135 17
= 1 13219
spec 7462 1 7463
spec 6631 5 13221
refl 26
law 13223
subst 13220 26 13218 13222 13224
= 13190 113
refl 20
law 13227
subst 13226 8 13 6943 13228
subst 13191 13218 26 13225 13229
subst 13193 20 26 13230 13210
gen 13231
gen 13232
gen 13233
mp 30 13217 13234
intro 13235
+ 18 193
+ 17 11919
= 13237 13238
imp 21 13239
all 13240
+ 8 0
+ 5 9367
= 13242 13243
ind 21
+ 18 0
= 13246 1
= 18 25
= 1 9335
refl 9367
law 13250
subst 13249 9367 1 9371 13251
refl 8
law 13253
subst 13248 1 9367 13252 13254
add0 8
law 13256
subst 13247 8 13243 13255 13257
mp 13244 13245 13258
+ 12800 6
= 13260 1
s 19
s 13192
= 13263 1
s 20
s 13190
= 13266 1
+ 17 9
+ 112 12875
= 13269 113
= 1 11933
subst 13271 11919 9 12924 11949
refl 13268
law 13273
subst 13270 9 11919 13272 13274
= 1 13269
addS 17 8
law 13277
subst 13276 13268 13265 13278 13274
subst 13267 13268 13238 13275 13279
= 13263 193
refl 13262
law 13282
subst 13281 19 20 1708 13283
subst 13264 13265 13238 13280 13284
addS 18 1
law 13286
subst 13261 13262 13238 13285 13287
intro 13288
gen 13289
mp 13241 13259 13290
gen 13291
gen 13292
mp 24 13236 13293
intro 13294
= 11919 9305
imp 14 13296
all 13297
= 9367 2
ind 14
+ 0 5
= 1 13301
refl 2
law 13303
subst 13302 2 1 12705 13304
subst 12683 1 2 13305 9371
mp 13299 13300 13306
= 12875 1
s 13
= 1 9308
spec 11 1 1708
spec 10 5 13311
subst 13310 9305 13309 13312 9383
= 12875 193
refl 9
law 13315
subst 13314 8 13 1708 13316
subst 13308 13309 9305 13313 13317
subst 11934 9 9305 13318 12924
intro 13319
gen 13320
mp 13298 13307 13321
gen 13322
mp 16 13295 13323
intro 13324
+ 6 193
s 11919
= 13326 13327
imp 10 13328
all 13329
+ 193 0
= 13331 9368
ind 10
+ 6 0
= 13334 1
subst 11870 1 9367 13252 11895
add0 193
law 13337
subst 13335 193 9368 13336 13338
mp 13332 13333 13339
+ 168 6
= 13341 1
s 7
s 9311
= 13344 1
s 9
s 12875
= 13347 193
refl 13346
law 13349
subst 13348 9 11919 13272 13350
= 13344 193
refl 13343
law 13353
subst 13352 7 9 1708 13354
subst 13345 13346 13327 13351 13355
addS 6 1
law 13357
subst 13342 13343 13327 13356 13358
intro 13359
gen 13360
mp 13330 13340 13361
gen 13362
mp 12 13325 13363
intro 13364
+ 0 193
= 13366 193
imp 3 13367
all 13368
+ 0 0
= 13370 0
ind 3
add0 0
law 13373
mp 13371 13372 13374
+ 0 6
= 13376 1
s 2
s 13301
= 13379 193
refl 13378
law 13381
subst 13380 2 1 1708 13382
addS 0 1
law 13384
subst 13377 13378 193 13383 13385
intro 13386
gen 13387
mp 13369 13375 13388
mp 4 13365 13389"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n2)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n14) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, (((n7 + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, (((n6 + n14) = (n0 * n7)) → False)) → False) → (((((((n8 * n9) = 0) → ((((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (n8 + n9)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n12) + n10) = n6) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n8 + n9)) → False)) → False) → (((((n8 + n9) * n13) + n11) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n4) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n4) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n16) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n6) + n19) = (Nat.succ ((Nat.succ n16) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ n4)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n16) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n7) + n19) = (Nat.succ ((Nat.succ n16) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n6) + n16) = n9) → False)) → False) → (((((∀ n16 : Nat, (((n9 + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, (((n8 + n16) = (n0 * n9)) → False)) → False) → (((((((n10 * n11) = 0) → ((((((n8 * n8) + n11) = ((n0 * (n9 * n9)) + n10)) → (((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (n10 + n11)) → False)) → False) → (((∀ n16 : Nat, ((((Nat.succ (n10 + n11)) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (n10 + n11)) → False)) → False) → (((((n10 + n11) * n14) + n12) = n8) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (n10 + n11)) → False)) → False) → (((((n10 + n11) * n15) + n13) = n9) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n10) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((n5 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n10) + n11)) + n12)) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n4) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n4)))))))))) ∧ ((∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n2))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n16))) + n14)))))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n14)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n14) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n14) * n16))) + n5)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n4) + n14) = n7)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n5)) ∧ ((∃ n14 : Nat, ((n6 + n14) = (n0 * n7))) ∧ ((((n8 * n9) = 0) ∧ ((((n6 * n6) + n9) = ((n0 * (n7 * n7)) + n8)) ∧ ((∃ n14 : Nat, (((Nat.succ 0) + n14) = (n8 + n9))) ∧ (∃ n14 : Nat, (((Nat.succ (n8 + n9)) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n12) + n10) = n6)) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n8 + n9))) ∧ ((((n8 + n9) * n13) + n11) = n7)) ∧ ((∃ n14 : Nat, (((Nat.succ n8) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n3 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n8) + n9)) + n10)) + n11))))))))))))))))))))))))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n4)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n4) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n4) * n18))) + n16)))))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n16)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n6) + n19) = (Nat.succ ((Nat.succ n16) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n6)))))))))) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ n4))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)))))))) ∧ (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n16)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n7) + n19) = (Nat.succ ((Nat.succ n16) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n16) * n18))) + n7)))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n6) + n16) = n9)) ∧ ((∃ n16 : Nat, ((n9 + n16) = n7)) ∧ ((∃ n16 : Nat, ((n8 + n16) = (n0 * n9))) ∧ ((((n10 * n11) = 0) ∧ ((((n8 * n8) + n11) = ((n0 * (n9 * n9)) + n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (n10 + n11))) ∧ (∃ n16 : Nat, (((Nat.succ (n10 + n11)) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ (((∃ n16 : Nat, (((Nat.succ n12) + n16) = (n10 + n11))) ∧ ((((n10 + n11) * n14) + n12) = n8)) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (n10 + n11))) ∧ ((((n10 + n11) * n15) + n13) = n9)) ∧ ((∃ n16 : Nat, (((Nat.succ n10) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))))) ∧ (n5 = (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0) + (Nat.succ (Nat.succ 0))) * n10) + n11)) + n12)) + n13))))))))))))))))))))))))))))))))) :=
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
