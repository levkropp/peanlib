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
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
s 26
+ 82 2
z
s 84
* 85 6
s 86
= 83 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 26
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
v n5
s 101
+ 102 2
* 1 6
s 104
= 103 105
imp 106 10
all 107
imp 108 10
* 2 105
+ 110 101
= 14 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
= 3 26
imp 119 10
all 120
imp 121 10
* 1 4
s 123
= 25 124
imp 125 10
all 126
imp 127 10
* 2 124
+ 129 14
= 101 130
imp 131 10
all 132
imp 133 10
imp 134 10
imp 128 135
imp 136 10
s 1
* 138 4
s 139
= 32 140
imp 141 10
all 142
imp 143 10
* 2 140
+ 145 6
= 101 146
imp 147 10
all 148
imp 149 10
imp 150 10
imp 144 151
imp 152 10
v n9
+ 33 26
* 155 155
+ 156 33
+ 101 4
* 158 158
+ 159 101
+ 157 160
* 161 161
+ 162 157
= 154 163
+ 0 14
* 165 165
+ 166 0
+ 6 2
* 168 168
+ 169 6
+ 167 170
* 171 171
+ 172 167
= 40 173
* 0 14
= 175 84
v n20
* 33 177
v n19
* 26 179
+ 178 180
v n22
v n18
* 101 183
v n17
* 4 185
+ 184 186
* 182 187
v n21
* 4 183
* 101 185
+ 190 191
* 189 192
+ 188 193
+ 181 194
+ 195 14
* 26 177
* 33 179
+ 197 198
* 189 187
* 182 192
+ 200 201
+ 199 202
+ 203 0
= 196 204
* 6 2
= 206 84
* 33 183
* 26 185
+ 208 209
* 101 177
* 4 179
+ 211 212
+ 210 213
+ 214 2
* 26 183
* 33 185
+ 216 217
* 4 177
* 101 179
+ 219 220
+ 218 221
+ 222 6
= 215 223
imp 224 10
imp 207 225
imp 226 10
imp 227 10
imp 205 228
imp 229 10
imp 230 10
imp 176 231
imp 232 10
imp 233 10
imp 174 234
imp 235 10
imp 236 10
imp 164 237
imp 238 10
imp 239 10
all 240
imp 241 10
imp 242 10
all 243
imp 244 10
imp 245 10
all 246
imp 247 10
imp 248 10
all 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 254 10
all 255
imp 256 10
imp 257 10
all 258
imp 259 10
imp 260 10
all 261
imp 262 10
imp 153 263
imp 137 264
imp 122 265
all 266
all 267
all 268
imp 269 10
imp 118 270
imp 271 10
imp 272 10
imp 100 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 278 10
all 279
imp 280 10
v n10
= 282 163
= 154 173
v n15
* 33 285
v n14
* 26 287
+ 286 288
v n13
* 101 290
v n12
* 4 292
+ 291 293
* 185 294
v n16
* 4 290
* 101 292
+ 297 298
* 296 299
+ 295 300
+ 289 301
+ 302 14
* 26 285
* 33 287
+ 304 305
* 296 294
* 185 299
+ 307 308
+ 306 309
+ 310 0
= 303 311
* 33 290
* 26 292
+ 313 314
* 101 285
* 4 287
+ 316 317
+ 315 318
+ 319 2
* 26 290
* 33 292
+ 321 322
* 4 285
* 101 287
+ 324 325
+ 323 326
+ 327 6
= 320 328
imp 329 10
imp 207 330
imp 331 10
imp 332 10
imp 312 333
imp 334 10
imp 335 10
imp 176 336
imp 337 10
imp 338 10
imp 284 339
imp 340 10
imp 341 10
imp 283 342
imp 343 10
imp 344 10
all 345
imp 346 10
imp 347 10
all 348
imp 349 10
imp 350 10
all 351
imp 352 10
imp 353 10
all 354
imp 355 10
imp 356 10
all 357
imp 358 10
imp 359 10
all 360
imp 361 10
imp 362 10
all 363
imp 364 10
imp 365 10
all 366
imp 367 10
+ 5 2
* 138 6
s 370
= 369 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 4
= 14 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
= 3 82
imp 385 10
all 386
imp 387 10
imp 388 265
all 389
all 390
all 391
imp 392 10
imp 384 393
imp 394 10
imp 395 10
imp 100 396
imp 397 10
imp 398 10
all 399
imp 400 10
imp 401 10
all 402
imp 403 10
imp 368 404
imp 281 405
all 406
all 407
all 408
all 409
all 410
all 411
all 412
all 413
all 414
all 415
imp 81 416"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
+ 122 1
= 146 18
imp 147 76
all 148
imp 149 76
imp 150 104
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 76
all 158
imp 159 76
imp 95 160
all 161
all 162
= 7 5
imp 164 76
all 165
imp 166 76
imp 167 76
all 168
= 1 0
imp 170 76
s 1
= 5 172
imp 173 76
all 174
imp 175 76
imp 171 176
all 177
imp 95 76
= 8 17
imp 180 76
all 181
imp 182 76
imp 179 183
all 184
all 185
imp 91 76
= 156 5
imp 188 76
all 189
imp 190 76
imp 187 191
imp 95 192
all 193
all 194
imp 183 91
imp 95 196
all 197
all 198
s 99
+ 200 1
s 114
* 202 5
s 203
= 201 204
imp 205 76
all 206
imp 207 76
* 1 204
+ 209 99
= 17 210
imp 211 76
all 212
imp 213 76
imp 214 76
imp 208 215
imp 216 76
v n6
= 156 218
imp 219 76
all 220
imp 221 76
v n7
* 155 223
s 224
= 7 225
imp 226 76
all 227
imp 228 76
v n8
* 1 225
+ 231 5
= 230 232
imp 233 76
all 234
imp 235 76
imp 236 76
imp 229 237
imp 238 76
* 155 99
s 240
= 7 241
imp 242 76
all 243
imp 244 76
* 1 241
+ 246 5
= 114 247
imp 248 76
all 249
imp 250 76
imp 251 76
imp 245 252
imp 253 76
imp 239 254
imp 222 255
all 256
all 257
imp 258 76
imp 217 259
imp 260 76
imp 261 76
all 262
imp 263 76
imp 264 76
all 265
imp 266 76
all 267
all 268
all 269
all 270
imp 271 271
s 0
+ 273 1
= 274 6
imp 275 76
all 276
imp 277 76
all 278
imp 160 95
all 280
all 281
= 7 200
imp 283 76
all 284
imp 285 76
* 200 1
+ 287 5
= 288 17
imp 289 76
all 290
imp 291 76
imp 292 76
imp 286 293
imp 294 76
imp 295 76
all 296
imp 297 76
all 298
all 299
* 241 1
+ 301 5
= 302 114
imp 303 76
all 304
imp 305 76
imp 306 76
imp 245 307
imp 308 76
imp 309 254
all 310
all 311
all 312
all 313
imp 254 76
all 315
imp 316 76
all 317
all 318
all 319
= 7 17
imp 321 76
all 322
imp 323 76
imp 179 324
all 325
all 326
+ 202 1
v n5
s 329
= 328 330
imp 331 76
all 332
imp 333 76
+ 203 99
= 335 329
* 202 1
+ 337 17
= 338 329
imp 339 183
imp 336 340
imp 334 341
all 342
all 343
all 344
all 345
all 346
all 347
= 156 200
imp 349 76
all 350
imp 351 76
+ 287 17
= 353 114
imp 354 76
all 355
imp 356 76
imp 357 76
imp 352 358
imp 359 76
= 288 114
imp 361 76
all 362
imp 363 76
imp 364 76
imp 286 365
imp 366 76
imp 367 91
imp 360 368
all 369
all 370
all 371
all 372
imp 254 309
all 374
all 375
all 376
all 377
* 200 114
s 379
= 156 380
imp 381 76
all 382
imp 383 76
* 1 380
+ 385 17
= 329 386
imp 387 76
all 388
imp 389 76
imp 390 76
imp 384 391
imp 392 76
= 7 380
imp 394 76
all 395
imp 396 76
+ 385 5
= 329 398
imp 399 76
all 400
imp 401 76
imp 402 76
imp 397 403
imp 404 76
imp 405 91
imp 393 406
all 407
all 408
all 409
all 410
all 411
= 156 329
imp 413 76
all 414
imp 415 76
* 155 230
s 417
= 7 418
imp 419 76
all 420
imp 421 76
v n9
* 1 418
+ 424 5
= 423 425
imp 426 76
all 427
imp 428 76
imp 429 76
imp 422 430
imp 431 76
* 155 218
s 433
= 7 434
imp 435 76
all 436
imp 437 76
* 1 434
+ 439 5
= 223 440
imp 441 76
all 442
imp 443 76
imp 444 76
imp 438 445
imp 446 76
imp 432 447
imp 416 448
all 449
all 450
= 156 99
imp 452 76
all 453
imp 454 76
* 155 114
s 456
= 7 457
imp 458 76
all 459
imp 460 76
* 1 457
+ 462 5
= 329 463
imp 464 76
all 465
imp 466 76
imp 467 76
imp 461 468
imp 469 76
imp 470 447
imp 455 471
imp 451 472
all 473
all 474
all 475
all 476
all 477
all 478
all 479
s 218
+ 481 1
* 273 5
s 483
= 482 484
imp 485 76
all 486
imp 487 76
* 1 484
+ 489 218
= 17 490
imp 491 76
all 492
imp 493 76
imp 494 76
imp 488 495
imp 496 76
+ 330 1
* 200 5
s 499
= 498 500
imp 501 76
all 502
imp 503 76
* 1 500
+ 505 329
= 17 506
imp 507 76
all 508
imp 509 76
imp 510 76
imp 504 511
imp 512 76
= 201 218
imp 514 76
all 515
imp 516 76
s 200
* 518 114
s 519
= 7 520
imp 521 76
all 522
imp 523 76
* 1 520
+ 525 5
= 329 526
imp 527 76
all 528
imp 529 76
imp 530 76
imp 524 531
imp 532 76
+ 223 218
* 534 534
+ 535 223
+ 329 114
* 537 537
+ 538 329
+ 536 539
* 540 540
+ 541 536
= 423 542
+ 99 17
* 544 544
+ 545 99
* 8 8
+ 547 5
+ 546 548
* 549 549
+ 550 546
= 230 551
* 99 17
= 553 0
v n20
* 223 555
v n19
* 218 557
+ 556 558
v n22
v n18
* 329 561
v n17
* 114 563
+ 562 564
* 560 565
v n21
* 114 561
* 329 563
+ 568 569
* 567 570
+ 566 571
+ 559 572
+ 573 17
* 218 555
* 223 557
+ 575 576
* 567 565
* 560 570
+ 578 579
+ 577 580
+ 581 99
= 574 582
= 52 0
* 223 561
* 218 563
+ 585 586
* 329 555
* 114 557
+ 588 589
+ 587 590
+ 591 1
* 218 561
* 223 563
+ 593 594
* 114 555
* 329 557
+ 596 597
+ 595 598
+ 599 5
= 592 600
imp 601 76
imp 584 602
imp 603 76
imp 604 76
imp 583 605
imp 606 76
imp 607 76
imp 554 608
imp 609 76
imp 610 76
imp 552 611
imp 612 76
imp 613 76
imp 543 614
imp 615 76
imp 616 76
all 617
imp 618 76
imp 619 76
all 620
imp 621 76
imp 622 76
all 623
imp 624 76
imp 625 76
all 626
imp 627 76
imp 628 76
all 629
imp 630 76
imp 631 76
all 632
imp 633 76
imp 634 76
all 635
imp 636 76
imp 637 76
all 638
imp 639 76
imp 533 640
imp 393 641
imp 517 642
all 643
all 644
all 645
imp 646 76
imp 513 647
imp 648 76
imp 649 76
imp 497 650
imp 651 76
imp 652 76
all 653
imp 654 76
imp 655 76
all 656
hyp
s 223
+ 659 1
= 660 484
imp 661 76
all 662
imp 663 76
+ 489 223
= 17 665
imp 666 76
all 667
imp 668 76
imp 669 76
imp 664 670
imp 671 76
s 202
* 673 5
s 674
= 498 675
imp 676 76
all 677
imp 678 76
* 1 675
+ 680 329
= 17 681
imp 682 76
all 683
imp 684 76
imp 685 76
imp 679 686
imp 687 76
= 201 659
imp 689 76
all 690
imp 691 76
* 223 567
+ 693 575
v n23
+ 597 568
* 695 696
+ 589 562
* 560 698
+ 697 699
+ 694 700
+ 701 17
* 218 567
+ 703 556
* 560 696
* 695 698
+ 705 706
+ 704 707
+ 708 99
= 702 709
+ 576 593
* 329 567
+ 712 596
+ 711 713
+ 714 1
+ 558 585
* 114 567
+ 717 588
+ 716 718
+ 719 5
= 715 720
imp 721 76
imp 584 722
imp 723 76
imp 724 76
imp 710 725
imp 726 76
imp 727 76
imp 554 728
imp 729 76
imp 730 76
imp 552 731
imp 732 76
imp 733 76
imp 543 734
imp 735 76
imp 736 76
all 737
imp 738 76
imp 739 76
all 740
imp 741 76
imp 742 76
all 743
imp 744 76
imp 745 76
all 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
imp 754 76
all 755
imp 756 76
imp 757 76
all 758
imp 759 76
imp 533 760
imp 393 761
imp 692 762
all 763
all 764
all 765
imp 766 76
imp 688 767
imp 768 76
imp 769 76
imp 672 770
imp 771 76
imp 772 76
all 773
imp 774 76
imp 775 76
all 776
imp 777 76
s 230
+ 779 1
= 780 484
imp 781 76
all 782
imp 783 76
+ 489 230
= 17 785
imp 786 76
all 787
imp 788 76
imp 789 76
imp 784 790
imp 791 76
s 330
* 793 5
s 794
= 482 795
imp 796 76
all 797
imp 798 76
* 1 795
+ 800 218
= 17 801
imp 802 76
all 803
imp 804 76
imp 805 76
imp 799 806
imp 807 76
= 201 779
imp 809 76
all 810
imp 811 76
* 223 560
+ 813 703
v n24
* 815 590
* 695 598
+ 816 817
+ 814 818
+ 819 17
* 218 560
+ 821 693
* 695 590
* 815 598
+ 823 824
+ 822 825
+ 826 99
= 820 827
* 329 560
+ 829 717
+ 559 830
+ 831 1
* 114 560
+ 833 712
+ 577 834
+ 835 5
= 832 836
imp 837 76
imp 584 838
imp 839 76
imp 840 76
imp 828 841
imp 842 76
imp 843 76
imp 554 844
imp 845 76
imp 846 76
imp 552 847
imp 848 76
imp 849 76
imp 543 850
imp 851 76
imp 852 76
all 853
imp 854 76
imp 855 76
all 856
imp 857 76
imp 858 76
all 859
imp 860 76
imp 861 76
all 862
imp 863 76
imp 864 76
all 865
imp 866 76
imp 867 76
all 868
imp 869 76
imp 870 76
all 871
imp 872 76
imp 873 76
all 874
imp 875 76
imp 533 876
imp 393 877
imp 812 878
all 879
all 880
all 881
imp 882 76
imp 808 883
imp 884 76
imp 885 76
imp 792 886
imp 887 76
imp 888 76
all 889
imp 890 76
imp 891 76
all 892
imp 893 76
= 156 659
imp 895 76
all 896
imp 897 76
* 155 329
s 899
= 7 900
imp 901 76
all 902
imp 903 76
* 1 900
+ 905 5
= 218 906
imp 907 76
all 908
imp 909 76
imp 910 76
imp 904 911
imp 912 76
imp 913 254
imp 898 914
all 915
all 916
imp 917 76
imp 808 918
imp 919 76
imp 920 76
all 921
imp 922 76
imp 923 76
all 924
s 481
* 926 5
s 927
= 201 928
imp 929 76
all 930
imp 931 76
* 1 928
+ 933 99
= 17 934
imp 935 76
all 936
imp 937 76
imp 938 76
imp 932 939
imp 940 76
= 156 779
imp 942 76
all 943
imp 944 76
imp 447 254
imp 945 946
all 947
all 948
imp 949 76
imp 941 950
imp 951 76
imp 952 76
all 953
imp 954 76
imp 955 76
all 956
imp 957 76
= 423 232
imp 959 76
all 960
imp 961 76
imp 962 76
imp 229 963
imp 964 76
imp 965 254
imp 222 966
all 967
all 968
imp 969 76
imp 217 970
imp 971 76
imp 972 76
all 973
imp 974 76
imp 975 76
all 976
imp 977 76
all 978
all 979
mp 271 658 658
spec 270 5 981
spec 980 1 982
spec 268 155 983
spec 958 99 984
s 423
+ 986 1
= 987 484
imp 988 76
all 989
imp 990 76
+ 489 423
= 17 992
imp 993 76
all 994
imp 995 76
imp 996 76
imp 991 997
imp 998 76
= 660 928
imp 1000 76
all 1001
imp 1002 76
+ 933 223
= 17 1004
imp 1005 76
all 1006
imp 1007 76
imp 1008 76
imp 1003 1009
imp 1010 76
= 201 986
imp 1012 76
all 1013
imp 1014 76
* 223 695
+ 1016 821
v n25
* 1018 713
* 815 718
+ 1019 1020
+ 1017 1021
+ 1022 17
* 218 695
+ 1024 813
* 815 713
* 1018 718
+ 1026 1027
+ 1025 1028
+ 1029 99
= 1023 1030
* 329 695
+ 1032 833
+ 694 1033
+ 1034 1
* 114 695
+ 1036 829
+ 704 1037
+ 1038 5
= 1035 1039
imp 1040 76
imp 584 1041
imp 1042 76
imp 1043 76
imp 1031 1044
imp 1045 76
imp 1046 76
imp 554 1047
imp 1048 76
imp 1049 76
imp 552 1050
imp 1051 76
imp 1052 76
imp 543 1053
imp 1054 76
imp 1055 76
all 1056
imp 1057 76
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
all 1062
imp 1063 76
imp 1064 76
all 1065
imp 1066 76
imp 1067 76
all 1068
imp 1069 76
imp 1070 76
all 1071
imp 1072 76
imp 1073 76
all 1074
imp 1075 76
imp 1076 76
all 1077
imp 1078 76
imp 533 1079
imp 393 1080
imp 1015 1081
all 1082
all 1083
all 1084
imp 1085 76
imp 1011 1086
imp 1087 76
imp 1088 76
imp 999 1089
imp 1090 76
imp 1091 76
all 1092
imp 1093 76
imp 1094 76
all 1095
imp 1096 76
v n10
s 1098
+ 1099 1
= 1100 484
imp 1101 76
all 1102
imp 1103 76
+ 489 1098
= 17 1105
imp 1106 76
all 1107
imp 1108 76
imp 1109 76
imp 1104 1110
imp 1111 76
s 659
* 1113 5
s 1114
= 780 1115
imp 1116 76
all 1117
imp 1118 76
* 1 1115
+ 1120 230
= 17 1121
imp 1122 76
all 1123
imp 1124 76
imp 1125 76
imp 1119 1126
imp 1127 76
= 201 1099
imp 1129 76
all 1130
imp 1131 76
* 223 815
+ 1133 1024
v n26
* 1135 830
* 1018 834
+ 1136 1137
+ 1134 1138
+ 1139 17
* 218 815
+ 1141 1016
* 1018 830
* 1135 834
+ 1143 1144
+ 1142 1145
+ 1146 99
= 1140 1147
* 329 815
+ 1149 1036
+ 814 1150
+ 1151 1
* 114 815
+ 1153 1032
+ 822 1154
+ 1155 5
= 1152 1156
imp 1157 76
imp 584 1158
imp 1159 76
imp 1160 76
imp 1148 1161
imp 1162 76
imp 1163 76
imp 554 1164
imp 1165 76
imp 1166 76
imp 552 1167
imp 1168 76
imp 1169 76
imp 543 1170
imp 1171 76
imp 1172 76
all 1173
imp 1174 76
imp 1175 76
all 1176
imp 1177 76
imp 1178 76
all 1179
imp 1180 76
imp 1181 76
all 1182
imp 1183 76
imp 1184 76
all 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1193 76
all 1194
imp 1195 76
imp 533 1196
imp 393 1197
imp 1132 1198
all 1199
all 1200
all 1201
imp 1202 76
imp 1128 1203
imp 1204 76
imp 1205 76
imp 1112 1206
imp 1207 76
imp 1208 76
all 1209
imp 1210 76
imp 1211 76
all 1212
imp 1213 76
= 99 992
imp 1215 76
all 1216
imp 1217 76
imp 1218 76
imp 991 1219
imp 1220 76
= 99 1004
imp 1222 76
all 1223
imp 1224 76
imp 1225 76
imp 1003 1226
imp 1227 76
= 218 386
imp 1229 76
all 1230
imp 1231 76
imp 1232 76
imp 384 1233
imp 1234 76
= 218 526
imp 1236 76
all 1237
imp 1238 76
imp 1239 76
imp 524 1240
imp 1241 76
imp 1242 1079
imp 1235 1243
imp 1015 1244
all 1245
all 1246
all 1247
imp 1248 76
imp 1228 1249
imp 1250 76
imp 1251 76
imp 1221 1252
imp 1253 76
imp 1254 76
all 1255
imp 1256 76
spec 1212 5 658
spec 1255 1 658
* 273 99
s 1260
= 780 1261
imp 1262 76
all 1263
imp 1264 76
* 1 1261
+ 1266 230
= 114 1267
imp 1268 76
all 1269
imp 1270 76
imp 1271 76
imp 1265 1272
imp 1273 76
= 274 330
imp 1275 76
all 1276
imp 1277 76
= 274 481
imp 1279 76
all 1280
imp 1281 76
* 273 114
s 1283
= 7 1284
imp 1285 76
all 1286
imp 1287 76
* 1 1284
+ 1289 5
= 329 1290
imp 1291 76
all 1292
imp 1293 76
imp 1294 76
imp 1288 1295
imp 1296 76
* 273 17
s 1298
= 7 1299
imp 1300 76
all 1301
imp 1302 76
* 1 1299
+ 1304 5
= 99 1305
imp 1306 76
all 1307
imp 1308 76
imp 1309 76
imp 1303 1310
imp 1311 76
imp 1297 1312
imp 1282 1313
spec 916 0 658
spec 1314 223 1315
spec 278 114 658
mp 1278 1316 1317
mp 1274 1318 658
mp 792 658 1319
mp 808 658 658
= 17 223
imp 1322 76
= 201 230
imp 1324 76
all 1325
imp 1326 76
* 518 218
s 1328
= 7 1329
imp 1330 76
all 1331
imp 1332 76
* 1 1329
+ 1334 5
= 223 1335
imp 1336 76
all 1337
imp 1338 76
imp 1339 76
imp 1333 1340
imp 1341 76
* 200 218
s 1343
= 156 1344
imp 1345 76
all 1346
imp 1347 76
* 1 1344
+ 1349 17
= 223 1350
imp 1351 76
all 1352
imp 1353 76
imp 1354 76
imp 1348 1355
imp 1356 76
= 328 423
imp 1358 76
all 1359
imp 1360 76
* 202 223
s 1362
= 201 1363
imp 1364 76
all 1365
imp 1366 76
* 1 1363
+ 1368 99
= 230 1369
imp 1370 76
all 1371
imp 1372 76
imp 1373 76
imp 1367 1374
imp 1375 76
* 673 223
s 1377
= 7 1378
imp 1379 76
all 1380
imp 1381 76
* 1 1378
+ 1383 5
= 230 1384
imp 1385 76
all 1386
imp 1387 76
imp 1388 76
imp 1382 1389
imp 1390 76
= 1098 542
imp 1392 1053
imp 1393 76
imp 1394 76
all 1395
imp 1396 76
imp 1397 76
all 1398
imp 1399 76
imp 1400 76
all 1401
imp 1402 76
imp 1403 76
all 1404
imp 1405 76
imp 1406 76
all 1407
imp 1408 76
imp 1409 76
all 1410
imp 1411 76
imp 1412 76
all 1413
imp 1414 76
imp 1415 76
all 1416
imp 1417 76
imp 1391 1418
imp 1376 1419
imp 1361 1420
= 498 1098
imp 1422 76
all 1423
imp 1424 76
* 330 230
s 1426
= 156 1427
imp 1428 76
all 1429
imp 1430 76
* 1 1427
+ 1432 17
= 423 1433
imp 1434 76
all 1435
imp 1436 76
imp 1437 76
imp 1431 1438
imp 1439 76
* 793 230
s 1441
= 7 1442
imp 1443 76
all 1444
imp 1445 76
* 1 1442
+ 1447 5
= 423 1448
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
imp 1446 1453
imp 1454 76
imp 1455 1196
imp 1440 1456
imp 1425 1457
all 1458
v n11
= 201 1460
imp 1461 76
all 1462
imp 1463 76
* 200 423
s 1465
= 156 1466
imp 1467 76
all 1468
imp 1469 76
* 1 1466
+ 1471 17
= 1098 1472
imp 1473 76
all 1474
imp 1475 76
imp 1476 76
imp 1470 1477
imp 1478 76
* 518 423
s 1480
= 7 1481
imp 1482 76
all 1483
imp 1484 76
* 1 1481
+ 1486 5
= 1098 1487
imp 1488 76
all 1489
imp 1490 76
imp 1491 76
imp 1485 1492
imp 1493 76
* 223 1018
+ 1495 1141
v n27
* 1497 1033
* 1135 1037
+ 1498 1499
+ 1496 1500
+ 1501 17
* 218 1018
+ 1503 1133
* 1135 1033
* 1497 1037
+ 1505 1506
+ 1504 1507
+ 1508 99
= 1502 1509
* 329 1018
+ 1511 1153
+ 1017 1512
+ 1513 1
* 114 1018
+ 1515 1149
+ 1025 1516
+ 1517 5
= 1514 1518
imp 1519 76
imp 584 1520
imp 1521 76
imp 1522 76
imp 1510 1523
imp 1524 76
imp 1525 76
imp 554 1526
imp 1527 76
imp 1528 76
imp 552 1529
imp 1530 76
imp 1531 76
imp 543 1532
imp 1533 76
imp 1534 76
all 1535
imp 1536 76
imp 1537 76
all 1538
imp 1539 76
imp 1540 76
all 1541
imp 1542 76
imp 1543 76
all 1544
imp 1545 76
imp 1546 76
all 1547
imp 1548 76
imp 1549 76
all 1550
imp 1551 76
imp 1552 76
all 1553
imp 1554 76
imp 1555 76
all 1556
imp 1557 76
imp 1494 1558
imp 1479 1559
imp 1464 1560
all 1561
all 1562
spec 1563 17 658
spec 1459 5 1564
spec 1421 1 1565
mp 1327 1566 658
= 156 1099
imp 1568 76
all 1569
imp 1570 76
imp 1571 448
all 1572
all 1573
s 1460
= 156 1575
imp 1576 76
all 1577
imp 1578 76
* 155 423
s 1580
= 7 1581
imp 1582 76
all 1583
imp 1584 76
* 1 1581
+ 1586 5
= 1098 1587
imp 1588 76
all 1589
imp 1590 76
imp 1591 76
imp 1585 1592
imp 1593 76
imp 1594 239
imp 1579 1595
all 1596
all 1597
= 328 986
imp 1599 76
all 1600
imp 1601 76
* 202 329
s 1603
= 7 1604
imp 1605 76
all 1606
imp 1607 76
* 1 1604
+ 1609 5
= 218 1610
imp 1611 76
all 1612
imp 1613 76
imp 1614 76
imp 1608 1615
imp 1616 76
= 7 1363
imp 1618 76
all 1619
imp 1620 76
+ 1368 5
= 230 1622
imp 1623 76
all 1624
imp 1625 76
imp 1626 76
imp 1621 1627
imp 1628 76
imp 1617 1629
imp 1602 1630
imp 1598 1631
v n12
s 1633
= 156 1634
imp 1635 76
all 1636
imp 1637 76
* 155 1098
s 1639
= 7 1640
imp 1641 76
all 1642
imp 1643 76
* 1 1640
+ 1645 5
= 1460 1646
imp 1647 76
all 1648
imp 1649 76
imp 1650 76
imp 1644 1651
imp 1652 76
imp 1653 432
imp 1638 1654
all 1655
all 1656
imp 447 432
imp 1571 1658
imp 1657 1659
all 1660
* 155 1460
s 1662
= 7 1663
imp 1664 76
all 1665
imp 1666 76
* 1 1663
+ 1668 5
= 1633 1669
imp 1670 76
all 1671
imp 1672 76
imp 1673 76
imp 1667 1674
imp 1675 76
imp 1676 1594
imp 416 1677
all 1678
all 1679
imp 239 1594
imp 455 1681
imp 1680 1682
all 1683
all 1684
* 155 1633
s 1686
= 7 1687
imp 1688 76
all 1689
imp 1690 76
v n13
* 1 1687
+ 1693 5
= 1692 1694
imp 1695 76
all 1696
imp 1697 76
imp 1698 76
imp 1691 1699
imp 1700 76
= 1460 440
imp 1702 76
all 1703
imp 1704 76
imp 1705 76
imp 438 1706
imp 1707 76
imp 1701 1708
imp 416 1709
all 1710
all 1711
= 423 463
imp 1713 76
all 1714
imp 1715 76
imp 1716 76
imp 461 1717
imp 1718 76
imp 1719 1653
imp 455 1720
imp 1712 1721
all 1722
all 1723
all 1724
* 155 1692
s 1726
= 7 1727
imp 1728 76
all 1729
imp 1730 76
v n14
* 1 1727
+ 1733 5
= 1732 1734
imp 1735 76
all 1736
imp 1737 76
imp 1738 76
imp 1731 1739
imp 1740 76
imp 1741 447
imp 416 1742
all 1743
all 1744
imp 470 1676
imp 455 1746
imp 1745 1747
all 1748
all 1749
all 1750
all 1751
v n15
= 1753 425
imp 1754 76
all 1755
imp 1756 76
imp 1757 76
imp 422 1758
imp 1759 76
imp 1760 447
imp 416 1761
all 1762
all 1763
= 1692 440
imp 1765 76
all 1766
imp 1767 76
imp 1768 76
imp 438 1769
imp 1770 76
imp 470 1771
imp 455 1772
imp 1764 1773
all 1774
all 1775
all 1776
all 1777
all 1778
spec 479 218 658
spec 1779 329 1780
spec 1752 114 1781
spec 1725 99 1782
spec 1685 659 1783
spec 1661 17 1784
spec 1632 5 1785
mp 1574 1786 658
+ 230 1
= 1788 779
imp 1789 76
all 1790
imp 1791 76
+ 423 1
= 1793 5
imp 1794 76
all 1795
imp 1796 76
= 328 5
imp 1798 76
all 1799
imp 1800 76
imp 1797 1801
imp 1361 1802
= 498 17
imp 1804 76
all 1805
imp 1806 76
= 498 5
imp 1808 76
all 1809
imp 1810 76
imp 95 1811
imp 1807 1812
all 1813
spec 112 155 658
spec 1814 223 1815
spec 1803 659 1816
mp 1327 1817 658
spec 89 223 658
mp 1792 1818 1819
mp 812 1787 1820
mp 393 1821 658
mp 1357 1567 1822
+ 518 1
= 1824 779
imp 1825 76
all 1826
imp 1827 76
+ 673 1
= 1829 986
imp 1830 76
all 1831
imp 1832 76
* 673 329
s 1834
= 7 1835
imp 1836 76
all 1837
imp 1838 76
* 1 1835
+ 1840 5
= 218 1841
imp 1842 76
all 1843
imp 1844 76
imp 1845 76
imp 1839 1846
imp 1847 76
imp 1848 1391
imp 1833 1849
imp 1598 1850
spec 1661 155 1784
spec 1851 1 1852
mp 1574 1853 658
= 1829 6
imp 1855 76
all 1856
imp 1857 76
imp 1801 1858
spec 162 155 658
spec 1859 223 1860
mp 1327 1861 658
mp 1828 1854 1862
mp 533 1863 658
mp 1342 1823 1864
intro 1865
= 100 230
imp 1867 76
all 1868
imp 1869 76
= 115 5
imp 1871 76
all 1872
imp 1873 76
= 99 1
imp 1875 76
imp 1876 1801
imp 1874 1877
spec 194 17 658
spec 1878 223 1879
= 328 6
imp 1881 76
all 1882
imp 1883 76
imp 1884 1874
spec 281 17 658
spec 1885 223 1886
mp 812 1887 658
mp 1870 1880 1888
mp 1323 1889 658
mp 1327 1866 1890
mp 876 658 1891
intro 1892
= 230 542
= 423 551
imp 1895 1050
imp 1896 76
imp 1897 76
imp 1894 1898
imp 1899 76
imp 1900 76
all 1901
imp 1902 76
imp 1903 76
all 1904
imp 1905 76
imp 1906 76
all 1907
imp 1908 76
imp 1909 76
all 1910
imp 1911 76
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
all 1916
imp 1917 76
imp 1918 76
all 1919
imp 1920 76
imp 1921 76
all 1922
imp 1923 76
* 779 114
s 1925
= 156 1926
imp 1927 76
all 1928
imp 1929 76
* 1 1926
+ 1931 17
= 329 1932
imp 1933 76
all 1934
imp 1935 76
imp 1936 76
imp 1930 1937
imp 1938 76
= 1100 1926
imp 1940 76
all 1941
imp 1942 76
+ 1931 1098
= 329 1944
imp 1945 76
all 1946
imp 1947 76
imp 1948 76
imp 1943 1949
imp 1950 76
+ 1575 1
* 986 329
s 1953
= 1952 1954
imp 1955 76
all 1956
imp 1957 76
* 1 1954
+ 1959 1460
= 218 1960
imp 1961 76
all 1962
imp 1963 76
imp 1964 76
imp 1958 1965
imp 1966 76
= 7 1954
imp 1968 76
all 1969
imp 1970 76
+ 1959 5
= 218 1972
imp 1973 76
all 1974
imp 1975 76
imp 1976 76
imp 1971 1977
imp 1978 76
= 1098 1
imp 1979 1980
imp 1967 1981
* 1099 218
s 1983
= 156 1984
imp 1985 76
all 1986
imp 1987 76
* 1 1984
+ 1989 17
= 223 1990
imp 1991 76
all 1992
imp 1993 76
imp 1994 76
imp 1988 1995
imp 1996 76
= 7 1984
imp 1998 76
all 1999
imp 2000 76
+ 1989 5
= 223 2002
imp 2003 76
all 2004
imp 2005 76
imp 2006 76
imp 2001 2007
imp 2008 76
imp 2009 91
imp 1997 2010
all 2011
* 200 223
s 2013
= 156 2014
imp 2015 76
all 2016
imp 2017 76
* 1 2014
+ 2019 17
= 230 2020
imp 2021 76
all 2022
imp 2023 76
imp 2024 76
imp 2018 2025
imp 2026 76
= 7 2014
imp 2028 76
all 2029
imp 2030 76
+ 2019 5
= 230 2032
imp 2033 76
all 2034
imp 2035 76
imp 2036 76
imp 2031 2037
imp 2038 76
imp 2039 91
imp 2027 2040
all 2041
all 2042
= 423 386
imp 2044 76
all 2045
imp 2046 76
imp 2047 76
imp 384 2048
imp 2049 76
= 423 398
imp 2051 76
all 2052
imp 2053 76
imp 2054 76
imp 397 2055
imp 2056 76
imp 2057 91
imp 2050 2058
all 2059
all 2060
all 2061
spec 411 114 658
spec 2062 99 2063
spec 2043 223 2064
spec 2012 423 2065
spec 1982 5 2066
* 779 218
s 2068
= 1100 2069
imp 2070 76
all 2071
imp 2072 76
* 1 2069
+ 2074 1098
= 223 2075
imp 2076 76
all 2077
imp 2078 76
imp 2079 76
imp 2073 2080
imp 2081 76
= 780 779
imp 2083 76
all 2084
imp 2085 76
= 987 986
imp 2087 76
all 2088
imp 2089 76
* 986 223
s 2091
= 7 2092
imp 2093 76
all 2094
imp 2095 76
* 1 2092
+ 2097 5
= 230 2098
imp 2099 76
all 2100
imp 2101 76
imp 2102 76
imp 2096 2103
imp 2104 76
imp 2105 1979
imp 2090 2106
spec 1573 223 658
spec 2107 423 2108
spec 79 659 658
mp 2086 2109 2110
mp 2082 2111 658
mp 1951 2067 2112
* 6 329
s 2114
= 201 2115
imp 2116 76
all 2117
imp 2118 76
* 1 2115
+ 2120 99
= 218 2121
imp 2122 76
all 2123
imp 2124 76
imp 2125 76
imp 2119 2126
imp 2127 76
subst 2128 17 223 658 658
mp 1939 2113 2129
= 561 542
imp 2131 1053
imp 2132 76
imp 2133 76
all 2134
imp 2135 76
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
all 2140
imp 2141 76
imp 2142 76
all 2143
imp 2144 76
imp 2145 76
all 2146
imp 2147 76
imp 2148 76
all 2149
imp 2150 76
imp 2151 76
all 2152
imp 2153 76
imp 2154 76
all 2155
imp 2156 76
s 779
* 2158 114
s 2159
= 7 2160
imp 2161 76
all 2162
imp 2163 76
* 1 2160
+ 2165 5
= 329 2166
imp 2167 76
all 2168
imp 2169 76
imp 2170 76
imp 2164 2171
imp 2172 76
= 987 2160
imp 2174 76
all 2175
imp 2176 76
+ 2165 423
= 329 2178
imp 2179 76
all 2180
imp 2181 76
imp 2182 76
imp 2177 2183
imp 2184 76
s 986
* 2186 329
s 2187
= 1100 2188
imp 2189 76
all 2190
imp 2191 76
* 1 2188
+ 2193 1098
= 218 2194
imp 2195 76
all 2196
imp 2197 76
imp 2198 76
imp 2192 2199
imp 2200 76
= 7 2188
imp 2202 76
all 2203
imp 2204 76
+ 2193 5
= 218 2206
imp 2207 76
all 2208
imp 2209 76
imp 2210 76
imp 2205 2211
imp 2212 76
= 423 1
imp 2213 2214
imp 2201 2215
s 1099
* 2217 218
s 2218
= 156 2219
imp 2220 76
all 2221
imp 2222 76
* 1 2219
+ 2224 17
= 223 2225
imp 2226 76
all 2227
imp 2228 76
imp 2229 76
imp 2223 2230
imp 2231 76
= 7 2219
imp 2233 76
all 2234
imp 2235 76
+ 2224 5
= 223 2237
imp 2238 76
all 2239
imp 2240 76
imp 2241 76
imp 2236 2242
imp 2243 76
imp 2244 91
imp 2232 2245
all 2246
spec 2043 659 2064
spec 2247 230 2248
spec 2216 1 2249
mp 2185 2250 658
s 6
* 2252 329
s 2253
= 156 2254
imp 2255 76
all 2256
imp 2257 76
* 1 2254
+ 2259 17
= 218 2260
imp 2261 76
all 2262
imp 2263 76
imp 2264 76
imp 2258 2265
imp 2266 76
subst 2267 17 223 658 658
mp 2173 2251 2268
subst 2157 230 1 2269 658
subst 1924 423 5 2130 2270
mp 876 658 2271
intro 2272
mp 1323 1893 2273
intro 2274
dne 2275
intro 2276
intro 2277
intro 2278
gen 2279
gen 2280
gen 2281
mp 882 1321 2282
intro 2283
mp 885 1320 2284
intro 2285
mp 888 1259 2286
intro 2287
mp 1257 1258 2288
intro 2289
intro 2290
mp 917 658 658
intro 2292
intro 2293
mp 919 658 2294
intro 2295
dne 2296
mp 917 2291 2297
intro 2298
intro 1321
intro 2300
mp 919 658 2301
intro 2302
dne 2303
mp 808 2299 2304
intro 2305
mp 920 2306 658
mp 1214 658 2307
intro 2308
gen 2309
mp 922 658 2310
intro 2311
dne 2312
mp 1097 658 2313
intro 2314
gen 2315
mp 925 985 2316
intro 2317
dne 2318
intro 2319
mp 646 658 658
intro 2321
intro 2322
mp 648 658 2323
intro 2324
dne 2325
mp 646 2320 2326
intro 2327
mp 513 658 658
intro 2329
intro 2330
mp 648 658 2331
intro 2332
dne 2333
mp 513 2328 2334
intro 2335
mp 649 658 658
intro 2337
intro 2338
mp 651 658 2339
intro 2340
dne 2341
mp 649 2336 2342
intro 2343
mp 497 658 658
intro 2345
intro 2346
mp 651 658 2347
intro 2348
dne 2349
mp 497 2344 2350
intro 2351
mp 652 2352 658
mp 894 658 2353
intro 2354
gen 2355
mp 654 658 2356
intro 2357
dne 2358
mp 778 658 2359
intro 2360
gen 2361
mp 657 658 2362
intro 2363
dne 2364
intro 2365
intro 2366
gen 2367
gen 2368
gen 2369
gen 2370
gen 2371
gen 2372
gen 2373
gen 2374
gen 2375
gen 2376
intro 2377
intro 2378
imp 2039 76
all 2380
imp 432 76
all 2382
imp 2383 76
= 1098 247
imp 2385 76
all 2386
imp 2387 76
imp 2388 76
imp 245 2389
imp 2390 76
imp 2391 76
all 2392
imp 2393 76
all 2394
spec 319 218 658
spec 2395 329 2396
spec 2384 5 2397
* 202 230
s 2399
= 7 2400
imp 2401 76
all 2402
imp 2403 76
* 1 2400
+ 2405 5
= 423 2406
imp 2407 76
all 2408
imp 2409 76
imp 2410 76
imp 2404 2411
imp 2412 76
* 200 329
s 2414
= 156 2415
imp 2416 76
all 2417
imp 2418 76
* 1 2415
+ 2420 17
= 218 2421
imp 2422 76
all 2423
imp 2424 76
imp 2425 76
imp 2419 2426
imp 2427 76
= 7 2415
imp 2429 76
all 2430
imp 2431 76
+ 2420 5
= 218 2433
imp 2434 76
all 2435
imp 2436 76
imp 2437 76
imp 2432 2438
imp 2439 76
* 202 218
s 2441
= 156 2442
imp 2443 76
all 2444
imp 2445 76
* 1 2442
+ 2447 17
= 223 2448
imp 2449 76
all 2450
imp 2451 76
imp 2452 76
imp 2446 2453
imp 2454 76
= 7 2442
imp 2456 76
all 2457
imp 2458 76
+ 2447 5
= 223 2460
imp 2461 76
all 2462
imp 2463 76
imp 2464 76
imp 2459 2465
imp 2466 76
imp 2467 91
imp 2455 2468
* 330 223
s 2470
= 156 2471
imp 2472 76
all 2473
imp 2474 76
* 1 2471
+ 2476 17
= 230 2477
imp 2478 76
all 2479
imp 2480 76
imp 2481 76
imp 2475 2482
imp 2483 76
= 7 2471
imp 2485 76
all 2486
imp 2487 76
+ 2476 5
= 230 2489
imp 2490 76
all 2491
imp 2492 76
imp 2493 76
imp 2488 2494
imp 2495 76
imp 2496 91
imp 2484 2497
all 2498
* 200 230
s 2500
= 156 2501
imp 2502 76
all 2503
imp 2504 76
* 1 2501
+ 2506 17
= 423 2507
imp 2508 76
all 2509
imp 2510 76
imp 2511 76
imp 2505 2512
imp 2513 76
= 7 2501
imp 2515 76
all 2516
imp 2517 76
+ 2506 5
= 423 2519
imp 2520 76
all 2521
imp 2522 76
imp 2523 76
imp 2518 2524
imp 2525 76
imp 2526 91
imp 2514 2527
all 2528
all 2529
= 1098 386
imp 2531 76
all 2532
imp 2533 76
imp 2534 76
imp 384 2535
imp 2536 76
= 1098 398
imp 2538 76
all 2539
imp 2540 76
imp 2541 76
imp 397 2542
imp 2543 76
imp 2544 91
imp 2537 2545
all 2546
all 2547
all 2548
spec 411 329 658
spec 2549 114 2550
spec 2530 17 2551
spec 2499 1 2552
spec 2469 5 2553
= 201 114
imp 2555 76
all 2556
imp 2557 76
= 328 329
imp 2559 76
all 2560
imp 2561 76
imp 2413 2467
imp 2562 2563
imp 222 1595
all 2565
spec 2566 17 658
spec 2564 1 2567
mp 2558 2568 658
mp 2039 2569 658
mp 2440 2554 2570
mp 2428 2571 658
subst 2413 1 5 2572 658
mp 2027 658 2573
intro 2574
gen 2575
mp 2381 2398 2576
intro 2577
dne 2578
intro 2579
intro 2580
intro 2581
gen 2582
gen 2583
gen 2584
gen 2585
gen 2586
gen 2587
gen 2588
mp 480 2379 2589
intro 2590
* 380 1
+ 2592 5
= 2593 329
imp 2594 76
all 2595
imp 2596 76
imp 2597 76
imp 397 2598
imp 2599 76
+ 2592 17
= 2601 329
imp 2602 76
all 2603
imp 2604 76
imp 2605 76
imp 384 2606
imp 2607 76
= 201 1604
imp 2609 76
all 2610
imp 2611 76
* 1604 1
+ 2613 99
= 2614 218
imp 2615 76
all 2616
imp 2617 76
imp 2618 76
imp 2612 2619
imp 2620 76
+ 2613 5
= 2622 218
imp 2623 76
all 2624
imp 2625 76
imp 2626 76
imp 1608 2627
imp 2628 76
= 17 1
imp 2629 2630
imp 2621 2631
* 330 218
s 2633
= 156 2634
imp 2635 76
all 2636
imp 2637 76
* 2634 1
+ 2639 17
= 2640 223
imp 2641 76
all 2642
imp 2643 76
imp 2644 76
imp 2638 2645
imp 2646 76
= 7 2634
imp 2648 76
all 2649
imp 2650 76
+ 2639 5
= 2652 223
imp 2653 76
all 2654
imp 2655 76
imp 2656 76
imp 2651 2657
imp 2658 76
imp 2659 91
imp 2647 2660
all 2661
= 353 230
imp 2663 76
all 2664
imp 2665 76
imp 2666 76
imp 352 2667
imp 2668 76
= 288 230
imp 2670 76
all 2671
imp 2672 76
imp 2673 76
imp 286 2674
imp 2675 76
imp 2676 91
imp 2669 2677
all 2678
all 2679
spec 372 114 658
spec 2680 240 2681
spec 2662 5 2682
spec 2632 1 2683
imp 1617 2629
* 434 1
+ 2686 5
= 2687 223
imp 2688 76
all 2689
imp 2690 76
imp 2691 76
imp 438 2692
imp 2693 76
imp 447 2694
all 2695
= 230 247
imp 2697 76
all 2698
imp 2699 76
imp 2700 76
imp 245 2701
imp 2702 76
= 302 230
imp 2704 76
all 2705
imp 2706 76
imp 2707 76
imp 245 2708
imp 2709 76
imp 2703 2710
all 2711
all 2712
spec 377 114 658
spec 2713 99 2714
spec 2696 17 2715
spec 2685 5 2716
mp 393 2717 658
mp 2608 2684 2718
spec 2685 1 2716
mp 405 2720 658
mp 2600 2719 2721
intro 2722
intro 2723
gen 2724
gen 2725
gen 2726
gen 2727
gen 2728
mp 412 2591 2729
intro 2730
mp 245 658 658
intro 2732
intro 2733
mp 253 658 2734
intro 2735
dne 2736
mp 245 658 2737
mp 251 658 658
intro 2739
intro 2740
mp 253 658 2741
intro 2742
dne 2743
spec 2603 1 658
* 380 5
+ 2746 17
= 2747 1
= 1 329
refl 114
law 2750
subst 2749 114 247 658 2751
= 2747 42
= 2592 385
spec 59 241 658
spec 2754 1 2755
refl 302
law 2757
subst 2753 301 246 2756 2758
subst 2748 247 114 2752 2759
mp 303 2745 2760
intro 2761
mp 2605 658 2762
intro 2763
gen 2764
mp 250 2744 2765
intro 2766
dne 2767
mp 306 2738 2768
intro 2769
intro 2770
gen 2771
gen 2772
gen 2773
gen 2774
mp 378 2731 2775
intro 2776
imp 339 76
all 2778
= 99 17
+ 203 17
= 335 2781
+ 1 114
+ 1 99
= 2783 2784
= 114 99
imp 2785 2786
+ 1 329
= 2788 13
= 329 5
imp 2789 2790
all 2791
spec 46 99 658
spec 2792 17 2793
spec 2787 203 2794
* 330 17
+ 2796 114
= 2797 1
= 218 1
* 330 1
+ 2800 99
+ 2796 99
= 2801 2802
= 1 5
= 1 17
= 8 99
imp 2806 76
all 2807
imp 2808 76
imp 2809 2630
imp 108 2810
spec 198 5 658
spec 2811 1 2812
= 201 330
imp 2814 76
all 2815
imp 2816 76
= 328 481
imp 2818 76
all 2819
imp 2820 76
* 330 5
+ 2822 99
= 2823 218
+ 2800 114
= 2825 218
imp 2826 183
imp 2824 2827
imp 2821 2828
= 498 659
imp 2830 76
all 2831
imp 2832 76
* 481 5
+ 2834 114
= 2835 223
* 481 1
+ 2837 329
= 2838 223
imp 2839 183
imp 2836 2840
imp 2833 2841
all 2842
= 482 779
imp 2844 76
all 2845
imp 2846 76
* 659 5
+ 2848 329
= 2849 230
* 659 1
+ 2851 17
= 2852 230
imp 2853 183
imp 2850 2854
imp 2847 2855
all 2856
all 2857
* 779 5
+ 2859 99
= 2860 423
* 779 1
+ 2862 17
= 2863 423
imp 2864 183
imp 2861 2865
imp 1602 2866
all 2867
all 2868
all 2869
= 335 1098
= 338 1098
imp 2872 183
imp 2871 2873
imp 334 2874
all 2875
all 2876
all 2877
all 2878
spec 347 329 658
spec 2879 114 2880
spec 2870 17 2881
spec 2858 99 2882
spec 2843 1 2883
spec 2829 5 2884
mp 2817 2885 658
mp 339 2886 658
mp 336 2887 658
mp 95 2813 2888
= 498 481
imp 2890 76
all 2891
imp 2892 76
= 2797 218
= 2801 218
imp 2895 2809
imp 2894 2896
imp 2893 2897
= 482 659
imp 2899 76
all 2900
imp 2901 76
+ 2834 329
= 2903 223
+ 2837 114
= 2905 223
imp 2906 183
imp 2904 2907
imp 2902 2908
all 2909
= 660 779
imp 2911 76
all 2912
imp 2913 76
+ 2848 218
= 2915 230
imp 2916 2854
imp 2914 2917
all 2918
all 2919
spec 2870 99 2881
spec 2920 17 2921
spec 2910 5 2922
spec 2898 1 2923
mp 334 2924 658
mp 336 2925 658
mp 339 2926 658
mp 183 2889 2927
refl 5
law 2929
subst 2805 5 1 2928 2930
refl 1
law 2932
subst 2804 1 5 2931 2933
refl 2781
law 2935
subst 2803 5 1 2934 2936
= 1 2823
refl 338
law 2939
subst 2938 338 329 658 2940
subst 2799 338 2781 2937 2941
subst 2798 329 2781 2942 658
mp 2782 2795 2943
mp 2780 658 2944
intro 2945
gen 2946
mp 2779 658 2947
intro 2948
dne 2949
mp 37 658 2950
intro 2951
gen 2952
mp 356 658 2953
intro 2954
dne 2955
intro 2956
mp 364 658 658
intro 2958
intro 2959
mp 366 658 2960
intro 2961
dne 2962
mp 364 2957 2963
intro 2964
mp 286 658 658
intro 2966
intro 2967
mp 366 658 2968
intro 2969
dne 2970
mp 286 2965 2971
intro 2972
mp 367 2973 658
intro 2974
mp 357 658 658
intro 2976
intro 2977
mp 359 658 2978
intro 2979
dne 2980
mp 357 2975 2981
intro 2982
mp 352 658 658
intro 2984
intro 2985
mp 359 658 2986
intro 2987
dne 2988
mp 352 2983 2989
intro 2990
mp 360 2991 658
intro 2992
intro 2993
gen 2994
gen 2995
gen 2996
gen 2997
mp 373 2777 2998
intro 2999
s 2797
+ 3001 1
= 3002 2797
imp 3003 76
all 3004
imp 3005 76
spec 168 335 658
+ 2823 1
= 3008 2797
imp 3009 76
all 3010
imp 3011 76
= 3002 2823
imp 3013 76
all 3014
imp 3015 76
* 481 99
+ 3017 329
s 3018
+ 3019 1
* 481 17
+ 3021 114
= 3020 3022
imp 3023 76
all 3024
imp 3025 76
+ 3022 1
= 3027 5
imp 3028 76
all 3029
imp 3030 76
= 3020 5
imp 3032 76
all 3033
imp 3034 76
imp 3031 3035
imp 3026 3036
* 659 114
+ 3038 218
s 3039
+ 3040 1
= 3041 17
imp 3042 76
all 3043
imp 3044 76
= 3041 5
imp 3046 76
all 3047
imp 3048 76
imp 95 3049
imp 3045 3050
all 3051
s 335
spec 112 3053 658
spec 3052 338 3054
spec 3037 335 3055
+ 2796 330
+ 3057 1
= 3058 2823
imp 3059 76
all 3060
imp 3061 76
= 3002 3057
imp 3063 76
all 3064
imp 3065 76
+ 3017 481
= 3020 3067
imp 3068 76
all 3069
imp 3070 76
+ 3067 1
= 3072 5
imp 3073 76
all 3074
imp 3075 76
imp 3076 3035
imp 3071 3077
+ 203 202
spec 3052 3079 3054
spec 3078 338 3080
+ 2796 202
+ 3082 1
= 3083 3057
imp 3084 76
all 3085
imp 3086 76
= 3002 3082
imp 3088 76
all 3089
imp 3090 76
+ 3017 330
= 3020 3092
imp 3093 76
all 3094
imp 3095 76
+ 3092 1
= 3097 5
imp 3098 76
all 3099
imp 3100 76
imp 3101 3035
imp 3096 3102
+ 203 200
spec 3052 3104 3054
spec 3103 3079 3105
= 3053 3104
= 3001 1
imp 3108 3035
spec 97 3053 658
spec 3109 3104 3110
= 1 3082
addS 203 99
law 3113
refl 3104
law 3115
subst 3112 3104 3053 3114 3116
mp 3107 3111 3117
mp 3091 3106 3118
+ 2796 1
= 3120 2796
imp 3121 76
all 3122
imp 3123 76
+ 3017 1
= 3125 3017
imp 3126 76
all 3127
imp 3128 76
+ 3017 5
= 3097 3130
imp 3131 76
all 3132
imp 3133 76
imp 1811 3134
imp 3129 3135
+ 3038 1
= 3137 3038
imp 3138 76
all 3139
imp 3140 76
+ 3038 17
+ 3142 1
+ 3038 5
= 3143 3144
imp 3145 76
all 3146
imp 3147 76
imp 95 3148
imp 3141 3149
all 3150
* 779 329
+ 3152 1
= 3153 99
imp 3154 76
all 3155
imp 3156 76
+ 3152 17
+ 3158 1
= 3159 122
imp 3160 76
all 3161
imp 3162 76
imp 95 3163
imp 3157 3164
all 3165
all 3166
spec 131 203 658
spec 3167 203 3168
spec 3151 200 3169
spec 3136 202 3170
spec 79 203 658
mp 3124 3171 3172
mp 334 3173 658
mp 3087 3119 3174
mp 3066 3081 3175
+ 2822 1
= 3177 2823
imp 3178 76
all 3179
imp 3180 76
= 3058 2822
imp 3182 76
all 3183
imp 3184 76
= 3072 3021
imp 3186 76
all 3187
imp 3188 76
+ 3021 1
= 3190 5
imp 3191 76
all 3192
imp 3193 76
imp 3194 3076
imp 3189 3195
+ 3038 659
+ 3197 1
= 3198 17
imp 3199 76
all 3200
imp 3201 76
= 3198 5
imp 3203 76
all 3204
imp 3205 76
imp 95 3206
imp 3202 3207
all 3208
spec 112 3079 658
spec 3209 337 3210
spec 3196 338 3211
* 330 155
+ 3213 1
= 3214 2822
imp 3215 76
all 3216
imp 3217 76
= 3058 3213
imp 3219 76
all 3220
imp 3221 76
* 481 200
= 3072 3223
imp 3224 76
all 3225
imp 3226 76
+ 3223 1
= 3228 5
imp 3229 76
all 3230
imp 3231 76
imp 3232 3076
imp 3227 3233
* 202 6
spec 3209 3235 3210
spec 3234 337 3236
= 3079 3235
= 3057 1
imp 3239 3076
spec 97 3079 658
spec 3240 3235 3241
= 1 3213
mulS 202 5
law 3244
refl 3235
law 3246
subst 3243 3235 3079 3245 3247
mp 3238 3242 3248
mp 3222 3237 3249
= 498 330
imp 3251 76
all 3252
imp 3253 76
= 482 481
imp 3255 76
all 3256
imp 3257 76
= 201 5
imp 3259 76
all 3260
imp 3261 76
= 3228 2834
imp 3263 76
all 3264
imp 3265 76
imp 3262 3266
imp 3258 3267
= 660 659
imp 3269 76
all 3270
imp 3271 76
* 659 17
+ 3273 1
= 3274 2848
imp 3275 76
all 3276
imp 3277 76
imp 95 3278
imp 3272 3279
all 3280
= 780 99
imp 3282 76
all 3283
imp 3284 76
* 779 17
+ 3286 1
= 3287 135
imp 3288 76
all 3289
imp 3290 76
imp 95 3291
imp 3285 3292
all 3293
all 3294
spec 144 202 658
spec 3295 202 3296
spec 3281 6 3297
spec 3268 1 3298
spec 79 202 658
mp 3254 3299 3300
mp 191 3301 658
mp 3218 3250 3302
mp 3185 3212 3303
= 338 338
spec 3179 17 658
mp 3305 3306 2940
intro 3307
mp 3181 3304 3308
mp 3062 3176 3309
mp 3016 3056 3310
= 338 335
= 2823 1
imp 3313 3031
spec 97 338 658
spec 3314 335 3315
= 1 2797
refl 335
law 3318
subst 3317 335 329 658 3319
subst 3313 329 335 3320 658
mp 3312 3316 3321
mp 3012 3311 3322
mp 3006 3007 3323
intro 3324
imp 183 76
spec 326 1 658
spec 325 5 3327
mp 3326 3328 658
mp 191 3325 3329
intro 3330
dne 3331
intro 3332
intro 3333
intro 3334
gen 3335
gen 3336
gen 3337
gen 3338
gen 3339
gen 3340
mp 348 3000 3341
intro 3342
imp 2804 76
spec 194 1 658
spec 193 5 3345
imp 108 76
imp 3347 2809
spec 185 5 658
spec 3348 1 3349
mp 179 3350 658
mp 183 3346 3351
imp 2630 108
spec 97 5 658
spec 3353 1 3354
subst 2804 1 5 658 2933
mp 91 3355 3356
mp 95 658 3357
intro 3358
mp 3344 3352 3359
intro 3360
gen 3361
gen 3362
mp 327 3343 3363
intro 3364
imp 309 76
all 3366
= 2593 17
imp 3368 76
all 3369
imp 3370 76
imp 3371 76
imp 397 3372
imp 3373 76
imp 3374 76
all 3375
imp 3376 76
* 172 5
spec 299 3378 658
spec 3377 17 3379
imp 405 76
all 3381
imp 3382 76
spec 3381 1 658
imp 2600 405
* 900 1
+ 3386 5
= 3387 218
imp 3388 76
all 3389
imp 3390 76
imp 3391 76
imp 904 3392
imp 3393 76
imp 3394 913
all 3395
= 302 223
imp 3397 76
all 3398
imp 3399 76
imp 3400 76
imp 245 3401
imp 3402 76
= 223 247
imp 3404 76
all 3405
imp 3406 76
imp 3407 76
imp 245 3408
imp 3409 76
imp 3403 3410
all 3411
all 3412
spec 313 99 658
spec 3413 17 3414
spec 3396 5 3415
spec 3385 1 3416
mp 309 3417 658
mp 254 3384 3418
intro 3419
mp 3383 658 3420
intro 3421
gen 3422
mp 3367 3380 3423
intro 3424
dne 3425
gen 3426
gen 3427
gen 3428
mp 320 3365 3429
intro 3430
mp 308 658 2734
intro 3432
dne 3433
mp 245 658 3434
mp 306 658 658
intro 3436
intro 3437
mp 308 658 3438
intro 3439
dne 3440
spec 388 1 658
= 329 1
= 1 2747
subst 3444 302 114 658 2758
subst 3443 302 247 2759 3445
mp 248 3442 3446
intro 3447
mp 390 658 3448
intro 3449
gen 3450
mp 305 3441 3451
intro 3452
dne 3453
mp 251 3435 3454
intro 3455
intro 3456
gen 3457
gen 3458
gen 3459
gen 3460
mp 314 3431 3461
intro 3462
= 288 155
imp 3464 76
all 3465
imp 3466 76
imp 3467 76
imp 286 3468
imp 3469 76
imp 3470 76
all 3471
imp 3472 76
imp 298 3473
all 3474
= 7 155
imp 3476 76
all 3477
imp 3478 76
* 155 1
+ 3480 5
= 3481 0
imp 3482 76
all 3483
imp 3484 76
imp 3485 76
imp 3479 3486
imp 3487 76
imp 3488 76
all 3489
imp 3490 76
ind 298
+ 51 0
= 3493 0
imp 3494 76
all 3495
imp 3496 76
imp 3497 76
imp 278 3498
imp 3499 76
spec 3489 0 658
spec 278 1 658
mp 278 658 3502
* 172 0
+ 3504 0
= 3505 0
spec 3495 0 658
* 6 0
+ 3508 0
= 3509 1
mul0 172
law 3511
add0 3504
law 3513
subst 3510 3504 0 3512 3514
mp 3506 3507 3515
intro 3516
mp 3497 3503 3517
intro 3518
mp 3500 3501 3519
intro 3520
mp 3491 3492 3521
= 7 202
imp 3523 76
all 3524
imp 3525 76
+ 337 5
= 3527 200
imp 3528 76
all 3529
imp 3530 76
imp 3531 76
imp 3526 3532
imp 3533 76
imp 3534 76
all 3535
imp 3536 76
mp 292 658 658
intro 3538
intro 3539
mp 294 658 3540
intro 3541
dne 3542
= 7 330
imp 3544 76
all 3545
imp 3546 76
+ 2800 5
= 3548 202
imp 3549 76
all 3550
imp 3551 76
imp 3552 76
imp 3547 3553
imp 3554 76
imp 3555 76
all 3556
imp 3557 76
= 6 200
imp 3559 76
s 155
+ 3561 1
= 3562 202
imp 3563 76
all 3564
imp 3565 76
+ 337 155
= 3567 200
imp 3568 76
all 3569
imp 3570 76
imp 3571 76
imp 3566 3572
imp 3573 76
spec 3556 6 658
= 156 202
imp 3576 76
all 3577
imp 3578 76
= 155 1
imp 3580 76
= 1824 5
imp 3582 76
all 3583
imp 3584 76
imp 3581 3585
imp 3262 3586
spec 194 6 658
spec 3587 200 3588
mp 3579 3589 658
mp 3560 3590 658
mp 3566 658 3591
+ 287 6
= 3593 155
spec 3569 1 658
+ 203 155
= 3596 1
s 288
s 2781
= 3599 172
refl 3598
law 3601
subst 3600 288 17 658 3602
addS 287 5
law 3604
subst 3597 3598 155 3603 3605
mp 3594 3595 3606
intro 3607
mp 3571 3592 3608
intro 3609
mp 3574 3575 3610
intro 3611
mp 3558 658 3612
intro 3613
= 274 202
imp 3615 76
all 3616
imp 3617 76
+ 337 0
= 3619 200
imp 3620 76
all 3621
imp 3622 76
imp 3623 76
imp 3618 3624
imp 3625 76
spec 3556 0 658
spec 278 99 658
mp 3618 658 3628
* 200 172
+ 3630 0
= 3631 155
spec 3621 172 658
+ 3235 0
= 3634 1
+ 287 200
= 3079 1
+ 57 1
+ 57 155
= 3638 3639
= 1 202
= 1 155
refl 6
law 3643
subst 3642 6 200 658 3644
refl 200
law 3646
subst 3641 200 6 3645 3647
+ 51 6
refl 3649
law 3650
subst 3640 6 200 3648 3651
subst 3637 3593 155 3606 3652
mulS 200 1
law 3654
add0 3630
law 3656
subst 3635 3630 3636 3655 3657
subst 3635 3636 155 3653 3658
mp 3632 3633 3659
intro 3660
mp 3623 3629 3661
intro 3662
mp 3626 3627 3663
intro 3664
mp 3558 658 3665
intro 3666
mp 3560 3614 3667
intro 3668
dne 3669
mp 3558 658 3670
intro 3671
gen 3672
mp 291 3543 3673
intro 3674
dne 3675
intro 3676
mp 294 658 2968
intro 3678
dne 3679
mp 286 3677 3680
mp 3537 658 3681
intro 3682
gen 3683
mp 297 658 3684
intro 3685
dne 3686
intro 3687
gen 3688
mp 3475 3522 3689
gen 3690
mp 300 3463 3691
intro 3692
+ 17 273
+ 3694 1
+ 5 273
= 3695 3696
imp 3697 76
all 3698
imp 3699 76
+ 114 5
+ 3701 1
= 3702 18
imp 3703 76
all 3704
imp 3705 76
= 115 17
imp 3707 76
all 3708
imp 3709 76
imp 3706 3710
all 3711
spec 153 5 658
spec 3712 1 3713
spec 151 273 3714
= 156 3696
imp 3716 76
all 3717
imp 3718 76
= 3695 155
imp 3720 76
all 3721
imp 3722 76
+ 99 273
+ 3724 1
= 3725 200
imp 3726 76
all 3727
imp 3728 76
= 3725 5
imp 3730 76
all 3731
imp 3732 76
imp 3262 3733
imp 3729 3734
+ 1 273
+ 114 273
+ 3737 1
= 3738 17
imp 3739 76
all 3740
imp 3741 76
= 3738 5
imp 3743 76
all 3744
imp 3745 76
imp 95 3746
imp 3742 3747
all 3748
spec 112 3696 658
spec 3749 6 3750
spec 3735 3736 3751
= 3696 6
= 3694 1
imp 3754 3733
spec 97 3696 658
spec 3755 6 3756
+ 273 5
= 25 42
spec 15 5 658
spec 3759 273 3760
= 1 3694
+ 5 0
s 3763
+ 17 0
s 3765
= 3766 172
add0 5
law 3768
refl 3764
law 3770
subst 3767 3763 5 3769 3771
addS 5 0
law 3773
subst 3754 3764 6 3772 3774
refl 3696
law 3776
subst 3762 3696 6 3775 3777
subst 3580 3696 3758 3761 3778
subst 3642 6 3758 3779 3644
subst 3754 3758 6 3780 3761
mp 3753 3757 3781
mp 3723 3752 3782
= 7 3696
imp 3784 76
all 3785
imp 3786 76
= 201 155
imp 3788 76
all 3789
imp 3790 76
imp 191 3262
imp 3791 3792
= 328 17
imp 3794 76
all 3795
imp 3796 76
imp 95 1801
imp 3797 3798
all 3799
spec 112 6 658
spec 3800 172 3801
spec 3793 3736 3802
mp 160 3803 658
= 172 3736
= 6 1
imp 3806 191
spec 97 172 658
spec 3807 3736 3808
= 1 3696
spec 15 1 658
spec 14 273 3811
refl 3736
law 3813
subst 3810 3736 274 3812 3814
= 3696 1
+ 1 0
s 3817
= 3764 172
add0 1
law 3820
refl 3818
law 3822
subst 3819 3817 1 3821 3823
addS 1 0
law 3825
subst 3816 3818 172 3824 3826
subst 3810 3736 172 3827 3814
subst 3806 3736 274 3812 3828
subst 3806 274 3736 3815 3829
mp 3805 3809 3830
mp 3787 3804 3831
mp 3719 3783 3832
mp 3700 3715 3833
intro 3834
gen 3835
gen 3836
mp 282 3693 3837
intro 3838
imp 84 278
spec 162 0 658
spec 3840 1 3841
spec 84 1 658
mp 84 3842 3843
gen 3844
mp 279 3839 3845
intro 3846
intro 658
mp 272 3847 3848
intro 3849
= 156 17
imp 3851 76
all 3852
imp 3853 76
spec 168 5 658
= 201 17
imp 3856 76
all 3857
imp 3858 76
imp 95 3262
imp 3859 3860
spec 3800 1 3801
spec 3861 5 3862
imp 2630 76
imp 3864 3262
imp 108 3865
spec 194 5 658
spec 3866 1 3867
mp 95 3868 658
mp 187 3869 658
mp 191 3863 3870
mp 183 3871 658
mp 3854 3855 3872
intro 3873
dne 3874
intro 3875
intro 3876
gen 3877
gen 3878
mp 199 3850 3879
intro 3880
spec 177 1 658
mp 171 3882 658
= 328 99
imp 3884 76
all 3885
imp 3886 76
spec 3885 1 658
+ 202 5
= 3889 1
= 1 99
= 1 120
refl 122
law 3893
subst 3892 122 17 658 3894
refl 17
law 3896
subst 3891 17 122 3895 3897
= 3889 115
subst 2805 5 172 658 2930
+ 273 2784
+ 99 172
+ 114 6
= 1 3903
= 3903 1
+ 99 274
+ 114 3758
= 3907 1
+ 273 100
+ 273 3701
= 3910 274
= 115 2783
spec 15 99 658
spec 3912 1 3913
refl 3909
law 3915
subst 3911 100 2784 3914 3916
+ 114 274
+ 273 115
= 3918 3919
+ 329 8
+ 329 1
+ 5 3922
= 3921 3923
all 3924
spec 34 99 658
spec 3925 273 3926
spec 3920 1 3927
subst 3908 3909 3901 3917 3928
= 3903 115
refl 3902
law 3931
subst 3930 172 274 3829 3932
subst 3905 3906 3901 3929 3933
subst 3904 3902 3901 3934 3932
+ 273 99
+ 3936 1
+ 273 114
+ 3938 5
= 3939 1
+ 3938 1
= 3941 3919
+ 3758 1
+ 273 8
= 3943 3944
all 3945
spec 23 273 658
spec 3946 99 3947
spec 3942 1 3948
subst 3940 3909 3901 3917 3949
= 3889 13
= 202 1
spec 3912 273 3913
= 1 3737
= 3737 1
+ 99 0
s 3956
+ 114 0
s 3958
= 3959 172
add0 99
law 3961
refl 3957
law 3963
subst 3960 3956 99 3962 3964
addS 99 0
law 3966
subst 3955 3957 200 3965 3967
refl 3724
law 3969
subst 3954 3724 200 3968 3970
subst 3952 3724 3936 3953 3971
refl 201
law 3973
subst 3951 200 3936 3972 3974
subst 3890 3937 3901 3950 3975
subst 3890 3901 3902 3935 3976
subst 3899 172 5 3900 3977
subst 3890 122 17 3898 3978
mp 3856 3888 3979
intro 3980
mp 3887 658 3981
intro 3982
gen 3983
mp 175 3883 3984
intro 3985
dne 3986
mp 3859 658 3987
intro 3988
= 99 100
subst 2804 1 0 658 2933
= 1 3956
add0 17
law 3993
refl 3765
law 3995
subst 3992 3765 17 3994 3996
subst 3990 0 1 3991 3997
subst 1875 25 5 658 3998
mp 37 658 3999
intro 4000
dne 4001
mp 3859 658 4002
intro 4003
mp 171 3989 4004
intro 4005
dne 4006
mp 3859 658 4007
intro 4008
gen 4009
mp 94 658 4010
intro 4011
dne 4012
intro 4013
intro 4014
gen 4015
gen 4016
mp 195 3881 4017
intro 4018
imp 191 76
= 8 155
imp 4021 76
all 4022
imp 4023 76
imp 4020 4024
all 4025
imp 185 4026
all 4027
imp 84 76
= 8 0
imp 4030 76
all 4031
imp 4032 76
imp 4029 4033
all 4034
ind 185
mp 84 658 3843
intro 4037
dne 4038
intro 4039
gen 4040
mp 4035 4036 4041
= 25 200
imp 4043 76
all 4044
imp 4045 76
= 8 202
imp 4047 76
all 4048
imp 4049 76
spec 162 1 658
spec 161 17 4051
imp 1874 76
= 8 114
imp 4054 76
all 4055
imp 4056 76
imp 4053 4057
spec 4058 1 658
imp 1874 1884
spec 162 17 658
spec 4060 1 4061
mp 108 4062 658
subst 1801 172 5 3900 4063
mp 3859 658 4064
intro 4065
mp 3347 4059 4066
mp 2809 4052 4067
subst 4050 172 5 3900 4068
mp 4046 658 4069
intro 4070
gen 4071
mp 175 3883 4072
intro 4073
dne 4074
mp 4024 658 4075
intro 4076
= 8 200
imp 4078 76
all 4079
imp 4080 76
spec 84 6 658
subst 4081 0 1 3991 4082
mp 4024 658 4083
intro 4084
mp 171 4077 4085
intro 4086
dne 4087
intro 4088
gen 4089
intro 4090
gen 4091
mp 4028 4042 4092
mp 186 4019 4093
intro 4094
= 172 0
imp 4096 76
= 6 172
imp 4098 76
all 4099
imp 4100 76
imp 4097 4101
imp 177 4102
all 4103
= 0 0
imp 4105 76
= 0 172
imp 4107 76
all 4108
imp 4109 76
imp 4106 4110
ind 177
refl 0
law 4113
mp 4105 658 4114
intro 4115
dne 4116
intro 4117
mp 4111 4112 4118
= 172 172
spec 4099 1 658
refl 172
law 4122
mp 4120 4121 4123
intro 4124
intro 4125
intro 4126
gen 4127
mp 4104 4119 4128
mp 178 4095 4129
intro 4130
nz 1
law 4132
+ 5 172
= 4134 3763
+ 1 6
= 4136 3817
= 6 0
imp 4137 4138
+ 1 155
= 4140 13
= 155 5
imp 4141 4142
all 4143
spec 46 172 658
spec 4144 0 4145
spec 4139 5 4146
+ 17 6
= 4148 1
+ 155 5
= 4150 1
= 1 3765
refl 3763
law 4153
subst 4152 3763 5 3769 4154
subst 4151 5 3763 4155 658
+ 273 13
= 1 4150
+ 273 17
+ 4159 5
= 4160 1
+ 273 18
= 4162 274
spec 3759 1 3760
refl 3944
law 4165
subst 4163 8 13 4164 4166
+ 4159 1
+ 273 25
= 4168 4169
spec 3946 5 3947
spec 4170 1 4171
subst 4161 3944 4157 4167 4172
= 4150 13
refl 7
law 4175
subst 4174 6 3758 3779 4176
subst 4151 3943 4157 4173 4177
subst 4158 7 4157 4178 4176
+ 5 274
+ 17 3758
= 4181 1
+ 17 274
= 4183 4169
+ 99 8
+ 5 100
= 4185 4186
all 4187
spec 34 5 658
spec 4188 273 4189
spec 4184 1 4190
subst 4182 3944 4157 4167 4191
= 4148 25
refl 4134
law 4194
subst 4193 172 274 3829 4195
subst 4149 4180 4157 4192 4196
subst 4149 4157 7 4179 4197
subst 4149 7 3763 4156 4198
mp 4135 4147 4199
mp 4096 4133 4200
mp 76 658 4201
intro 4202
gen 4203
mp 166 658 4204
intro 4205
dne 4206
intro 4207
gen 4208
mp 169 4131 4209
intro 4210
spec 3789 1 658
+ 200 5
= 4213 172
= 1 122
refl 25
law 4216
subst 4215 25 5 658 4217
subst 2805 5 25 4218 2930
= 4213 1
+ 273 42
s 25
s 122
= 1 4223
= 4223 1
+ 42 273
+ 5 99
+ 4227 273
= 4228 1
+ 1 4159
= 4180 3944
spec 34 1 658
spec 33 273 4232
spec 4231 17 4233
+ 1 3694
+ 5 3724
= 4236 8
= 100 2784
spec 15 17 658
spec 4238 273 4239
refl 4235
law 4241
subst 4237 3694 4159 4240 4242
+ 4227 1
= 4244 4186
spec 23 1 658
spec 22 17 4246
spec 4245 273 4247
subst 4229 4235 4230 4243 4248
subst 4229 4230 4221 4234 4249
s 42
= 1 4228
+ 42 0
s 4253
+ 4227 0
s 4255
= 4256 172
add0 42
law 4258
refl 4254
law 4260
subst 4257 4253 42 4259 4261
addS 42 0
law 4263
subst 4229 4254 4251 4262 4264
refl 4226
law 4266
subst 4252 4226 4251 4265 4267
= 4223 172
spec 4238 1 4239
refl 4222
law 4271
subst 4269 25 42 4270 4272
subst 4225 4251 4226 4268 4273
subst 4225 4226 4221 4250 4274
subst 4224 4222 4221 4275 4272
+ 3936 5
= 4277 1
+ 273 122
= 4279 274
refl 4169
law 4281
subst 4280 25 42 4270 4282
= 3937 3909
spec 3946 17 3947
spec 4284 1 4285
subst 4278 4169 4221 4283 4286
= 4213 13
= 200 1
= 1 3724
= 3724 1
= 3957 172
refl 3766
law 4293
subst 4292 3765 17 3994 4294
addS 17 0
law 4296
subst 4291 3766 155 4295 4297
refl 3694
law 4299
subst 4290 3694 155 4298 4300
subst 4289 3694 4159 4240 4301
refl 156
law 4303
subst 4288 155 4159 4302 4304
subst 4220 4168 4221 4287 4305
subst 4220 4221 4222 4276 4306
subst 4214 25 5 4219 4307
mp 157 4212 4308
intro 4309
mp 3791 658 4310
intro 4311
gen 4312
mp 94 658 4313
intro 4314
dne 4315
intro 4316
gen 4317
gen 4318
mp 163 4211 4319
intro 4320
spec 117 1 658
+ 100 5
= 4323 18
= 3702 100
= 3701 99
imp 4325 4326
+ 329 17
+ 4328 1
= 4329 8
= 4328 5
imp 4330 4331
all 4332
spec 40 100 658
spec 4333 17 4334
spec 4327 5 4335
+ 3701 17
= 4337 1
+ 1 4227
+ 120 5
= 1 4340
= 4340 1
+ 17 114
+ 4343 5
= 4344 1
+ 5 2784
spec 4188 1 4189
spec 32 99 4347
+ 17 3701
= 4349 25
refl 4186
law 4351
subst 4350 100 2784 3914 4352
+ 4343 1
+ 17 115
= 4354 4355
= 146 4185
all 4357
spec 23 5 658
spec 4358 99 4359
spec 4356 1 4360
subst 4345 4186 4346 4353 4361
subst 4345 4346 4339 4348 4362
= 4340 13
spec 3912 5 3913
refl 146
law 4366
subst 4364 122 4227 4365 4367
subst 4342 4244 4339 4363 4368
subst 4341 146 4339 4369 4367
+ 2784 5
+ 5 114
+ 4372 17
= 4373 1
+ 1 122
+ 5 120
= 4376 8
refl 4375
law 4378
subst 4377 122 4227 4365 4379
+ 4372 1
+ 5 115
= 4381 4382
spec 22 99 4246
spec 4383 5 4384
subst 4374 4375 4339 4380 4385
= 4337 42
refl 4323
law 4388
subst 4387 100 2784 3914 4389
subst 4338 4371 4339 4386 4390
subst 4338 4339 146 4370 4391
subst 4338 146 18 658 4392
mp 4324 4336 4393
mp 101 4322 4394
intro 4395
mp 119 658 4396
intro 4397
gen 4398
mp 149 658 4399
intro 4400
dne 4401
intro 4402
gen 4403
gen 4404
gen 4405
mp 154 4321 4406
intro 4407
* 329 99
+ 4409 1
= 4410 133
imp 4411 76
all 4412
imp 4413 76
* 218 114
+ 4415 1
= 4416 4409
imp 4417 76
all 4418
imp 4419 76
* 5 99
* 114 1
+ 4421 4422
+ 4409 4423
= 4424 133
spec 4418 4423 658
* 17 114
+ 4427 57
+ 4415 4428
* 1 99
= 4429 4430
+ 329 5
+ 218 17
= 1 4433
refl 4432
law 4435
subst 4434 4432 114 658 4436
subst 2749 114 4432 4437 2751
* 4433 5
+ 4427 4439
+ 4415 4440
* 4433 1
= 4441 4442
= 1 3701
refl 100
law 4445
subst 4444 100 17 658 4446
subst 3891 17 100 4447 3897
= 4441 1
* 1 329
* 99 329
+ 4421 4451
+ 4450 4452
+ 57 4453
* 4432 100
* 4433 3701
= 1 4456
= 4456 1
+ 5 329
* 4459 2784
+ 17 218
* 4461 4372
= 4462 1
+ 57 4421
+ 4450 4451
+ 4464 4465
* 5 17
+ 4467 4427
* 5 218
* 114 218
+ 4469 4470
+ 4468 4471
= 4472 1
+ 4421 4465
+ 57 4474
+ 4427 4471
+ 4467 4476
+ 4467 1
= 4477 4478
+ 4469 1
+ 4427 4480
+ 4427 1
+ 4469 4482
= 4481 4483
+ 4451 8
+ 4451 1
+ 5 4486
= 4485 4487
all 4488
spec 34 4421 658
spec 4489 4450 4490
spec 4484 4451 4491
refl 4475
law 4493
subst 4479 4474 4453 4492 4494
+ 4468 1
+ 4467 4482
= 4496 4497
* 17 99
+ 4499 5
+ 4500 1
+ 4499 8
= 4501 4502
all 4503
spec 23 57 658
spec 4504 4421 4505
spec 4498 4465 4506
subst 4473 4475 4454 4495 4507
* 5 2784
* 329 2784
+ 4509 4510
* 17 4372
* 218 4372
+ 4512 4513
= 4514 1
+ 4464 4510
+ 4468 4513
= 4517 4496
= 4513 1
* 329 1
+ 4520 4409
* 218 5
+ 4522 4415
= 4523 1
+ 4450 4409
+ 4469 4415
= 4526 4480
* 218 1
* 1 218
= 4528 4529
spec 59 329 658
spec 4530 99 4531
refl 4525
law 4533
subst 4527 4409 4451 4532 4534
+ 1 4415
= 4523 4536
spec 4530 1 4531
refl 4521
law 4539
subst 4537 4520 4450 4538 4540
subst 4524 4525 4465 4535 4541
* 218 8
+ 4522 4528
= 4543 4544
* 223 8
* 223 5
* 223 1
+ 4547 4548
= 4546 4549
all 4550
spec 67 329 658
spec 4551 1 4552
spec 4545 99 4553
subst 4519 4521 4465 4542 4554
refl 4516
law 4556
subst 4518 4510 4465 4555 4557
+ 1 4513
= 4514 4559
= 4512 1
+ 52 4421
+ 62 4427
+ 1 4427
= 4563 4564
* 1 17
= 63 4566
spec 59 5 658
spec 4567 1 4568
refl 4562
law 4570
subst 4565 52 57 4569 4571
* 99 8
* 99 1
+ 135 4574
= 4573 4575
all 4576
spec 67 5 658
spec 4577 1 4578
spec 65 99 4579
subst 4561 4562 4464 4572 4580
refl 4511
law 4582
subst 4560 4509 4464 4581 4583
subst 4515 4516 4466 4558 4584
* 4461 1
+ 63 4528
= 4586 4587
* 122 1
+ 4574 52
= 4589 4590
all 4591
spec 73 5 658
spec 4592 329 4593
spec 4588 2784 4594
subst 4463 4511 4466 4585 4595
subst 4463 4466 4454 4508 4596
* 4459 100
* 4461 3701
= 4599 4586
refl 4598
law 4601
subst 4600 100 2784 3914 4602
* 1 3701
= 4456 4604
+ 218 1
+ 1 218
= 4606 4607
spec 15 329 658
spec 4608 5 4609
refl 4455
law 4611
subst 4605 4432 4459 4610 4612
subst 4458 4598 4460 4603 4613
subst 4458 4460 4454 4597 4614
subst 4457 4455 4454 4615 4612
+ 4450 4421
+ 57 4617
+ 4451 4618
+ 4469 4427
+ 4467 4620
+ 4470 4621
= 4622 1
+ 4451 4617
+ 57 4624
+ 4470 4620
+ 4467 4626
= 4627 4478
= 4626 1
+ 4451 4421
+ 4450 4630
+ 4470 4427
+ 4469 4632
= 4633 4480
+ 4470 1
+ 1 4470
= 4635 4636
spec 15 4451 658
spec 4637 4421 4638
refl 4631
law 4640
subst 4634 4630 4452 4639 4641
+ 4470 4480
+ 4469 4635
= 4643 4644
* 329 223
+ 4646 8
+ 4646 1
+ 5 4648
= 4647 4649
all 4650
spec 34 4451 658
spec 4651 4450 4652
spec 4645 4421 4653
subst 4629 4631 4453 4642 4654
refl 4625
law 4656
subst 4628 4624 4453 4655 4657
+ 4470 4478
+ 4467 4635
= 4659 4660
spec 4651 57 4652
spec 4661 4617 4662
subst 4623 4625 4454 4658 4663
* 4432 1
+ 4421 4665
+ 4451 4666
+ 4470 4440
= 4668 4635
= 4440 1
+ 57 4450
+ 4421 4671
+ 4467 4469
+ 4427 4673
= 4674 1
+ 4421 4450
+ 57 4676
+ 4427 4469
+ 4467 4678
= 4679 4478
= 4482 4564
spec 15 4421 658
spec 4681 4450 4682
refl 4677
law 4684
subst 4680 4676 4617 4683 4685
+ 4427 4478
= 4687 4497
spec 4489 57 4490
spec 4688 4450 4689
subst 4675 4677 4618 4686 4690
= 4440 4482
= 4439 1
* 4459 1
* 4461 5
= 4695 1
+ 52 4520
+ 62 4522
= 4698 1
+ 57 4520
+ 4467 4522
= 4701 4478
refl 4700
law 4703
subst 4702 4520 4450 4538 4704
+ 1 4522
= 4698 4706
refl 4697
law 4708
subst 4707 52 57 4569 4709
subst 4699 4700 4671 4705 4710
spec 4588 1 4594
subst 4696 4697 4671 4711 4712
= 4439 57
refl 4665
law 4715
subst 4714 4432 4459 4610 4716
subst 4693 4694 4671 4713 4717
refl 4666
law 4719
subst 4692 4665 4671 4718 4720
subst 4670 4672 4618 4691 4721
refl 4667
law 4723
subst 4669 4666 4618 4722 4724
+ 1 4440
= 4441 4726
+ 4409 4666
refl 4728
law 4729
subst 4727 4409 4451 4532 4730
subst 4449 4667 4619 4725 4731
subst 4449 4619 4454 4664 4732
subst 4449 4454 4455 4616 4733
subst 4443 100 17 4448 4734
subst 4431 4432 114 4438 4735
mp 4425 4426 4736
intro 4737
mp 4420 658 4738
intro 4739
gen 4740
mp 103 658 4741
intro 4742
dne 4743
mp 4414 658 4744
intro 4745
gen 4746
mp 118 658 4747
intro 4748
dne 4749
intro 4750
intro 4751
gen 4752
gen 4753
gen 4754
gen 4755
mp 145 4408 4756
intro 4757
+ 329 99
+ 4759 1
= 4760 120
imp 4761 76
all 4762
imp 4763 76
+ 218 114
+ 4765 1
= 4766 4759
imp 4767 76
all 4768
imp 4769 76
+ 4759 8
= 4771 120
spec 4768 8 658
+ 4765 18
= 4774 2784
+ 4433 1
= 4774 4776
= 4774 1
+ 99 329
+ 5 4779
+ 1 4780
+ 4432 100
+ 4433 3701
= 1 4783
= 4783 1
+ 4459 2784
+ 4461 4372
= 4787 1
+ 1 4779
+ 5 4789
spec 32 4779 4347
+ 329 2784
+ 5 4792
+ 218 4372
+ 17 4794
= 4795 25
= 4794 1
+ 1 4759
+ 5 4765
= 4799 8
spec 4608 99 4609
refl 4798
law 4802
subst 4800 4759 4779 4801 4803
+ 218 8
+ 5 4606
= 4805 4806
+ 223 8
+ 223 1
+ 5 4809
= 4808 4810
all 4811
spec 34 329 658
spec 4812 1 4813
spec 4807 99 4814
subst 4797 4798 4789 4804 4815
refl 4793
law 4817
subst 4796 4792 4789 4816 4818
+ 4461 1
+ 17 4606
= 4820 4821
spec 4358 329 4359
spec 4822 2784 4823
subst 4788 4793 4790 4819 4824
subst 4788 4790 4781 4791 4825
+ 4459 100
+ 4461 3701
= 4828 4820
refl 4827
law 4830
subst 4829 100 2784 3914 4831
+ 1 3701
= 4783 4833
refl 4782
law 4835
subst 4834 4432 4459 4610 4836
subst 4785 4827 4786 4832 4837
subst 4785 4786 4781 4826 4838
subst 4784 4782 4781 4839 4836
+ 4779 13
+ 114 218
+ 5 17
+ 4842 4843
= 4844 1
+ 1 4459
+ 99 4846
+ 5 4461
+ 114 4848
= 4849 1
+ 99 4459
+ 1 4851
+ 114 4461
+ 5 4853
= 4854 8
+ 114 25
= 4856 4355
spec 3925 5 3926
spec 4857 329 4858
refl 4852
law 4860
subst 4855 4851 4780 4859 4861
+ 114 8
= 4863 4382
spec 3925 1 3926
spec 4864 4459 4865
subst 4850 4852 4781 4862 4866
+ 329 13
+ 99 4868
+ 218 4843
+ 114 4870
= 4871 115
= 4870 1
+ 1 4432
+ 5 4433
= 4875 8
refl 4874
law 4877
subst 4876 4432 4459 4610 4878
spec 4807 5 4814
subst 4873 4874 4846 4879 4880
refl 4869
law 4882
subst 4872 4868 4846 4881 4883
+ 4842 1
+ 114 4606
= 4885 4886
+ 4432 1
= 4888 3921
all 4889
spec 23 99 658
spec 4890 329 4891
spec 4887 13 4892
subst 4845 4869 4847 4884 4893
subst 4845 4847 4781 4867 4894
+ 4779 8
+ 4842 18
= 4897 4885
refl 4896
law 4899
subst 4898 8 13 4164 4900
+ 1 18
= 4774 4902
refl 4771
law 4904
subst 4903 4759 4779 4801 4905
subst 4778 4896 4841 4901 4906
subst 4778 4841 4781 4895 4907
subst 4778 4781 4782 4840 4908
subst 4777 100 17 4448 4909
subst 4775 4432 114 4438 4910
mp 4772 4773 4911
intro 4912
mp 4770 658 4913
intro 4914
gen 4915
mp 103 658 4916
intro 4917
dne 4918
mp 4764 658 4919
intro 4920
gen 4921
mp 118 658 4922
intro 4923
dne 4924
intro 4925
intro 4926
gen 4927
gen 4928
gen 4929
gen 4930
mp 132 4758 4931
intro 4932
= 3922 99
imp 4934 76
all 4935
imp 4936 76
= 4863 17
spec 4935 8 658
+ 329 18
= 4940 1
= 4940 13
= 1 114
= 1 4328
refl 3701
law 4945
subst 4944 3701 99 658 4946
refl 99
law 4948
subst 4943 99 3701 4947 4949
+ 1 4372
+ 4328 5
= 1 4952
= 4952 1
+ 17 329
+ 4955 5
= 4956 1
+ 5 2783
spec 32 114 4347
+ 17 4432
= 4960 25
= 3922 2788
spec 15 114 658
spec 4962 1 4963
refl 4382
law 4965
subst 4961 115 2783 4964 4966
+ 4955 1
+ 17 3922
= 4968 4969
spec 4358 114 4359
spec 4970 1 4971
subst 4957 4382 4958 4967 4972
subst 4957 4958 4951 4959 4973
= 4952 13
spec 4962 5 4963
refl 3702
law 4977
subst 4975 3701 4372 4976 4978
subst 4954 4381 4951 4974 4979
subst 4953 3702 4951 4980 4978
+ 114 13
+ 329 4843
= 4983 1
+ 5 4328
= 4985 8
refl 4833
law 4987
subst 4986 3701 4372 4976 4988
all 4807
spec 34 114 658
spec 4990 1 4991
spec 3924 5 4992
subst 4984 4833 4951 4989 4993
= 4940 3922
refl 4863
law 4996
subst 4995 8 13 4164 4997
subst 4941 4982 4951 4994 4998
subst 4941 4951 3702 4981 4999
subst 4942 3701 99 4950 5000
subst 4941 100 17 4448 5001
mp 4938 4939 5002
intro 5003
mp 4937 658 5004
intro 5005
gen 5006
mp 103 658 5007
intro 5008
dne 5009
mp 3710 658 5010
intro 5011
gen 5012
mp 103 658 5013
intro 5014
dne 5015
intro 5016
intro 5017
gen 5018
gen 5019
gen 5020
mp 113 4933 5021
intro 5022
= 3763 1
spec 93 0 658
= 3765 1
subst 5026 5 1 658 3769
mp 5024 5025 5027
intro 5028
intro 5029
gen 5030
gen 5031
mp 98 5023 5032
intro 5033
= 3736 172
spec 87 273 658
= 1 6
subst 5037 172 274 3829 4123
subst 3816 274 172 5038 3812
mp 5035 5036 5039
intro 5040
gen 5041
mp 90 5034 5042
intro 5043
spec 82 1 658
spec 3 1 658
mp 3 5045 5046
intro 5047
gen 5048
mp 85 5044 5049
intro 5050
= 3817 1
spec 77 0 658
mp 5052 5053 3821
intro 5054
gen 5055
mp 80 5051 5056
intro 5057
* 544 5
= 5059 1
* 1 18
* 5 544
= 5062 1
+ 4566 57
+ 4421 4467
= 5065 1
+ 63 57
+ 135 4467
+ 135 1
= 5068 5069
spec 59 1 658
spec 58 5 5071
refl 5067
law 5073
subst 5070 57 52 5072 5074
+ 1 4467
= 5065 5076
spec 58 17 5071
refl 5064
law 5079
subst 5077 4566 63 5078 5080
subst 5066 5067 70 5075 5081
* 5 100
+ 4421 52
= 5083 5084
spec 67 1 658
spec 66 17 5086
spec 5085 5 5087
subst 5063 5064 70 5082 5088
* 544 1
* 1 544
= 5090 5091
spec 59 18 658
spec 5092 1 5093
subst 5060 5061 70 5089 5094
gen 5095
gen 5096
gen 5097
mp 74 5058 5098
intro 5099
* 17 4134
* 17 172
+ 62 5102
= 5101 5103
imp 65 5104
all 5105
* 5 3817
* 5 0
+ 52 5108
= 5107 5109
ind 65
* 17 3763
= 5112 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 5116 5117
* 17 0
= 1 5119
mul0 5
law 5121
refl 5108
law 5123
subst 5120 5108 0 5122 5124
refl 5115
law 5126
subst 5118 0 5108 5125 5127
= 1 5116
add0 52
law 5130
subst 5129 5115 52 5131 5127
subst 5114 5115 5109 5128 5132
= 5112 63
refl 5107
law 5135
subst 5134 3817 1 3821 5136
subst 5113 52 5109 5133 5137
mp 5110 5111 5138
* 99 4148
= 5140 1
* 17 9
s 18
* 99 5143
= 5144 1
+ 61 17
* 99 18
+ 5147 99
= 5148 1
+ 64 17
+ 553 135
+ 5151 99
= 5152 1
+ 63 17
+ 62 5154
+ 135 99
+ 553 5156
+ 553 1
= 5157 5158
* 99 6
= 1 5160
mulS 17 1
law 5162
refl 5102
law 5164
subst 5161 5102 5154 5163 5165
refl 5155
law 5167
subst 5159 5154 5102 5166 5168
+ 5151 1
+ 553 5069
= 5170 5171
* 114 99
+ 5173 5
+ 5174 1
+ 5173 8
= 5175 5176
all 5177
spec 23 62 658
spec 5178 63 5179
spec 5172 17 5180
subst 5153 5155 5103 5169 5181
= 5148 2784
refl 5146
law 5184
subst 5183 61 64 658 5185
subst 5149 5150 5103 5182 5186
mulS 17 8
law 5188
subst 5145 5146 5103 5187 5189
= 5140 4574
addS 5 1
law 5192
refl 5101
law 5194
subst 5191 4134 9 5193 5195
subst 5141 5142 5103 5190 5196
intro 5197
gen 5198
mp 5106 5139 5199
gen 5200
gen 5201
mp 68 5100 5202
intro 5203
* 5 172
= 5205 3378
imp 58 5206
all 5207
* 1 0
= 5209 48
ind 58
= 5108 1
* 0 5
= 1 5213
spec 49 1 658
refl 48
law 5216
subst 5214 48 0 5215 5217
mul0 1
law 5219
subst 5212 0 48 5218 5220
mp 5210 5211 5221
* 17 6
= 5223 1
+ 52 5
+ 62 17
= 5226 1
+ 57 5
* 6 17
= 1 5229
spec 55 1 658
spec 54 5 5231
refl 3378
law 5233
subst 5230 3378 5228 5232 5234
= 5226 42
refl 5225
law 5237
subst 5236 52 57 658 5238
subst 5227 5228 3378 5235 5239
mulS 5 1
law 5241
subst 5224 5225 3378 5240 5242
intro 5243
gen 5244
mp 5208 5222 5245
gen 5246
mp 60 5204 5247
intro 5248
* 6 172
+ 5205 172
= 5250 5251
imp 54 5252
all 5253
+ 5209 0
= 3504 5255
ind 54
= 3508 1
= 0 1
+ 5108 0
= 1 5260
add0 5209
law 5262
refl 5255
law 5264
subst 5261 5255 5209 5263 5265
= 1 5108
refl 5209
law 5268
subst 5267 5209 0 5220 5269
subst 5259 5209 5255 5266 5270
subst 5258 0 5255 5271 3512
mp 5256 5257 5272
* 155 6
= 5274 1
* 155 5
+ 5276 155
= 5277 1
+ 53 6
+ 62 5
+ 5280 155
= 5281 1
+ 53 5
s 5283
+ 5280 17
s 5285
= 5286 1
+ 5225 1
s 5288
+ 5226 5
s 5290
= 5291 1
+ 5225 172
+ 5226 6
= 5294 4136
= 1 5223
refl 5205
law 5297
subst 5296 5205 5225 5242 5298
refl 5293
law 5300
subst 5295 5225 5205 5299 5301
= 1 5294
addS 5225 1
law 5304
subst 5303 5293 5289 5305 5301
subst 5292 5293 5251 5302 5306
= 5286 172
+ 5280 1
+ 5117 5
= 5309 5310
+ 553 5
+ 5312 1
+ 5158 5
= 5313 5314
all 5315
spec 29 52 658
spec 5316 1 5317
spec 5311 5 5318
refl 5284
law 5320
subst 5308 5283 5288 5319 5321
subst 5287 5289 5251 5307 5322
addS 53 5
law 5324
subst 5282 5284 5251 5323 5325
= 5277 4140
subst 5327 51 53 658 3651
subst 5278 5279 5251 5326 5328
mulS 6 1
law 5330
subst 5275 3649 5251 5329 5331
intro 5332
gen 5333
mp 5254 5273 5334
gen 5335
mp 56 5249 5336
intro 5337
* 0 172
= 5339 0
imp 49 5340
all 5341
* 0 0
= 5343 0
ind 49
mul0 0
law 5346
mp 5344 5345 5347
* 0 6
= 5349 1
+ 48 0
+ 5213 0
= 5352 1
add0 48
law 5354
subst 5353 48 0 658 5355
mulS 0 1
law 5357
subst 5350 5351 0 5356 5358
intro 5359
gen 5360
mp 5342 5348 5361
mp 50 5338 5362
intro 5363
= 100 25
imp 5365 2780
= 115 8
= 114 5
imp 5367 5368
all 5369
spec 40 17 658
spec 5370 5 5371
spec 5366 1 5372
= 122 1
= 4227 1
spec 14 5 3811
subst 5375 13 8 5376 658
subst 5374 42 8 5377 4270
mp 36 5373 5378
intro 5379
gen 5380
gen 5381
gen 5382
mp 47 5364 5383
intro 5384
+ 17 172
= 5386 4134
imp 5387 37
imp 38 5388
all 5389
= 3763 3817
imp 5391 91
ind 38
subst 5026 3817 1 3821 658
subst 2630 3763 1 5394 4155
intro 5395
mp 5392 5393 5396
= 4222 9
inj 25 8
law 5399
+ 99 6
= 5401 1
subst 5402 4134 9 5193 658
= 1 5401
addS 17 1
law 5405
refl 5386
law 5407
subst 5404 5386 4222 5406 5408
subst 4225 5386 9 5403 5409
mp 5398 5400 5410
mp 36 658 5411
intro 5412
intro 5413
gen 5414
mp 5390 5397 5415
gen 5416
gen 5417
mp 41 5385 5418
intro 5419
+ 99 18
= 5421 1
+ 544 5
= 5423 1
+ 4843 1
+ 17 99
+ 5426 1
+ 17 100
= 5427 5428
spec 4358 17 4359
spec 5429 1 5430
= 5423 13
spec 4238 5 4239
refl 19
law 5434
subst 5432 18 4843 5433 5435
subst 5424 5425 31 5431 5436
= 1 5423
+ 544 1
+ 99 25
= 5439 5440
= 3702 4863
all 5442
spec 23 17 658
spec 5443 5 5444
spec 5441 1 5445
subst 5438 19 20 5446 5435
subst 5422 19 31 5437 5447
gen 5448
gen 5449
gen 5450
mp 35 5420 5451
intro 5452
+ 17 13
+ 122 17
= 1 5455
spec 5443 1 5444
spec 4357 5 5457
refl 26
law 5459
subst 5456 26 5454 5458 5460
= 5421 100
refl 20
law 5463
subst 5462 8 13 4164 5464
subst 5422 5454 26 5461 5465
subst 5424 20 26 5466 5446
gen 5467
gen 5468
gen 5469
mp 30 5453 5470
intro 5471
+ 18 172
+ 17 4134
= 5473 5474
imp 21 5475
all 5476
+ 8 0
+ 5 3817
= 5478 5479
ind 21
+ 18 0
= 5482 1
= 18 25
= 1 3763
refl 3817
law 5486
subst 5485 3817 1 3821 5487
refl 8
law 5489
subst 5484 1 3817 5488 5490
add0 8
law 5492
subst 5483 8 5479 5491 5493
mp 5480 5481 5494
+ 544 6
= 5496 1
s 19
s 5423
= 5499 1
s 20
s 5421
= 5502 1
+ 17 9
+ 99 5143
= 5505 100
= 1 4148
subst 5507 4134 9 5193 4195
refl 5504
law 5509
subst 5506 9 4134 5508 5510
= 1 5505
addS 17 8
law 5513
subst 5512 5504 5501 5514 5510
subst 5503 5504 5474 5511 5515
= 5499 172
refl 5498
law 5518
subst 5517 19 20 658 5519
subst 5500 5501 5474 5516 5520
addS 18 1
law 5522
subst 5497 5498 5474 5521 5523
intro 5524
gen 5525
mp 5477 5495 5526
gen 5527
gen 5528
mp 24 5472 5529
intro 5530
+ 172 5
= 4134 5532
imp 14 5533
all 5534
= 3817 2
ind 14
+ 0 5
= 1 5538
refl 2
law 5540
subst 5539 2 1 5046 5541
subst 5024 1 2 5542 3821
mp 5536 5537 5543
= 5143 1
s 13
+ 6 17
= 1 5547
spec 11 1 658
spec 10 5 5549
refl 5532
law 5551
subst 5548 5532 5546 5550 5552
= 5143 172
refl 9
law 5555
subst 5554 8 13 658 5556
subst 5545 5546 5532 5553 5557
subst 4149 9 5532 5558 5193
intro 5559
gen 5560
mp 5535 5544 5561
gen 5562
mp 16 5531 5563
intro 5564
+ 6 172
s 4134
= 5566 5567
imp 10 5568
all 5569
+ 172 0
= 5571 3818
ind 10
+ 6 0
= 5574 1
subst 4098 1 3817 5488 4123
add0 172
law 5577
subst 5575 172 3818 5576 5578
mp 5572 5573 5579
+ 155 6
= 5581 1
s 7
s 4150
= 5584 1
s 9
s 5143
= 5587 172
refl 5586
law 5589
subst 5588 9 4134 5508 5590
= 5584 172
refl 5583
law 5593
subst 5592 7 9 658 5594
subst 5585 5586 5567 5591 5595
addS 6 1
law 5597
subst 5582 5583 5567 5596 5598
intro 5599
gen 5600
mp 5570 5580 5601
gen 5602
mp 12 5565 5603
intro 5604
+ 0 172
= 5606 172
imp 3 5607
all 5608
+ 0 0
= 5610 0
ind 3
add0 0
law 5613
mp 5611 5612 5614
+ 0 6
= 5616 1
s 2
s 5538
= 5619 172
refl 5618
law 5621
subst 5620 2 1 658 5622
addS 0 1
law 5624
subst 5617 5618 172 5623 5625
intro 5626
gen 5627
mp 5609 5615 5628
mp 4 5605 5629"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n9) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n9) * n11))) + n7)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = n9) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, ((((n7 = ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) → ((((n8 = ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) → (((((n14 * n15) = 0) → ((((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n15) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n14)) → (((((n16 * n17) = 0) → ((((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n17) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) + n8)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ n9)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) → ((((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) → (((((n19 * n20) = 0) → ((((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) → (((((n21 * n22) = 0) → ((((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)))) ∧ (((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n9) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n9) * n11))) + n7)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = n9)) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21))))))))))))))))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, ((n7 = ((((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12)) * ((((n10 + n11) * (n10 + n11)) + n10) + (((n12 + n13) * (n12 + n13)) + n12))) + (((n10 + n11) * (n10 + n11)) + n10))) ∧ ((n8 = ((((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16)) * ((((n14 + n15) * (n14 + n15)) + n14) + (((n16 + n17) * (n16 + n17)) + n16))) + (((n14 + n15) * (n14 + n15)) + n14))) ∧ (((n14 * n15) = 0) ∧ ((((((n10 * n2) + (n11 * n3)) + ((n0 * ((n12 * n4) + (n13 * n5))) + (n1 * ((n13 * n4) + (n12 * n5))))) + n15) = ((((n11 * n2) + (n10 * n3)) + ((n1 * ((n12 * n4) + (n13 * n5))) + (n0 * ((n13 * n4) + (n12 * n5))))) + n14)) ∧ (((n16 * n17) = 0) ∧ (((((n10 * n4) + (n11 * n5)) + ((n12 * n2) + (n13 * n3))) + n17) = ((((n11 * n4) + (n10 * n5)) + ((n13 * n2) + (n12 * n3))) + n16))))))))))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + n6)))) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) + n8)))) ∧ (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ n9))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((n13 = ((((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17)) * ((((n15 + n16) * (n15 + n16)) + n15) + (((n17 + n18) * (n17 + n18)) + n17))) + (((n15 + n16) * (n15 + n16)) + n15))) ∧ ((n14 = ((((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21)) * ((((n19 + n20) * (n19 + n20)) + n19) + (((n21 + n22) * (n21 + n22)) + n21))) + (((n19 + n20) * (n19 + n20)) + n19))) ∧ (((n19 * n20) = 0) ∧ ((((((n15 * n2) + (n16 * n3)) + ((n0 * ((n17 * n4) + (n18 * n5))) + (n1 * ((n18 * n4) + (n17 * n5))))) + n20) = ((((n16 * n2) + (n15 * n3)) + ((n1 * ((n17 * n4) + (n18 * n5))) + (n0 * ((n18 * n4) + (n17 * n5))))) + n19)) ∧ (((n21 * n22) = 0) ∧ (((((n15 * n4) + (n16 * n5)) + ((n17 * n2) + (n18 * n3))) + n22) = ((((n16 * n4) + (n15 * n5)) + ((n18 * n2) + (n17 * n3))) + n21)))))))))))))))))))))))))))))))))))))) :=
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
