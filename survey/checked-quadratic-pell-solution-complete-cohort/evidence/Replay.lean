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
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
s 5
+ 41 3
v n10
= 42 43
imp 44 9
all 45
imp 46 9
s 31
+ 48 3
v n6
* 41 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 31
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 24
+ 67 3
* 41 13
s 69
= 68 70
imp 71 9
all 72
imp 73 9
v n5
* 3 70
+ 76 24
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n12
* 31 85
v n11
* 87 24
+ 86 88
s 89
+ 90 3
s 41
* 92 50
s 93
= 91 94
imp 95 9
all 96
imp 97 9
* 3 94
+ 99 89
= 57 100
imp 101 9
all 102
imp 103 9
imp 104 9
imp 98 105
imp 106 9
* 24 85
+ 31 108
s 109
+ 110 3
* 92 13
s 112
= 111 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 109
= 75 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 107 127
imp 128 9
imp 84 129
imp 66 130
imp 47 131
all 132
all 133
all 134
s 50
+ 136 3
s 57
* 138 5
s 139
= 137 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 50
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
s 75
+ 154 3
* 138 24
s 156
= 155 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 75
= 31 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 153 171
imp 172 9
imp 173 9
imp 135 174
imp 175 9
imp 176 9
imp 40 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
all 200
all 201
all 202
= 4 31
imp 204 9
all 205
imp 206 9
* 24 24
+ 3 1
= 208 209
* 3 3
* 31 208
+ 212 1
= 211 213
v n8
= 42 215
imp 216 9
all 217
imp 218 9
imp 219 131
all 220
all 221
all 222
* 154 5
s 224
= 137 225
imp 226 9
all 227
imp 228 9
* 3 225
+ 230 50
= 13 231
imp 232 9
all 233
imp 234 9
imp 235 9
imp 229 236
imp 237 9
+ 138 3
* 154 24
s 240
= 239 241
imp 242 9
all 243
imp 244 9
* 3 241
+ 246 57
= 31 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 245 252
imp 253 9
imp 254 9
imp 238 255
imp 256 9
imp 257 9
imp 223 258
imp 259 9
imp 260 9
imp 40 261
imp 262 9
imp 263 9
imp 22 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
imp 278 9
all 279
imp 280 9
imp 214 281
all 282
all 283
imp 210 284
imp 207 285
all 286
all 287
imp 288 9
imp 203 289
imp 290 9"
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
s 51
+ 216 1
* 51 112
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 127 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
+ 51 1
* 51 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 0
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
+ 249 1
= 250 0
imp 251 89
all 252
imp 253 89
v n6
* 249 255
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n7
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 249 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 5
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n9
* 17 288
v n8
* 290 5
+ 289 291
s 292
+ 293 1
s 249
* 295 255
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 292
= 262 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
* 5 288
+ 17 311
s 312
+ 313 1
* 295 127
s 315
= 314 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 312
= 278 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
imp 329 89
imp 310 330
imp 331 89
imp 287 332
imp 271 333
imp 254 334
all 335
all 336
all 337
imp 248 89
imp 232 339
imp 340 89
imp 341 89
imp 338 342
imp 343 89
imp 344 89
imp 248 345
imp 346 89
imp 347 89
imp 232 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
all 363
= 233 6
imp 365 89
all 366
imp 367 89
all 368
= 233 17
imp 370 89
all 371
imp 372 89
= 233 5
imp 374 89
all 375
imp 376 89
= 233 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
= 7 249
imp 431 89
all 432
imp 433 89
* 249 1
+ 435 5
= 436 17
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
all 447
* 168 112
s 449
= 7 450
imp 451 89
all 452
imp 453 89
* 450 1
+ 455 5
= 456 127
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
* 1 450
+ 464 5
= 127 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 454 470
imp 471 89
imp 463 472
all 473
all 474
all 475
all 476
imp 472 89
all 478
imp 479 89
all 480
all 481
all 482
imp 377 197
all 484
* 5 5
* 5 486
s 487
= 58 488
imp 489 89
all 490
imp 491 89
imp 377 492
all 493
* 112 17
* 495 59
* 148 70
= 496 497
all 498
all 499
all 500
all 501
= 233 127
imp 503 89
all 504
imp 505 89
= 8 127
imp 507 89
all 508
imp 509 89
= 59 278
imp 511 89
all 512
imp 513 89
imp 510 514
imp 377 515
all 516
= 25 112
imp 518 89
all 519
imp 520 89
= 7 17
imp 522 89
all 523
imp 524 89
* 168 278
s 526
* 527 5
* 249 278
s 529
* 530 1
s 531
= 528 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 525 539
imp 521 540
imp 517 541
imp 506 542
all 543
all 544
all 545
all 546
s 70
* 5 548
+ 549 1
* 17 550
s 551
s 69
* 553 548
= 552 554
all 555
all 556
all 557
= 59 112
imp 559 89
all 560
imp 561 89
imp 204 562
imp 377 563
all 564
= 7 112
imp 566 89
all 567
imp 568 89
* 6 127
s 570
* 571 1
* 273 17
s 573
= 572 574
imp 575 89
all 576
imp 577 89
imp 569 578
all 579
imp 580 89
all 581
imp 582 89
imp 565 583
imp 373 584
all 585
all 586
s 435
+ 495 5
* 588 589
+ 17 590
* 1 589
+ 592 17
* 593 249
+ 594 5
= 591 595
all 596
all 597
all 598
all 599
= 169 273
imp 601 89
all 602
imp 603 89
+ 279 17
= 278 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
* 273 1
= 613 5
imp 614 89
all 615
imp 616 89
+ 278 5
= 618 605
imp 619 89
all 620
imp 621 89
imp 622 89
imp 604 623
imp 624 89
imp 617 625
imp 612 626
all 627
all 628
all 629
all 630
all 631
= 233 112
imp 633 89
all 634
imp 635 89
= 59 127
imp 637 89
all 638
imp 639 89
imp 412 640
imp 377 641
all 642
= 5 605
imp 644 89
all 645
imp 646 89
imp 647 89
imp 604 648
imp 649 89
= 169 278
imp 651 89
all 652
imp 653 89
* 168 255
s 655
= 7 656
imp 657 89
all 658
imp 659 89
* 1 656
+ 661 5
= 262 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 660 667
imp 668 89
= 112 662
imp 670 89
all 671
imp 672 89
imp 673 89
imp 660 674
imp 675 89
imp 669 676
imp 654 677
all 678
all 679
imp 680 89
imp 650 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 412 686
imp 643 687
imp 636 688
all 689
all 690
all 691
all 692
imp 472 510
all 694
all 695
all 696
all 697
imp 200 525
all 699
all 700
s 127
+ 702 1
s 278
= 703 704
imp 705 89
all 706
imp 707 89
* 702 5
+ 709 112
= 710 278
* 702 1
+ 712 17
= 713 278
imp 714 204
imp 711 715
imp 708 716
all 717
all 718
all 719
all 720
all 721
all 722
= 169 249
imp 724 89
all 725
imp 726 89
+ 435 17
= 728 127
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
= 436 127
imp 736 89
all 737
imp 738 89
imp 739 89
imp 434 740
imp 741 89
imp 742 104
imp 735 743
all 744
all 745
all 746
all 747
imp 472 463
all 749
all 750
all 751
all 752
imp 287 104
imp 612 754
all 755
all 756
all 757
all 758
all 759
= 128 5
imp 761 89
all 762
imp 763 89
* 168 127
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 112 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 669 779
imp 654 780
all 781
all 782
imp 783 89
all 784
imp 785 89
imp 764 786
imp 419 787
imp 377 788
all 789
all 790
all 791
all 792
s 709
= 250 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 112
= 17 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
= 169 255
imp 808 89
all 809
imp 810 89
* 168 262
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 290 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 826 472
imp 811 827
all 828
all 829
imp 830 89
imp 807 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
all 839
all 840
all 841
all 842
* 168 290
s 844
= 7 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 5
= 288 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
imp 858 669
imp 654 859
all 860
all 861
= 169 112
imp 863 89
all 864
imp 865 89
= 278 772
imp 867 89
all 868
imp 869 89
imp 870 89
imp 770 871
imp 872 89
imp 873 669
imp 866 874
imp 862 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
v n10
= 250 884
imp 885 89
all 886
imp 887 89
v n12
* 17 889
v n11
* 891 5
+ 890 892
s 893
+ 894 1
= 895 297
imp 896 89
all 897
imp 898 89
+ 302 893
= 262 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
* 5 889
+ 17 908
s 909
+ 910 1
= 911 316
imp 912 89
all 913
imp 914 89
+ 321 909
= 278 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 907 924
imp 925 89
imp 287 926
imp 271 927
imp 888 928
all 929
all 930
all 931
s 255
+ 933 1
s 262
* 935 112
s 936
= 934 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 255
= 127 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
+ 704 1
* 935 5
s 952
= 951 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 278
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 950 967
imp 968 89
imp 969 89
imp 932 970
imp 971 89
imp 972 89
imp 248 973
imp 974 89
imp 975 89
imp 232 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
s 884
= 250 991
imp 992 89
all 993
imp 994 89
imp 995 928
all 996
all 997
all 998
* 255 288
* 290 278
+ 1000 1001
s 1002
+ 1003 1
s 935
* 1005 112
s 1006
= 1004 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 1002
= 127 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
* 278 288
+ 255 1021
s 1022
+ 1023 1
* 1005 5
s 1025
= 1024 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 1022
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 89
imp 1020 1040
imp 1041 89
imp 1042 89
imp 999 1043
imp 1044 89
imp 1045 89
imp 248 1046
imp 1047 89
imp 1048 89
imp 232 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 990 1063
all 1064
all 1065
all 1066
all 1067
all 1068
imp 990 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
all 1075
all 1076
all 1077
= 703 112
imp 1079 89
all 1080
imp 1081 89
s 146
+ 1083 1
= 1084 148
imp 1085 89
all 1086
imp 1087 89
imp 108 1088
imp 373 1089
imp 1082 1090
all 1091
all 1092
all 1093
all 1094
* 17 17
+ 1096 1
= 1097 486
imp 1098 89
all 1099
imp 1100 89
imp 1101 108
all 1102
all 1103
s 135
+ 1105 1
= 1106 18
imp 1107 89
all 1108
imp 1109 89
= 250 17
imp 1111 89
all 1112
imp 1113 89
imp 1110 1114
all 1115
all 1116
all 1117
s 133
+ 1119 1
= 1120 135
imp 1121 89
all 1122
imp 1123 89
imp 108 1124
imp 1082 1125
all 1126
all 1127
all 1128
all 1129
s 1096
+ 1131 1
= 1132 486
imp 1133 89
all 1134
imp 1135 89
imp 1136 186
all 1137
all 1138
= 217 127
imp 1140 89
all 1141
imp 1142 89
* 112 112
+ 17 51
= 1144 1145
* 1 1
* 17 1147
+ 1148 51
= 486 1149
* 127 1147
+ 1151 51
= 486 1152
* 5 278
* 127 1
+ 1154 1155
= 1156 112
* 1 278
+ 5 1158
= 1159 17
imp 1160 89
imp 1157 1161
imp 1162 89
imp 1163 89
imp 1153 1164
imp 1165 89
imp 1166 89
imp 569 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 377 1175
imp 1150 1176
imp 1146 1177
imp 1143 1178
all 1179
all 1180
all 1181
all 1182
= 217 17
imp 1184 89
all 1185
imp 1186 89
+ 1 51
= 486 1188
* 17 486
+ 1190 51
= 1147 1191
= 250 290
imp 1193 89
all 1194
imp 1195 89
imp 1196 928
all 1197
all 1198
all 1199
* 704 112
s 1201
= 934 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 255
= 127 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
+ 935 1
* 704 5
s 1217
= 1216 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 262
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1215 1232
imp 1233 89
imp 1234 89
imp 1200 1235
imp 1236 89
imp 1237 89
imp 248 1238
imp 1239 89
imp 1240 89
imp 232 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1192 1258
all 1259
all 1260
imp 1189 1261
imp 1187 1262
all 1263
all 1264
hyp
mp 1078 1266 1266
mp 1265 1267 1266
intro 1268
intro 1269
* 112 486
+ 1271 51
= 1147 1272
v n13
* 17 1274
* 889 5
+ 1275 1276
s 1277
+ 1278 1
= 1279 297
imp 1280 89
all 1281
imp 1282 89
+ 302 1277
= 262 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
* 5 1274
+ 17 1292
s 1293
+ 1294 1
= 1295 316
imp 1296 89
all 1297
imp 1298 89
+ 321 1293
= 278 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 1307 89
imp 1291 1308
imp 1309 89
imp 287 1310
imp 271 1311
imp 1196 1312
all 1313
all 1314
all 1315
imp 1316 1235
imp 1317 89
imp 1318 89
imp 248 1319
imp 1320 89
imp 1321 89
imp 232 1322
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
imp 1273 1339
all 1340
imp 525 1341
all 1342
all 1343
= 7 6
imp 1345 89
all 1346
imp 1347 89
= 7 168
imp 1349 89
all 1350
imp 1351 89
imp 1352 1341
* 127 486
+ 1354 51
= 1147 1355
v n14
* 17 1357
* 1274 5
+ 1358 1359
s 1360
+ 1361 1
= 1362 297
imp 1363 89
all 1364
imp 1365 89
+ 302 1360
= 262 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1366 1372
imp 1373 89
* 5 1357
+ 17 1375
s 1376
+ 1377 1
= 1378 316
imp 1379 89
all 1380
imp 1381 89
+ 321 1376
= 278 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1374 1391
imp 1392 89
imp 287 1393
imp 271 1394
imp 1196 1395
all 1396
all 1397
all 1398
imp 1399 1235
imp 1400 89
imp 1401 89
imp 248 1402
imp 1403 89
imp 1404 89
imp 232 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1356 1422
all 1423
imp 525 1424
all 1425
spec 1426 193 1266
spec 1353 1 1427
spec 92 193 1266
mp 1348 1428 1429
gen 1430
intro 1431
all 1353
imp 1343 1433
all 1434
= 7 0
imp 1436 89
all 1437
imp 1438 89
imp 1439 1260
all 1440
ind 1343
spec 181 1 1266
= 169 0
imp 1444 89
all 1445
imp 1446 89
imp 97 186
imp 1447 1448
= 250 5
imp 1450 89
all 1451
imp 1452 89
imp 108 1453
imp 1114 1454
all 1455
spec 125 193 1266
spec 1456 0 1457
spec 1449 1 1458
mp 1439 1459 1266
spec 97 1 1266
mp 97 1460 1461
mp 180 1443 1462
intro 1463
dne 1464
intro 1465
gen 1466
mp 1441 1442 1467
= 5 0
imp 1469 89
= 7 127
imp 1471 89
all 1472
imp 1473 89
* 278 1147
+ 1475 51
= 486 1476
* 5 255
* 278 1
+ 1478 1479
= 1480 17
* 1 255
+ 5 1482
= 1483 112
imp 1484 89
imp 1481 1485
imp 1486 89
imp 1487 89
imp 1477 1488
imp 1489 89
imp 1490 89
imp 1474 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
* 127 127
+ 112 51
= 1499 1500
= 217 278
imp 1502 89
all 1503
imp 1504 89
= 217 255
imp 1506 89
all 1507
imp 1508 89
* 278 278
+ 127 51
= 1510 1511
* 255 1147
+ 1513 51
= 486 1514
* 5 262
* 255 1
+ 1516 1517
= 1518 112
* 1 262
+ 5 1520
= 1521 17
imp 1522 89
imp 1519 1523
imp 1524 89
imp 1525 89
imp 1515 1526
imp 1527 89
imp 1528 89
imp 569 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 377 1537
imp 1153 1538
imp 1512 1539
imp 1509 1540
= 217 262
imp 1542 89
all 1543
imp 1544 89
* 255 255
+ 278 51
= 1546 1547
* 262 1147
+ 1549 51
= 486 1550
* 5 290
* 262 1
+ 1552 1553
= 1554 112
* 1 290
+ 5 1556
= 1557 17
imp 1558 89
imp 1555 1559
imp 1560 89
imp 1561 89
imp 1551 1562
imp 1563 89
imp 1564 89
imp 569 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 377 1573
imp 1477 1574
imp 1548 1575
imp 1545 1576
all 1577
= 217 290
imp 1579 89
all 1580
imp 1581 89
* 262 262
= 1583 1145
+ 311 1155
= 1585 112
* 1 288
+ 5 1587
= 1588 17
imp 1589 89
imp 1586 1590
imp 1591 89
imp 1592 89
imp 1153 1593
imp 1594 89
imp 1595 89
imp 569 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 377 1604
imp 1150 1605
imp 1584 1606
imp 1582 1607
all 1608
all 1609
spec 1182 127 1266
spec 1610 112 1611
spec 1578 1 1612
spec 1541 5 1613
mp 1505 1614 1266
mp 1501 1615 1266
mp 1273 1616 1266
= 0 5
imp 1618 89
= 2 17
imp 1620 89
all 1621
imp 1622 89
= 0 1
imp 1624 89
imp 1625 377
imp 97 1626
spec 210 0 1266
spec 1627 5 1628
spec 97 5 1266
mp 1623 1629 1630
refl 0
law 1632
subst 191 0 5 1266 1633
mp 1469 1266 1634
intro 1635
mp 1619 1631 1636
mp 373 1617 1637
= 1216 1202
imp 1639 89
all 1640
imp 1641 89
+ 1207 262
= 127 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1649 89
s 290
+ 1651 1
= 1652 1218
imp 1653 89
all 1654
imp 1655 89
+ 1223 290
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1650 1665
imp 1666 89
imp 1667 89
imp 1399 1668
imp 1669 89
imp 1670 89
imp 248 1671
imp 1672 89
imp 1673 89
imp 232 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
v n15
* 17 1692
* 1357 5
+ 1693 1694
s 1695
+ 1696 1
= 1697 297
imp 1698 89
all 1699
imp 1700 89
+ 302 1695
= 262 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
* 5 1692
+ 17 1710
s 1711
+ 1712 1
= 1713 316
imp 1714 89
all 1715
imp 1716 89
+ 321 1711
= 278 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 1709 1726
imp 1727 89
imp 287 1728
imp 271 1729
imp 1196 1730
all 1731
all 1732
all 1733
= 1652 1202
imp 1735 89
all 1736
imp 1737 89
+ 1207 290
= 127 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
s 288
+ 1747 1
= 1748 1218
imp 1749 89
all 1750
imp 1751 89
+ 1223 288
= 17 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 1760 89
imp 1746 1761
imp 1762 89
imp 1763 89
imp 1734 1764
imp 1765 89
imp 1766 89
imp 248 1767
imp 1768 89
imp 1769 89
imp 232 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
= 934 1218
imp 1788 89
all 1789
imp 1790 89
+ 1223 255
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1650 1800
imp 1801 89
imp 1802 89
imp 1734 1803
imp 1804 89
imp 1805 89
imp 248 1806
imp 1807 89
imp 1808 89
imp 232 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
* 255 486
+ 1826 51
= 1147 1827
v n16
* 17 1829
* 1692 5
+ 1830 1831
s 1832
+ 1833 1
= 1834 297
imp 1835 89
all 1836
imp 1837 89
+ 302 1832
= 262 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
* 5 1829
+ 17 1847
s 1848
+ 1849 1
= 1850 316
imp 1851 89
all 1852
imp 1853 89
+ 321 1848
= 278 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1854 1860
imp 1861 89
imp 1862 89
imp 1846 1863
imp 1864 89
imp 287 1865
imp 271 1866
imp 1196 1867
all 1868
all 1869
all 1870
imp 1871 1235
imp 1872 89
imp 1873 89
imp 248 1874
imp 1875 89
imp 1876 89
imp 232 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1828 1894
= 7 278
imp 1896 89
all 1897
imp 1898 89
* 262 486
+ 1900 51
= 1147 1901
v n17
* 17 1903
* 1829 5
+ 1904 1905
s 1906
+ 1907 1
= 1908 297
imp 1909 89
all 1910
imp 1911 89
+ 302 1906
= 262 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
* 5 1903
+ 17 1921
s 1922
+ 1923 1
= 1924 316
imp 1925 89
all 1926
imp 1927 89
+ 321 1922
= 278 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 287 1939
imp 271 1940
imp 1196 1941
all 1942
all 1943
all 1944
imp 1945 1235
imp 1946 89
imp 1947 89
imp 248 1948
imp 1949 89
imp 1950 89
imp 232 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1902 1968
all 1969
imp 1899 1970
spec 1971 1 1266
mp 1474 1972 1266
spec 1895 5 1973
mp 1477 1974 1266
= 1748 1202
imp 1976 89
all 1977
imp 1978 89
+ 1207 288
= 127 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
+ 991 1
= 1988 1218
imp 1989 89
all 1990
imp 1991 89
+ 1223 884
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 1987 2001
imp 2002 89
imp 2003 89
imp 1871 2004
imp 2005 89
imp 2006 89
imp 248 2007
imp 2008 89
imp 2009 89
imp 232 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
= 250 1651
imp 2028 89
all 2029
imp 2030 89
imp 2031 1730
all 2032
all 2033
all 2034
s 704
* 2036 112
s 2037
= 1652 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 290
= 127 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
* 2036 5
s 2052
= 1748 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 288
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 2069 89
imp 2035 2070
imp 2071 89
imp 2072 89
imp 248 2073
imp 2074 89
imp 2075 89
imp 232 2076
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
spec 2025 193 1266
= 250 1747
imp 2092 89
all 2093
imp 2094 89
imp 2095 1867
all 2096
all 2097
all 2098
s 933
* 2100 112
s 2101
= 1748 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 288
= 127 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
* 2100 5
s 2116
= 951 2117
imp 2118 89
all 2119
imp 2120 89
* 1 2117
+ 2122 278
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2121 2128
imp 2129 89
imp 2130 89
imp 2115 2131
imp 2132 89
imp 2133 89
imp 2099 2134
imp 2135 89
imp 2136 89
imp 248 2137
imp 2138 89
imp 2139 89
imp 232 2140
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
+ 17 1516
= 951 2102
imp 2156 89
all 2157
imp 2158 89
+ 2107 278
= 127 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
* 262 1274
+ 290 2168
s 2169
+ 2170 1
= 2171 2117
imp 2172 89
all 2173
imp 2174 89
+ 2122 2169
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2167 2184
imp 2185 89
imp 2186 89
imp 2099 2187
imp 2188 89
imp 2189 89
imp 248 2190
imp 2191 89
imp 2192 89
imp 232 2193
imp 2194 89
imp 2195 89
all 2196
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
* 17 262
* 255 5
+ 2208 2209
= 250 288
imp 2211 89
all 2212
imp 2213 89
imp 2214 1867
all 2215
all 2216
all 2217
* 933 112
s 2219
= 1652 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 290
= 127 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
* 933 5
s 2234
= 951 2235
imp 2236 89
all 2237
imp 2238 89
* 1 2235
+ 2240 278
= 17 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2239 2246
imp 2247 89
imp 2248 89
imp 2233 2249
imp 2250 89
imp 2251 89
imp 2218 2252
imp 2253 89
imp 2254 89
imp 248 2255
imp 2256 89
imp 2257 89
imp 232 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
* 290 1274
* 889 278
+ 2273 2274
s 2275
+ 2276 1
= 2277 2102
imp 2278 89
all 2279
imp 2280 89
+ 2107 2275
= 127 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
* 278 1274
+ 290 2290
s 2291
+ 2292 1
= 2293 2117
imp 2294 89
all 2295
imp 2296 89
+ 2122 2291
= 17 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2297 2303
imp 2304 89
imp 2305 89
imp 2289 2306
imp 2307 89
imp 2308 89
imp 2099 2309
imp 2310 89
imp 2311 89
imp 248 2312
imp 2313 89
imp 2314 89
imp 232 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2272 2329
imp 888 1941
all 2331
all 2332
all 2333
imp 2334 970
imp 2335 89
imp 2336 89
imp 248 2337
imp 2338 89
imp 2339 89
imp 232 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 995 1941
all 2355
all 2356
all 2357
* 255 1357
* 1274 278
+ 2359 2360
s 2361
+ 2362 1
= 2363 1007
imp 2364 89
all 2365
imp 2366 89
+ 1012 2361
= 127 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
* 278 1357
+ 255 2376
s 2377
+ 2378 1
= 2379 1026
imp 2380 89
all 2381
imp 2382 89
+ 1031 2377
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2391 89
imp 2375 2392
imp 2393 89
imp 2394 89
imp 2358 2395
imp 2396 89
imp 2397 89
imp 248 2398
imp 2399 89
imp 2400 89
imp 232 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2354 2415
all 2416
v n18
* 17 2418
* 1903 5
+ 2419 2420
s 2421
+ 2422 1
= 2423 297
imp 2424 89
all 2425
imp 2426 89
+ 302 2421
= 262 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
* 5 2418
+ 17 2436
s 2437
+ 2438 1
= 2439 316
imp 2440 89
all 2441
imp 2442 89
+ 321 2437
= 278 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
imp 2435 2452
imp 2453 89
imp 287 2454
imp 271 2455
imp 888 2456
all 2457
all 2458
all 2459
imp 2460 970
imp 2461 89
imp 2462 89
imp 248 2463
imp 2464 89
imp 2465 89
imp 232 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 995 2456
all 2481
all 2482
all 2483
* 255 1692
* 1357 278
+ 2485 2486
s 2487
+ 2488 1
= 2489 1007
imp 2490 89
all 2491
imp 2492 89
+ 1012 2487
= 127 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2493 2499
imp 2500 89
* 278 1692
+ 255 2502
s 2503
+ 2504 1
= 2505 1026
imp 2506 89
all 2507
imp 2508 89
+ 1031 2503
= 17 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2509 2515
imp 2516 89
imp 2517 89
imp 2501 2518
imp 2519 89
imp 2520 89
imp 2484 2521
imp 2522 89
imp 2523 89
imp 248 2524
imp 2525 89
imp 2526 89
imp 232 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2480 2541
all 2542
all 2543
v n19
* 17 2545
+ 2546 892
s 2547
+ 2548 1
= 2549 297
imp 2550 89
all 2551
imp 2552 89
+ 302 2547
= 262 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
* 5 2545
+ 17 2562
s 2563
+ 2564 1
= 2565 316
imp 2566 89
all 2567
imp 2568 89
+ 321 2563
= 278 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 2561 2578
imp 2579 89
imp 287 2580
imp 271 2581
imp 888 2582
all 2583
all 2584
all 2585
imp 2586 970
imp 2587 89
imp 2588 89
imp 248 2589
imp 2590 89
imp 2591 89
imp 232 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 995 2582
all 2607
all 2608
all 2609
* 255 1829
+ 2611 1001
s 2612
+ 2613 1
= 2614 1007
imp 2615 89
all 2616
imp 2617 89
+ 1012 2612
= 127 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
* 278 1829
+ 255 2627
s 2628
+ 2629 1
= 2630 1026
imp 2631 89
all 2632
imp 2633 89
+ 1031 2628
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 2642 89
imp 2626 2643
imp 2644 89
imp 2645 89
imp 2610 2646
imp 2647 89
imp 2648 89
imp 248 2649
imp 2650 89
imp 2651 89
imp 232 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2606 2666
all 2667
all 2668
all 2669
spec 1068 262 1266
spec 2670 255 2671
spec 2544 1 2672
spec 2417 17 2673
spec 2330 5 2674
mp 1823 2675 1266
subst 2207 2210 112 1266 2676
subst 2154 2155 127 1266 2677
mp 2090 2091 2678
intro 2679
mp 2027 1266 2680
intro 2681
gen 2682
mp 1825 1975 2683
intro 2684
dne 2685
intro 2686
mp 1484 1266 1266
intro 2688
intro 2689
mp 1486 1266 2690
intro 2691
dne 2692
mp 1484 2687 2693
intro 2694
mp 1481 1266 1266
intro 2696
intro 2697
mp 1486 1266 2698
intro 2699
dne 2700
mp 1481 2695 2701
intro 2702
mp 1487 1266 1266
intro 2704
intro 2705
mp 1489 1266 2706
intro 2707
dne 2708
mp 1487 2703 2709
intro 2710
mp 1477 1266 1266
intro 2712
intro 2713
mp 1489 1266 2714
intro 2715
dne 2716
mp 1477 2711 2717
intro 2718
mp 1490 1266 1266
intro 2720
intro 2721
mp 1492 1266 2722
intro 2723
dne 2724
mp 1490 2719 2725
intro 2726
mp 1474 1266 1266
intro 2728
intro 2729
mp 1492 1266 2730
intro 2731
dne 2732
mp 1474 2727 2733
intro 2734
mp 1493 2735 1266
mp 1787 1266 2736
intro 2737
gen 2738
mp 1495 1266 2739
intro 2740
dne 2741
mp 1691 1266 2742
intro 2743
gen 2744
mp 1498 1638 2745
intro 2746
dne 2747
mp 1339 1266 2748
intro 2749
imp 254 928
all 2751
all 2752
all 2753
= 951 219
imp 2755 89
all 2756
imp 2757 89
+ 224 278
= 127 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
= 934 235
imp 2767 89
all 2768
imp 2769 89
+ 240 255
= 17 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2770 2776
imp 2777 89
imp 2778 89
imp 2766 2779
imp 2780 89
imp 2781 89
imp 2754 2782
imp 2783 89
imp 2784 89
imp 248 2785
imp 2786 89
imp 2787 89
imp 232 2788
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
imp 2799 89
all 2800
imp 2801 89
spec 1337 0 1266
imp 254 1312
all 2804
all 2805
all 2806
= 934 219
imp 2808 89
all 2809
imp 2810 89
+ 224 255
= 127 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
= 951 235
imp 2820 89
all 2821
imp 2822 89
+ 240 278
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 2831 89
imp 2819 2832
imp 2833 89
imp 2834 89
imp 2807 2835
imp 2836 89
imp 2837 89
imp 248 2838
imp 2839 89
imp 2840 89
imp 232 2841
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
imp 2852 89
all 2853
imp 2854 89
= 1 17
refl 5
law 2857
subst 2856 5 0 1266 2858
imp 2766 339
imp 2860 89
imp 2861 89
imp 2807 2862
imp 2863 89
imp 2864 89
imp 248 2865
imp 2866 89
imp 2867 89
imp 232 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
= 1 5
= 8 51
imp 2884 89
all 2885
imp 2886 89
spec 214 1 1266
spec 213 51 2888
+ 486 1
* 51 51
= 2890 2891
imp 2892 89
all 2893
imp 2894 89
spec 1103 1 1266
spec 1102 51 2896
= 1147 2891
= 486 1
= 1097 5
imp 2900 89
all 2901
imp 2902 89
imp 2899 2903
spec 110 1147 1266
spec 2904 2891 2905
= 1 2891
spec 56 51 1266
refl 2891
law 2909
subst 2907 2891 51 2908 2910
= 1152 51
* 0 0
* 127 2913
+ 2914 51
= 2915 1
+ 0 51
spec 3 51 1266
= 2915 1188
* 112 2913
= 2914 1
* 112 0
mul0 112
law 2923
= 2914 1155
mul0 0
law 2926
refl 2920
law 2928
subst 2925 2913 0 2927 2929
subst 2921 2922 0 2924 2930
+ 2920 51
refl 2932
law 2933
subst 2919 2920 0 2931 2934
subst 2916 2917 51 2918 2935
subst 2912 0 5 2859 2936
subst 2899 1272 51 2937 1266
subst 2899 51 2891 2911 2938
mp 2898 2906 2939
mp 2895 2897 2940
mp 2887 2889 2941
+ 2891 1
= 2943 486
imp 2944 89
all 2945
imp 2946 89
imp 2947 377
spec 1103 51 1266
spec 2948 1 2949
= 2891 1147
= 2891 1
= 2943 5
imp 2953 89
all 2954
imp 2955 89
imp 2952 2956
spec 110 2891 1266
spec 2957 1147 2958
= 1 486
refl 1147
law 2961
subst 2960 1147 51 2938 2962
subst 2952 51 1147 2963 2908
mp 2951 2959 2964
mp 2947 2950 2965
mp 377 2942 2966
refl 1
law 2968
subst 2883 1 51 2967 2969
+ 1275 291
s 2971
+ 2972 1
= 2973 297
imp 2974 89
all 2975
imp 2976 89
+ 302 2971
= 262 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 1308
imp 2986 89
imp 287 2987
imp 271 2988
imp 254 2989
all 2990
all 2991
all 2992
imp 2993 342
imp 2994 89
imp 2995 89
imp 248 2996
imp 2997 89
imp 2998 89
imp 232 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
spec 363 127 1266
spec 3013 112 3014
subst 2882 51 1 2970 3015
subst 2855 0 5 2859 3016
mp 2802 2803 3017
intro 3018
mp 1339 1266 3019
intro 3020
mp 1470 2750 3021
intro 3022
dne 3023
intro 3024
gen 3025
intro 3026
* 278 486
+ 3028 51
= 1147 3029
imp 1734 1235
imp 3031 89
imp 3032 89
imp 248 3033
imp 3034 89
imp 3035 89
imp 232 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3030 3053
all 3054
imp 1474 3055
spec 3056 1 1266
imp 121 186
imp 866 3058
spec 1456 5 1457
spec 3059 17 3060
mp 525 3061 1266
= 250 6
imp 3063 89
all 3064
imp 3065 89
imp 3066 121
spec 400 5 1266
spec 3067 17 3068
mp 727 3069 1266
mp 521 3062 3070
mp 569 3057 3071
intro 3072
gen 3073
mp 1426 3027 3074
intro 3075
gen 3076
intro 3077
gen 3078
mp 1435 1468 3079
mp 1344 1432 3080
intro 3081
intro 3082
gen 3083
gen 3084
mp 1265 1270 3085
intro 3086
= 127 193
imp 3088 89
all 3089
spec 484 112 1266
= 233 216
imp 3092 89
all 3093
imp 3094 89
= 217 5
imp 3096 89
all 3097
imp 3098 89
imp 3099 377
imp 3095 3100
imp 108 377
imp 373 3102
all 3103
spec 125 51 1266
spec 3104 216 3105
spec 3101 112 3106
= 2 51
imp 3108 89
all 3109
imp 3110 89
imp 97 368
spec 175 0 1266
spec 3112 51 3113
spec 97 51 1266
mp 3111 3114 3115
mp 3095 3107 3116
mp 1143 3117 1266
mp 506 3091 3118
= 1480 127
imp 3120 1485
imp 3121 89
imp 3122 89
imp 1477 3123
imp 3124 89
imp 3125 89
imp 1474 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
* 278 112
= 147 3135
imp 3136 89
all 3137
* 146 146
+ 3139 1
* 3135 3135
= 3140 3141
imp 3142 89
all 3143
imp 3144 89
+ 3141 1
= 3146 486
imp 3147 89
all 3148
imp 3149 89
+ 3135 1
= 3151 5
imp 3152 89
all 3153
imp 3154 89
imp 3150 3155
spec 1103 148 1266
spec 3156 146 3157
* 1499 1096
+ 3159 1
= 3160 3141
imp 3161 89
all 3162
imp 3163 89
= 3140 3159
imp 3165 89
all 3166
imp 3167 89
* 1510 1144
= 3146 3169
imp 3170 89
all 3171
imp 3172 89
+ 3169 1
= 3174 5
imp 3175 89
all 3176
imp 3177 89
= 3146 5
imp 3179 89
all 3180
imp 3181 89
imp 3178 3182
imp 3173 3183
* 255 127
* 3185 3185
+ 3186 1
= 3187 17
imp 3188 89
all 3189
imp 3190 89
= 3187 5
imp 3192 89
all 3193
imp 3194 89
imp 108 3195
imp 3191 3196
all 3197
* 1144 486
* 148 148
spec 125 3200 1266
spec 3198 3199 3201
spec 3184 3139 3202
= 3200 3199
= 3139 1
imp 3205 3182
spec 110 3200 1266
spec 3206 3199 3207
* 5 1144
* 5 3209
= 1 3159
= 3159 1
* 5 112
* 5 3213
* 112 3214
* 17 127
* 17 3216
* 127 3217
= 3218 1
* 112 3213
* 5 3220
* 127 3216
* 17 3222
= 3223 70
= 3222 1
* 3213 112
* 3216 1
* 17 1155
= 3227 3228
* 148 1
* 112 59
= 3230 3231
all 3232
spec 86 5 1266
spec 3233 112 3234
spec 3229 112 3235
* 148 112
* 146 127
* 1 127
= 3238 3239
= 1155 3239
spec 66 112 1266
spec 3241 5 3242
refl 3237
law 3244
subst 3240 148 3213 3243 3245
= 1 3238
* 146 1
* 127 70
= 3248 3249
* 278 5
* 3251 1
* 278 59
= 3252 3253
all 3254
spec 86 112 1266
spec 3255 5 3256
spec 3250 112 3257
subst 3247 3237 3220 3258 3245
subst 3225 3237 3226 3246 3259
subst 3225 3226 3209 3236 3260
refl 3221
law 3262
subst 3224 3220 3209 3261 3263
* 3213 3213
spec 3229 3213 3235
* 148 3213
* 146 3216
* 1 3216
= 3268 3269
refl 3267
law 3271
subst 3270 148 3213 3243 3272
= 1 3268
spec 3250 3213 3257
subst 3274 3267 3215 3275 3272
subst 3219 3267 3265 3273 3276
subst 3219 3265 3221 3266 3277
subst 3219 3221 3210 3264 3278
* 112 1271
* 127 1096
* 127 3281
= 3282 1155
= 3281 1
* 5 148
* 17 146
= 3286 70
refl 3285
law 3288
subst 3287 148 3213 3243 3289
* 3213 5
spec 3229 5 3235
* 148 5
* 146 17
* 1 17
= 3294 3295
refl 3293
law 3297
subst 3296 148 3213 3243 3298
= 1 3294
spec 3250 5 3257
subst 3300 3293 1271 3301 3298
subst 3284 3293 3291 3299 3302
subst 3284 3291 3285 3292 3303
subst 3284 3285 3214 3290 3304
refl 3280
law 3306
subst 3283 1271 3214 3305 3307
* 1499 1
* 127 1155
= 3309 3310
spec 3255 112 3256
spec 3311 486 3312
subst 3212 3280 3215 3308 3313
subst 3212 3215 3210 3279 3314
refl 3199
law 3316
subst 3211 3199 3210 3315 3317
* 3216 3216
= 3319 1
subst 3320 3221 3210 3264 3266
* 3213 148
* 3216 146
= 3323 3227
refl 3322
law 3325
subst 3324 148 3213 3243 3326
* 1 146
= 3139 3328
refl 3200
law 3330
subst 3329 148 3213 3243 3331
subst 3205 3322 3265 3327 3332
subst 3205 3265 3210 3321 3333
subst 3205 3210 3199 3318 3334
mp 3204 3208 3335
mp 3168 3203 3336
+ 3159 3281
+ 3338 1511
+ 3339 1
= 3340 3141
imp 3341 89
all 3342
imp 3343 89
= 3160 3339
imp 3345 89
all 3346
imp 3347 89
* 278 1144
+ 3169 3349
+ 3350 1547
= 3174 3351
imp 3352 89
all 3353
imp 3354 89
+ 3351 1
= 3356 5
imp 3357 89
all 3358
imp 3359 89
imp 3360 3178
imp 3355 3361
* 1546 1499
+ 3363 1
= 3364 17
imp 3365 89
all 3366
imp 3367 89
= 3364 5
imp 3369 89
all 3370
imp 3371 89
imp 108 3372
imp 3368 3373
all 3374
+ 3199 1271
+ 3376 1500
spec 125 3199 1266
spec 3375 3377 3378
spec 3362 3139 3379
+ 1271 1500
+ 3199 3381
= 3382 3377
spec 3346 3381 1266
+ 3281 1511
+ 3159 3385
= 3386 1
+ 3210 112
+ 3214 3388
+ 51 3389
= 1 3339
= 3339 1
+ 3214 3210
+ 51 112
+ 3393 3394
* 17 1499
* 17 3396
+ 3217 3397
+ 51 127
+ 3398 3399
= 3400 1
+ 51 3388
+ 3214 3402
+ 3217 233
+ 3217 1
+ 51 3405
= 3404 3406
* 112 278
* 112 3408
+ 3409 8
+ 3409 1
+ 5 3411
= 3410 3412
all 3413
spec 34 3214 1266
spec 3414 51 3415
spec 3407 3388 3416
+ 3210 3394
+ 3214 3418
+ 3397 3399
+ 3217 3420
= 3421 3405
+ 3397 233
+ 3397 1
+ 51 3424
= 3423 3425
* 112 1510
* 112 3427
+ 3428 8
+ 3428 1
+ 5 3430
= 3429 3431
all 3432
spec 34 3210 1266
spec 3433 51 3434
spec 3426 112 3435
refl 3419
law 3437
subst 3422 3418 3402 3436 3438
+ 3398 1
+ 3217 3424
= 3440 3441
+ 3409 5
+ 3443 1
= 3444 3410
all 3445
spec 23 3214 1266
spec 3446 3210 3447
spec 3442 3394 3448
subst 3401 3419 3403 3439 3449
subst 3401 3403 3390 3417 3450
+ 3393 1500
+ 3398 1511
= 3453 3440
+ 1 127
= 128 3455
spec 15 112 1266
spec 3456 51 3457
refl 3452
law 3459
subst 3454 1500 3394 3458 3460
+ 1 1511
= 3339 3462
= 3338 1
+ 3210 3214
+ 1 3397
= 3424 3466
spec 15 3210 1266
spec 3467 3214 3468
+ 3210 1271
+ 3397 3281
= 3471 3424
refl 3470
law 3473
subst 3472 1271 3214 3305 3474
+ 1 3281
= 3338 3476
refl 3376
law 3478
subst 3477 3199 3210 3315 3479
subst 3464 3470 3465 3475 3480
subst 3464 3465 3393 3469 3481
refl 3377
law 3483
subst 3463 3376 3393 3482 3484
subst 3392 3452 3395 3461 3485
subst 3392 3395 3390 3451 3486
subst 3391 3377 3390 3487 3484
+ 3214 112
+ 51 3489
+ 3210 3490
+ 3217 127
+ 51 3492
+ 3397 3493
= 3494 1
+ 3210 3489
+ 51 3496
+ 3397 3492
+ 51 3498
= 3499 233
+ 3397 3405
= 3501 3441
spec 3433 3214 3434
spec 3502 112 3503
refl 3497
law 3505
subst 3500 3496 3389 3504 3506
spec 3426 3489 3435
subst 3495 3497 3390 3507 3508
+ 3210 3381
+ 3397 3385
= 3511 3424
= 3385 1
+ 3214 3394
spec 3407 112 3416
+ 3214 1500
+ 3217 1511
= 3517 3405
refl 3516
law 3519
subst 3518 1500 3394 3458 3520
= 3385 3462
refl 3381
law 3523
subst 3522 1271 3214 3305 3524
subst 3513 3516 3514 3521 3525
subst 3513 3514 3490 3515 3526
refl 3510
law 3528
subst 3512 3381 3490 3527 3529
+ 1 3385
= 3386 3531
refl 3382
law 3533
subst 3532 3199 3210 3315 3534
subst 3387 3510 3491 3530 3535
subst 3387 3491 3390 3509 3536
subst 3387 3390 3377 3488 3537
mp 3383 3384 3538
intro 3539
mp 3348 3380 3540
= 3377 3139
imp 3392 3360
spec 110 3377 1266
spec 3543 3139 3544
= 1 3141
= 3141 1
= 3169 1
* 1500 1272
+ 3281 51
* 1511 3550
= 3551 1
+ 51 3214
* 3394 3553
+ 51 3217
* 3399 3555
= 3556 1
+ 3553 3388
+ 3555 1
= 3559 3406
+ 51 5
+ 3561 1
+ 51 8
= 3562 3563
all 3564
spec 23 51 1266
spec 3565 3214 3566
spec 3560 3388 3567
* 51 3553
* 112 3553
+ 3569 3570
* 51 3555
* 127 3555
+ 3572 3573
= 3574 1
+ 3553 3570
+ 3555 3573
= 3577 3559
= 3573 1
+ 112 3210
spec 3456 3210 3457
* 112 51
+ 3582 3215
* 127 51
+ 3584 3218
= 3585 1
+ 112 3215
+ 127 3218
= 3588 128
refl 3587
law 3590
subst 3589 3215 3210 3279 3591
+ 1 3218
= 3585 3593
spec 53 112 1266
refl 3583
law 3596
subst 3594 3582 112 3595 3597
subst 3586 3587 3580 3592 3598
* 127 233
+ 3584 1155
= 3600 3601
* 278 8
+ 3251 1479
= 3603 3604
all 3605
spec 74 112 1266
spec 3606 51 3607
spec 3602 3214 3608
subst 3579 3583 3580 3599 3609
subst 3579 3580 3388 3581 3610
refl 3576
law 3612
subst 3578 3570 3388 3611 3613
+ 1 3573
= 3574 3615
= 3572 1
* 51 3214
+ 2891 3618
* 51 3217
+ 2891 3620
= 3621 1
+ 51 3618
+ 51 3620
= 3624 233
spec 56 3214 1266
refl 3623
law 3627
subst 3625 3618 3214 3626 3628
+ 1 3620
= 3621 3630
refl 3619
law 3632
subst 3631 2891 51 2908 3633
subst 3622 3623 3553 3629 3634
* 51 233
+ 2891 55
= 3636 3637
* 51 8
+ 234 55
= 3639 3640
all 3641
spec 74 51 1266
spec 3642 51 3643
spec 3638 3214 3644
subst 3617 3619 3553 3635 3645
refl 3571
law 3647
subst 3616 3569 3553 3646 3648
subst 3575 3576 3558 3614 3649
* 3399 1
+ 55 1155
= 3651 3652
* 3561 1
+ 55 59
= 3654 3655
all 3656
spec 80 51 1266
spec 3657 112 3658
spec 3653 3553 3659
subst 3557 3571 3558 3650 3660
subst 3557 3558 3390 3568 3661
* 3394 1272
* 3399 3550
= 3664 3651
= 3550 1
+ 3214 51
+ 1 3217
= 3405 3668
spec 15 3214 1266
spec 3669 51 3670
= 3550 1188
refl 1272
law 3673
subst 3672 1271 3214 3305 3674
subst 3666 3667 3553 3671 3675
refl 3663
law 3677
subst 3665 1272 3553 3676 3678
* 1 3550
= 3551 3680
refl 3549
law 3682
subst 3681 1500 3394 3458 3683
subst 3552 3663 3554 3679 3684
subst 3552 3554 3390 3662 3685
subst 3552 3390 3377 3488 3686
* 1 1144
= 3688 3551
= 1 1510
refl 1499
law 3691
subst 3690 1499 1500 1266 3692
* 1511 1
= 3694 3551
= 1 1144
refl 1096
law 3697
subst 3696 1096 1272 1266 3698
subst 3695 1272 1096 3699 3683
subst 3689 1500 1499 3693 3700
subst 3548 3549 3377 3687 3701
= 1 3169
* 278 3409
= 3704 1
* 278 3408
* 112 3706
= 3707 386
= 3706 1
* 3216 127
* 3408 1
* 112 1479
= 3711 3712
* 127 5
* 3714 1
* 127 59
= 3715 3716
all 3717
spec 86 17 1266
spec 3718 127 3719
spec 3713 127 3720
* 3135 278
= 3722 1158
= 1479 1158
spec 66 127 1266
spec 3724 17 3725
refl 3238
law 3727
subst 3723 146 3216 3726 3728
= 1 3722
* 3135 1
* 278 386
= 3731 3732
* 2209 1
* 255 59
= 3734 3735
all 3736
spec 86 127 1266
spec 3737 17 3738
spec 3733 127 3739
subst 3730 3238 3222 3740 3728
subst 3709 3238 3710 3729 3741
subst 3709 3710 3396 3721 3742
refl 3223
law 3744
subst 3708 3222 3396 3743 3745
spec 3713 3216 3720
* 3135 3408
* 1 3408
= 3748 3749
refl 3268
law 3751
subst 3750 146 3216 3726 3752
= 1 3748
spec 3733 3216 3739
subst 3754 3268 3218 3755 3752
subst 3705 3268 3319 3753 3756
subst 3705 3319 3223 3747 3757
subst 3705 3223 3397 3746 3758
* 278 3349
= 3760 1479
= 3349 1
* 112 3135
= 3763 386
refl 3286
law 3765
subst 3764 146 3216 3726 3766
* 3216 17
spec 3713 17 3720
* 3135 112
* 1 112
= 3770 3771
refl 3294
law 3773
subst 3772 146 3216 3726 3774
= 1 3770
spec 3733 17 3739
subst 3776 3294 3281 3777 3774
subst 3762 3294 3768 3775 3778
subst 3762 3768 3286 3769 3779
subst 3762 3286 3217 3767 3780
refl 3282
law 3782
subst 3761 3281 3217 3781 3783
* 1510 1
* 278 1479
= 3785 3786
spec 3737 127 3738
spec 3787 1096 3788
subst 3548 3282 3218 3784 3789
subst 3548 3218 3397 3759 3790
refl 3159
law 3792
subst 3703 3159 3397 3791 3793
* 3408 3408
= 3795 1
subst 3796 3223 3397 3746 3747
* 3408 3135
= 3798 3711
refl 3323
law 3800
subst 3799 146 3216 3726 3801
* 1 3135
= 3141 3803
refl 3139
law 3805
subst 3804 146 3216 3726 3806
subst 3547 3323 3319 3802 3807
subst 3547 3319 3397 3797 3808
subst 3547 3397 3159 3794 3809
subst 3547 3159 3377 3702 3810
subst 3546 3139 3377 3811 3806
mp 3542 3545 3812
mp 3344 3541 3813
mp 3164 3337 3814
mp 3145 3158 3815
= 1518 278
= 1521 127
imp 3818 89
imp 3817 3819
imp 3820 89
imp 3821 89
imp 1515 3822
imp 3823 89
imp 3824 89
imp 1899 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
* 255 112
= 128 3834
imp 3835 89
all 3836
+ 1499 1
* 3834 3834
= 3838 3839
imp 3840 89
all 3841
imp 3842 89
+ 1510 1
= 3844 486
imp 3845 89
all 3846
imp 3847 89
+ 278 1
= 3849 5
imp 3850 89
all 3851
imp 3852 89
imp 3848 3853
* 278 17
spec 1103 112 1266
spec 3854 3855 3856
+ 3349 51
+ 3858 1
= 3859 3839
imp 3860 89
all 3861
imp 3862 89
= 3838 3858
imp 3864 89
all 3865
imp 3866 89
* 255 1499
+ 3868 51
= 3844 3869
imp 3870 89
all 3871
imp 3872 89
+ 3869 1
= 3874 5
imp 3875 89
all 3876
imp 3877 89
= 3844 5
imp 3879 89
all 3880
imp 3881 89
imp 3878 3882
imp 3873 3883
* 3855 3855
+ 1546 1
= 3886 17
imp 3887 89
all 3888
imp 3889 89
= 3886 5
imp 3891 89
all 3892
imp 3893 89
imp 108 3894
imp 3890 3895
all 3896
spec 125 1144 1266
spec 3897 3550 3898
spec 3884 3885 3899
= 1144 3550
= 1499 1
imp 3902 3882
spec 110 1144 1266
spec 3903 3550 3904
mp 3901 3905 1266
mp 3867 3900 3906
* 1546 1144
+ 3908 1
= 3909 3839
imp 3910 89
all 3911
imp 3912 89
= 3859 3908
imp 3914 89
all 3915
imp 3916 89
* 1583 1499
= 3874 3918
imp 3919 89
all 3920
imp 3921 89
+ 3918 1
= 3923 5
imp 3924 89
all 3925
imp 3926 89
imp 3927 3878
imp 3922 3928
* 262 1510
+ 3930 51
+ 3931 1
= 3932 17
imp 3933 89
all 3934
imp 3935 89
= 3932 5
imp 3937 89
all 3938
imp 3939 89
imp 108 3940
imp 3936 3941
all 3942
* 1510 1096
spec 125 3550 1266
spec 3943 3944 3945
spec 3929 3885 3946
* 5 1499
= 3874 3948
imp 3949 89
all 3950
imp 3951 89
= 1 1546
refl 1510
law 3954
subst 3953 1510 1511 1266 3955
+ 3281 1096
* 1511 1096
+ 3349 1144
= 3959 1
+ 1096 3217
* 1547 1144
= 1 3962
= 3962 1
* 3399 1096
+ 51 278
* 3966 1144
= 3967 1
* 51 1096
+ 3969 3281
* 51 1144
+ 3971 3349
= 3972 1
+ 1096 3281
+ 1144 3349
+ 1144 1
= 3975 3976
refl 3974
law 3978
subst 3977 3281 3217 3781 3979
+ 1 3349
= 3972 3981
spec 56 1096 1266
refl 3970
law 3984
subst 3982 3969 1096 3983 3985
subst 3973 3974 3961 3980 3986
* 3966 1
+ 55 1479
= 3988 3989
spec 3657 127 3658
spec 3990 1096 3991
subst 3968 3970 3961 3987 3992
= 3962 3688
+ 1 278
= 3849 3995
spec 15 127 1266
spec 3996 51 3997
refl 3958
law 3999
subst 3994 1511 3399 3998 4000
subst 3964 3965 3961 3993 4001
subst 3963 3958 3961 4002 4000
+ 3217 1096
+ 1 3409
= 3411 4005
spec 15 3217 1266
spec 4006 1096 4007
+ 1 1144
= 3959 4009
refl 3957
law 4011
subst 4010 3281 3217 3781 4012
subst 3960 4004 3961 4008 4013
subst 3960 3961 3958 4003 4014
= 233 1144
imp 4016 89
all 4017
imp 4018 89
+ 3349 1
= 4020 3349
imp 4021 89
all 4022
imp 4023 89
+ 3868 1
= 4025 3868
imp 4026 89
all 4027
imp 4028 89
+ 3868 5
= 3874 4030
imp 4031 89
all 4032
imp 4033 89
imp 377 4034
imp 4029 4035
+ 3930 1
= 4037 3930
imp 4038 89
all 4039
imp 4040 89
+ 3930 17
+ 4042 1
+ 3930 5
= 4043 4044
imp 4045 89
all 4046
imp 4047 89
imp 108 4048
imp 4041 4049
all 4050
* 290 1546
+ 4052 1
= 4053 112
imp 4054 89
all 4055
imp 4056 89
+ 4052 17
+ 4058 1
= 4059 135
imp 4060 89
all 4061
imp 4062 89
imp 108 4063
imp 4057 4064
all 4065
all 4066
spec 144 3281 1266
spec 4067 3281 4068
spec 4051 51 4069
spec 4036 1096 4070
spec 92 3281 1266
mp 4024 4071 4072
= 233 3714
imp 4074 89
all 4075
imp 4076 89
imp 377 4077
imp 506 4078
spec 384 17 1266
spec 4079 17 4080
mp 636 4081 1266
mp 636 4082 1266
mp 4019 4073 4083
subst 3878 3957 3958 4015 4084
subst 3952 1511 1510 3956 4085
mp 3917 3947 4086
= 3944 3885
= 3908 1
imp 4089 3927
spec 110 3944 1266
spec 4090 3885 4091
* 17 1510
* 17 4093
= 1 3839
= 3839 1
* 17 278
* 4097 4097
* 112 255
* 4099 4099
= 4100 1
* 278 4097
* 17 4102
* 255 4099
* 112 4104
= 4105 386
= 4104 1
* 4097 278
* 4099 1
* 112 1517
= 4109 4110
spec 3718 278 3719
spec 4111 278 4112
* 3855 278
* 3834 255
= 4115 1482
= 1517 1482
spec 66 278 1266
spec 4117 17 4118
refl 4114
law 4120
subst 4116 3855 4097 4119 4121
= 1 4115
* 3834 1
* 255 386
= 4124 4125
* 262 5
* 4127 1
* 262 59
= 4128 4129
all 4130
spec 86 278 1266
spec 4131 17 4132
spec 4126 278 4133
subst 4123 4114 4102 4134 4121
subst 4107 4114 4108 4122 4135
subst 4107 4108 4093 4113 4136
refl 4103
law 4138
subst 4106 4102 4093 4137 4139
spec 4111 4097 4112
subst 4101 4103 4094 4140 4141
* 4097 3855
* 4099 3834
= 4144 4109
refl 4143
law 4146
subst 4145 3855 4097 4119 4147
* 1 3834
= 3839 4149
refl 3885
law 4151
subst 4150 3855 4097 4119 4152
subst 4096 4143 4098 4148 4153
subst 4096 4098 4094 4142 4154
subst 4095 3885 4094 4155 4152
* 17 4097
* 278 4157
* 112 4099
* 255 4159
= 4160 1
* 3855 4097
* 3834 4099
* 1 4099
= 4163 4164
refl 4162
law 4166
subst 4165 3855 4097 4119 4167
= 1 4163
spec 4126 4097 4133
subst 4169 4162 4158 4170 4167
subst 4161 4162 4098 4168 4171
subst 4161 4098 4103 4141 4172
subst 4161 4103 4094 4140 4173
* 278 1096
* 278 4175
* 255 1144
* 255 4177
= 4178 1517
= 4177 1
* 17 3855
* 112 3834
= 4182 386
refl 4181
law 4184
subst 4183 3855 4097 4119 4185
* 4097 17
spec 4111 17 4112
* 3855 17
* 3834 112
= 4190 3771
refl 4189
law 4192
subst 4191 3855 4097 4119 4193
= 1 4190
spec 4126 17 4133
subst 4195 4189 4175 4196 4193
subst 4180 4189 4187 4194 4197
subst 4180 4187 4181 4188 4198
subst 4180 4181 4157 4186 4199
refl 4176
law 4201
subst 4179 4175 4157 4200 4202
* 1546 1
* 255 1517
= 4204 4205
spec 4131 278 4132
spec 4206 1096 4207
subst 4089 4176 4158 4203 4208
subst 4089 4158 4094 4174 4209
subst 4089 4094 3885 4156 4210
mp 4088 4092 4211
mp 3913 4087 4212
mp 3863 3907 4213
mp 3843 3857 4214
= 7 255
imp 4216 89
all 4217
imp 4218 89
= 1554 255
= 1557 278
imp 4221 89
imp 4220 4222
imp 4223 89
imp 4224 89
imp 1551 4225
imp 4226 89
imp 4227 89
imp 4219 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 1096 1514
+ 2208 1517
= 4238 278
+ 17 1520
= 4240 127
imp 4241 89
imp 4239 4242
imp 4243 89
imp 4244 89
imp 4237 4245
imp 4246 89
imp 4247 89
imp 1899 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
spec 4234 5 1266
spec 4251 1 1266
+ 5 278
s 4256
+ 4257 1
+ 127 278
= 4258 4259
imp 4260 89
all 4261
imp 4262 89
s 18
+ 4264 1
= 4265 618
imp 4266 89
all 4267
imp 4268 89
imp 4269 654
spec 1117 1 1266
spec 1116 112 4271
spec 4270 127 4272
+ 278 255
= 7 4274
imp 4275 89
all 4276
imp 4277 89
* 17 112
+ 112 4279
* 112 127
+ 127 4281
= 4282 1
= 272 1
* 262 127
= 4285 1
spec 3996 1 3997
= 1 618
refl 128
law 4289
subst 4288 128 3834 1266 4290
subst 4286 128 3455 4287 4291
= 272 3239
= 1 262
refl 255
law 4295
subst 4294 255 168 1266 4296
refl 449
law 4298
subst 4293 168 255 4297 4299
subst 4284 3834 3455 4292 4300
+ 4279 112
= 1 272
+ 51 17
* 4304 112
* 3394 127
= 4306 1
spec 3456 4279 3457
+ 218 4279
* 51 127
+ 4310 4281
+ 1 4281
= 4311 4312
spec 56 112 1266
refl 4309
law 4315
subst 4313 218 112 4314 4316
* 3394 1
+ 55 386
= 4318 4319
spec 3657 17 3658
spec 4320 112 4321
subst 4307 4309 4280 4317 4322
subst 4307 4280 4302 4308 4323
= 249 1
+ 1 112
= 113 4326
spec 15 17 1266
spec 4327 51 4328
= 1 1500
= 1500 1
+ 17 0
s 4332
+ 112 0
s 4334
= 4335 193
add0 17
law 4337
refl 4333
law 4339
subst 4336 4332 17 4338 4340
addS 17 0
law 4342
subst 4331 4333 168 4341 4343
refl 1145
law 4345
subst 4330 1145 168 4344 4346
subst 4325 1145 4304 4329 4347
subst 4293 168 4304 4348 4299
subst 4284 4305 4302 4324 4349
subst 4303 449 4302 4350 4299
subst 4283 4302 449 4351 4308
subst 4283 449 3455 4301 4352
= 1 4282
refl 4280
law 4355
subst 4354 4280 4302 4308 4356
* 127 278
+ 4358 278
s 4359
+ 4360 1
= 4361 5
imp 4362 89
all 4363
imp 4364 89
+ 127 112
+ 112 127
spec 3996 112 3997
= 128 127
imp 4369 89
all 4370
imp 4371 89
s 4281
+ 4373 1
= 4374 278
imp 4375 89
all 4376
imp 4377 89
s 4358
+ 4379 1
= 4380 255
imp 4381 89
all 4382
imp 4383 89
+ 255 5
= 4361 4385
imp 4386 89
all 4387
imp 4388 89
imp 3853 4389
imp 4384 4390
* 278 255
s 4392
+ 4393 1
= 4394 262
imp 4395 89
all 4396
imp 4397 89
+ 4392 17
s 4399
+ 4400 1
+ 262 5
= 4401 4402
imp 4403 89
all 4404
imp 4405 89
imp 108 4406
imp 4398 4407
all 4408
* 255 262
s 4410
+ 4411 1
= 4412 112
imp 4413 89
all 4414
imp 4415 89
+ 4410 17
s 4417
+ 4418 1
= 4419 135
imp 4420 89
all 4421
imp 4422 89
imp 108 4423
imp 4416 4424
all 4425
all 4426
spec 1129 4279 1266
spec 4427 127 4428
spec 4409 112 4429
spec 4391 112 4430
* 4281 4281
s 4432
+ 4433 1
= 4434 1510
imp 4435 89
all 4436
imp 4437 89
* 4358 4358
s 4439
+ 4440 1
= 4441 486
imp 4442 89
all 4443
imp 4444 89
= 4380 5
imp 4446 89
all 4447
imp 4448 89
imp 4445 4449
spec 1138 4279 1266
spec 4450 127 4451
= 7 1546
imp 4453 89
all 4454
imp 4455 89
* 1096 1144
* 4279 4279
* 1144 1499
= 4459 1
* 17 1144
* 17 4461
= 1 4432
= 4432 1
* 112 4279
* 17 4465
* 127 4281
* 112 4467
= 4468 386
= 4467 1
* 4279 112
* 4281 1
* 112 1155
= 4472 4473
spec 3718 112 3719
spec 4474 112 4475
* 495 112
* 127 112
* 4478 127
= 4479 3239
spec 3241 17 3242
refl 4477
law 4482
subst 4480 495 4279 4481 4483
= 1 4479
* 4478 1
* 127 386
= 4486 4487
spec 3255 17 3256
spec 4488 112 4489
subst 4485 4477 4465 4490 4483
subst 4470 4477 4471 4484 4491
subst 4470 4471 4461 4476 4492
refl 4466
law 4494
subst 4469 4465 4461 4493 4495
spec 4474 4279 4475
subst 4464 4466 4462 4496 4497
refl 4458
law 4499
subst 4463 4458 4462 4498 4500
* 1144 1
* 112 386
= 4502 4503
spec 3718 17 3719
spec 4504 1144 4505
subst 4460 4462 4458 4501 4506
* 1499 1510
s 4508
+ 4509 1
= 4510 5
imp 4511 89
all 4512
imp 4513 89
s 3349
s 3868
= 4516 1
subst 3690 1499 3858 1266 3692
+ 51 3409
= 1 3869
= 3869 1
+ 3409 51
* 127 255
* 127 4523
+ 4524 1
+ 1 4524
= 4525 4526
spec 15 3409 1266
spec 4527 51 4528
= 3869 1188
= 3868 1
* 127 3185
= 4532 1155
spec 4117 112 4118
refl 3763
law 4535
subst 4533 3135 3408 4534 4536
* 3408 112
* 4523 1
* 127 1517
= 4539 4540
spec 3255 278 3256
spec 4541 112 4542
* 3185 127
= 4544 3239
refl 3770
law 4546
subst 4545 3135 3408 4534 4547
= 1 4544
* 3185 1
* 255 1155
= 4550 4551
spec 4131 112 4132
spec 4552 112 4553
subst 4549 3770 3349 4554 4547
subst 4531 3770 4538 4548 4555
subst 4531 4538 3763 4543 4556
subst 4531 3763 3409 4537 4557
refl 3858
law 4559
subst 4530 3349 3409 4558 4560
subst 4521 4522 4519 4529 4561
subst 4520 3858 4519 4562 4560
s 3409
+ 4524 51
= 1 4565
= 4565 1
+ 3409 0
s 4568
+ 4524 0
s 4570
= 4571 193
add0 3409
law 4573
refl 4569
law 4575
subst 4572 4568 3409 4574 4576
addS 3409 0
law 4578
subst 4567 4569 4564 4577 4579
refl 4522
law 4581
subst 4566 4522 4564 4580 4582
= 4516 193
refl 4515
law 4585
subst 4584 3349 3409 4558 4586
subst 4517 4564 4522 4583 4587
subst 4517 4522 4519 4529 4588
subst 4517 4519 3858 4563 4589
subst 4517 3858 1499 4518 4590
+ 4516 1
= 4592 4516
imp 4593 89
all 4594
imp 4595 89
s 4459
+ 4597 1
= 4598 4516
imp 4599 89
all 4600
imp 4601 89
s 3930
= 4510 4603
imp 4604 89
all 4605
imp 4606 89
+ 4603 1
= 4608 5
imp 4609 89
all 4610
imp 4611 89
imp 4612 4514
imp 4607 4613
* 1510 1546
s 4615
+ 4616 1
= 4617 17
imp 4618 89
all 4619
imp 4620 89
= 4617 5
imp 4622 89
all 4623
imp 4624 89
imp 108 4625
imp 4621 4626
all 4627
s 4457
spec 125 4629 1266
spec 4628 4515 4630
spec 4614 4515 4631
+ 4459 1
= 4633 3868
imp 4634 89
all 4635
imp 4636 89
+ 4508 1
= 4638 5
imp 4639 89
all 4640
imp 4641 89
= 4510 6
imp 4643 89
all 4644
imp 4645 89
imp 4642 4646
spec 175 4457 1266
spec 4647 3349 4648
= 3838 1499
imp 4650 89
all 4651
imp 4652 89
= 3976 255
imp 4654 89
all 4655
imp 4656 89
= 3838 262
imp 4658 89
all 4659
imp 4660 89
= 4638 4127
imp 4662 89
all 4663
imp 4664 89
imp 3882 4665
imp 4661 4666
= 3844 290
imp 4668 89
all 4669
imp 4670 89
* 1510 17
+ 4672 1
= 4673 291
imp 4674 89
all 4675
imp 4676 89
imp 108 4677
imp 4671 4678
all 4679
= 3886 112
imp 4681 89
all 4682
imp 4683 89
* 1546 17
+ 4685 1
= 4686 148
imp 4687 89
all 4688
imp 4689 89
imp 108 4690
imp 4684 4691
all 4692
all 4693
spec 157 1096 1266
spec 4694 278 4695
spec 4680 1144 4696
spec 4667 1144 4697
= 3838 5
imp 4699 89
all 4700
imp 4701 89
* 216 17
+ 1096 4703
= 1 255
+ 4704 51
= 1547 4706
+ 255 1
* 216 112
+ 1144 4709
+ 4710 1
= 4708 4711
= 255 4710
imp 4712 4713
+ 262 1
= 4715 8
= 262 5
imp 4716 4717
all 4718
spec 40 278 1266
spec 4719 4704 4720
spec 4714 51 4721
+ 255 51
= 4723 1
= 1583 1
* 168 168
* 249 249
= 4727 1
+ 17 1096
+ 17 4729
+ 51 4730
+ 4710 51
= 1 4732
= 4732 1
+ 4730 51
+ 112 1144
+ 112 4736
+ 4737 51
= 4738 1
+ 51 4729
+ 17 4740
+ 112 233
+ 51 113
= 4742 4743
+ 127 8
+ 5 128
= 4745 4746
all 4747
spec 34 17 1266
spec 4748 51 4749
spec 4744 4729 4750
+ 4729 51
+ 17 4752
+ 4736 51
+ 112 4754
= 4755 113
= 4754 1
+ 51 1096
+ 17 4758
spec 4744 1096 4750
+ 1096 51
+ 17 4761
+ 1144 51
+ 112 4763
= 4764 113
= 3976 4009
spec 15 1096 1266
spec 4766 51 4767
refl 4762
law 4769
subst 4765 4761 4758 4768 4770
+ 4736 1
+ 112 3976
= 4772 4773
+ 127 5
+ 4775 1
= 4776 4745
all 4777
spec 23 17 1266
spec 4778 1096 4779
spec 4774 51 4780
subst 4757 4762 4759 4771 4781
subst 4757 4759 4740 4760 4782
refl 4753
law 4784
subst 4756 4752 4740 4783 4785
+ 4737 1
+ 112 4772
= 4787 4788
spec 4778 4729 4779
spec 4789 51 4790
subst 4739 4753 4741 4786 4791
subst 4739 4741 4731 4751 4792
= 4732 1188
= 4710 1
+ 17 17
+ 1096 4796
+ 112 112
+ 1144 4798
= 4799 1
+ 1096 17
+ 17 4801
+ 1144 112
+ 112 4803
= 4804 113
spec 4766 17 4767
refl 4802
law 4807
subst 4805 4801 4729 4806 4808
+ 1144 113
= 4810 4773
+ 1499 8
+ 5 3838
= 4812 4813
all 4814
spec 34 1096 1266
spec 4815 17 4816
spec 4811 17 4817
subst 4800 4802 4730 4809 4818
= 4710 3976
= 4709 1
+ 51 51
* 4822 17
* 4822 112
= 4824 1
* 51 17
+ 4826 4826
+ 218 218
= 4828 1
+ 17 4826
+ 112 218
= 4831 113
spec 56 17 1266
refl 4830
law 4834
subst 4832 4826 17 4833 4835
+ 1 218
= 4828 4837
refl 4827
law 4839
subst 4838 4826 17 4833 4840
subst 4829 4830 4796 4836 4841
* 4822 1
+ 55 55
= 4843 4844
spec 3657 51 3658
spec 4845 17 4846
subst 4825 4827 4796 4842 4847
= 4709 3771
= 1 4822
= 4822 1
+ 51 0
s 4852
= 4853 193
add0 51
law 4855
refl 4853
law 4857
subst 4854 4852 51 4856 4858
addS 51 0
law 4860
subst 4851 4853 216 4859 4861
refl 4822
law 4863
subst 4850 4822 216 4862 4864
refl 4703
law 4866
subst 4849 216 4822 4865 4867
subst 4821 4823 4796 4848 4868
refl 4704
law 4870
subst 4820 4703 4796 4869 4871
subst 4795 4797 4730 4819 4872
refl 4706
law 4874
subst 4794 4704 4730 4873 4875
subst 4734 4735 4731 4793 4876
subst 4733 4706 4731 4877 4875
* 4304 4304
* 3394 3394
= 4880 1
+ 4304 4729
+ 3394 1
= 4883 4743
spec 3565 17 3566
spec 4884 4729 4885
* 51 4304
* 17 4304
+ 4887 4888
* 51 3394
* 112 3394
+ 4890 4891
= 4892 1
+ 4304 4888
+ 3394 4891
= 4895 4883
= 4891 1
* 17 51
+ 4898 1096
+ 3582 1144
= 4900 4009
spec 53 17 1266
refl 4899
law 4903
subst 4901 4898 17 4902 4904
* 112 233
+ 3582 386
= 4906 4907
* 127 8
+ 3714 1155
= 4909 4910
all 4911
spec 74 17 1266
spec 4912 51 4913
spec 4908 17 4914
subst 4897 4899 4729 4905 4915
refl 4894
law 4917
subst 4896 4888 4729 4916 4918
+ 1 4891
= 4892 4920
= 4890 1
+ 2891 4826
+ 2891 218
= 4924 1
+ 51 4826
+ 51 218
= 4927 233
refl 4926
law 4929
subst 4928 4826 17 4833 4930
= 4924 4837
refl 4923
law 4933
subst 4932 2891 51 2908 4934
subst 4925 4926 4304 4931 4935
spec 3638 17 3644
subst 4922 4923 4304 4936 4937
refl 4889
law 4939
subst 4921 4887 4304 4938 4940
subst 4893 4894 4882 4919 4941
spec 4320 4304 4321
subst 4881 4889 4882 4942 4943
subst 4881 4882 4731 4886 4944
* 4304 168
* 3394 249
= 4947 4318
refl 4946
law 4949
subst 4948 168 4304 4348 4950
* 1 249
= 4727 4952
refl 4726
law 4954
subst 4953 168 4304 4348 4955
subst 4728 4946 4879 4951 4956
subst 4728 4879 4731 4945 4957
subst 4728 4731 4706 4878 4958
= 1147 4727
subst 4960 168 255 4297 4955
subst 4725 4726 4706 4959 4961
= 1 1583
refl 1546
law 4964
subst 4963 1546 1547 1266 4965
subst 4724 1546 4706 4962 4966
mp 4707 4722 4967
refl 278
law 4969
subst 4705 278 4704 4968 4970
= 4704 4704
= 3976 4710
imp 4973 89
spec 4974 4703 1266
mp 4972 4975 4871
intro 4976
subst 4702 4704 278 4971 4977
mp 4657 4698 4978
spec 92 1144 1266
mp 4653 4979 4980
mp 4637 4649 4981
mp 4602 4632 4982
spec 92 4515 1266
mp 4596 4983 4984
subst 4514 4515 1499 4591 4985
subst 4456 4457 4458 4507 4986
mp 4438 4452 4987
mp 4378 4431 4988
spec 92 112 1266
mp 4372 4989 4990
subst 4365 4366 4367 4368 4991
subst 4278 4302 4280 4357 4992
subst 4278 4280 3455 4353 4993
mp 4263 4273 4994
mp 1474 1266 4995
+ 486 3349
+ 1476 3349
= 4997 4998
+ 1827 1
= 1097 5000
= 1096 1827
imp 5001 5002
= 3976 8
= 1144 5
imp 5004 5005
all 5006
spec 40 486 1266
spec 5007 1476 5008
spec 5003 3349 5009
+ 1096 3868
= 5011 1
* 1483 1483
* 278 5013
+ 486 5014
* 2155 2155
* 255 5016
+ 1096 5017
= 5018 1
* 1480 1480
+ 5020 1475
* 2210 2210
+ 5022 1826
= 5023 1
+ 1499 1475
+ 1510 1826
= 5026 1
+ 3858 1475
+ 3869 1826
= 5029 1
* 1 1158
+ 5031 3409
+ 51 5032
+ 1827 3868
= 1 5034
= 5034 1
+ 51 5031
+ 5037 3409
* 5 1478
+ 51 5039
+ 5040 1
+ 5039 1
+ 51 5042
= 5041 5043
spec 3565 5031 3566
spec 5044 3409 5045
+ 5037 3349
+ 5040 3868
= 5048 5041
refl 5047
law 5050
subst 5049 3349 3409 4558 5051
+ 1 3868
= 5034 5053
= 1827 1
+ 5031 51
+ 1 5039
= 5042 5057
spec 15 5031 1266
spec 5058 51 5059
= 1827 1188
= 1826 1
* 1 1479
* 5 2209
= 5064 59
spec 4117 1 4118
refl 5063
law 5067
subst 5065 1479 1158 5066 5068
* 1158 1
* 1478 1
* 5 1517
= 5071 5072
spec 86 1 1266
spec 85 278 5074
spec 5073 1 5075
* 1479 1
* 2209 5
= 5078 64
refl 5077
law 5080
subst 5079 1479 1158 5066 5081
= 1 5078
spec 4131 1 4132
spec 3736 1 5084
subst 5083 5077 1475 5085 5081
subst 5062 5077 5070 5082 5086
subst 5062 5070 5063 5076 5087
subst 5062 5063 5031 5069 5088
refl 1476
law 5090
subst 5061 1475 5031 5089 5091
subst 5055 5056 5037 5060 5092
refl 4998
law 5094
subst 5054 1476 5037 5093 5095
subst 5036 5047 5038 5052 5096
subst 5036 5038 5033 5046 5097
subst 5035 4998 5033 5098 5095
+ 4519 5031
+ 51 4524
+ 5101 5039
= 5102 1
+ 3409 5031
+ 51 5104
+ 4524 5039
+ 51 5106
= 5107 233
spec 4527 5031 4528
refl 5105
law 5110
subst 5108 5104 5032 5109 5111
+ 5101 1
+ 51 4525
= 5113 5114
spec 3565 3409 3566
spec 5115 5031 5116
subst 5103 5105 5033 5112 5117
+ 4519 1475
+ 5101 1826
= 5120 5113
refl 5119
law 5122
subst 5121 1475 5031 5089 5123
+ 1 1826
= 5029 5125
refl 5028
law 5127
subst 5126 3858 4519 4562 5128
subst 5030 5119 5100 5124 5129
subst 5030 5100 5033 5118 5130
subst 5030 5033 4998 5099 5131
= 5125 5029
subst 5133 3858 1499 4518 5128
subst 5027 5028 4998 5132 5134
+ 1147 1826
= 5136 5026
= 1 2210
* 255 278
* 5139 112
* 278 127
+ 5140 5141
+ 1480 5142
+ 127 5142
= 5143 5144
+ 2210 1
= 5146 3849
= 2210 278
imp 5147 5148
* 112 290
* 262 17
+ 5150 5151
+ 5152 1
= 5153 8
= 5152 5
imp 5154 5155
all 5156
spec 40 1480 1266
spec 5157 127 5158
spec 5149 5142 5159
* 262 255
* 5161 127
+ 5162 5139
+ 2210 5163
= 5164 1
+ 3135 5
* 255 5166
* 278 128
+ 5167 5168
+ 3185 17
* 262 5170
* 255 618
+ 5171 5172
= 5173 1
* 255 3185
* 278 3834
+ 5175 5176
* 262 278
* 262 5178
* 255 4285
+ 5179 5180
= 5181 1
* 1546 127
+ 5183 5176
* 1583 278
+ 5185 5180
= 5186 1
* 1547 127
+ 5188 5176
* 4723 278
+ 5190 5180
= 5191 1
* 112 4392
+ 127 4358
+ 5193 5194
+ 278 5163
= 1 5196
= 5196 1
+ 5193 4358
+ 127 5199
* 127 4410
+ 5201 1
+ 278 5202
+ 5201 3849
= 5203 5204
+ 255 8
+ 5 4708
= 5206 5207
all 5208
spec 34 127 1266
spec 5209 5193 5210
spec 5205 4358 5211
= 5196 3849
= 5163 1
+ 5193 5141
+ 5201 5139
= 5216 5202
spec 4117 127 4118
refl 5215
law 5219
subst 5217 5141 4358 5218 5220
+ 1 5139
= 5163 5222
= 5162 1
* 4392 112
* 4410 127
= 5226 1
* 278 4099
* 127 262
* 255 5229
= 5230 1
* 3408 255
spec 4541 255 4542
* 3135 255
* 3185 262
= 5235 1520
refl 5234
law 5237
subst 5236 3135 3408 4534 5238
= 1 5235
spec 4552 255 4553
subst 5240 5234 5228 5241 5238
subst 5231 5234 5232 5239 5242
subst 5231 5232 5193 5233 5243
= 5180 1517
= 1553 1520
spec 66 255 1266
spec 5246 112 5247
refl 5176
law 5249
subst 5245 3834 4099 5248 5250
* 4410 1
* 255 1553
= 5252 5253
spec 4131 255 4132
spec 5254 112 5255
subst 5227 5176 5228 5251 5256
subst 5227 5228 5193 5244 5257
= 5162 3239
spec 5246 278 5247
refl 5140
law 5261
subst 5259 5139 4392 5260 5262
subst 5224 5225 5193 5258 5263
refl 5142
law 5265
subst 5223 5140 5193 5264 5266
subst 5214 5215 5199 5221 5267
refl 5144
law 5269
subst 5213 5142 5199 5268 5270
subst 5198 5200 5195 5212 5271
subst 5197 5144 5195 5272 5270
+ 5194 5193
+ 278 4392
+ 5275 5201
= 5276 1
+ 4358 5193
+ 127 5278
+ 4392 5201
+ 278 5280
= 5281 3849
+ 4392 1
+ 1 4392
= 5283 5284
spec 15 4358 1266
spec 5285 5193 5286
refl 5279
law 5288
subst 5282 5278 5199 5287 5289
+ 5275 1
+ 278 5283
= 5291 5292
+ 4385 1
= 5294 5206
all 5295
spec 23 127 1266
spec 5296 4358 5297
spec 5293 5193 5298
subst 5277 5279 5200 5290 5299
subst 5277 5200 5195 5212 5300
+ 5194 5176
+ 5275 5180
= 5303 5291
= 5180 1
subst 5305 5228 5193 5244 5251
refl 5302
law 5307
subst 5304 5176 5193 5306 5308
+ 1 5180
= 5191 5310
= 5190 1
* 3966 127
+ 51 255
* 5314 278
= 5315 1
+ 4310 5141
* 51 278
+ 5318 5139
= 5319 1
+ 127 5141
+ 278 5139
= 5322 3849
refl 5321
law 5324
subst 5323 5141 4358 5218 5325
= 5319 5222
spec 56 127 1266
refl 5317
law 5329
subst 5327 4310 127 5328 5330
subst 5320 5321 5194 5326 5331
* 5314 1
+ 55 1517
= 5333 5334
spec 3657 278 3658
spec 5335 127 5336
subst 5316 5317 5194 5332 5337
= 5190 1158
+ 1 255
= 4708 5340
spec 15 278 1266
spec 5341 51 5342
refl 5188
law 5344
subst 5339 1547 3966 5343 5345
subst 5312 5313 5194 5338 5346
refl 5189
law 5348
subst 5311 5188 5194 5347 5349
subst 5192 5302 5274 5309 5350
subst 5192 5274 5195 5301 5351
subst 5192 5195 5144 5273 5352
+ 1158 5180
= 5354 5191
subst 5355 1547 1546 4966 5349
subst 5187 5189 5144 5353 5356
* 127 1546
+ 5193 5358
= 1 5186
+ 5358 5193
* 278 1583
+ 5362 1
+ 1 5362
= 5363 5364
spec 15 5358 1266
spec 5365 5193 5366
+ 5358 5176
+ 5362 5180
= 5369 5363
refl 5368
law 5371
subst 5370 5176 5193 5306 5372
= 5186 5310
= 5185 1
* 255 4523
* 278 262
* 262 5377
= 5378 1
* 4523 255
* 5377 1
* 278 1553
= 5381 5382
spec 3737 255 3738
spec 5383 255 5384
* 3185 255
* 5178 262
= 5387 1520
spec 5246 127 5247
refl 5386
law 5390
subst 5388 3185 4523 5389 5391
= 1 5387
* 5178 1
* 262 1479
= 5394 5395
* 291 1
* 290 59
= 5397 5398
all 5399
spec 86 255 1266
spec 5400 127 5401
spec 5396 255 5402
subst 5393 5386 5376 5403 5391
subst 5379 5386 5380 5392 5404
subst 5379 5380 5358 5385 5405
= 5179 1553
refl 5175
law 5408
subst 5407 3185 4523 5389 5409
* 1583 1
* 262 1553
= 5411 5412
spec 5400 255 5401
spec 5413 127 5414
subst 5375 5175 5376 5410 5415
subst 5375 5376 5358 5406 5416
refl 5184
law 5418
subst 5374 5183 5358 5417 5419
subst 5187 5368 5361 5373 5420
subst 5187 5361 5359 5367 5421
subst 5360 5184 5359 5422 5419
= 5181 5310
= 5179 1
subst 5425 5376 5358 5406 5410
refl 5177
law 5427
subst 5424 5175 5358 5426 5428
subst 5182 5368 5361 5373 5429
subst 5182 5361 5359 5367 5430
subst 5182 5359 5184 5423 5431
subst 5182 5184 5144 5357 5432
+ 1553 5172
= 5434 5181
= 1 5170
refl 5166
law 5437
subst 5436 5166 3185 1266 5438
+ 5179 1517
= 5440 5181
subst 5441 3834 128 4291 5428
subst 5435 3185 5166 5439 5442
subst 5174 5177 5144 5433 5443
+ 1478 5199
+ 1158 5445
= 1 5173
+ 1478 5193
+ 1158 4358
+ 5448 5449
+ 2208 5201
+ 1478 4392
+ 5451 5452
= 5453 1
+ 1158 5199
+ 1478 5455
+ 1478 1
+ 2208 5457
+ 2208 1
+ 1478 5459
= 5458 5460
+ 5150 8
+ 5150 1
+ 5 5463
= 5462 5464
all 5465
spec 34 1478 1266
spec 5466 1158 5467
spec 5461 5199 5468
+ 5193 5449
+ 1478 5470
+ 5201 5452
+ 2208 5472
= 5473 5459
+ 5201 5457
+ 1478 5202
= 5475 5476
* 262 290
* 278 5478
+ 5479 8
+ 5479 1
+ 5 5481
= 5480 5482
all 5483
spec 34 5193 1266
spec 5484 1158 5485
spec 5477 4358 5486
refl 5471
law 5488
subst 5474 5470 5455 5487 5489
+ 5451 1
+ 2208 5202
= 5491 5492
+ 5150 5
+ 5494 1
= 5495 5462
all 5496
spec 23 1478 1266
spec 5497 5193 5498
spec 5493 5449 5499
subst 5454 5471 5456 5490 5500
subst 5454 5456 5446 5469 5501
+ 5448 5168
+ 5451 5172
= 5504 5491
= 5172 1
* 278 3455
* 255 4256
= 5508 1
+ 1479 5141
+ 2209 5139
= 5511 1
+ 1158 5141
+ 1478 5139
= 5514 5457
refl 5513
law 5516
subst 5515 5141 4358 5218 5517
= 5511 5222
refl 5510
law 5520
subst 5519 1479 1158 5066 5521
subst 5512 5513 5449 5518 5522
* 255 8
+ 2209 1517
= 5524 5525
* 262 8
+ 4127 1553
= 5527 5528
all 5529
spec 74 278 1266
spec 5530 1 5531
spec 5526 127 5532
subst 5509 5510 5449 5523 5533
= 5172 1517
refl 5168
law 5536
subst 5535 128 3455 4287 5537
subst 5506 5507 5449 5534 5538
refl 5503
law 5540
subst 5505 5168 5449 5539 5541
+ 1 5172
= 5173 5543
= 5171 1
+ 5 3408
* 255 5546
+ 17 4523
* 262 5548
= 5549 1
* 255 3408
+ 2209 5551
* 262 4523
+ 5151 5553
= 5554 1
+ 1478 5551
+ 2208 5553
= 5557 5459
= 5553 1
* 112 5139
* 127 5161
= 5561 1155
refl 5560
law 5563
subst 5562 5139 4392 5260 5564
* 4099 278
* 5229 1
* 127 1553
= 5567 5568
spec 3255 255 3256
spec 5569 278 5570
* 3834 278
* 4285 255
= 5573 1482
refl 5572
law 5575
subst 5574 3834 4099 5248 5576
= 1 5573
* 4285 1
* 262 1155
= 5579 5580
spec 5400 112 5401
spec 5581 278 5582
subst 5578 5572 5551 5583 5576
subst 5559 5572 5566 5577 5584
subst 5559 5566 5560 5571 5585
subst 5559 5560 5193 5565 5586
refl 5556
law 5588
subst 5558 5551 5193 5587 5589
+ 1 5553
= 5554 5591
spec 5246 5 5247
refl 5552
law 5594
subst 5592 2209 1478 5593 5595
subst 5555 5556 5448 5590 5596
* 262 25
+ 5151 1553
= 5598 5599
* 290 8
* 290 1
+ 291 5602
= 5601 5603
all 5604
spec 74 255 1266
spec 5605 5 5606
spec 5600 3408 5607
subst 5550 5552 5448 5597 5608
= 5171 1553
= 5170 1
+ 3408 5
+ 4523 1
+ 1 4523
= 5613 5614
spec 15 3408 1266
spec 5615 5 5616
= 5170 42
subst 5618 3135 3408 4534 5438
subst 5611 5612 5546 5617 5619
refl 5167
law 5621
subst 5610 5166 5546 5620 5622
subst 5545 5547 5448 5609 5623
refl 5169
law 5625
subst 5544 5167 5448 5624 5626
subst 5174 5503 5450 5542 5627
subst 5174 5450 5446 5502 5628
subst 5447 5169 5446 5629 5626
+ 1158 1478
+ 5631 5199
+ 1478 2208
+ 5633 1
= 5634 5460
+ 2208 5
+ 5636 1
+ 2208 8
= 5637 5638
all 5639
spec 23 1158 1266
spec 5640 1478 5641
spec 5635 5199 5642
+ 5631 5142
+ 5633 5163
= 5645 5634
refl 5644
law 5647
subst 5646 5142 5199 5268 5648
+ 1 5163
= 5164 5650
= 2210 1
+ 1478 1158
+ 1 2208
= 5459 5654
spec 15 1478 1266
spec 5655 1158 5656
= 2210 5459
refl 1480
law 5659
subst 5658 1479 1158 5066 5660
subst 5652 5653 5631 5657 5661
refl 5143
law 5663
subst 5651 1480 5631 5662 5664
subst 5165 5644 5632 5649 5665
subst 5165 5632 5446 5643 5666
subst 5165 5446 5169 5630 5667
subst 5165 5169 5144 5444 5668
mp 5145 5160 5669
subst 5138 1480 127 5670 5660
refl 5025
law 5672
subst 5137 127 1480 5671 5673
subst 5024 5025 4998 5135 5674
= 1 5023
* 1546 486
* 5139 5
* 5678 1
* 216 5679
+ 5677 5680
* 1510 1147
+ 5681 5682
+ 5683 1475
* 1583 1096
* 5161 17
* 5686 5
* 216 5687
+ 5685 5688
+ 5689 5677
+ 5690 1826
= 5691 1
+ 486 3028
+ 5693 5680
* 278 1546
* 5695 1147
+ 5694 5696
* 255 1096
+ 1096 5698
+ 5699 5688
* 255 1583
* 5701 486
+ 5700 5702
= 5703 1
* 1 5695
* 1 5705
* 5 4392
* 1 5707
* 5 1154
+ 486 5709
+ 5708 5710
+ 5708 5711
+ 5706 5712
= 1 5018
+ 5708 5709
+ 5708 5715
+ 5706 5716
+ 486 5717
* 5 5701
* 5 5719
* 17 4410
* 5 5721
* 17 255
* 17 5723
+ 5722 5724
+ 5722 5725
+ 5720 5726
+ 1096 5727
= 5728 1
+ 486 5716
+ 5706 5730
+ 1096 5726
+ 5720 5732
+ 5720 1
= 5733 5734
= 5732 1
+ 486 5715
+ 5708 5737
+ 1096 5725
+ 5722 5739
+ 5722 1
= 5740 5741
+ 1096 5741
+ 5722 1097
= 5743 5744
+ 1144 8
+ 5 3976
= 5746 5747
all 5748
spec 34 486 1266
spec 5749 5708 5750
spec 5745 5709 5751
refl 5738
law 5753
subst 5742 5737 5711 5752 5754
spec 5745 5715 5751
subst 5736 5738 5712 5755 5756
refl 5731
law 5758
subst 5735 5730 5712 5757 5759
+ 1096 5734
+ 5720 1097
= 5761 5762
spec 5749 5706 5750
spec 5763 5716 5764
subst 5729 5731 5713 5760 5765
= 5018 1097
= 5017 1
* 1 1546
* 1 5769
* 1 1478
+ 5771 486
+ 5771 5772
+ 5770 5773
* 278 5774
* 5 1583
* 5 5776
* 5 2208
+ 5778 1096
+ 5778 5779
+ 5777 5780
* 255 5781
= 5782 1
* 278 5770
* 278 5773
+ 5784 5785
* 255 5777
* 255 5780
+ 5787 5788
= 5789 1
+ 5706 5785
+ 5720 5788
= 5792 5734
= 5788 1
* 278 5771
* 278 5772
+ 5795 5796
* 255 5778
* 255 5779
+ 5798 5799
= 5800 1
+ 5708 5796
+ 5722 5799
= 5803 5741
= 5799 1
+ 5795 3028
+ 5798 5698
= 5807 1
+ 5708 3028
+ 5722 5698
= 5810 5741
= 5698 1
* 5 3251
* 255 17
* 17 5814
= 5815 70
spec 4117 5 4118
refl 5813
law 5818
subst 5816 3251 1154 5817 5819
* 1154 5
* 5723 1
* 17 1517
= 5822 5823
spec 3233 278 3234
spec 5824 5 5825
* 3251 5
* 5814 17
= 5828 3295
refl 5827
law 5830
subst 5829 3251 1154 5817 5831
= 1 5828
* 5814 1
* 255 70
= 5834 5835
spec 4131 5 4132
spec 5836 5 5837
subst 5833 5827 3028 5838 5831
subst 5812 5827 5821 5832 5839
subst 5812 5821 5813 5826 5840
subst 5812 5813 5709 5820 5841
refl 5809
law 5843
subst 5811 3028 5709 5842 5844
+ 1 5698
= 5807 5846
= 5798 1
* 278 1478
* 1 5849
* 255 2208
* 5 5851
= 5852 59
= 5851 1
* 1154 255
spec 5824 255 5825
* 3251 255
* 5814 262
= 5858 1520
refl 5857
law 5860
subst 5859 3251 1154 5817 5861
= 1 5858
spec 5836 255 5837
subst 5863 5857 5849 5864 5861
subst 5854 5857 5855 5862 5865
subst 5854 5855 5707 5856 5866
refl 5850
law 5868
subst 5853 5849 5707 5867 5869
* 1158 1478
spec 5073 1478 5075
* 1479 1478
* 2209 2208
* 1 2208
= 5874 5875
refl 5873
law 5877
subst 5876 1479 1158 5066 5878
= 1 5874
spec 3736 1478 5084
subst 5880 5873 5795 5881 5878
subst 5848 5873 5871 5879 5882
subst 5848 5871 5850 5872 5883
subst 5848 5850 5708 5870 5884
refl 5806
law 5886
subst 5847 5795 5708 5885 5887
subst 5808 5809 5715 5845 5888
+ 5778 1
* 255 5890
+ 5798 1517
= 5891 5892
spec 5530 5771 5531
spec 5893 486 5894
subst 5805 5806 5715 5889 5895
refl 5802
law 5897
subst 5804 5796 5715 5896 5898
+ 1 5799
= 5800 5900
refl 5797
law 5902
subst 5901 5795 5708 5885 5903
subst 5801 5802 5716 5899 5904
spec 5893 5772 5894
subst 5794 5797 5716 5905 5906
refl 5791
law 5908
subst 5793 5785 5716 5907 5909
+ 1 5788
= 5789 5911
= 5787 1
* 278 5769
* 1 5914
* 255 5776
* 5 5916
= 5917 59
= 5916 1
* 1158 1546
spec 5073 1546 5075
* 1479 1546
* 2209 1583
* 1 1583
= 5923 5924
refl 5922
law 5926
subst 5925 1479 1158 5066 5927
= 1 5923
spec 3736 1546 5084
subst 5929 5922 5914 5930 5927
subst 5919 5922 5920 5928 5931
subst 5919 5920 5705 5921 5932
refl 5915
law 5934
subst 5918 5914 5705 5933 5935
* 1158 5769
spec 5073 5769 5075
* 1479 5769
* 2209 5776
* 1 5776
= 5940 5941
refl 5939
law 5943
subst 5942 1479 1158 5066 5944
= 1 5940
spec 3736 5769 5084
subst 5946 5939 5784 5947 5944
subst 5913 5939 5937 5945 5948
subst 5913 5937 5915 5938 5949
subst 5913 5915 5706 5936 5950
refl 5786
law 5952
subst 5912 5784 5706 5951 5953
subst 5790 5791 5717 5910 5954
+ 5777 1
* 255 5956
+ 5787 1517
= 5957 5958
spec 5530 5770 5531
spec 5959 5773 5960
subst 5783 5786 5717 5955 5961
= 5017 1517
= 5016 1
+ 1482 5
* 5965 5965
+ 1516 17
* 5967 5967
= 5968 1
+ 5770 5771
+ 5970 5772
+ 5777 5778
+ 5972 1
+ 5777 5890
= 5973 5974
* 290 290
* 17 5976
* 17 5977
+ 5978 5
+ 5979 1
+ 5978 8
= 5980 5981
all 5982
spec 23 5770 1266
spec 5983 5771 5984
spec 5975 5772 5985
* 1482 5965
* 5 5965
+ 5987 5988
* 1516 5967
* 17 5967
+ 5990 5991
= 5992 1
+ 5970 5988
+ 5972 5991
= 5995 5973
= 5991 1
* 5 1482
+ 5998 486
* 17 1516
+ 6000 1096
+ 1 1096
= 6001 6002
= 6000 1
* 64 255
* 5 17
* 6006 1
* 5 70
= 6007 6008
spec 85 5 5074
spec 6009 255 6010
* 59 255
* 69 262
= 6013 1520
= 70 3295
spec 66 5 1266
spec 6015 1 6016
refl 6012
law 6018
subst 6014 59 64 6017 6019
= 1 6013
spec 3233 1 3234
spec 84 255 6022
subst 6021 6012 5998 6023 6019
subst 6004 6012 6005 6020 6024
subst 6004 6005 5771 6011 6025
refl 5999
law 6027
subst 6003 5998 5771 6026 6028
+ 1516 1
* 17 6030
+ 6000 70
= 6031 6032
* 112 8
+ 148 386
= 6034 6035
all 6036
spec 74 5 1266
spec 6037 1482 6038
spec 6033 5 6039
subst 5997 5999 5772 6029 6040
refl 5994
law 6042
subst 5996 5988 5772 6041 6043
+ 1 5991
= 5992 6045
= 5990 1
* 1482 1482
* 1482 5
+ 6048 6049
* 1516 1516
* 1516 17
+ 6051 6052
= 6053 1
+ 5770 6049
+ 5777 6052
= 6056 5956
= 6052 1
* 1 2209
* 5 5151
= 6060 59
refl 6059
law 6062
subst 6061 2209 1478 5593 6063
* 1516 1
* 5 1553
= 6065 6066
spec 85 255 5074
spec 6067 5 6068
subst 6058 6059 5771 6064 6069
refl 6055
law 6071
subst 6057 6049 5771 6070 6072
+ 1 6052
= 6053 6074
= 6051 1
* 255 1482
* 1 6077
* 262 1516
* 5 6079
= 6080 59
= 6079 1
* 1482 255
spec 6067 255 6068
* 1517 255
* 4127 262
= 6086 1520
spec 5246 1 5247
refl 6085
law 6089
subst 6087 1517 1482 6088 6090
= 1 6086
spec 5400 1 5401
spec 4130 255 6093
subst 6092 6085 6077 6094 6090
subst 6082 6085 6083 6091 6095
subst 6082 6083 5769 6084 6096
refl 6078
law 6098
subst 6081 6077 5769 6097 6099
spec 6067 1482 6068
subst 6076 6078 5770 6100 6101
refl 6050
law 6103
subst 6075 6048 5770 6102 6104
subst 6054 6055 5970 6073 6105
* 1516 6030
+ 6051 6065
= 6107 6108
* 17 290
* 6110 8
* 6110 5
* 6110 1
+ 6112 6113
= 6111 6114
all 6115
spec 74 1482 1266
spec 6116 1482 6117
spec 6109 5 6118
subst 6047 6050 5970 6106 6119
refl 5989
law 6121
subst 6046 5987 5970 6120 6122
subst 5993 5994 5971 6044 6123
* 5967 1
+ 6065 70
= 6125 6126
+ 6110 5
* 6128 1
+ 6113 59
= 6129 6130
all 6131
spec 80 1482 1266
spec 6132 5 6133
spec 6127 5965 6134
subst 5969 5989 5971 6124 6135
subst 5969 5971 5774 5986 6136
* 5965 1483
* 5967 2155
= 6139 6125
= 25 42
spec 15 5 1266
spec 6141 1482 6142
refl 6138
law 6144
subst 6140 1483 5965 6143 6145
* 1 2155
= 5016 6147
refl 5013
law 6149
subst 6148 1483 5965 6143 6150
subst 5964 6138 5966 6146 6151
subst 5964 5966 5774 6137 6152
refl 5014
law 6154
subst 5963 5013 5774 6153 6155
subst 5768 5775 5717 5962 6156
refl 5015
law 6158
subst 5767 5014 5717 6157 6159
subst 5019 5718 5713 5766 6160
subst 5714 5015 5713 6161 6159
+ 5712 5706
+ 1096 5724
+ 5722 6164
+ 5722 6165
+ 6166 5720
= 6167 1
+ 5706 5711
+ 5708 6169
+ 5722 5734
+ 5720 5741
= 6171 6172
* 112 5478
* 17 6174
+ 6175 8
+ 6175 1
+ 5 6177
= 6176 6178
all 6179
spec 34 5708 1266
spec 6180 5706 6181
spec 6173 5711 6182
+ 5711 5706
+ 5708 6184
+ 6165 5720
+ 5722 6186
= 6187 5741
= 6186 1
+ 5706 5710
+ 5708 6190
spec 6173 5710 6182
+ 5710 5706
+ 5708 6193
+ 6164 5720
+ 5722 6195
= 6196 5741
= 6195 1
+ 5706 5709
+ 486 6199
spec 5763 5709 5764
+ 5709 5706
+ 486 6202
+ 5724 5720
+ 1096 6204
= 6205 1097
+ 5724 1
+ 1 5724
= 6207 6208
spec 15 5709 1266
spec 6209 5706 6210
refl 6203
law 6212
subst 6206 6202 6199 6211 6213
+ 6164 1
+ 1096 6207
= 6215 6216
+ 1144 5
+ 6218 1
= 6219 5746
all 6220
spec 23 486 1266
spec 6221 5709 6222
spec 6217 5706 6223
subst 6198 6203 6200 6214 6224
subst 6198 6200 6190 6201 6225
refl 6194
law 6227
subst 6197 6193 6190 6226 6228
+ 6165 1
+ 5722 6215
= 6230 6231
+ 6175 5
+ 6233 1
= 6234 6176
all 6235
spec 23 5708 1266
spec 6236 5710 6237
spec 6232 5706 6238
subst 6189 6194 6191 6229 6239
subst 6189 6191 6169 6192 6240
refl 6185
law 6242
subst 6188 6184 6169 6241 6243
+ 6166 1
+ 5722 6230
= 6245 6246
spec 6236 5711 6237
spec 6247 5706 6248
subst 6168 6185 6170 6244 6249
subst 6168 6170 5713 6183 6250
+ 5712 5696
+ 6166 5702
= 6253 6245
= 5702 1
* 1546 1147
* 278 6256
* 1583 486
* 255 6258
= 6259 1517
= 6258 1
* 1 1482
* 255 6262
* 5 1516
* 262 6264
= 6265 1
* 1517 1482
* 4127 1516
* 1 1516
= 6268 6269
refl 6267
law 6271
subst 6270 1517 1482 6088 6272
= 1 6268
spec 4130 1482 6093
subst 6274 6267 6263 6275 6272
subst 6266 6267 6048 6273 6276
subst 6266 6048 6078 6101 6277
subst 6266 6078 5770 6100 6278
* 255 1513
* 262 1900
= 6281 1553
= 1900 1
* 1 1517
* 5 4127
= 6285 59
refl 6284
law 6287
subst 6286 1517 1482 6088 6288
* 1482 1
spec 6067 1 6068
* 1517 1
* 4127 5
= 6293 64
refl 6292
law 6295
subst 6294 1517 1482 6088 6296
= 1 6293
spec 4130 1 6093
subst 6298 6292 1513 6299 6296
subst 6283 6292 6290 6297 6300
subst 6283 6290 6284 6291 6301
subst 6283 6284 6262 6289 6302
refl 6280
law 6304
subst 6282 1513 6262 6303 6305
spec 5413 1147 5414
subst 6261 6280 6263 6306 6307
subst 6261 6263 5770 6279 6308
refl 6257
law 6310
subst 6260 6256 5770 6309 6311
* 5701 1
* 255 5411
= 6313 6314
spec 4131 1546 4132
spec 6315 1147 6316
subst 6255 6257 5784 6312 6317
subst 6255 5784 5706 5951 6318
refl 6252
law 6320
subst 6254 5696 5706 6319 6321
+ 1 5702
= 5703 6323
= 5700 1
+ 5708 5708
+ 5710 6326
+ 5722 5722
+ 6164 6328
= 6329 1
+ 5709 6326
+ 486 6331
+ 5724 6328
+ 1096 6333
= 6334 1097
= 6333 1
+ 5709 5708
+ 5708 6337
+ 5724 5722
+ 5722 6339
= 6340 5741
spec 6209 5708 6210
refl 6338
law 6343
subst 6341 6337 5715 6342 6344
+ 5724 5741
+ 5722 6207
= 6346 6347
* 112 262
* 112 6349
+ 6350 8
+ 6350 1
+ 5 6352
= 6351 6353
all 6354
spec 34 5709 1266
spec 6355 5708 6356
spec 6348 5708 6357
subst 6336 6338 5716 6345 6358
refl 6332
law 6360
subst 6335 6331 5716 6359 6361
spec 6217 6326 6223
subst 6330 6332 5730 6362 6363
subst 6330 5730 5712 5757 6364
+ 5710 5680
+ 6164 5688
= 6367 6215
= 5688 1
* 4822 5708
* 4822 5722
= 6371 1
* 51 5708
+ 6373 6373
* 51 5722
+ 6375 6375
= 6376 1
+ 5708 6373
+ 5722 6375
= 6379 5741
spec 56 5708 1266
refl 6378
law 6382
subst 6380 6373 5708 6381 6383
+ 1 6375
= 6376 6385
refl 6374
law 6387
subst 6386 6373 5708 6381 6388
subst 6377 6378 6326 6384 6389
spec 4845 5708 4846
subst 6372 6374 6326 6390 6391
* 4822 5679
* 4822 5687
= 6394 4843
= 5687 1
* 5707 1
* 5721 5
= 6398 1
* 1 4392
* 5 6400
* 5 4410
* 17 6402
= 6403 1
* 64 4392
spec 6009 4392 6010
* 59 4392
* 69 4410
* 1 4410
= 6408 6409
refl 6407
law 6411
subst 6410 59 64 6017 6412
= 1 6408
spec 84 4392 6022
subst 6414 6407 6401 6415 6412
subst 6404 6407 6405 6413 6416
subst 6404 6405 5708 6406 6417
* 4392 1
* 5 6419
* 4410 5
* 17 6421
= 6422 70
= 6421 1
* 278 1482
* 255 1516
= 6426 1
* 1158 255
spec 5073 255 5075
* 1479 255
* 2209 262
= 6431 1520
refl 6430
law 6433
subst 6432 1479 1158 5066 6434
= 1 6431
spec 3736 255 5084
subst 6436 6430 6425 6437 6434
subst 6427 6430 6428 6435 6438
subst 6427 6428 6400 6429 6439
* 278 1517
* 255 4127
= 6442 1517
refl 6441
law 6444
subst 6443 1517 1482 6088 6445
spec 5254 1 5255
subst 6424 6441 6425 6446 6447
subst 6424 6425 6400 6440 6448
refl 6420
law 6450
subst 6423 6419 6400 6449 6451
* 5721 1
* 17 5252
= 6453 6454
spec 3233 4392 3234
spec 6455 1 6456
subst 6399 6420 6401 6452 6457
subst 6399 6401 5708 6418 6458
= 5687 64
= 5686 1
* 4392 5
* 4410 17
= 6463 1
* 278 2209
* 255 5151
= 6466 1517
refl 6465
law 6468
subst 6467 2209 1478 5593 6469
spec 5254 5 5255
subst 6464 6465 5849 6470 6471
subst 6464 5849 5707 5867 6472
= 5686 3295
refl 5678
law 6475
subst 6474 5139 4392 5260 6476
subst 6461 6462 5707 6473 6477
refl 5679
law 6479
subst 6460 5678 5707 6478 6480
subst 6396 6397 5708 6459 6481
refl 6393
law 6483
subst 6395 5679 5708 6482 6484
* 1 5687
= 5688 6486
refl 5680
law 6488
subst 6487 216 4822 4865 6489
subst 6369 6393 6370 6485 6490
subst 6369 6370 6326 6392 6491
refl 6366
law 6493
subst 6368 5680 6326 6492 6494
+ 1 5688
= 5700 6496
= 5699 1097
refl 5693
law 6499
subst 6498 3028 5709 5842 6500
refl 5694
law 6502
subst 6497 5693 5710 6501 6503
subst 6325 6366 6327 6495 6504
subst 6325 6327 5712 6365 6505
refl 5697
law 6507
subst 6324 5694 5712 6506 6508
subst 5704 6252 6163 6322 6509
subst 5704 6163 5713 6251 6510
subst 5704 5713 5015 6162 6511
* 1 1096
+ 6513 5688
+ 6514 5677
+ 6515 1826
* 1517 486
+ 5700 6517
= 6516 6518
* 4723 1096
+ 6520 5688
+ 6521 5677
+ 6522 1826
= 6523 1
* 1 1510
* 1 6525
+ 6526 5712
+ 5031 6527
* 278 1547
* 6529 1147
+ 5694 6530
* 255 4723
* 6532 486
+ 5700 6533
= 1 6534
= 6534 1
+ 5031 6526
+ 5712 6537
* 5 1546
* 5 6539
+ 5039 6540
+ 6166 6541
= 6542 1
+ 6526 5711
+ 5031 6544
+ 5708 6545
+ 6540 6165
+ 5039 6547
+ 5722 6548
= 6549 1
+ 5708 6544
+ 5031 6551
+ 5722 6547
+ 5039 6553
= 6554 5042
+ 6540 1
+ 5722 6556
+ 6540 5741
= 6557 6558
spec 6180 6526 6181
spec 6559 5711 6560
refl 6552
law 6562
subst 6555 6551 6527 6561 6563
+ 5722 5042
+ 5039 5741
= 6565 6566
spec 6180 5031 6181
spec 6567 6544 6568
subst 6550 6552 6528 6564 6569
+ 5711 6537
+ 5708 6571
+ 6165 6541
+ 5722 6573
= 6574 5741
= 6573 1
+ 6526 5710
+ 5031 6577
+ 5708 6578
+ 6540 6164
+ 5039 6580
+ 5722 6581
= 6582 1
+ 5708 6577
+ 5031 6584
+ 5722 6580
+ 5039 6586
= 6587 5042
spec 6559 5710 6560
refl 6585
law 6590
subst 6588 6584 6544 6589 6591
spec 6567 6577 6568
subst 6583 6585 6545 6592 6593
+ 5710 6537
+ 5708 6595
+ 6164 6541
+ 5722 6597
= 6598 5741
= 6597 1
+ 6526 5709
+ 5031 6601
+ 486 6602
+ 6540 5724
+ 5039 6604
+ 1096 6605
= 6606 1
+ 486 6601
+ 5031 6608
+ 1096 6604
+ 5039 6610
= 6611 5042
+ 1096 6556
+ 6540 1097
= 6613 6614
spec 5749 6526 5750
spec 6615 5709 6616
refl 6609
law 6618
subst 6612 6608 6577 6617 6619
+ 1096 5042
+ 5039 1097
= 6621 6622
spec 5749 5031 5750
spec 6623 6601 6624
subst 6607 6609 6578 6620 6625
+ 5709 6537
+ 486 6627
+ 5724 6541
+ 1096 6629
= 6630 1097
= 6629 1
+ 5709 6526
+ 5031 6633
+ 5724 6540
+ 5039 6635
= 6636 5042
spec 6209 6526 6210
refl 6634
law 6639
subst 6637 6633 6601 6638 6640
+ 5724 5042
+ 5039 6207
= 6642 6643
spec 6355 5031 6356
spec 6644 6526 6645
subst 6632 6634 6602 6641 6646
refl 6628
law 6648
subst 6631 6627 6602 6647 6649
spec 6217 6537 6223
subst 6600 6628 6603 6650 6651
subst 6600 6603 6578 6626 6652
refl 6596
law 6654
subst 6599 6595 6578 6653 6655
spec 6232 6537 6238
subst 6576 6596 6579 6656 6657
subst 6576 6579 6545 6594 6658
refl 6572
law 6660
subst 6575 6571 6545 6659 6661
spec 6247 6537 6248
subst 6543 6572 6546 6662 6663
subst 6543 6546 6528 6570 6664
+ 5712 6530
+ 6166 6533
= 6667 6245
= 6533 1
+ 278 1510
* 6670 1147
+ 255 1546
* 6672 486
= 6673 1
+ 1475 5682
+ 1826 5677
= 6676 1
+ 5031 5682
+ 5039 5677
= 6679 5042
= 5677 1
* 278 5031
* 255 5039
= 6683 1
* 278 1158
* 1 6685
* 255 1478
* 5 6687
= 6688 59
= 6687 1
* 1158 278
spec 5073 278 5075
* 1479 278
* 2209 255
= 6694 1482
refl 6693
law 6696
subst 6695 1479 1158 5066 6697
= 1 6694
spec 3736 278 5084
subst 6699 6693 6685 6700 6697
subst 6690 6693 6691 6698 6701
subst 6690 6691 6525 6692 6702
refl 6686
law 6704
subst 6689 6685 6525 6703 6705
* 1158 1158
spec 5073 1158 5075
* 1479 1158
* 2209 1478
= 6710 5771
refl 6709
law 6712
subst 6711 1479 1158 5066 6713
= 1 6710
spec 3736 1158 5084
subst 6715 6709 6682 6716 6713
subst 6684 6709 6707 6714 6717
subst 6684 6707 6686 6708 6718
subst 6684 6686 6526 6706 6719
* 278 1475
* 255 1826
= 6722 1517
refl 6721
law 6724
subst 6723 1475 5031 5089 6725
spec 4206 1147 4207
subst 6681 6721 6682 6726 6727
subst 6681 6682 6526 6720 6728
refl 6678
law 6730
subst 6680 5682 6526 6729 6731
+ 1 5677
= 6676 6733
refl 6675
law 6735
subst 6734 1475 5031 5089 6736
subst 6677 6678 6537 6732 6737
* 6672 1
+ 1517 4204
= 6739 6740
* 4402 1
+ 1553 59
= 6742 6743
all 6744
spec 80 278 1266
spec 6745 1510 6746
spec 6741 1147 6747
subst 6674 6675 6537 6738 6748
* 1 486
= 6533 6750
= 6532 1
* 278 3966
* 255 5314
= 6754 1
* 278 51
+ 6756 1510
* 255 51
+ 6758 1546
+ 1 1546
= 6759 6760
spec 53 278 1266
refl 6757
law 6763
subst 6761 6756 278 6762 6764
* 255 233
+ 6758 1517
= 6766 6767
spec 5530 51 5531
spec 6768 278 6769
subst 6755 6757 6670 6765 6770
= 6532 1517
refl 6529
law 6773
subst 6772 1547 3966 5343 6774
subst 6752 6753 6670 6771 6775
refl 6530
law 6777
subst 6751 6529 6670 6776 6778
subst 6669 6671 6537 6749 6779
refl 6666
law 6781
subst 6668 6530 6537 6780 6782
+ 1 6533
= 6534 6784
refl 6531
law 6786
subst 6785 5694 5712 6506 6787
subst 6536 6666 6538 6783 6788
subst 6536 6538 6528 6665 6789
subst 6535 6531 6528 6790 6787
+ 6527 5031
+ 6540 6166
+ 6793 5039
= 6794 1
+ 5031 5712
+ 6526 6796
+ 6540 5042
+ 5039 6556
= 6798 6799
* 17 1583
* 17 6801
+ 6802 8
+ 6802 1
+ 5 6804
= 6803 6805
all 6806
spec 34 6526 1266
spec 6807 5031 6808
spec 6800 5712 6809
+ 5712 5031
+ 6526 6811
+ 6166 5039
+ 6540 6813
= 6814 6556
= 6813 1
+ 5031 5711
+ 5708 6817
spec 6567 5711 6568
+ 5711 5031
+ 5708 6820
+ 6165 5039
+ 5722 6822
= 6823 5741
= 6822 1
+ 5031 5710
+ 5708 6826
spec 6567 5710 6568
+ 5710 5031
+ 5708 6829
+ 6164 5039
+ 5722 6831
= 6832 5741
= 6831 1
+ 5031 5709
+ 486 6835
spec 6623 5709 6624
+ 5709 5031
+ 486 6838
+ 5724 5039
+ 1096 6840
= 6841 1097
spec 6209 5031 6210
refl 6839
law 6844
subst 6842 6838 6835 6843 6845
spec 6217 5031 6223
subst 6834 6839 6836 6846 6847
subst 6834 6836 6826 6837 6848
refl 6830
law 6850
subst 6833 6829 6826 6849 6851
spec 6232 5031 6238
subst 6825 6830 6827 6852 6853
subst 6825 6827 6817 6828 6854
refl 6821
law 6856
subst 6824 6820 6817 6855 6857
spec 6247 5031 6248
subst 6816 6821 6818 6858 6859
subst 6816 6818 6796 6819 6860
refl 6812
law 6862
subst 6815 6811 6796 6861 6863
+ 6793 1
+ 6540 6245
= 6865 6866
+ 6802 5
+ 6868 1
= 6869 6803
all 6870
spec 23 6526 1266
spec 6871 5712 6872
spec 6867 5031 6873
subst 6795 6812 6797 6864 6874
subst 6795 6797 6528 6810 6875
+ 6527 1475
+ 6793 1826
= 6878 6865
refl 6877
law 6880
subst 6879 1475 5031 5089 6881
= 6523 5125
* 1547 486
+ 6884 5680
+ 6885 5682
= 6522 1
+ 5712 6526
+ 6166 6540
= 6889 1
+ 5711 6526
+ 5708 6891
+ 6165 6540
+ 5722 6893
= 6894 5741
= 6893 1
+ 5710 6526
+ 5708 6897
+ 6164 6540
+ 5722 6899
= 6900 5741
= 6899 1
+ 486 6633
+ 1096 6635
= 6904 1097
refl 6903
law 6906
subst 6905 6633 6601 6638 6907
spec 6217 6526 6223
subst 6902 6903 6608 6908 6909
subst 6902 6608 6577 6617 6910
refl 6898
law 6912
subst 6901 6897 6577 6911 6913
spec 6232 6526 6238
subst 6896 6898 6584 6914 6915
subst 6896 6584 6544 6589 6916
refl 6892
law 6918
subst 6895 6891 6544 6917 6919
spec 6247 6526 6248
subst 6890 6892 6551 6920 6921
subst 6890 6551 6527 6561 6922
+ 5712 5682
+ 6166 5677
= 6925 6245
refl 6924
law 6927
subst 6926 5682 6526 6729 6928
= 6522 6733
= 6521 1
= 6521 6496
= 6520 1
* 3966 486
* 5314 1096
= 6935 1
* 51 486
+ 6937 3028
+ 3969 5698
= 6939 1
= 6939 5846
spec 56 486 1266
refl 6938
law 6943
subst 6941 6937 486 6942 6944
subst 6940 5693 5710 6501 6945
spec 5335 486 5336
subst 6936 6938 5710 6946 6947
= 6520 6513
refl 6884
law 6950
subst 6949 1547 3966 5343 6951
subst 6933 6934 5710 6948 6952
refl 6885
law 6954
subst 6932 6884 5710 6953 6955
subst 6931 6366 6327 6495 6956
subst 6931 6327 5712 6365 6957
refl 6886
law 6959
subst 6930 6885 5712 6958 6960
subst 6887 6924 6888 6929 6961
subst 6887 6888 6527 6923 6962
+ 6886 1475
refl 6964
law 6965
subst 6883 6886 6527 6963 6966
subst 6524 6877 6792 6882 6967
subst 6524 6792 6528 6876 6968
subst 6524 6528 6531 6791 6969
subst 6519 1547 1546 4966 6970
subst 5692 5697 5015 6512 6971
+ 5708 6540
+ 5708 6973
+ 6526 6974
+ 5031 6975
= 1 5691
+ 6975 5031
+ 5722 6802
+ 5722 6979
+ 6540 6980
+ 6981 5039
= 6982 1
+ 5031 6974
+ 6526 6984
spec 6800 6974 6809
+ 6974 5031
+ 6526 6987
+ 6980 5039
+ 6540 6989
= 6990 6556
= 6989 1
+ 5031 6973
+ 5708 6993
spec 6567 6973 6568
+ 6973 5031
+ 5708 6996
+ 6979 5039
+ 5722 6998
= 6999 5741
= 6998 1
+ 5031 6540
+ 5708 7002
spec 6567 6540 6568
+ 6540 5031
+ 5708 7005
+ 6802 5039
+ 5722 7007
= 7008 5741
+ 1 6802
= 6804 7010
spec 15 6540 1266
spec 7011 5031 7012
refl 7006
law 7014
subst 7009 7005 7002 7013 7015
+ 6979 1
+ 5722 6804
= 7017 7018
spec 6236 6540 6237
spec 7019 5031 7020
subst 7001 7006 7003 7016 7021
subst 7001 7003 6993 7004 7022
refl 6997
law 7024
subst 7000 6996 6993 7023 7025
+ 6980 1
+ 5722 7017
= 7027 7028
spec 6236 6973 6237
spec 7029 5031 7030
subst 6992 6997 6994 7026 7031
subst 6992 6994 6984 6995 7032
refl 6988
law 7034
subst 6991 6987 6984 7033 7035
+ 6981 1
+ 6540 7027
= 7037 7038
spec 6871 6974 6872
spec 7039 5031 7040
subst 6983 6988 6985 7036 7041
subst 6983 6985 6976 6986 7042
+ 6975 1475
+ 6981 1826
= 7045 7037
refl 7044
law 7047
subst 7046 1475 5031 5089 7048
= 5691 5125
= 5690 1
+ 6974 6526
+ 6980 6540
= 7053 1
+ 6526 6973
+ 5708 7055
spec 6559 6973 6560
+ 6973 6526
+ 5708 7058
+ 6979 6540
+ 5722 7060
= 7061 5741
= 7060 1
+ 6526 6540
+ 5708 7064
spec 6559 6540 6560
+ 6540 6526
+ 5708 7067
+ 6802 6540
+ 5722 7069
= 7070 5741
spec 7011 6526 7012
refl 7068
law 7073
subst 7071 7067 7064 7072 7074
spec 7019 6526 7020
subst 7063 7068 7065 7075 7076
subst 7063 7065 7055 7066 7077
refl 7059
law 7079
subst 7062 7058 7055 7078 7080
spec 7029 6526 7030
subst 7054 7059 7056 7081 7082
subst 7054 7056 6975 7057 7083
+ 6974 5682
+ 6980 5677
= 7086 7027
refl 7085
law 7088
subst 7087 5682 6526 6729 7089
= 5690 6733
= 5689 1
+ 6540 6326
+ 6802 6328
= 7094 1
+ 6540 5708
+ 5708 7096
+ 6802 5722
+ 5722 7098
= 7099 5741
spec 7011 5708 7012
refl 7097
law 7102
subst 7100 7096 6973 7101 7103
+ 6802 5741
= 7105 7018
* 112 5976
* 112 7107
+ 7108 8
+ 7108 1
+ 5 7110
= 7109 7111
all 7112
spec 34 6540 1266
spec 7113 5708 7114
spec 7106 5708 7115
subst 7095 7097 6974 7104 7116
+ 6540 5680
+ 6802 5688
= 7119 6804
refl 7118
law 7121
subst 7120 5680 6326 6492 7122
= 5689 6496
= 5685 1
* 17 2208
* 262 7126
= 7127 1
* 262 2208
* 17 7129
= 7130 70
= 7129 1
* 1478 255
* 2208 1
* 17 1553
= 7134 7135
spec 3233 255 3234
spec 7136 255 7137
* 5151 262
= 7139 1520
refl 6694
law 7141
subst 7140 2209 1478 5593 7142
= 1 7139
* 5151 1
* 262 70
= 7145 7146
spec 5400 5 5401
spec 7147 255 7148
subst 7144 6694 6687 7149 7142
subst 7132 6694 7133 7143 7150
subst 7132 7133 6539 7138 7151
refl 6688
law 7153
subst 7131 6687 6539 7152 7154
* 1478 1478
spec 7136 1478 7137
* 5151 2208
= 7158 5875
refl 6710
law 7160
subst 7159 2209 1478 5593 7161
= 1 7158
spec 7147 1478 7148
subst 7163 6710 6683 7164 7161
subst 7128 6710 7156 7162 7165
subst 7128 7156 6688 7157 7166
subst 7128 6688 6540 7155 7167
* 262 1096
* 262 7169
= 7170 1553
= 7169 1
* 17 5151
= 7173 70
refl 5064
law 7175
subst 7174 2209 1478 5593 7176
* 1478 5
spec 7136 5 7137
* 5151 17
= 7180 3295
refl 5078
law 7182
subst 7181 2209 1478 5593 7183
= 1 7180
spec 7147 5 7148
subst 7185 5078 1826 7186 7183
subst 7172 5078 7178 7184 7187
subst 7172 7178 5064 7179 7188
subst 7172 5064 5039 7177 7189
refl 6722
law 7191
subst 7171 1826 5039 7190 7192
spec 5413 486 5414
subst 7125 6722 6683 7193 7194
subst 7125 6683 6540 7168 7195
refl 5681
law 7197
subst 7124 5677 6540 7196 7198
subst 7092 7118 7093 7123 7199
subst 7092 7093 6974 7117 7200
refl 5683
law 7202
subst 7091 5681 6974 7201 7203
subst 7051 7085 7052 7090 7204
subst 7051 7052 6975 7084 7205
refl 5684
law 7207
subst 7050 5683 6975 7206 7208
subst 5692 7044 6978 7049 7209
subst 5692 6978 6976 7043 7210
subst 6977 5684 6976 7211 7208
= 5023 5125
= 5022 1
* 5631 5631
* 5633 5633
= 7216 1
+ 6526 5708
+ 7218 6973
+ 6540 5722
+ 7220 1
= 7221 6558
spec 6871 5708 6872
spec 7222 6973 7223
* 1158 5631
* 1478 5631
+ 7225 7226
* 1478 5633
* 2208 5633
+ 7228 7229
= 7230 1
+ 7218 7226
+ 7220 7229
= 7233 7221
= 7229 1
* 1478 1158
+ 7236 7156
* 2208 1478
* 2208 2208
+ 7238 7239
= 7240 1
+ 5708 7156
+ 5722 7239
= 7243 5741
= 7239 1
subst 7245 6688 6540 7155 7157
refl 7242
law 7247
subst 7244 7156 6540 7246 7248
+ 1 7239
= 7240 7250
= 7238 1
* 255 1158
* 5 7253
* 262 1478
* 17 7255
= 7256 70
= 7255 1
* 1 5139
* 5 5161
= 7260 59
refl 7259
law 7262
subst 7261 5139 4392 5260 7263
* 1482 278
spec 6067 278 6068
* 1517 278
* 4127 255
= 7268 1482
refl 7267
law 7270
subst 7269 1517 1482 6088 7271
= 1 7268
spec 4130 278 6093
subst 7273 7267 7253 7274 7271
subst 7258 7267 7265 7272 7275
subst 7258 7265 7259 7266 7276
subst 7258 7259 6400 7264 7277
refl 7254
law 7279
subst 7257 7253 6400 7278 7280
spec 7136 1158 7137
subst 7252 7254 6401 7281 7282
subst 7252 6401 5708 6418 7283
refl 7237
law 7285
subst 7251 7236 5708 7284 7286
subst 7241 7242 6973 7249 7287
* 2208 5457
+ 7238 7134
= 7289 7290
* 5150 8
* 5150 5
* 5150 1
+ 7293 7294
= 7292 7295
all 7296
spec 74 1478 1266
spec 7297 1158 7298
spec 7291 1478 7299
subst 7235 7237 6973 7288 7300
refl 7232
law 7302
subst 7234 7226 6973 7301 7303
+ 1 7229
= 7230 7305
= 7228 1
+ 6707 5871
* 1478 2208
+ 7156 7309
= 7310 1
+ 6526 5871
+ 6540 7309
= 7313 6556
= 7309 1
subst 7315 5850 5708 5870 5872
refl 7312
law 7317
subst 7314 5871 5708 7316 7318
+ 1 7309
= 7310 7320
= 7156 1
subst 7322 6686 6526 6706 6708
refl 7308
law 7324
subst 7321 6707 6526 7323 7325
subst 7311 7312 7218 7319 7326
* 1478 5457
+ 7156 5071
= 7328 7329
* 2208 8
* 2208 5
+ 7332 7134
= 7331 7333
all 7334
spec 74 1158 1266
spec 7335 1158 7336
spec 7330 1478 7337
subst 7307 7308 7218 7327 7338
refl 7227
law 7340
subst 7306 7225 7218 7339 7341
subst 7231 7232 7219 7304 7342
* 5633 1
+ 5071 7134
= 7344 7345
* 5636 1
+ 7134 59
= 7347 7348
all 7349
spec 80 1158 1266
spec 7350 1478 7351
spec 7346 5631 7352
subst 7217 7227 7219 7343 7353
subst 7217 7219 6975 7224 7354
* 5631 1480
* 5633 2210
= 7357 7344
refl 7356
law 7359
subst 7358 1480 5631 5662 7360
* 1 2210
= 5022 7362
refl 5020
law 7364
subst 7363 1480 5631 5662 7365
subst 7214 7356 7215 7361 7366
subst 7214 7215 6975 7355 7367
refl 5021
law 7369
subst 7213 5020 6975 7368 7370
subst 5024 7044 6978 7049 7371
subst 5024 6978 6976 7043 7372
subst 5024 6976 5684 7212 7373
subst 5024 5684 5015 6972 7374
subst 5676 5021 5015 7375 7370
subst 5019 5021 4998 5675 7376
+ 1096 1513
= 5011 7378
= 1 2155
+ 3135 3185
+ 1483 7381
+ 112 7381
= 7382 7383
+ 2155 1
= 7385 128
= 2155 127
imp 7386 7387
+ 112 6110
+ 7389 1
= 7390 8
= 7389 5
imp 7391 7392
all 7393
spec 40 1483 1266
spec 7394 112 7395
spec 7388 7381 7396
+ 3185 5178
+ 2155 7398
= 7399 1
* 255 128
+ 5166 7401
* 262 618
+ 5170 7403
= 7404 1
* 255 3834
+ 3185 7406
* 262 4285
+ 5178 7408
= 7409 1
* 1546 112
+ 3185 7411
* 1583 127
+ 5178 7413
= 7414 1
* 1547 112
+ 3185 7416
* 4723 127
+ 5178 7418
= 7419 1
+ 3408 4523
+ 112 7421
+ 127 7398
= 1 7423
= 7423 128
= 7398 1
+ 3408 3185
+ 4523 5178
= 7428 5613
refl 7427
law 7430
subst 7429 3185 4523 5389 7431
+ 1 5178
= 7398 7433
refl 7381
law 7435
subst 7434 3135 3408 4534 7436
subst 7426 7427 7421 7432 7437
refl 7383
law 7439
subst 7425 7381 7421 7438 7440
subst 7424 7383 7422 7441 7440
+ 112 3408
+ 4523 7443
+ 127 4523
+ 5377 7445
= 7446 1
+ 4523 3408
+ 112 7448
+ 5377 4523
+ 127 7450
= 7451 128
+ 5377 1
+ 1 5377
= 7453 7454
spec 15 4523 1266
spec 7455 3408 7456
refl 7449
law 7458
subst 7452 7448 7421 7457 7459
+ 5377 128
+ 127 7453
= 7461 7462
* 255 290
+ 7464 8
+ 7464 1
+ 5 7466
= 7465 7467
all 7468
spec 34 4523 1266
spec 7469 112 7470
spec 7463 3408 7471
subst 7447 7449 7422 7460 7472
+ 4523 7416
+ 5377 7418
= 7475 7453
= 7418 1
* 3966 112
* 5314 127
= 7479 1
+ 218 3135
+ 4310 3185
= 7482 1
+ 112 3135
+ 127 3185
= 7485 128
refl 7484
law 7487
subst 7486 3135 3408 4534 7488
+ 1 3185
= 7482 7490
refl 7481
law 7492
subst 7491 218 112 4314 7493
subst 7483 7484 7443 7489 7494
spec 5335 112 5336
subst 7480 7481 7443 7495 7496
= 7418 3239
refl 7416
law 7499
subst 7498 1547 3966 5343 7500
subst 7477 7478 7443 7497 7501
refl 7474
law 7503
subst 7476 7416 7443 7502 7504
+ 1 7418
= 7419 7506
refl 7417
law 7508
subst 7507 3185 4523 5389 7509
subst 7420 7474 7444 7505 7510
subst 7420 7444 7422 7473 7511
subst 7420 7422 7383 7442 7512
+ 5178 3239
= 7514 7419
subst 7515 1547 1546 4966 7509
subst 7415 7417 7383 7513 7516
* 112 1546
+ 7518 4523
= 1 7414
+ 4523 7518
spec 7455 7518 7456
+ 4523 7411
+ 5377 7413
= 7524 7453
= 7413 1
* 262 5229
= 7527 1
* 4099 255
spec 5569 255 5570
* 4285 262
= 7531 1520
refl 4115
law 7533
subst 7532 3834 4099 5248 7534
= 1 7531
spec 5581 255 5582
subst 7536 4115 4104 7537 7534
subst 7528 4115 7529 7535 7538
subst 7528 7529 7518 7530 7539
= 7408 1553
refl 7406
law 7542
subst 7541 3834 4099 5248 7543
spec 5413 112 5414
subst 7526 7406 4104 7544 7545
subst 7526 4104 7518 7540 7546
refl 7523
law 7548
subst 7525 7411 7518 7547 7549
+ 1 7413
= 7414 7551
refl 7412
law 7553
subst 7552 3185 4523 5389 7554
subst 7415 7523 7521 7550 7555
subst 7415 7521 7519 7522 7556
subst 7520 7412 7519 7557 7554
+ 4523 7406
+ 5377 7408
= 7560 7453
= 7408 1
subst 7562 4104 7518 7540 7544
refl 7559
law 7564
subst 7561 7406 7518 7563 7565
+ 1 7408
= 7409 7567
refl 7407
law 7569
subst 7568 3185 4523 5389 7570
subst 7410 7559 7521 7566 7571
subst 7410 7521 7519 7522 7572
subst 7410 7519 7412 7558 7573
subst 7410 7412 7383 7517 7574
+ 1 7403
= 7576 7409
+ 5178 1553
= 7578 7409
subst 7579 3834 128 4291 7570
subst 7577 3185 5166 5439 7580
subst 7405 7407 7383 7575 7581
+ 5 7421
+ 1482 7583
= 1 7404
+ 1482 4523
+ 5546 7586
+ 1516 5377
+ 5548 7588
= 7589 1
+ 1482 7421
+ 5 7591
+ 17 6030
+ 1516 25
= 7593 7594
+ 112 8
+ 5 113
= 7596 7597
all 7598
spec 34 5 1266
spec 7599 1482 7600
spec 7595 7421 7601
+ 3408 7586
+ 5 7603
+ 4523 7588
+ 17 7605
= 7606 25
+ 4523 6030
+ 1516 5613
= 7608 7609
+ 5377 8
+ 5 7453
= 7611 7612
all 7613
spec 34 3408 1266
spec 7614 1482 7615
spec 7610 4523 7616
refl 7604
law 7618
subst 7607 7603 7591 7617 7619
+ 5548 1
+ 17 5613
= 7621 7622
= 159 7596
all 7624
spec 23 5 1266
spec 7625 3408 7626
spec 7623 7586 7627
subst 7590 7604 7592 7620 7628
subst 7590 7592 7584 7602 7629
+ 5546 7401
+ 5548 7403
= 7632 7621
= 7403 1
* 255 3455
* 262 4256
= 7636 1
+ 1517 3185
+ 4127 5178
= 7639 1
+ 1482 3185
+ 1516 5178
= 7642 6030
refl 7641
law 7644
subst 7643 3185 4523 5389 7645
= 7639 7433
refl 7638
law 7648
subst 7647 1517 1482 6088 7649
subst 7640 7641 7586 7646 7650
spec 5605 1 5606
spec 5529 127 7652
subst 7637 7638 7586 7651 7653
= 7403 1553
refl 7401
law 7656
subst 7655 128 3455 4287 7657
subst 7634 7635 7586 7654 7658
refl 7631
law 7660
subst 7633 7401 7586 7659 7661
= 7404 7576
refl 7402
law 7664
subst 7663 5166 5546 5620 7665
subst 7405 7631 7587 7662 7666
subst 7405 7587 7584 7630 7667
subst 7585 7402 7584 7668 7665
+ 5965 7421
+ 5967 1
= 7671 7594
+ 6128 1
+ 6110 8
= 7673 7674
all 7675
spec 23 1482 1266
spec 7676 5 7677
spec 7672 7421 7678
+ 5965 7381
+ 5967 7398
= 7681 7671
refl 7680
law 7683
subst 7682 7381 7421 7438 7684
+ 1 7398
= 7399 7686
refl 7382
law 7688
subst 7687 1483 5965 6143 7689
subst 7400 7680 7670 7685 7690
subst 7400 7670 7584 7679 7691
subst 7400 7584 7402 7669 7692
subst 7400 7402 7383 7582 7693
mp 7384 7397 7694
refl 1483
law 7696
subst 7380 1483 112 7695 7697
refl 4997
law 7699
subst 7379 112 1483 7698 7700
subst 5012 5015 4998 7377 7701
mp 4999 5010 7702
mp 1477 1266 7703
mp 3120 1266 5670
mp 1484 7705 7695
intro 7706
mp 3122 7704 7707
intro 7708
mp 3125 4996 7709
intro 7710
mp 3128 4255 7711
intro 7712
mp 4253 4254 7713
intro 7714
mp 4236 1266 7715
intro 7716
gen 7717
mp 3837 4215 7718
intro 7719
dne 7720
mp 3833 1266 7721
intro 7722
gen 7723
mp 3138 3816 7724
intro 7725
dne 7726
mp 3134 1266 7727
intro 7728
gen 7729
mp 3090 3119 7730
intro 7731
dne 7732
intro 7733
intro 7734
intro 7735
intro 7736
gen 7737
gen 7738
gen 7739
gen 7740
mp 1183 3087 7741
intro 7742
imp 204 89
spec 700 1 1266
spec 699 5 7745
= 1132 1096
imp 7747 89
all 7748
imp 7749 89
spec 181 486 1266
= 2890 1096
imp 7752 89
all 7753
imp 7754 89
s 1144
+ 7756 1
= 7757 1096
imp 7758 89
all 7759
imp 7760 89
= 7757 5
imp 7762 89
all 7763
imp 7764 89
imp 2903 7765
imp 7761 7766
s 1499
+ 7768 1
= 7769 17
imp 7770 89
all 7771
imp 7772 89
= 7769 5
imp 7774 89
all 7775
imp 7776 89
imp 108 7777
imp 7773 7778
all 7779
s 486
spec 125 7781 1266
spec 7780 1147 7782
spec 7767 486 7783
mp 1136 7784 1266
= 1097 148
imp 7786 89
all 7787
imp 7788 89
imp 108 7789
imp 521 7790
= 113 127
imp 7792 89
all 7793
imp 7794 89
+ 495 1
= 7796 3714
imp 7797 89
all 7798
imp 7799 89
imp 108 7800
imp 7795 7801
all 7802
spec 157 1 1266
spec 156 5 7804
spec 7803 1 7805
spec 7791 5 7806
mp 204 7807 1266
mp 204 7808 1266
mp 7755 7785 7809
mp 7750 7751 7810
intro 7811
mp 7744 7746 7812
intro 7813
gen 7814
gen 7815
mp 1139 7743 7816
intro 7817
+ 702 17
+ 7819 1
= 7820 135
imp 7821 89
all 7822
imp 7823 89
= 1120 7819
imp 7825 89
all 7826
imp 7827 89
+ 278 112
s 7829
+ 7830 1
+ 704 112
= 7831 7832
imp 7833 89
all 7834
imp 7835 89
+ 7832 1
= 7837 5
imp 7838 89
all 7839
imp 7840 89
= 7831 5
imp 7842 89
all 7843
imp 7844 89
imp 7841 7845
imp 7836 7846
+ 255 127
s 7848
+ 7849 1
= 7850 17
imp 7851 89
all 7852
imp 7853 89
= 7850 5
imp 7855 89
all 7856
imp 7857 89
imp 108 7858
imp 7854 7859
all 7860
+ 249 5
spec 125 1105 1266
spec 7861 7862 7863
spec 7847 25 7864
= 1105 7862
= 1119 1
imp 7867 7845
spec 110 1105 1266
spec 7868 7862 7869
= 1 7819
s 128
= 703 7872
spec 11 112 1266
spec 7873 5 7874
refl 7862
law 7876
subst 7871 7862 1105 7875 7877
mp 7866 7870 7878
mp 7828 7865 7879
= 951 127
imp 7881 89
all 7882
imp 7883 89
= 7837 4775
imp 7885 89
all 7886
imp 7887 89
imp 121 7888
imp 7884 7889
= 934 278
imp 7891 89
all 7892
imp 7893 89
+ 933 17
+ 7895 1
= 7896 618
imp 7897 89
all 7898
imp 7899 89
imp 108 7900
imp 7894 7901
all 7902
= 1216 112
imp 7904 89
all 7905
imp 7906 89
+ 935 17
+ 7908 1
= 7909 135
imp 7910 89
all 7911
imp 7912 89
imp 108 7913
imp 7907 7914
all 7915
all 7916
spec 144 249 1266
spec 7917 17 7918
spec 7903 5 7919
spec 7890 1 7920
mp 1082 7921 1266
mp 108 7922 1266
mp 7824 7880 7923
intro 7924
intro 7925
gen 7926
gen 7927
gen 7928
gen 7929
mp 1130 7818 7930
intro 7931
+ 7862 1
= 7933 18
imp 7934 89
all 7935
imp 7936 89
+ 702 5
+ 7938 1
= 7939 135
imp 7940 89
all 7941
imp 7942 89
imp 7943 1082
+ 704 5
+ 7945 1
= 7946 18
imp 7947 89
all 7948
imp 7949 89
= 951 17
imp 7951 89
all 7952
imp 7953 89
imp 7950 7954
all 7955
spec 166 168 1266
spec 7956 5 7957
spec 7944 1 7958
= 7933 1105
imp 7960 89
all 7961
imp 7962 89
= 7820 1119
imp 7964 89
all 7965
imp 7966 89
= 1120 5
imp 7968 89
all 7969
imp 7970 89
= 7820 5
imp 7972 89
all 7973
imp 7974 89
imp 7971 7975
imp 7967 7976
= 7837 17
imp 7978 89
all 7979
imp 7980 89
imp 108 7841
imp 7981 7982
all 7983
s 25
spec 125 169 1266
spec 7984 7985 7986
spec 7977 8 7987
= 169 7985
= 7862 1
imp 7990 7975
spec 110 169 1266
spec 7991 7985 7992
s 113
= 250 7994
spec 11 17 1266
spec 7995 1 7996
mp 7989 7993 7997
mp 7963 7988 7998
mp 1110 7999 1266
mp 7937 7959 8000
intro 8001
gen 8002
gen 8003
gen 8004
mp 1118 7932 8005
intro 8006
+ 7781 1
= 8008 486
imp 8009 89
all 8010
imp 8011 89
spec 181 1147 1266
= 8008 1096
imp 8014 89
all 8015
imp 8016 89
= 1132 1144
imp 8018 89
all 8019
imp 8020 89
= 3976 5
imp 8022 89
all 8023
imp 8024 89
= 1132 5
imp 8026 89
all 8027
imp 8028 89
imp 8025 8029
imp 8021 8030
= 7757 17
imp 8032 89
all 8033
imp 8034 89
imp 108 7765
imp 8035 8036
all 8037
s 1147
spec 125 8039 1266
spec 8038 486 8040
spec 8031 1147 8041
s 6006
+ 8043 1
= 8044 1096
imp 8045 89
all 8046
imp 8047 89
= 8008 8043
imp 8049 89
all 8050
imp 8051 89
s 4279
= 1132 8053
imp 8054 89
all 8055
imp 8056 89
+ 8053 1
= 8058 5
imp 8059 89
all 8060
imp 8061 89
imp 8062 8029
imp 8057 8063
s 64
spec 8038 8065 8040
spec 8064 486 8066
= 2890 6006
imp 8068 89
all 8069
imp 8070 89
= 1132 6
imp 8072 89
all 8073
imp 8074 89
imp 2903 8075
spec 175 1147 1266
spec 8076 64 8077
= 25 17
imp 8079 89
all 8080
imp 8081 89
= 1097 69
imp 8083 89
all 8084
imp 8085 89
imp 108 8086
imp 8082 8087
= 113 112
imp 8089 89
all 8090
imp 8091 89
= 7796 148
imp 8093 89
all 8094
imp 8095 89
imp 108 8096
imp 8092 8097
all 8098
spec 156 1 7804
spec 8099 1 8100
spec 8088 5 8101
spec 92 1 1266
mp 92 8102 8103
= 25 168
imp 8105 89
all 8106
imp 8107 89
imp 186 108
imp 8108 8109
spec 125 1 1266
spec 124 193 8111
spec 8110 5 8112
spec 102 1 1266
mp 102 8113 8114
imp 420 569
spec 700 5 1266
spec 8116 1 8117
mp 200 8118 1266
mp 525 8115 8119
mp 204 8104 8120
mp 8071 8078 8121
mp 8052 8067 8122
= 8058 148
imp 8124 89
all 8125
imp 8126 89
imp 121 8127
imp 636 8128
imp 866 8129
= 250 127
imp 8131 89
all 8132
imp 8133 89
s 495
+ 8135 1
= 8136 3714
imp 8137 89
all 8138
imp 8139 89
imp 108 8140
imp 373 8141
imp 8134 8142
all 8143
spec 1094 1 1266
spec 1093 5 8145
spec 8144 5 8146
spec 8130 5 8147
mp 525 8148 8119
= 233 168
imp 8150 89
all 8151
imp 8152 89
imp 186 377
imp 8153 8154
spec 3104 193 3105
spec 8155 5 8156
spec 3112 1 3113
mp 97 8158 1461
mp 368 8157 8159
mp 525 8160 8119
mp 373 8149 8161
spec 92 5 1266
mp 8082 8162 8163
mp 8048 8123 8164
mp 8017 8042 8165
mp 1101 8166 1266
mp 8012 8013 8167
intro 8168
dne 8169
intro 8170
gen 8171
gen 8172
mp 1104 8007 8173
intro 8174
* 702 17
+ 8176 1
= 8177 148
imp 8178 89
all 8179
imp 8180 89
= 1084 8176
imp 8182 89
all 8183
imp 8184 89
s 3135
+ 8186 1
= 8187 1201
imp 8188 89
all 8189
imp 8190 89
+ 1201 1
= 8192 5
imp 8193 89
all 8194
imp 8195 89
= 8187 5
imp 8197 89
all 8198
imp 8199 89
imp 8196 8200
imp 8191 8201
s 3185
+ 8203 1
= 8204 17
imp 8205 89
all 8206
imp 8207 89
= 8204 5
imp 8209 89
all 8210
imp 8211 89
imp 108 8212
imp 8208 8213
all 8214
* 249 5
s 148
spec 125 8217 1266
spec 8215 8216 8218
spec 8202 70 8219
+ 146 51
+ 8221 1
= 8222 8176
imp 8223 89
all 8224
imp 8225 89
= 1084 8221
imp 8227 89
all 8228
imp 8229 89
+ 3135 51
= 8187 8231
imp 8232 89
all 8233
imp 8234 89
+ 8231 1
= 8236 5
imp 8237 89
all 8238
imp 8239 89
imp 8240 8200
imp 8235 8241
+ 148 51
spec 8215 8243 8218
spec 8242 8216 8244
= 8217 8243
= 1083 1
imp 8247 8200
spec 110 8217 1266
spec 8248 8243 8249
+ 51 3213
= 1 8221
= 8221 1
+ 3213 51
+ 3216 1
+ 1 3216
= 8255 8256
spec 15 3213 1266
spec 8257 51 8258
= 8221 1188
refl 8243
law 8261
subst 8260 148 3213 3243 8262
subst 8253 8254 8251 8259 8263
subst 8252 8243 8251 8264 8262
s 3213
+ 3216 51
= 1 8267
= 8267 1
+ 3213 0
s 8270
+ 3216 0
s 8272
= 8273 193
add0 3213
law 8275
refl 8271
law 8277
subst 8274 8270 3213 8276 8278
addS 3213 0
law 8280
subst 8269 8271 8266 8279 8281
refl 8254
law 8283
subst 8268 8254 8266 8282 8284
= 1083 193
refl 8217
law 8287
subst 8286 148 3213 3243 8288
subst 8247 8266 8254 8285 8289
subst 8247 8254 8251 8259 8290
subst 8247 8251 8243 8265 8291
mp 8246 8250 8292
mp 8230 8245 8293
+ 146 17
+ 8295 1
= 8296 8176
imp 8297 89
all 8298
imp 8299 89
= 8222 8295
imp 8301 89
all 8302
imp 8303 89
+ 3135 112
= 8236 8305
imp 8306 89
all 8307
imp 8308 89
+ 8305 1
= 8310 5
imp 8311 89
all 8312
imp 8313 89
imp 8314 8240
imp 8309 8315
+ 3185 51
+ 8317 1
= 8318 17
imp 8319 89
all 8320
imp 8321 89
= 8318 5
imp 8323 89
all 8324
imp 8325 89
imp 108 8326
imp 8322 8327
all 8328
+ 148 5
spec 125 8243 1266
spec 8329 8330 8331
spec 8316 8216 8332
= 147 146
imp 8334 89
all 8335
imp 8336 89
= 3151 3135
imp 8338 89
all 8339
imp 8340 89
= 8236 5166
imp 8342 89
all 8343
imp 8344 89
imp 377 8345
imp 8341 8346
+ 3185 1
= 8348 3185
imp 8349 89
all 8350
imp 8351 89
+ 5170 1
+ 3185 5
= 8353 8354
imp 8355 89
all 8356
imp 8357 89
imp 108 8358
imp 8352 8359
all 8360
+ 5178 1
= 8362 112
imp 8363 89
all 8364
imp 8365 89
+ 5178 17
+ 8367 1
= 8368 135
imp 8369 89
all 8370
imp 8371 89
imp 108 8372
imp 8366 8373
all 8374
all 8375
spec 144 148 1266
spec 8376 148 8377
spec 8361 51 8378
spec 8347 5 8379
spec 92 148 1266
mp 8337 8380 8381
mp 373 8382 1266
mp 8304 8333 8383
= 8330 8216
= 8295 1
imp 8386 8314
spec 110 8330 1266
spec 8387 8216 8388
+ 5 3213
= 1 8176
= 8176 1
* 3394 5
* 3399 17
= 8394 1
+ 234 148
+ 4826 146
= 8397 1
+ 5 148
+ 17 146
= 8400 25
refl 8399
law 8402
subst 8401 148 3213 3243 8403
+ 1 146
= 8397 8405
spec 56 5 1266
refl 8396
law 8408
subst 8406 234 5 8407 8409
subst 8398 8399 8390 8404 8410
spec 3653 5 3659
subst 8395 8396 8390 8411 8412
= 8176 3295
= 702 1
= 1 1511
= 1511 1
+ 127 0
s 8418
= 8419 193
add0 112
law 8421
refl 4335
law 8423
subst 8420 4334 112 8422 8424
addS 112 0
law 8426
subst 8417 4335 249 8425 8427
refl 1500
law 8429
subst 8416 1500 249 8428 8430
subst 8415 1500 3394 3458 8431
refl 8216
law 8433
subst 8414 249 3394 8432 8434
subst 8392 8393 8390 8413 8435
subst 8391 8216 8390 8436 8434
+ 3213 5
spec 8257 5 8258
= 8295 42
refl 8330
law 8441
subst 8440 148 3213 3243 8442
subst 8386 8438 8390 8439 8443
subst 8386 8390 8216 8437 8444
mp 8385 8389 8445
mp 8300 8384 8446
mp 8226 8294 8447
mp 8185 8220 8448
= 8192 3714
imp 8450 89
all 8451
imp 8452 89
imp 121 8453
imp 7884 8454
* 933 17
+ 8456 1
= 8457 3251
imp 8458 89
all 8459
imp 8460 89
imp 108 8461
imp 7894 8462
all 8463
* 935 17
+ 8465 1
= 8466 148
imp 8467 89
all 8468
imp 8469 89
imp 108 8470
imp 7907 8471
all 8472
all 8473
spec 157 249 1266
spec 8474 17 8475
spec 8464 5 8476
spec 8455 1 8477
mp 1082 8478 1266
mp 108 8479 1266
mp 8181 8449 8480
intro 8481
intro 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
mp 1095 8175 8488
intro 8489
= 934 1007
imp 8491 89
all 8492
imp 8493 89
+ 1012 255
= 127 8495
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8494 8500
imp 8501 89
= 951 1026
imp 8503 89
all 8504
imp 8505 89
+ 1031 278
= 17 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8506 8512
imp 8513 89
imp 8514 89
imp 8502 8515
imp 8516 89
imp 8517 89
imp 999 8518
imp 8519 89
imp 8520 89
imp 248 8521
imp 8522 89
imp 8523 89
imp 232 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 1075 8544
all 8545
* 17 891
* 884 5
+ 8547 8548
s 8549
+ 8550 1
= 8551 297
imp 8552 89
all 8553
imp 8554 89
+ 302 8549
= 262 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8555 8561
imp 8562 89
* 5 891
+ 17 8564
s 8565
+ 8566 1
= 8567 316
imp 8568 89
all 8569
imp 8570 89
+ 321 8565
= 278 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 8579 89
imp 8563 8580
imp 8581 89
imp 287 8582
imp 271 8583
imp 254 8584
all 8585
all 8586
all 8587
imp 8588 2835
imp 8589 89
imp 8590 89
imp 248 8591
imp 8592 89
imp 8593 89
imp 232 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
ind 1075
* 17 884
* 288 5
+ 8616 8617
s 8618
+ 8619 1
= 8620 297
imp 8621 89
all 8622
imp 8623 89
+ 302 8618
= 262 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
* 5 884
+ 17 8633
s 8634
+ 8635 1
= 8636 316
imp 8637 89
all 8638
imp 8639 89
+ 321 8634
= 278 8641
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 8640 8646
imp 8647 89
imp 8648 89
imp 8632 8649
imp 8650 89
imp 287 8651
imp 271 8652
imp 254 8653
all 8654
all 8655
all 8656
imp 232 2832
imp 8658 89
imp 8659 89
imp 8657 8660
imp 8661 89
imp 8662 89
imp 248 8663
imp 8664 89
imp 8665 89
imp 232 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
spec 8612 51 1266
spec 8681 0 1266
+ 8616 291
s 8686
+ 8687 1
= 8688 297
imp 8689 89
all 8690
imp 8691 89
+ 302 8686
= 262 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8692 8698
imp 8699 89
imp 8700 8649
imp 8701 89
imp 287 8702
imp 271 8703
imp 254 8704
all 8705
all 8706
all 8707
imp 8708 342
imp 8709 89
imp 8710 89
imp 248 8711
imp 8712 89
imp 8713 89
imp 232 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
spec 363 5 1266
spec 8728 1 8729
mp 362 8685 8730
intro 8731
mp 8683 8684 8732
intro 8733
mp 8614 8615 8734
s 891
= 250 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 1312
all 8741
all 8742
all 8743
s 1651
* 8745 112
s 8746
= 934 8747
imp 8748 89
all 8749
imp 8750 89
* 1 8747
+ 8752 255
= 127 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8751 8758
imp 8759 89
* 8745 5
s 8761
= 951 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 278
= 17 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
imp 8775 89
imp 8760 8776
imp 8777 89
imp 8778 89
imp 8744 8779
imp 8780 89
imp 8781 89
imp 248 8782
imp 8783 89
imp 8784 89
imp 232 8785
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
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
s 889
= 250 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 1395
all 8811
all 8812
all 8813
s 1747
* 8815 112
s 8816
= 934 8817
imp 8818 89
all 8819
imp 8820 89
* 1 8817
+ 8822 255
= 127 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8821 8828
imp 8829 89
* 8815 5
s 8831
= 951 8832
imp 8833 89
all 8834
imp 8835 89
* 1 8832
+ 8837 278
= 17 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8836 8843
imp 8844 89
imp 8845 89
imp 8830 8846
imp 8847 89
imp 8848 89
imp 8814 8849
imp 8850 89
imp 8851 89
imp 248 8852
imp 8853 89
imp 8854 89
imp 232 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
* 262 884
* 288 255
+ 8876 8877
s 8878
+ 8879 1
= 8880 8747
imp 8881 89
all 8882
imp 8883 89
+ 8752 8878
= 127 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 8892 8776
imp 8893 89
imp 8894 89
imp 8744 8895
imp 8896 89
imp 8897 89
imp 248 8898
imp 8899 89
imp 8900 89
imp 232 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
* 5 127
+ 8919 386
spec 8873 8920 1266
+ 5 3239
spec 8916 8922 1266
= 250 891
imp 8924 89
all 8925
imp 8926 89
imp 8927 1312
all 8928
all 8929
all 8930
* 1651 112
s 8932
= 1216 8933
imp 8934 89
all 8935
imp 8936 89
* 1 8933
+ 8938 262
= 127 8939
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8937 8944
imp 8945 89
* 1651 5
s 8947
= 951 8948
imp 8949 89
all 8950
imp 8951 89
* 1 8948
+ 8953 278
= 17 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 8952 8959
imp 8960 89
imp 8961 89
imp 8946 8962
imp 8963 89
imp 8964 89
imp 8931 8965
imp 8966 89
imp 8967 89
imp 248 8968
imp 8969 89
imp 8970 89
imp 232 8971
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
* 288 278
+ 8876 8986
s 8987
+ 8988 1
= 8989 8747
imp 8990 89
all 8991
imp 8992 89
+ 8752 8987
= 127 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8993 8999
imp 9000 89
* 278 884
+ 262 9002
s 9003
+ 9004 1
= 9005 8762
imp 9006 89
all 9007
imp 9008 89
+ 8767 9003
= 17 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
imp 9017 89
imp 9001 9018
imp 9019 89
imp 9020 89
imp 8744 9021
imp 9022 89
imp 9023 89
imp 248 9024
imp 9025 89
imp 9026 89
imp 232 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 8985 9041
= 250 889
imp 9043 89
all 9044
imp 9045 89
imp 9046 1395
all 9047
all 9048
all 9049
* 1747 112
s 9051
= 934 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 255
= 127 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
* 1747 5
s 9066
= 951 9067
imp 9068 89
all 9069
imp 9070 89
* 1 9067
+ 9072 278
= 17 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9071 9078
imp 9079 89
imp 9080 89
imp 9065 9081
imp 9082 89
imp 9083 89
imp 9050 9084
imp 9085 89
imp 9086 89
imp 248 9087
imp 9088 89
imp 9089 89
imp 232 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
* 255 891
* 884 278
+ 9105 9106
s 9107
+ 9108 1
= 9109 8817
imp 9110 89
all 9111
imp 9112 89
+ 8822 9107
= 127 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
* 278 891
+ 255 9122
s 9123
+ 9124 1
= 9125 8832
imp 9126 89
all 9127
imp 9128 89
+ 8837 9123
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9129 9135
imp 9136 89
imp 9137 89
imp 9121 9138
imp 9139 89
imp 9140 89
imp 8814 9141
imp 9142 89
imp 9143 89
imp 248 9144
imp 9145 89
imp 9146 89
imp 232 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9104 9161
all 9162
imp 888 1730
all 9164
all 9165
all 9166
imp 9167 970
imp 9168 89
imp 9169 89
imp 248 9170
imp 9171 89
imp 9172 89
imp 232 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 995 1730
all 9188
all 9189
all 9190
* 255 889
* 891 278
+ 9192 9193
s 9194
+ 9195 1
= 9196 1007
imp 9197 89
all 9198
imp 9199 89
+ 1012 9194
= 127 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9200 9206
imp 9207 89
* 278 889
+ 255 9209
s 9210
+ 9211 1
= 9212 1026
imp 9213 89
all 9214
imp 9215 89
+ 1031 9210
= 17 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9216 9222
imp 9223 89
imp 9224 89
imp 9208 9225
imp 9226 89
imp 9227 89
imp 9191 9228
imp 9229 89
imp 9230 89
imp 248 9231
imp 9232 89
imp 9233 89
imp 232 9234
imp 9235 89
imp 9236 89
all 9237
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
imp 9187 9248
all 9249
all 9250
+ 1830 892
s 9252
+ 9253 1
= 9254 297
imp 9255 89
all 9256
imp 9257 89
+ 302 9252
= 262 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9258 9264
imp 9265 89
imp 9266 1863
imp 9267 89
imp 287 9268
imp 271 9269
imp 888 9270
all 9271
all 9272
all 9273
imp 9274 970
imp 9275 89
imp 9276 89
imp 248 9277
imp 9278 89
imp 9279 89
imp 232 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 995 9270
all 9295
all 9296
all 9297
* 255 1274
+ 9299 1001
s 9300
+ 9301 1
= 9302 1007
imp 9303 89
all 9304
imp 9305 89
+ 1012 9300
= 127 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9306 9312
imp 9313 89
+ 255 2290
s 9315
+ 9316 1
= 9317 1026
imp 9318 89
all 9319
imp 9320 89
+ 1031 9315
= 17 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9321 9327
imp 9328 89
imp 9329 89
imp 9314 9330
imp 9331 89
imp 9332 89
imp 9298 9333
imp 9334 89
imp 9335 89
imp 248 9336
imp 9337 89
imp 9338 89
imp 232 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9294 9353
all 9354
all 9355
all 9356
spec 1068 127 1266
spec 9357 112 9358
spec 9251 17 9359
spec 9163 5 9360
spec 9042 1 9361
mp 990 9362 1266
mp 1063 8923 9363
intro 9364
mp 8918 8921 9365
intro 9366
mp 8875 1266 9367
intro 9368
gen 9369
mp 1071 1266 9370
intro 9371
dne 9372
mp 8805 1266 9373
intro 9374
gen 9375
mp 1074 1266 9376
intro 9377
dne 9378
intro 9379
gen 9380
mp 8546 8735 9381
gen 9382
gen 9383
mp 1078 8490 9384
intro 9385
* 255 884
+ 262 9387
s 9388
+ 9389 1
= 9390 8762
imp 9391 89
all 9392
imp 9393 89
+ 8767 9388
= 17 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
imp 9402 89
imp 8892 9403
imp 9404 89
imp 9405 89
imp 8744 9406
imp 9407 89
imp 9408 89
imp 248 9409
imp 9410 89
imp 9411 89
imp 232 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
* 290 891
* 884 262
+ 9427 9428
s 9429
+ 9430 1
= 9431 8817
imp 9432 89
all 9433
imp 9434 89
+ 8822 9429
= 127 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9435 9441
imp 9442 89
* 262 891
+ 290 9444
s 9445
+ 9446 1
= 9447 8832
imp 9448 89
all 9449
imp 9450 89
+ 8837 9445
= 17 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9451 9457
imp 9458 89
imp 9459 89
imp 9443 9460
imp 9461 89
imp 9462 89
imp 8814 9463
imp 9464 89
imp 9465 89
imp 248 9466
imp 9467 89
imp 9468 89
imp 232 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
s 1274
= 250 9484
imp 9485 89
all 9486
imp 9487 89
imp 9488 1730
all 9489
all 9490
all 9491
* 288 889
* 891 290
+ 9493 9494
s 9495
+ 9496 1
s 991
* 9498 112
s 9499
= 9497 9500
imp 9501 89
all 9502
imp 9503 89
* 1 9500
+ 9505 9495
= 127 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
* 290 889
+ 288 9514
s 9515
+ 9516 1
* 9498 5
s 9518
= 9517 9519
imp 9520 89
all 9521
imp 9522 89
* 1 9519
+ 9524 9515
= 17 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 9523 9530
imp 9531 89
imp 9532 89
imp 9513 9533
imp 9534 89
imp 9535 89
imp 9492 9536
imp 9537 89
imp 9538 89
imp 248 9539
imp 9540 89
imp 9541 89
imp 232 9542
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
imp 9553 89
all 9554
imp 9555 89
s 1357
= 250 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 1867
all 9562
all 9563
all 9564
* 884 1274
* 889 288
+ 9566 9567
s 9568
+ 9569 1
s 8736
* 9571 112
s 9572
= 9570 9573
imp 9574 89
all 9575
imp 9576 89
* 1 9573
+ 9578 9568
= 127 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9577 9584
imp 9585 89
* 288 1274
+ 884 9587
s 9588
+ 9589 1
* 9571 5
s 9591
= 9590 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 9588
= 17 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 89
imp 9586 9606
imp 9607 89
imp 9608 89
imp 9565 9609
imp 9610 89
imp 9611 89
imp 248 9612
imp 9613 89
imp 9614 89
imp 232 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
= 9431 8832
imp 9630 89
all 9631
imp 9632 89
+ 8837 9429
= 17 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9633 9639
imp 9640 89
= 169 8736
imp 9642 89
all 9643
imp 9644 89
imp 9645 827
all 9646
all 9647
imp 9648 89
imp 9641 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
= 250 9519
imp 9657 89
all 9658
imp 9659 89
+ 9524 112
= 17 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9660 9666
imp 9667 89
= 169 8806
imp 9669 89
all 9670
imp 9671 89
imp 858 472
imp 9672 9673
all 9674
all 9675
imp 9676 89
imp 9668 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
* 278 290
+ 9686 4285
* 168 288
s 9688
= 7 9689
imp 9690 89
all 9691
imp 9692 89
* 1 9689
+ 9694 5
= 884 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 9693 9700
imp 9701 89
imp 9702 472
imp 811 9703
all 9704
all 9705
imp 9706 89
imp 807 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
all 9715
= 891 819
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 817 9721
imp 9722 89
imp 9723 472
imp 811 9724
all 9725
all 9726
imp 9727 89
imp 807 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
all 9736
all 9737
spec 842 112 1266
spec 9738 17 9739
spec 9716 933 9740
spec 9685 9687 9741
s 1692
= 250 9743
imp 9744 89
all 9745
imp 9746 89
imp 9747 1941
all 9748
all 9749
all 9750
* 891 1357
* 1274 884
+ 9752 9753
s 9754
+ 9755 1
s 8806
* 9757 112
s 9758
= 9756 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 9754
= 127 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
* 884 1357
+ 891 9773
s 9774
+ 9775 1
* 9757 5
s 9777
= 9776 9778
imp 9779 89
all 9780
imp 9781 89
* 1 9778
+ 9783 9774
= 17 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9782 9789
imp 9790 89
imp 9791 89
imp 9772 9792
imp 9793 89
imp 9794 89
imp 9751 9795
imp 9796 89
imp 9797 89
imp 248 9798
imp 9799 89
imp 9800 89
imp 232 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
s 1829
= 250 9816
imp 9817 89
all 9818
imp 9819 89
imp 9820 2456
all 9821
all 9822
all 9823
* 889 1692
* 1357 891
+ 9825 9826
s 9827
+ 9828 1
s 9484
* 9830 112
s 9831
= 9829 9832
imp 9833 89
all 9834
imp 9835 89
* 1 9832
+ 9837 9827
= 127 9838
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 9836 9843
imp 9844 89
* 891 1692
+ 889 9846
s 9847
+ 9848 1
* 9830 5
s 9850
= 9849 9851
imp 9852 89
all 9853
imp 9854 89
* 1 9851
+ 9856 9847
= 17 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 9855 9862
imp 9863 89
imp 9864 89
imp 9845 9865
imp 9866 89
imp 9867 89
imp 9824 9868
imp 9869 89
imp 9870 89
imp 248 9871
imp 9872 89
imp 9873 89
imp 232 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
= 169 9484
imp 9889 89
all 9890
imp 9891 89
imp 9892 827
all 9893
all 9894
imp 9895 89
imp 9605 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
= 250 9778
imp 9904 89
all 9905
imp 9906 89
+ 9783 112
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9907 9913
imp 9914 89
= 169 9557
imp 9916 89
all 9917
imp 9918 89
imp 9919 9673
all 9920
all 9921
imp 9922 89
imp 9915 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
spec 9716 1651 9740
spec 9931 9388 9932
s 1903
= 250 9934
imp 9935 89
all 9936
imp 9937 89
* 2418 5
+ 2546 9939
s 9940
+ 9941 1
= 9942 297
imp 9943 89
all 9944
imp 9945 89
+ 302 9940
= 262 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9954 2578
imp 9955 89
imp 287 9956
imp 271 9957
imp 9938 9958
all 9959
all 9960
all 9961
* 1274 1829
* 1692 889
+ 9963 9964
s 9965
+ 9966 1
s 9557
* 9968 112
s 9969
= 9967 9970
imp 9971 89
all 9972
imp 9973 89
* 1 9970
+ 9975 9965
= 127 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9974 9981
imp 9982 89
* 889 1829
+ 1274 9984
s 9985
+ 9986 1
* 9968 5
s 9988
= 9987 9989
imp 9990 89
all 9991
imp 9992 89
* 1 9989
+ 9994 9985
= 17 9995
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9993 10000
imp 10001 89
imp 10002 89
imp 9983 10003
imp 10004 89
imp 10005 89
imp 9962 10006
imp 10007 89
imp 10008 89
imp 248 10009
imp 10010 89
imp 10011 89
imp 232 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
s 2418
= 250 10027
imp 10028 89
all 10029
imp 10030 89
v n20
* 17 10032
* 2545 5
+ 10033 10034
s 10035
+ 10036 1
= 10037 297
imp 10038 89
all 10039
imp 10040 89
+ 302 10035
= 262 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10041 10047
imp 10048 89
* 5 10032
+ 17 10050
s 10051
+ 10052 1
= 10053 316
imp 10054 89
all 10055
imp 10056 89
+ 321 10051
= 278 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
imp 10065 89
imp 10049 10066
imp 10067 89
imp 287 10068
imp 271 10069
imp 10031 10070
all 10071
all 10072
all 10073
* 1357 1903
* 1829 1274
+ 10075 10076
s 10077
+ 10078 1
s 9743
* 10080 112
s 10081
= 10079 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 10077
= 127 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
* 1274 1903
+ 1357 10096
s 10097
+ 10098 1
* 10080 5
s 10100
= 10099 10101
imp 10102 89
all 10103
imp 10104 89
* 1 10101
+ 10106 10097
= 17 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10105 10112
imp 10113 89
imp 10114 89
imp 10095 10115
imp 10116 89
imp 10117 89
imp 10074 10118
imp 10119 89
imp 10120 89
imp 248 10121
imp 10122 89
imp 10123 89
imp 232 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
= 262 225
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 223 10143
imp 10144 89
= 884 264
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 261 10150
imp 10151 89
= 884 9947
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 9946 10157
imp 10158 89
imp 10159 2578
imp 10160 89
imp 287 10161
imp 10152 10162
imp 9938 10163
all 10164
all 10165
all 10166
= 262 9976
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 9974 10172
imp 10173 89
imp 10174 10003
imp 10175 89
imp 10176 89
imp 10167 10177
imp 10178 89
imp 10179 89
imp 248 10180
imp 10181 89
imp 10182 89
imp 10145 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
spec 10136 112 1266
s 5318
= 217 10196
imp 10197 89
all 10198
imp 10199 89
* 1 10196
+ 10201 51
= 255 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10200 10207
imp 10208 89
* 249 290
s 10210
= 169 10211
imp 10212 89
all 10213
imp 10214 89
* 1 10211
+ 10216 17
= 288 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10215 10222
imp 10223 89
* 295 290
s 10225
= 2423 10226
imp 10227 89
all 10228
imp 10229 89
* 1 10226
+ 10231 2421
= 288 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10230 10237
imp 10238 89
imp 10239 2452
imp 10240 89
imp 287 10241
imp 10224 10242
imp 9820 10243
all 10244
all 10245
all 10246
* 9830 278
s 10248
= 9829 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 9827
= 255 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
imp 10262 9865
imp 10263 89
imp 10264 89
imp 10247 10265
imp 10266 89
imp 10267 89
imp 248 10268
imp 10269 89
imp 10270 89
imp 10209 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
spec 10192 17 1266
s 4310
= 217 10281
imp 10282 89
all 10283
imp 10284 89
* 1 10281
+ 10286 51
= 278 10287
imp 10288 89
all 10289
imp 10290 89
imp 10291 89
imp 10285 10292
imp 10293 89
= 112 241
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 239 10299
imp 10300 89
* 249 262
s 10302
= 169 10303
imp 10304 89
all 10305
imp 10306 89
* 1 10303
+ 10308 17
= 290 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10307 10314
imp 10315 89
= 255 280
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 277 10321
imp 10322 89
* 295 262
s 10324
= 1908 10325
imp 10326 89
all 10327
imp 10328 89
* 1 10325
+ 10330 1906
= 290 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10329 10336
imp 10337 89
= 255 1929
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 1928 10343
imp 10344 89
imp 10345 89
imp 10338 10346
imp 10347 89
imp 10323 10348
imp 10316 10349
imp 9747 10350
all 10351
all 10352
all 10353
* 9757 127
s 10355
= 9756 10356
imp 10357 89
all 10358
imp 10359 89
* 1 10356
+ 10361 9754
= 278 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10360 10367
imp 10368 89
= 112 9784
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 9782 10374
imp 10375 89
imp 10376 89
imp 10369 10377
imp 10378 89
imp 10379 89
imp 10354 10380
imp 10381 89
imp 10382 89
imp 10301 10383
imp 10384 89
imp 10385 89
imp 10294 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
spec 10277 5 1266
spec 10389 1 1266
* 51 262
s 10394
= 217 10395
imp 10396 89
all 10397
imp 10398 89
* 1 10395
+ 10400 51
= 290 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10399 10406
imp 10407 89
= 233 8736
imp 10409 89
all 10410
imp 10411 89
= 233 8806
imp 10413 89
all 10414
imp 10415 89
* 51 290
s 10417
= 7 10418
imp 10419 89
all 10420
imp 10421 89
* 1 10418
+ 10423 5
= 288 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10422 10429
imp 10430 89
= 7 10281
imp 10432 89
all 10433
imp 10434 89
+ 10286 5
= 278 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10431 10443
imp 10416 10444
= 7 527
imp 10446 89
all 10447
imp 10448 89
* 1 527
+ 10450 5
= 255 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10449 10456
imp 10457 89
imp 9702 10458
imp 9892 10459
all 10460
spec 10461 0 1266
spec 10445 51 10462
spec 368 884 1266
mp 10412 10463 10464
mp 10408 10465 1266
mp 232 1266 10466
= 233 10196
imp 10468 89
all 10469
imp 10470 89
+ 10201 0
= 255 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
* 51 255
s 10480
= 7 10481
imp 10482 89
all 10483
imp 10484 89
* 1 10481
+ 10486 5
= 262 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10485 10492
imp 10493 89
s 4826
= 7 10495
imp 10496 89
all 10497
imp 10498 89
* 1 10495
+ 10500 5
= 112 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10499 10506
imp 10507 89
imp 10494 10508
imp 10416 10509
spec 9894 0 1266
spec 10510 0 10511
mp 10412 10512 10464
mp 10479 10513 1266
mp 248 1266 10514
= 17 1274
imp 10516 89
= 250 1357
imp 10518 89
all 10519
imp 10520 89
* 295 884
s 10522
= 1834 10523
imp 10524 89
all 10525
imp 10526 89
* 1 10523
+ 10528 1832
= 891 10529
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 10527 10534
imp 10535 89
+ 295 1
= 10537 9557
imp 10538 89
all 10539
imp 10540 89
s 702
+ 10542 1
= 10543 9743
imp 10544 89
all 10545
imp 10546 89
* 10542 891
s 10548
= 7 10549
imp 10550 89
all 10551
imp 10552 89
* 1 10549
+ 10554 5
= 889 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
* 10542 262
s 10563
= 7 10564
imp 10565 89
all 10566
imp 10567 89
* 1 10564
+ 10569 5
= 290 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10568 10575
imp 10576 89
imp 10562 10577
imp 10547 10578
* 1357 1
+ 1710 10580
= 169 9816
imp 10582 89
all 10583
imp 10584 89
* 168 889
s 10586
= 7 10587
imp 10588 89
all 10589
imp 10590 89
* 1 10587
+ 10592 5
= 1274 10593
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 10591 10598
imp 10599 89
imp 10600 858
imp 10585 10601
all 10602
spec 10603 168 1266
spec 10579 10581 10604
= 703 5
imp 10606 89
all 10607
imp 10608 89
= 10543 6
imp 10610 89
all 10611
imp 10612 89
imp 10609 10613
spec 175 168 1266
spec 10614 1274 10615
mp 10521 10616 1266
mp 10541 10605 10617
= 1850 10226
imp 10619 89
all 10620
imp 10621 89
+ 10231 1848
= 288 10623
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 10622 10628
imp 10629 89
imp 10630 89
imp 10536 10631
= 7 10211
imp 10633 89
all 10634
imp 10635 89
+ 10216 5
= 288 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
* 249 884
s 10645
= 169 10646
imp 10647 89
all 10648
imp 10649 89
* 1 10646
+ 10651 17
= 891 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10650 10657
imp 10658 89
= 703 1692
imp 10660 89
all 10661
imp 10662 89
* 702 891
s 10664
= 250 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 112
= 889 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
* 702 288
s 10679
= 7 10680
imp 10681 89
all 10682
imp 10683 89
* 1 10680
+ 10685 5
= 884 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 10684 10691
imp 10692 89
* 112 1903
+ 10694 1905
s 10695
+ 10696 1
= 10697 10549
imp 10698 89
all 10699
imp 10700 89
+ 10554 10695
= 889 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
+ 112 1921
s 10710
+ 10711 1
* 10542 288
s 10713
= 10712 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 10710
= 884 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
imp 10727 89
imp 10709 10728
imp 10729 89
imp 10693 10730
imp 10678 10731
imp 10663 10732
= 951 1829
imp 10734 89
all 10735
imp 10736 89
* 704 889
s 10738
= 169 10739
imp 10740 89
all 10741
imp 10742 89
* 1 10739
+ 10744 17
= 1274 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10743 10750
imp 10751 89
* 704 884
s 10753
= 7 10754
imp 10755 89
all 10756
imp 10757 89
* 1 10754
+ 10759 5
= 891 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10758 10765
imp 10766 89
* 2036 889
s 10768
= 2423 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 2421
= 1274 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
* 2036 884
s 10783
= 2439 10784
imp 10785 89
all 10786
imp 10787 89
* 1 10784
+ 10789 2437
= 891 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10788 10795
imp 10796 89
imp 10797 89
imp 10782 10798
imp 10799 89
imp 10767 10800
imp 10752 10801
imp 10737 10802
all 10803
= 250 1903
imp 10805 89
all 10806
imp 10807 89
* 249 1274
s 10809
= 169 10810
imp 10811 89
all 10812
imp 10813 89
* 1 10810
+ 10815 17
= 1357 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10814 10821
imp 10822 89
* 249 891
s 10824
= 7 10825
imp 10826 89
all 10827
imp 10828 89
* 1 10825
+ 10830 5
= 889 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10829 10836
imp 10837 89
* 295 1274
s 10839
= 9942 10840
imp 10841 89
all 10842
imp 10843 89
* 1 10840
+ 10845 9940
= 1357 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10844 10851
imp 10852 89
* 295 891
s 10854
= 2565 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 2563
= 889 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
imp 10868 89
imp 10853 10869
imp 10870 89
imp 10838 10871
imp 10823 10872
imp 10808 10873
all 10874
all 10875
spec 10876 17 1266
spec 10804 5 10877
spec 10733 1 10878
mp 10521 10879 1266
all 10603
= 169 9934
imp 10882 89
all 10883
imp 10884 89
* 168 1274
s 10886
= 7 10887
imp 10888 89
all 10889
imp 10890 89
* 1 10887
+ 10892 5
= 1357 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
imp 10900 9702
imp 10885 10901
all 10902
all 10903
= 703 9743
imp 10905 89
all 10906
imp 10907 89
* 702 262
s 10909
= 7 10910
imp 10911 89
all 10912
imp 10913 89
* 1 10910
+ 10915 5
= 290 10916
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
imp 10914 10921
imp 10922 89
= 7 10665
imp 10924 89
all 10925
imp 10926 89
+ 10670 5
= 889 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10927 10933
imp 10934 89
imp 10923 10935
imp 10908 10936
imp 10904 10937
= 169 10027
imp 10939 89
all 10940
imp 10941 89
* 168 1357
s 10943
= 7 10944
imp 10945 89
all 10946
imp 10947 89
* 1 10944
+ 10949 5
= 1692 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10948 10955
imp 10956 89
* 168 884
s 10958
= 7 10959
imp 10960 89
all 10961
imp 10962 89
* 1 10959
+ 10964 5
= 891 10965
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 10963 10970
imp 10971 89
imp 10957 10972
imp 10942 10973
all 10974
all 10975
imp 858 10600
imp 10585 10977
imp 10976 10978
all 10979
* 168 1692
s 10981
= 7 10982
imp 10983 89
all 10984
imp 10985 89
* 1 10982
+ 10987 5
= 1829 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10986 10993
imp 10994 89
* 168 891
s 10996
= 7 10997
imp 10998 89
all 10999
imp 11000 89
* 1 10997
+ 11002 5
= 889 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
imp 10995 11010
imp 654 11011
all 11012
all 11013
imp 9702 10900
imp 866 11015
imp 11014 11016
all 11017
all 11018
* 168 1829
s 11020
= 7 11021
imp 11022 89
all 11023
imp 11024 89
* 1 11021
+ 11026 5
= 1903 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11025 11032
imp 11033 89
= 1274 662
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 660 11039
imp 11040 89
imp 11034 11041
imp 654 11042
all 11043
all 11044
= 891 772
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 770 11050
imp 11051 89
imp 11052 10957
imp 866 11053
imp 11045 11054
all 11055
all 11056
all 11057
* 168 1903
s 11059
= 7 11060
imp 11061 89
all 11062
imp 11063 89
* 1 11060
+ 11065 5
= 2418 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
imp 11064 11071
imp 11072 89
imp 11073 669
imp 654 11074
all 11075
all 11076
imp 873 10995
imp 866 11078
imp 11077 11079
all 11080
all 11081
all 11082
all 11083
= 2545 851
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 849 11089
imp 11090 89
imp 11091 669
imp 654 11092
all 11093
all 11094
= 1903 662
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 660 11100
imp 11101 89
imp 873 11102
imp 866 11103
imp 11095 11104
all 11105
all 11106
all 11107
all 11108
all 11109
spec 882 884 1266
spec 11110 288 11111
spec 11084 255 11112
spec 11058 278 11113
spec 11019 9484 11114
spec 10980 17 11115
spec 10938 5 11116
mp 10881 11117 1266
mp 9561 11118 1266
mp 271 11119 1266
mp 10659 10880 11120
imp 10972 669
imp 10585 11122
all 11123
all 11124
imp 11010 826
imp 10885 11126
all 11127
all 11128
* 702 278
s 11130
= 7 11131
imp 11132 89
all 11133
imp 11134 89
* 1 11131
+ 11136 5
= 255 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11135 11142
imp 11143 89
imp 11144 10693
imp 10908 11145
imp 11129 11146
imp 10942 10601
all 11148
all 11149
imp 669 10972
imp 10585 11151
imp 11150 11152
all 11153
imp 654 10901
all 11155
all 11156
imp 826 11010
imp 866 11158
imp 11157 11159
all 11160
all 11161
= 891 662
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 660 11167
imp 11168 89
imp 10957 11169
imp 654 11170
all 11171
all 11172
= 288 772
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 770 11178
imp 11179 89
imp 11180 10600
imp 866 11181
imp 11173 11182
all 11183
all 11184
all 11185
imp 10995 669
imp 654 11187
all 11188
all 11189
imp 873 10900
imp 866 11191
imp 11190 11192
all 11193
all 11194
all 11195
all 11196
= 1903 851
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 849 11202
imp 11203 89
imp 11204 669
imp 654 11205
all 11206
all 11207
= 1692 662
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 660 11213
imp 11214 89
imp 873 11215
imp 866 11216
imp 11208 11217
all 11218
all 11219
all 11220
all 11221
all 11222
spec 882 290 1266
spec 11223 262 11224
spec 11197 127 11225
spec 11186 112 11226
spec 11162 9484 11227
spec 11154 17 11228
spec 11147 1 11229
mp 11125 11230 1266
mp 9561 11231 1266
mp 287 11232 1266
mp 10644 11121 11233
mp 10536 1266 1266
intro 11235
intro 11236
mp 10632 11234 11237
intro 11238
dne 11239
mp 10536 10618 11240
mp 1846 1266 11241
= 7 10714
imp 11243 89
all 11244
imp 11245 89
+ 10719 5
= 884 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11246 11252
imp 11253 89
* 10542 278
s 11255
= 7 11256
imp 11257 89
all 11258
imp 11259 89
* 1 11256
+ 11261 5
= 255 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11260 11267
imp 11268 89
imp 11254 11269
imp 10547 11270
* 1 1692
+ 5 11272
spec 11124 168 1266
spec 11271 11273 11274
mp 10541 11275 10617
mp 10630 1266 1266
intro 11277
intro 11278
mp 10632 11234 11279
intro 11280
dne 11281
mp 10630 11276 11282
mp 1862 11242 11283
intro 11284
intro 11285
= 113 1357
imp 11287 89
all 11288
imp 11289 89
= 112 1
imp 11291 89
imp 11292 10609
imp 764 11293
spec 210 17 1266
spec 11294 1274 11295
= 703 6
imp 11297 89
all 11298
imp 11299 89
imp 11300 764
spec 400 17 1266
spec 11301 1274 11302
mp 9561 11303 1266
mp 11290 11296 11304
mp 10517 11305 1266
mp 10521 11286 11306
mp 1865 1266 11307
intro 11308
* 1829 17
+ 10694 11310
s 11311
+ 11312 1
s 6
* 11314 262
s 11315
= 11313 11316
imp 11317 89
all 11318
imp 11319 89
* 1 11316
+ 11321 11311
= 290 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11320 11327
imp 11328 89
+ 112 1904
s 11330
+ 11331 1
* 11314 278
s 11333
= 11332 11334
imp 11335 89
all 11336
imp 11337 89
* 1 11334
+ 11339 11330
= 255 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11338 11345
imp 11346 89
imp 11347 89
imp 11329 11348
imp 11349 89
= 1 112
refl 17
law 11352
subst 11351 17 1274 1266 11353
+ 1921 11310
s 11355
+ 11356 1
* 10080 262
s 11358
= 11357 11359
imp 11360 89
all 11361
imp 11362 89
* 1 11359
+ 11364 11355
= 290 11365
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11363 11370
imp 11371 89
+ 5 1904
s 11373
+ 11374 1
* 10080 278
s 11376
= 11375 11377
imp 11378 89
all 11379
imp 11380 89
* 1 11377
+ 11382 11373
= 255 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11381 11388
imp 11389 89
imp 11390 89
imp 11372 11391
imp 11392 89
* 9557 255
s 11394
= 169 11395
imp 11396 89
all 11397
imp 11398 89
* 1 11395
+ 11400 17
= 262 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11399 11406
imp 11407 89
+ 9484 1
= 11409 11395
imp 11410 89
all 11411
imp 11412 89
+ 11400 1274
= 262 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11413 11419
imp 11420 89
+ 9557 1
* 9743 262
s 11423
= 11422 11424
imp 11425 89
all 11426
imp 11427 89
* 1 11424
+ 11429 1357
= 290 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11428 11435
imp 11436 89
= 7 11424
imp 11438 89
all 11439
imp 11440 89
+ 11429 5
= 290 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11441 11447
imp 11448 89
= 1274 1
imp 11449 11450
imp 11437 11451
* 9816 290
s 11453
= 169 11454
imp 11455 89
all 11456
imp 11457 89
* 1 11454
+ 11459 17
= 288 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11458 11465
imp 11466 89
= 7 11454
imp 11468 89
all 11469
imp 11470 89
+ 11459 5
= 288 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11471 11477
imp 11478 89
imp 11479 104
imp 11467 11480
all 11481
* 249 288
s 11483
= 169 11484
imp 11485 89
all 11486
imp 11487 89
* 1 11484
+ 11489 17
= 884 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11488 11495
imp 11496 89
= 7 11484
imp 11498 89
all 11499
imp 11500 89
+ 11489 5
= 884 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
imp 11509 104
imp 11497 11510
all 11511
all 11512
= 891 605
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 604 11518
imp 11519 89
= 891 280
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 277 11525
imp 11526 89
imp 11527 104
imp 11520 11528
all 11529
all 11530
all 11531
spec 759 255 1266
spec 11532 278 11533
spec 11513 1274 11534
spec 11482 889 11535
spec 11452 5 11536
* 9557 884
s 11538
= 11409 11539
imp 11540 89
all 11541
imp 11542 89
* 1 11539
+ 11544 1274
= 891 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11543 11550
imp 11551 89
= 11422 9557
imp 11553 89
all 11554
imp 11555 89
+ 9743 1
= 11557 9743
imp 11558 89
all 11559
imp 11560 89
* 9743 891
s 11562
= 7 11563
imp 11564 89
all 11565
imp 11566 89
* 1 11563
+ 11568 5
= 889 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11567 11574
imp 11575 89
imp 11576 11449
imp 11561 11577
spec 10603 1274 1266
spec 11578 889 11579
spec 92 9484 1266
mp 11556 11580 11581
mp 11552 11582 1266
mp 11421 11537 11583
* 6 262
s 11585
= 250 11586
imp 11587 89
all 11588
imp 11589 89
* 1 11586
+ 11591 112
= 290 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11590 11597
imp 11598 89
subst 11599 17 1274 1266 1266
mp 11408 11584 11600
+ 10075 1905
s 11602
+ 11603 1
= 11604 11359
imp 11605 89
all 11606
imp 11607 89
+ 11364 11602
= 290 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11608 11614
imp 11615 89
+ 1357 1921
s 11617
+ 11618 1
= 11619 11377
imp 11620 89
all 11621
imp 11622 89
+ 11382 11617
= 255 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11623 11629
imp 11630 89
imp 11631 89
imp 11616 11632
imp 11633 89
* 9557 127
s 11635
= 7 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 5
= 278 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
+ 8806 1
= 11650 11636
imp 11651 89
all 11652
imp 11653 89
+ 11641 889
= 278 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11654 11660
imp 11661 89
* 9743 278
s 11663
= 11409 11664
imp 11665 89
all 11666
imp 11667 89
* 1 11664
+ 11669 1274
= 255 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11668 11675
imp 11676 89
= 7 11664
imp 11678 89
all 11679
imp 11680 89
+ 11669 5
= 255 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11681 11687
imp 11688 89
= 889 1
imp 11689 11690
imp 11677 11691
* 9816 255
s 11693
= 169 11694
imp 11695 89
all 11696
imp 11697 89
* 1 11694
+ 11699 17
= 262 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11698 11705
imp 11706 89
= 7 11694
imp 11708 89
all 11709
imp 11710 89
+ 11699 5
= 262 11712
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 11711 11717
imp 11718 89
imp 11719 104
imp 11707 11720
all 11721
= 7 10303
imp 11723 89
all 11724
imp 11725 89
+ 10308 5
= 290 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11726 11732
imp 11733 89
imp 11734 104
imp 10316 11735
all 11736
all 11737
= 288 605
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 604 11743
imp 11744 89
= 288 280
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 277 11750
imp 11751 89
imp 11752 104
imp 11745 11753
all 11754
all 11755
all 11756
spec 759 127 1266
spec 11757 112 11758
spec 11738 1274 11759
spec 11722 891 11760
spec 11692 1 11761
* 9557 290
s 11763
= 11650 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 889
= 288 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
* 9743 288
s 11778
= 7 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 5
= 884 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
imp 11792 11689
imp 11561 11793
spec 11124 1274 1266
spec 11794 891 11795
mp 11556 11796 11581
mp 11777 11797 1266
mp 11662 11762 11798
* 6 278
s 11800
= 169 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 17
= 255 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
subst 11814 17 1274 1266 1266
mp 11649 11799 11815
* 9968 127
s 11817
= 9987 11818
imp 11819 89
all 11820
imp 11821 89
* 1 11818
+ 11823 9985
= 278 11824
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 11822 11829
imp 11830 89
* 9968 255
s 11832
= 9967 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 9965
= 262 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
mp 11846 1266 1266
mp 11831 11847 1266
intro 11848
subst 11634 891 1 11816 11849
subst 11393 889 5 11601 11850
subst 11350 1274 17 11354 11851
mp 1865 1266 11852
intro 11853
mp 10517 11309 11854
intro 11855
dne 11856
intro 11857
intro 11858
intro 11859
gen 11860
gen 11861
gen 11862
mp 9565 1266 11863
mp 9586 1266 1266
mp 9605 11865 1266
intro 11866
mp 9608 11864 11867
intro 11868
mp 9611 10515 11869
intro 11870
mp 9614 10467 11871
intro 11872
mp 9617 10393 11873
intro 11874
mp 10391 10392 11875
intro 11876
mp 10279 10280 11877
intro 11878
mp 10194 10195 11879
intro 11880
intro 11881
mp 9895 1266 1266
intro 11883
intro 11884
mp 9897 1266 11885
intro 11886
dne 11887
mp 9895 11882 11888
intro 11889
mp 9605 1266 1266
intro 11891
intro 11892
mp 9897 1266 11893
intro 11894
dne 11895
mp 9605 11890 11896
intro 11897
mp 9898 11898 1266
mp 10138 1266 11899
intro 11900
gen 11901
mp 9900 1266 11902
intro 11903
dne 11904
mp 10026 1266 11905
intro 11906
gen 11907
mp 9903 9933 11908
intro 11909
dne 11910
intro 11911
mp 9648 1266 1266
intro 11913
intro 11914
mp 9650 1266 11915
intro 11916
dne 11917
mp 9648 11912 11918
intro 11919
mp 9641 1266 1266
intro 11921
intro 11922
mp 9650 1266 11923
intro 11924
dne 11925
mp 9641 11920 11926
intro 11927
mp 9651 11928 1266
mp 9888 1266 11929
intro 11930
gen 11931
mp 9653 1266 11932
intro 11933
dne 11934
mp 9815 1266 11935
intro 11936
gen 11937
mp 9656 9742 11938
intro 11939
dne 11940
intro 11941
mp 966 1266 1266
intro 11943
intro 11944
mp 968 1266 11945
intro 11946
dne 11947
mp 966 11942 11948
intro 11949
mp 950 1266 1266
intro 11951
intro 11952
mp 968 1266 11953
intro 11954
dne 11955
mp 950 11950 11956
intro 11957
mp 969 1266 1266
intro 11959
intro 11960
mp 971 1266 11961
intro 11962
dne 11963
mp 969 11958 11964
intro 11965
mp 932 1266 1266
intro 11967
intro 11968
mp 971 1266 11969
intro 11970
dne 11971
mp 932 11966 11972
intro 11973
mp 972 1266 1266
intro 11975
intro 11976
mp 974 1266 11977
intro 11978
dne 11979
mp 972 11974 11980
intro 11981
mp 248 1266 1266
intro 11983
intro 11984
mp 974 1266 11985
intro 11986
dne 11987
mp 248 11982 11988
intro 11989
mp 975 1266 1266
intro 11991
intro 11992
mp 977 1266 11993
intro 11994
dne 11995
mp 975 11990 11996
intro 11997
mp 232 1266 1266
intro 11999
intro 12000
mp 977 1266 12001
intro 12002
dne 12003
mp 232 11998 12004
intro 12005
mp 978 12006 1266
mp 9629 1266 12007
intro 12008
gen 12009
mp 980 1266 12010
intro 12011
dne 12012
mp 9556 1266 12013
intro 12014
gen 12015
mp 983 1266 12016
intro 12017
dne 12018
mp 9483 1266 12019
intro 12020
gen 12021
mp 986 1266 12022
intro 12023
dne 12024
mp 9426 1266 12025
intro 12026
gen 12027
mp 989 1266 12028
intro 12029
dne 12030
intro 12031
gen 12032
gen 12033
gen 12034
gen 12035
gen 12036
mp 1069 9386 12037
intro 12038
imp 11734 89
all 12040
imp 858 89
all 12042
imp 12043 89
= 884 465
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 454 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
all 12054
spec 482 255 1266
spec 12055 278 12056
spec 12044 5 12057
* 702 290
s 12059
= 7 12060
imp 12061 89
all 12062
imp 12063 89
* 1 12060
+ 12065 5
= 288 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
= 169 530
imp 12074 89
all 12075
imp 12076 89
* 1 530
+ 12078 17
= 255 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
= 7 530
imp 12087 89
all 12088
imp 12089 89
+ 12078 5
= 255 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12090 12096
imp 12097 89
* 702 255
s 12099
= 169 12100
imp 12101 89
all 12102
imp 12103 89
* 1 12100
+ 12105 17
= 262 12106
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12104 12111
imp 12112 89
= 7 12100
imp 12114 89
all 12115
imp 12116 89
+ 12105 5
= 262 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12117 12123
imp 12124 89
imp 12125 104
imp 12113 12126
* 704 262
s 12128
= 169 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 17
= 290 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
= 7 12129
imp 12143 89
all 12144
imp 12145 89
+ 12134 5
= 290 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
imp 12154 104
imp 12142 12155
all 12156
imp 10644 104
imp 10224 12158
all 12159
all 12160
= 884 605
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 604 12166
imp 12167 89
= 884 280
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 277 12173
imp 12174 89
imp 12175 104
imp 12168 12176
all 12177
all 12178
all 12179
spec 759 278 1266
spec 12180 127 12181
spec 12161 17 12182
spec 12157 1 12183
spec 12127 5 12184
= 703 278
imp 12186 89
all 12187
imp 12188 89
imp 12073 12125
imp 12189 12190
imp 9702 826
imp 811 12192
all 12193
spec 12194 17 1266
spec 12191 1 12195
mp 8134 12196 1266
mp 11734 12197 1266
mp 12098 12185 12198
mp 12086 12199 1266
subst 12073 1 5 12200 1266
mp 10316 1266 12201
intro 12202
gen 12203
mp 12041 12058 12204
intro 12205
dne 12206
intro 12207
intro 12208
intro 12209
gen 12210
gen 12211
gen 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 883 12039 12217
intro 12218
imp 510 416
imp 377 12220
all 12221
+ 278 17
+ 12223 1
= 12224 5
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12222 12229
imp 12230 89
imp 12231 89
imp 377 12232
imp 12233 89
imp 12234 89
all 12235
+ 255 112
+ 12237 1
= 12238 5
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 419 12243
imp 12244 89
imp 12245 89
imp 377 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
spec 429 113 1266
spec 12251 5 12252
= 703 1218
imp 12254 89
all 12255
imp 12256 89
+ 1223 127
= 17 12258
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 12257 12263
imp 12264 89
= 169 262
imp 12266 89
all 12267
imp 12268 89
imp 12269 9673
all 12270
all 12271
imp 12272 89
imp 12265 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 826 779
imp 811 12282
all 12283
all 12284
imp 12285 89
all 12286
= 8 278
imp 12288 89
all 12289
imp 12290 89
imp 12291 416
imp 377 12292
all 12293
= 4708 5
imp 12295 89
all 12296
imp 12297 89
imp 858 779
imp 12269 12299
all 12300
all 12301
imp 12302 89
all 12303
imp 12304 89
imp 12298 12305
imp 12294 12306
imp 377 12307
= 4715 5
imp 12309 89
all 12310
imp 12311 89
imp 9702 779
imp 654 12313
all 12314
all 12315
imp 12316 89
all 12317
imp 12318 89
imp 12312 12319
imp 419 12320
imp 377 12321
all 12322
+ 290 1
= 12324 5
imp 12325 89
all 12326
imp 12327 89
imp 11169 779
imp 654 12329
all 12330
all 12331
imp 12332 89
all 12333
imp 12334 89
imp 12328 12335
imp 419 12336
imp 377 12337
all 12338
all 12339
spec 792 127 1266
spec 12340 112 12341
spec 12323 17 12342
spec 12308 1 12343
mp 377 12344 1266
mp 12222 12345 1266
= 3849 12223
imp 12347 89
all 12348
imp 12349 89
= 4708 12237
imp 12351 89
all 12352
imp 12353 89
imp 12242 12298
imp 12354 12355
= 4715 17
imp 12357 89
all 12358
imp 12359 89
imp 108 12312
imp 12360 12361
all 12362
spec 125 127 1266
spec 12363 4775 12364
spec 12356 1 12365
= 4775 4775
spec 12348 5 1266
refl 4775
law 12369
mp 12367 12368 12370
intro 12371
mp 12350 12366 12372
mp 12228 12373 1266
mp 3853 12346 12374
= 169 290
imp 12376 89
all 12377
imp 12378 89
imp 12379 9703
all 12380
all 12381
imp 12382 89
imp 2248 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
= 703 1202
imp 12392 89
all 12393
imp 12394 89
+ 1207 127
= 5 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12395 12401
imp 12402 89
= 127 10451
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
imp 10449 12408
imp 12409 89
= 112 10451
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 10449 12415
imp 12416 89
imp 12410 12417
imp 12269 12418
all 12419
all 12420
imp 12421 89
imp 12403 12422
imp 12423 89
imp 12424 89
all 12425
imp 12291 562
imp 377 12427
all 12428
= 8 255
imp 12430 89
all 12431
imp 12432 89
imp 12433 640
imp 377 12434
all 12435
* 933 127
s 12437
= 169 12438
imp 12439 89
all 12440
imp 12441 89
* 1 12438
+ 12443 17
= 5 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12442 12449
imp 12450 89
= 278 662
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 660 12456
imp 12457 89
imp 12458 676
imp 12379 12459
all 12460
all 12461
imp 12462 89
imp 12451 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 412 12468
imp 12436 12469
imp 636 12470
imp 412 514
imp 377 12472
all 12473
= 5 12079
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 12077 12479
imp 12480 89
= 255 819
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 817 12486
imp 12487 89
= 112 819
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 817 12493
imp 12494 89
imp 12488 12495
imp 654 12496
all 12497
all 12498
imp 12499 89
imp 12481 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
imp 510 12505
imp 12474 12506
imp 506 12507
all 12508
spec 692 1 1266
spec 691 5 12510
spec 12509 112 12511
spec 12471 17 12512
mp 373 12513 1266
mp 12429 12514 1266
= 12238 17
imp 12516 89
all 12517
imp 12518 89
= 113 12237
imp 12520 89
all 12521
imp 12522 89
+ 262 127
= 128 12524
imp 12525 89
all 12526
imp 12527 89
+ 12524 1
= 12529 5
imp 12530 89
all 12531
imp 12532 89
imp 12533 764
imp 12528 12534
= 3849 17
imp 12536 89
all 12537
imp 12538 89
imp 108 3853
imp 12539 12540
all 12541
spec 125 17 1266
spec 12542 12223 12543
spec 12535 5 12544
+ 17 278
= 12546 12223
spec 12521 278 1266
spec 4327 278 4328
mp 12547 12548 12549
intro 12550
mp 12523 12545 12551
mp 12519 12552 1266
mp 117 12515 12553
= 934 953
imp 12555 89
all 12556
imp 12557 89
+ 958 255
= 17 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 12558 12564
imp 12565 89
= 169 288
imp 12567 89
all 12568
imp 12569 89
imp 10972 472
imp 12570 12571
all 12572
all 12573
imp 12574 89
imp 12566 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
spec 12581 1 1266
imp 858 12417
imp 12269 12585
all 12586
all 12587
imp 12588 89
imp 12403 12589
imp 12590 89
spec 12386 17 1266
mp 12403 1266 1266
= 7 257
imp 12594 89
all 12595
imp 12596 89
+ 263 5
= 278 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12597 12603
imp 12604 89
= 127 12598
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 12597 12610
imp 12611 89
imp 12605 12612
imp 1196 12613
= 278 819
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 817 12619
imp 12620 89
imp 12488 12621
imp 12570 12622
all 12623
spec 12624 5 1266
spec 12614 1 12625
mp 12269 12626 1266
imp 11509 12605
imp 1196 12628
imp 10972 12488
imp 12570 12630
all 12631
spec 12632 5 1266
spec 12629 1 12633
mp 12269 12634 1266
mp 858 12635 1266
mp 12410 12627 12636
intro 12637
intro 12638
gen 12639
gen 12640
mp 12588 12593 12641
intro 12642
mp 12591 12592 12643
intro 12644
mp 12388 12584 12645
intro 12646
intro 12647
mp 12421 1266 1266
intro 12649
intro 12650
mp 12423 1266 12651
intro 12652
dne 12653
mp 12421 12648 12654
intro 12655
intro 12593
intro 12657
mp 12423 1266 12658
intro 12659
dne 12660
mp 12403 12656 12661
intro 12662
mp 12424 12663 1266
mp 12583 1266 12664
intro 12665
gen 12666
mp 12426 12554 12667
intro 12668
dne 12669
mp 12391 1266 12670
intro 12671
gen 12672
mp 12287 12375 12673
intro 12674
dne 12675
intro 12676
mp 12228 1266 1266
intro 12678
intro 12679
mp 12230 1266 12680
intro 12681
dne 12682
mp 12228 12677 12683
intro 12684
mp 12222 1266 1266
intro 12686
intro 12687
mp 12230 1266 12688
intro 12689
dne 12690
mp 12222 12685 12691
intro 12692
mp 12231 1266 1266
intro 12694
intro 12695
mp 12233 1266 12696
intro 12697
dne 12698
mp 12231 12693 12699
intro 12700
mp 377 1266 1266
intro 12702
intro 12703
mp 12233 1266 12704
intro 12705
dne 12706
mp 377 12701 12707
intro 12708
mp 12234 12709 1266
mp 12281 1266 12710
intro 12711
gen 12712
mp 12236 12253 12713
intro 12714
dne 12715
gen 12716
gen 12717
gen 12718
gen 12719
mp 843 12219 12720
intro 12721
= 169 127
imp 12723 89
all 12724
imp 12725 89
imp 826 12417
imp 12726 12727
all 12728
all 12729
imp 12730 89
all 12731
imp 12732 89
imp 412 12733
all 12734
spec 12734 5 1266
mp 8082 12736 8163
intro 12737
= 169 702
imp 12739 89
all 12740
imp 12741 89
imp 12742 12727
all 12743
all 12744
imp 12745 89
all 12746
imp 12747 89
imp 569 12748
imp 12734 12749
all 12750
imp 1447 780
all 12752
all 12753
imp 12754 89
all 12755
imp 12756 89
imp 1623 12757
ind 12734
= 0 465
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 454 12764
imp 12765 89
imp 10458 12766
imp 1447 12767
all 12768
all 12769
spec 12755 0 1266
= 169 17
imp 12772 89
all 12773
imp 12774 89
spec 181 5 1266
imp 97 1453
imp 254 12777
= 703 17
imp 12779 89
all 12780
imp 12781 89
imp 108 10609
imp 12782 12783
all 12784
spec 125 6 1266
spec 12785 0 12786
spec 12778 5 12787
mp 1447 12788 1266
mp 1623 12789 1630
mp 12775 12776 12790
intro 12791
dne 12792
intro 12793
intro 12794
gen 12795
gen 12796
mp 12770 12771 12797
intro 12798
intro 12799
mp 12758 12759 12800
mp 412 1266 1266
= 169 704
imp 12803 89
all 12804
imp 12805 89
imp 858 676
imp 12806 12807
all 12808
all 12809
imp 12810 89
all 12811
imp 12812 89
= 262 12598
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 12597 12818
imp 12819 89
imp 12820 89
all 12821
imp 826 89
all 12823
imp 12824 89
= 288 465
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 454 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
all 12835
spec 482 278 1266
spec 12836 127 12837
spec 12825 5 12838
= 169 933
imp 12840 89
all 12841
imp 12842 89
imp 9702 12495
imp 12843 12844
all 12845
all 12846
imp 12847 89
all 12848
imp 12849 89
= 169 11131
imp 12851 89
all 12852
imp 12853 89
+ 11136 17
= 5 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12621 12495
imp 811 12863
all 12864
all 12865
imp 12866 89
imp 12862 12867
imp 12868 89
imp 12869 89
all 12870
= 233 278
imp 12872 89
all 12873
imp 12874 89
= 59 255
imp 12876 89
all 12877
imp 12878 89
imp 12291 12879
imp 377 12880
all 12881
* 704 255
s 12883
= 169 12884
imp 12885 89
all 12886
imp 12887 89
* 1 12884
+ 12889 17
= 5 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12888 12895
imp 12896 89
= 255 851
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 849 12902
imp 12903 89
= 112 851
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 849 12909
imp 12910 89
imp 12904 12911
imp 12269 12912
all 12913
all 12914
imp 12915 89
imp 12897 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12291 12921
imp 12882 12922
imp 12875 12923
= 233 255
imp 12925 89
all 12926
imp 12927 89
= 59 262
imp 12929 89
all 12930
imp 12931 89
imp 412 12932
imp 377 12933
all 12934
= 5 10309
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 10307 12940
imp 12941 89
= 262 9695
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 9693 12947
imp 12948 89
= 112 9695
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 9693 12954
imp 12955 89
imp 12949 12956
imp 654 12957
all 12958
all 12959
imp 12960 89
imp 12942 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12433 12966
imp 12935 12967
imp 12928 12968
all 12969
= 290 662
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 660 12975
imp 12976 89
imp 12977 676
imp 654 12978
all 12979
all 12980
imp 12981 89
imp 650 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 412 12987
imp 643 12988
imp 636 12989
all 12990
all 12991
spec 692 5 1266
spec 12992 112 12993
spec 12970 17 12994
spec 12924 1 12995
mp 506 12996 1266
= 8 262
imp 12998 89
all 12999
imp 13000 89
imp 13001 12879
imp 377 13002
spec 13003 1 1266
mp 377 13004 1266
= 128 255
imp 13006 89
all 13007
imp 13008 89
= 25 278
imp 13010 89
all 13011
imp 13012 89
imp 3853 108
imp 13013 13014
spec 124 112 8111
spec 13015 278 13016
mp 510 13017 1266
mp 13009 13018 1266
mp 12433 13005 13019
intro 13020
intro 13021
gen 13022
mp 517 12997 13023
= 4715 127
imp 13025 89
all 13026
imp 13027 89
= 25 290
imp 13029 89
all 13030
imp 13031 89
imp 12328 108
imp 13032 13033
spec 124 255 8111
spec 13034 112 13035
= 8 290
imp 13037 89
all 13038
imp 13039 89
imp 10923 13040
= 8 288
imp 13042 89
all 13043
imp 13044 89
imp 858 13045
all 13046
= 8 884
imp 13048 89
all 13049
imp 13050 89
imp 12051 13051
all 13052
all 13053
spec 697 255 1266
spec 13054 278 13055
spec 13047 17 13056
spec 13041 1 13057
mp 12820 13058 1266
mp 13001 13036 13059
mp 13028 13060 1266
mp 510 13024 13061
= 169 935
imp 13063 89
all 13064
imp 13065 89
imp 10972 12911
imp 13066 13067
all 13068
all 13069
imp 13070 89
all 13071
imp 13072 89
spec 13071 1 1266
= 5 278
imp 13075 89
= 250 262
imp 13077 89
all 13078
imp 13079 89
= 255 10637
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 10636 13085
imp 13086 89
= 127 10637
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 10636 13092
imp 13093 89
imp 13087 13094
imp 13080 13095
= 278 9695
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 9693 13101
imp 13102 89
imp 12949 13103
imp 12379 13104
all 13105
spec 13106 5 1266
spec 13096 1 13107
mp 811 13108 1266
= 7 10646
imp 13110 89
all 13111
imp 13112 89
+ 10651 5
= 891 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13113 13119
imp 13120 89
imp 13121 13087
imp 13080 13122
imp 11010 12949
imp 12379 13124
all 13125
spec 13126 5 1266
spec 13123 1 13127
mp 811 13128 1266
mp 9702 13129 1266
mp 12621 13109 13130
intro 13131
= 25 255
imp 13133 89
all 13134
imp 13135 89
= 17 1
imp 13137 89
imp 13138 1453
imp 121 13139
spec 210 5 1266
spec 13140 278 13141
spec 3067 278 3068
mp 12843 13143 1266
mp 13136 13142 13144
mp 13076 13145 1266
mp 811 13132 13146
mp 12495 1266 13147
intro 13148
* 6 290
s 13150
= 169 13151
imp 13152 89
all 13153
imp 13154 89
* 1 13151
+ 13156 17
= 127 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13155 13162
imp 13163 89
subst 2856 5 278 1266 2858
* 933 288
s 13166
= 7 13167
imp 13168 89
all 13169
imp 13170 89
* 1 13167
+ 13172 5
= 884 13173
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 13171 13178
imp 13179 89
* 935 290
s 13181
= 7 13182
imp 13183 89
all 13184
imp 13185 89
* 1 13182
+ 13187 5
= 127 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 13186 13193
imp 13194 89
= 703 13167
imp 13196 89
all 13197
imp 13198 89
+ 13172 127
= 884 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 13199 13205
imp 13206 89
* 935 884
s 13208
= 951 13209
imp 13210 89
all 13211
imp 13212 89
* 1 13209
+ 13214 278
= 891 13215
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 13213 13220
imp 13221 89
= 7 13209
imp 13223 89
all 13224
imp 13225 89
+ 13214 5
= 891 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 13226 13232
imp 13233 89
= 127 1
imp 13234 13235
imp 13222 13236
* 1651 891
s 13238
= 169 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 17
= 889 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
= 7 13239
imp 13253 89
all 13254
imp 13255 89
+ 13244 5
= 889 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 104
imp 13252 13265
all 13266
* 249 889
s 13268
= 169 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 17
= 1274 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
= 7 13269
imp 13283 89
all 13284
imp 13285 89
+ 13274 5
= 1274 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 13294 104
imp 13282 13295
all 13296
all 13297
= 1357 605
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 604 13303
imp 13304 89
= 1357 280
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 277 13310
imp 13311 89
imp 13312 104
imp 13305 13313
all 13314
all 13315
all 13316
spec 759 288 1266
spec 13317 290 13318
spec 13298 278 13319
spec 13267 112 13320
spec 13237 1 13321
mp 13207 13322 1266
mp 13180 13323 1266
subst 13195 112 1 13324 1266
intro 13325
* 6 884
s 13327
= 169 13328
imp 13329 89
all 13330
imp 13331 89
* 1 13328
+ 13333 17
= 891 13334
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 13332 13339
imp 13340 89
subst 4705 278 5 13165 4970
subst 13341 5 278 13342 1266
mp 13180 13326 13343
subst 13164 278 5 13165 13344
mp 12495 1266 13345
intro 13346
mp 13076 13149 13347
intro 13348
dne 13349
intro 13350
intro 13351
gen 13352
gen 13353
mp 12847 13074 13354
intro 13355
intro 13356
mp 12866 1266 1266
intro 13358
intro 13359
mp 12868 1266 13360
intro 13361
dne 13362
mp 12866 13357 13363
intro 13364
mp 12862 1266 1266
intro 13366
intro 13367
mp 12868 1266 13368
intro 13369
dne 13370
mp 12862 13365 13371
intro 13372
mp 12869 13373 1266
mp 13073 1266 13374
intro 13375
gen 13376
mp 12871 13062 13377
intro 13378
dne 13379
mp 12850 1266 13380
intro 13381
gen 13382
mp 12822 12839 13383
intro 13384
dne 13385
mp 12813 1266 13386
intro 13387
gen 13388
mp 12732 12802 13389
intro 13390
dne 13391
intro 13392
spec 8110 17 8112
mp 102 13394 8114
mp 569 13395 1266
mp 412 13393 13396
intro 13397
intro 13398
gen 13399
mp 12751 12801 13400
mp 12735 12738 13401
intro 13402
intro 13403
intro 13404
gen 13405
gen 13406
gen 13407
gen 13408
mp 793 12722 13409
intro 13410
+ 613 5
= 13412 278
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 277 13417
imp 13418 89
+ 613 17
= 13420 278
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 604 13425
imp 13426 89
= 250 11131
imp 13428 89
all 13429
imp 13430 89
* 11131 1
+ 13432 112
= 13433 255
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 13431 13438
imp 13439 89
+ 13432 5
= 13441 255
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 11135 13446
imp 13447 89
imp 13448 13137
imp 13440 13449
* 12884 1
+ 13451 17
= 13452 262
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 12888 13457
imp 13458 89
= 7 12884
imp 13460 89
all 13461
imp 13462 89
+ 13451 5
= 13464 262
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13463 13469
imp 13470 89
imp 13471 104
imp 13459 13472
all 13473
= 728 290
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 727 13479
imp 13480 89
= 436 290
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 434 13486
imp 13487 89
imp 13488 104
imp 13481 13489
all 13490
all 13491
spec 747 127 1266
spec 13492 449 13493
spec 13474 5 13494
spec 13450 1 13495
imp 11144 13448
* 656 1
+ 13498 5
= 13499 262
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 660 13504
imp 13505 89
imp 669 13506
all 13507
= 290 465
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 454 13513
imp 13514 89
= 456 290
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 454 13520
imp 13521 89
imp 13515 13522
all 13523
all 13524
spec 752 127 1266
spec 13525 112 13526
spec 13508 17 13527
spec 13497 5 13528
mp 612 13529 1266
mp 13427 13496 13530
spec 13497 1 13528
mp 287 13532 1266
mp 13419 13531 13533
intro 13534
intro 13535
gen 13536
gen 13537
gen 13538
gen 13539
gen 13540
mp 760 13411 13541
intro 13542
mp 454 1266 1266
intro 13544
intro 13545
mp 471 1266 13546
intro 13547
dne 13548
mp 454 1266 13549
mp 469 1266 1266
intro 13551
intro 13552
mp 471 1266 13553
intro 13554
dne 13555
spec 13422 1 1266
* 273 5
+ 13558 17
= 13559 1
= 1 278
refl 127
law 13562
subst 13561 127 465 1266 13563
= 13559 42
= 613 279
spec 66 450 1266
spec 13566 1 13567
refl 456
law 13569
subst 13565 455 464 13568 13570
subst 13560 465 127 13564 13571
mp 457 13557 13572
intro 13573
mp 13424 1266 13574
intro 13575
gen 13576
mp 468 13556 13577
intro 13578
dne 13579
mp 460 13550 13580
intro 13581
intro 13582
gen 13583
gen 13584
gen 13585
gen 13586
mp 753 13543 13587
intro 13588
imp 714 89
all 13590
= 112 17
+ 709 17
= 710 13593
= 3455 4326
= 127 112
imp 13595 13596
= 3995 13
= 278 5
imp 13598 13599
all 13600
spec 46 112 1266
spec 13601 17 13602
spec 13597 709 13603
* 704 17
+ 13605 127
= 13606 1
= 255 1
* 704 1
+ 13609 112
+ 13605 112
= 13610 13611
imp 412 13137
imp 121 13613
spec 214 5 1266
spec 13614 1 13615
= 250 704
imp 13617 89
all 13618
imp 13619 89
= 703 933
imp 13621 89
all 13622
imp 13623 89
+ 1217 112
= 13625 255
+ 13609 127
= 13627 255
imp 13628 204
imp 13626 13629
imp 13624 13630
= 951 935
imp 13632 89
all 13633
imp 13634 89
+ 2234 127
= 13636 262
* 933 1
+ 13638 278
= 13639 262
imp 13640 204
imp 13637 13641
imp 13635 13642
all 13643
= 934 1651
imp 13645 89
all 13646
imp 13647 89
+ 952 278
= 13649 290
* 935 1
+ 13651 17
= 13652 290
imp 13653 204
imp 13650 13654
imp 13648 13655
all 13656
all 13657
= 703 1747
imp 13659 89
all 13660
imp 13661 89
+ 8947 112
= 13663 288
* 1651 1
+ 13665 17
= 13666 288
imp 13667 204
imp 13664 13668
imp 13662 13669
all 13670
all 13671
all 13672
= 710 884
= 713 884
imp 13675 204
imp 13674 13676
imp 708 13677
all 13678
all 13679
all 13680
all 13681
spec 722 278 1266
spec 13682 127 13683
spec 13673 17 13684
spec 13658 112 13685
spec 13644 1 13686
spec 13631 5 13687
mp 13620 13688 1266
mp 714 13689 1266
mp 711 13690 1266
mp 108 13616 13691
= 951 933
imp 13693 89
all 13694
imp 13695 89
= 13606 255
= 13610 255
imp 13698 412
imp 13697 13699
imp 13696 13700
= 934 935
imp 13702 89
all 13703
imp 13704 89
+ 2234 278
= 13706 262
+ 13638 127
= 13708 262
imp 13709 204
imp 13707 13710
imp 13705 13711
all 13712
= 1216 1651
imp 13714 89
all 13715
imp 13716 89
+ 952 255
= 13718 290
imp 13719 13654
imp 13717 13720
all 13721
all 13722
spec 13673 112 13684
spec 13723 17 13724
spec 13713 5 13725
spec 13701 1 13726
mp 708 13727 1266
mp 711 13728 1266
mp 714 13729 1266
mp 204 13692 13730
subst 2856 5 1 13731 2858
subst 2883 1 5 13732 2969
refl 13593
law 13734
subst 13612 5 1 13733 13735
= 1 13625
refl 713
law 13738
subst 13737 713 278 1266 13739
subst 13608 713 13593 13736 13740
subst 13607 278 13593 13741 1266
mp 13594 13604 13742
mp 13592 1266 13743
intro 13744
gen 13745
mp 13591 1266 13746
intro 13747
dne 13748
mp 37 1266 13749
intro 13750
gen 13751
mp 731 1266 13752
intro 13753
dne 13754
intro 13755
mp 739 1266 1266
intro 13757
intro 13758
mp 741 1266 13759
intro 13760
dne 13761
mp 739 13756 13762
intro 13763
mp 434 1266 1266
intro 13765
intro 13766
mp 741 1266 13767
intro 13768
dne 13769
mp 434 13764 13770
intro 13771
mp 742 13772 1266
intro 13773
mp 732 1266 1266
intro 13775
intro 13776
mp 734 1266 13777
intro 13778
dne 13779
mp 732 13774 13780
intro 13781
mp 727 1266 1266
intro 13783
intro 13784
mp 734 1266 13785
intro 13786
dne 13787
mp 727 13782 13788
intro 13789
mp 735 13790 1266
intro 13791
intro 13792
gen 13793
gen 13794
gen 13795
gen 13796
mp 748 13589 13797
intro 13798
s 13606
+ 13800 1
= 13801 13606
imp 13802 89
all 13803
imp 13804 89
spec 181 710 1266
+ 13625 1
= 13807 13606
imp 13808 89
all 13809
imp 13810 89
= 13801 13625
imp 13812 89
all 13813
imp 13814 89
+ 2219 278
s 13816
+ 13817 1
+ 8456 127
= 13818 13819
imp 13820 89
all 13821
imp 13822 89
+ 13819 1
= 13824 5
imp 13825 89
all 13826
imp 13827 89
= 13818 5
imp 13829 89
all 13830
imp 13831 89
imp 13828 13832
imp 13823 13833
* 935 127
+ 13835 255
s 13836
+ 13837 1
= 13838 17
imp 13839 89
all 13840
imp 13841 89
= 13838 5
imp 13843 89
all 13844
imp 13845 89
imp 108 13846
imp 13842 13847
all 13848
s 710
spec 125 13850 1266
spec 13849 713 13851
spec 13834 710 13852
+ 13605 704
+ 13854 1
= 13855 13625
imp 13856 89
all 13857
imp 13858 89
= 13801 13854
imp 13860 89
all 13861
imp 13862 89
+ 2219 933
= 13818 13864
imp 13865 89
all 13866
imp 13867 89
+ 13864 1
= 13869 5
imp 13870 89
all 13871
imp 13872 89
imp 13873 13832
imp 13868 13874
+ 709 702
spec 13849 13876 13851
spec 13875 713 13877
+ 13605 702
+ 13879 1
= 13880 13854
imp 13881 89
all 13882
imp 13883 89
= 13801 13879
imp 13885 89
all 13886
imp 13887 89
+ 2219 704
= 13818 13889
imp 13890 89
all 13891
imp 13892 89
+ 13889 1
= 13894 5
imp 13895 89
all 13896
imp 13897 89
imp 13898 13832
imp 13893 13899
+ 709 249
spec 13849 13901 13851
spec 13900 13876 13902
= 13850 13901
= 13800 1
imp 13905 13832
spec 110 13850 1266
spec 13906 13901 13907
= 1 13879
addS 709 112
law 13910
refl 13901
law 13912
subst 13909 13901 13850 13911 13913
mp 13904 13908 13914
mp 13888 13903 13915
+ 13605 1
= 13917 13605
imp 13918 89
all 13919
imp 13920 89
+ 2219 1
= 13922 2219
imp 13923 89
all 13924
imp 13925 89
= 951 5
imp 13927 89
all 13928
imp 13929 89
+ 2219 5
= 13894 13931
imp 13932 89
all 13933
imp 13934 89
imp 13930 13935
imp 13926 13936
+ 13835 1
= 13938 13835
imp 13939 89
all 13940
imp 13941 89
+ 13835 17
+ 13943 1
+ 13835 5
= 13944 13945
imp 13946 89
all 13947
imp 13948 89
imp 108 13949
imp 13942 13950
all 13951
* 1651 278
+ 13953 1
= 13954 112
imp 13955 89
all 13956
imp 13957 89
+ 13953 17
+ 13959 1
= 13960 135
imp 13961 89
all 13962
imp 13963 89
imp 108 13964
imp 13958 13965
all 13966
all 13967
spec 144 709 1266
spec 13968 709 13969
spec 13952 249 13970
spec 13937 702 13971
spec 92 709 1266
mp 13921 13972 13973
mp 708 13974 1266
mp 13884 13916 13975
mp 13863 13878 13976
+ 1217 1
= 13978 13625
imp 13979 89
all 13980
imp 13981 89
= 13855 1217
imp 13983 89
all 13984
imp 13985 89
= 13869 8456
imp 13987 89
all 13988
imp 13989 89
= 8457 5
imp 13991 89
all 13992
imp 13993 89
imp 13994 13873
imp 13990 13995
+ 13835 935
+ 13997 1
= 13998 17
imp 13999 89
all 14000
imp 14001 89
= 13998 5
imp 14003 89
all 14004
imp 14005 89
imp 108 14006
imp 14002 14007
all 14008
spec 125 13876 1266
spec 14009 712 14010
spec 13996 713 14011
* 704 168
+ 14013 1
= 14014 1217
imp 14015 89
all 14016
imp 14017 89
= 13855 14013
imp 14019 89
all 14020
imp 14021 89
* 933 249
= 13869 14023
imp 14024 89
all 14025
imp 14026 89
+ 14023 1
= 14028 5
imp 14029 89
all 14030
imp 14031 89
imp 14032 13873
imp 14027 14033
* 702 6
spec 14009 14035 14010
spec 14034 712 14036
= 13876 14035
= 13854 1
imp 14039 13873
spec 110 13876 1266
spec 14040 14035 14041
= 1 14013
mulS 702 5
law 14044
refl 14035
law 14046
subst 14043 14035 13876 14045 14047
mp 14038 14042 14048
mp 14022 14037 14049
= 951 704
imp 14051 89
all 14052
imp 14053 89
= 934 933
imp 14055 89
all 14056
imp 14057 89
= 14028 2234
imp 14059 89
all 14060
imp 14061 89
imp 1453 14062
imp 14058 14063
= 1216 935
imp 14065 89
all 14066
imp 14067 89
= 8466 952
imp 14069 89
all 14070
imp 14071 89
imp 108 14072
imp 14068 14073
all 14074
= 1652 112
imp 14076 89
all 14077
imp 14078 89
* 1651 17
+ 14080 1
= 14081 148
imp 14082 89
all 14083
imp 14084 89
imp 108 14085
imp 14079 14086
all 14087
all 14088
spec 157 702 1266
spec 14089 702 14090
spec 14075 6 14091
spec 14064 1 14092
spec 92 702 1266
mp 14054 14093 14094
mp 186 14095 1266
mp 14018 14050 14096
mp 13986 14012 14097
= 713 713
spec 13980 17 1266
mp 14099 14100 13739
intro 14101
mp 13982 14098 14102
mp 13859 13977 14103
mp 13815 13853 14104
= 713 710
= 13625 1
imp 14107 13828
spec 110 713 1266
spec 14108 710 14109
= 1 13606
refl 710
law 14112
subst 14111 710 278 1266 14113
subst 14107 278 710 14114 1266
mp 14106 14110 14115
mp 13811 14105 14116
mp 13805 13806 14117
intro 14118
mp 7744 7746 1266
mp 186 14119 14120
intro 14121
dne 14122
intro 14123
intro 14124
intro 14125
gen 14126
gen 14127
gen 14128
gen 14129
gen 14130
gen 14131
mp 723 13799 14132
intro 14133
imp 2883 89
spec 210 1 1266
spec 209 5 14136
imp 420 412
spec 206 5 1266
spec 14138 1 14139
mp 200 14140 1266
mp 204 14137 14141
imp 13137 121
spec 110 5 1266
spec 14143 1 14144
subst 2883 1 5 1266 2969
mp 104 14145 14146
mp 108 1266 14147
intro 14148
mp 14135 14142 14149
intro 14150
gen 14151
gen 14152
mp 701 14134 14153
intro 14154
+ 5 464
= 14156 127
spec 13011 464 1266
* 5 273
+ 17 14159
= 14160 1
spec 6141 464 6142
subst 14161 465 127 13564 14162
mp 14157 14158 14163
intro 14164
mp 13013 1266 14165
intro 14166
gen 14167
mp 468 13556 14168
intro 14169
dne 14170
intro 14171
gen 14172
gen 14173
gen 14174
gen 14175
mp 698 14155 14176
intro 14177
* 11801 1
* 11131 17
s 14180
= 14179 14181
imp 14182 89
all 14183
imp 14184 89
imp 1474 14185
all 14186
imp 14187 89
all 14188
imp 204 514
imp 377 14190
all 14191
* 6 255
s 14193
* 14194 1
* 257 17
s 14196
= 14195 14197
imp 14198 89
all 14199
imp 14200 89
imp 569 14201
all 14202
imp 14203 89
all 14204
imp 14205 89
imp 14192 14206
imp 506 14207
spec 586 17 1266
spec 14208 5 14209
mp 636 14210 1266
mp 643 14211 1266
+ 11136 112
= 5 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 13431 14218
imp 14219 89
imp 826 12495
imp 811 14221
all 14222
all 14223
imp 14224 89
imp 14220 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
s 13558
* 272 278
+ 14232 17
* 14231 14233
+ 278 14234
= 14235 605
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 604 14240
imp 14241 89
* 12884 112
s 14243
* 12883 262
+ 14245 127
* 14244 14246
+ 262 14247
= 14248 662
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 660 14253
imp 14254 89
imp 669 14255
imp 654 14256
all 14257
all 14258
imp 14259 89
imp 14242 14260
imp 14261 89
s 455
* 449 127
+ 14264 5
* 14263 14265
+ 127 14266
spec 14228 14267 1266
= 25 272
imp 14269 89
all 14270
imp 14271 89
imp 121 3066
spec 175 5 1266
spec 14273 449 14274
= 128 272
imp 14276 89
all 14277
imp 14278 89
= 25 127
imp 14280 89
all 14281
imp 14282 89
= 113 278
imp 14284 89
all 14285
imp 14286 89
imp 3853 121
imp 14287 14288
= 128 17
imp 14290 89
all 14291
imp 14292 89
imp 108 764
imp 14293 14294
all 14295
spec 125 5 1266
spec 14296 112 14297
spec 14289 449 14298
mp 14283 14299 1266
+ 4310 1
= 14301 272
imp 14302 89
all 14303
imp 14304 89
= 128 4310
imp 14306 89
all 14307
imp 14308 89
= 3849 5318
imp 14310 89
all 14311
imp 14312 89
+ 5318 1
= 14314 5
imp 14315 89
all 14316
imp 14317 89
imp 14318 3853
imp 14313 14319
= 4708 17
imp 14321 89
all 14322
imp 14323 89
imp 108 12298
imp 14324 14325
all 14326
spec 125 112 1266
spec 14327 218 14328
spec 14320 449 14329
= 112 218
imp 13235 3853
spec 110 112 1266
spec 14332 218 14333
= 1 4310
refl 218
law 14336
subst 14335 218 112 4314 14337
mp 14331 14334 14338
mp 14309 14330 14339
= 233 249
imp 14341 89
all 14342
imp 14343 89
= 233 702
imp 14345 89
all 14346
imp 14347 89
= 14314 709
imp 14349 89
all 14350
imp 14351 89
imp 3853 14352
imp 14348 14353
= 233 704
imp 14355 89
all 14356
imp 14357 89
+ 4826 1
= 14359 1217
imp 14360 89
all 14361
imp 14362 89
imp 108 14363
imp 14358 14364
all 14365
= 14359 148
imp 14367 89
all 14368
imp 14369 89
imp 108 14370
imp 636 14371
all 14372
all 14373
spec 157 51 1266
spec 14374 168 14375
spec 14366 112 14376
spec 14354 112 14377
spec 368 17 1266
mp 14344 14378 14379
mp 4372 14380 4990
mp 14305 14340 14381
mp 14279 14300 14382
mp 14272 14275 14383
mp 604 1266 14384
* 1 14265
+ 14386 127
* 14387 450
+ 14388 5
= 14267 14389
spec 14237 14387 1266
s 613
* 14392 14233
+ 278 14393
* 1 14233
+ 14395 278
* 14396 273
+ 14397 17
= 14394 14398
s 13432
* 11130 255
+ 14401 5
* 14400 14402
+ 255 14403
* 1 14402
+ 14405 255
* 14406 11131
+ 14407 5
= 14404 14408
all 14409
s 13451
* 12883 17
+ 14412 5
* 14411 14413
+ 17 14414
* 1 14413
+ 14416 17
* 14417 12884
+ 14418 5
= 14415 14419
all 14420
all 14421
spec 599 449 1266
spec 14422 127 14423
spec 14410 5 14424
spec 14399 1 14425
mp 14390 14391 14426
intro 14427
mp 14239 14385 14428
intro 14429
mp 14242 1266 14430
= 13498 14247
imp 14432 89
all 14433
imp 14434 89
* 10303 1
= 14436 5
imp 14437 89
all 14438
imp 14439 89
+ 290 5
= 14441 10309
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 10307 14446
imp 14447 89
imp 14440 14448
imp 10316 14449
+ 14401 112
* 14181 14451
= 169 12060
imp 14453 89
all 14454
imp 14455 89
+ 12065 17
= 288 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14456 14462
imp 14463 89
* 12060 1
= 14465 5
imp 14466 89
all 14467
imp 14468 89
+ 288 5
= 14470 14457
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 14456 14475
imp 14476 89
imp 14469 14477
imp 14464 14478
all 14479
* 11484 1
= 14481 5
imp 14482 89
all 14483
imp 14484 89
+ 884 5
= 14486 11490
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 11488 14491
imp 14492 89
imp 14485 14493
imp 11497 14494
all 14495
all 14496
+ 891 5
= 14498 605
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 604 14503
imp 14504 89
imp 617 14505
imp 11520 14506
all 14507
all 14508
all 14509
spec 631 255 1266
spec 14510 278 14511
spec 14497 5 14512
spec 14480 1 14513
spec 14450 14452 14514
mp 669 14515 1266
= 13498 14244
imp 14517 89
all 14518
imp 14519 89
* 933 262
s 14521
* 14522 127
s 14523
= 14436 14524
imp 14525 89
all 14526
imp 14527 89
* 14524 5
= 14436 14529
imp 14530 89
all 14531
imp 14532 89
imp 14528 14533
= 14465 17
imp 14535 89
all 14536
imp 14537 89
= 14465 69
imp 14539 89
all 14540
imp 14541 89
imp 14538 14542
all 14543
spec 397 11801 1266
spec 14544 14181 14545
spec 14534 14451 14546
* 11586 1
= 14548 14524
imp 14549 89
all 14550
imp 14551 89
imp 4219 14552
spec 14553 5 1266
mp 654 14554 1266
mp 14520 14547 14555
mp 14435 14516 14556
intro 14557
intro 14558
gen 14559
gen 14560
mp 14259 14431 14561
intro 14562
mp 14262 14268 14563
intro 14564
mp 14230 1266 14565
intro 14566
gen 14567
mp 14189 14212 14568
intro 14569
dne 14570
intro 14571
intro 14572
intro 14573
gen 14574
gen 14575
gen 14576
gen 14577
mp 693 14178 14578
intro 14579
mp 604 1266 1266
intro 14581
intro 14582
mp 611 1266 14583
intro 14584
dne 14585
mp 604 1266 14586
mp 609 1266 1266
intro 14588
intro 14589
mp 611 1266 14590
intro 14591
dne 14592
+ 255 17
= 14594 14213
imp 14595 89
all 14596
imp 14597 89
= 13432 17
imp 14599 89
all 14600
+ 262 112
+ 12889 127
= 14602 14603
imp 14604 89
all 14605
imp 14606 89
* 8 11131
+ 14608 112
= 14594 14609
spec 14605 8 1266
* 18 12884
+ 14612 127
= 4326 14613
* 5 11131
+ 14615 112
subst 4294 255 14616 1266 4296
* 17 12884
+ 14618 127
+ 14619 1
= 14620 14613
* 12884 5
= 1 14622
refl 13432
law 14624
subst 14623 13432 17 1266 14625
subst 11351 17 13432 14626 11353
+ 14619 14622
= 14628 1
* 1 4358
* 5 4358
+ 1154 112
+ 14631 14632
+ 5 14633
+ 1158 14634
+ 14630 14635
+ 1 14636
= 1 14613
= 14613 1
+ 14631 1154
+ 5 14640
+ 1158 14641
+ 14630 14642
+ 1 14643
+ 14644 112
* 17 4392
+ 14646 5723
+ 17 14647
+ 1478 14648
+ 5707 14649
+ 5 14650
+ 14651 127
= 14652 1
+ 14643 112
+ 1 14654
+ 14650 127
+ 5 14656
= 14657 8
= 14656 1
+ 14642 112
+ 14630 14660
+ 14649 127
+ 5707 14662
+ 5707 1
= 14663 14664
= 14662 1
+ 14641 112
+ 1158 14667
+ 14648 127
+ 1478 14669
= 14670 5457
= 14669 1
+ 14640 112
+ 5 14673
+ 14647 127
+ 17 14675
= 14676 25
+ 14647 1
+ 5723 1
+ 14646 14679
= 14678 14680
* 112 4410
+ 14682 5
+ 14683 1
+ 14682 8
= 14684 14685
all 14686
spec 23 14631 1266
spec 14687 1154 14688
spec 14681 112 14689
refl 14674
law 14691
subst 14677 14673 14633 14690 14692
+ 14648 1
+ 17 14678
= 14694 14695
spec 7625 14640 7626
spec 14696 112 14697
subst 14672 14674 14634 14693 14698
refl 14668
law 14700
subst 14671 14667 14634 14699 14701
+ 14649 1
+ 1478 14694
= 14703 14704
spec 5640 14641 5641
spec 14705 112 14706
subst 14666 14668 14635 14702 14707
refl 14661
law 14709
subst 14665 14660 14635 14708 14710
+ 14650 1
+ 5707 14703
= 14712 14713
+ 5721 5
+ 14715 1
+ 5721 8
= 14716 14717
all 14718
spec 23 14630 1266
spec 14719 14642 14720
spec 14714 112 14721
subst 14659 14661 14636 14711 14722
refl 14655
law 14724
subst 14658 14654 14636 14723 14725
+ 14651 1
+ 5 14712
= 14727 14728
spec 23 1 1266
spec 22 14643 14730
spec 14729 112 14731
subst 14653 14655 14637 14726 14732
= 14613 3455
= 14612 1
+ 51 4359
* 13 14736
+ 5 17
+ 4392 255
+ 51 14739
* 14738 14740
= 14741 1
+ 14630 1158
+ 1 14743
+ 14744 14641
+ 5707 1478
+ 5 14746
+ 14747 14648
= 14748 1
+ 14743 14641
+ 1 14750
+ 14746 14648
+ 5 14752
= 14753 8
+ 14746 1
+ 5707 5457
= 14755 14756
spec 14719 1158 14720
spec 14757 14641 14758
refl 14751
law 14760
subst 14754 14750 14643 14759 14761
+ 14747 1
+ 5 14755
= 14763 14764
spec 22 14743 14730
spec 14765 14641 14766
subst 14749 14751 14644 14762 14767
* 1 14736
* 5 14736
+ 14769 14770
* 5 14740
* 17 14740
+ 14772 14773
= 14774 1
+ 14744 14770
+ 14747 14773
= 14777 14763
= 14773 1
* 5 51
* 5 4359
+ 14780 14781
* 17 14739
+ 4898 14783
= 14784 1
+ 5 14781
+ 17 14783
= 14787 25
* 17 5283
+ 14646 70
= 14789 14790
spec 6037 4358 6038
spec 14791 278 14792
refl 14786
law 14794
subst 14788 14781 14640 14793 14795
+ 1 14783
= 14784 14797
spec 53 5 1266
refl 14782
law 14800
subst 14798 14780 5 14799 14801
subst 14785 14786 14641 14796 14802
* 17 233
+ 4898 70
= 14804 14805
spec 6037 51 6038
spec 14806 4359 14807
subst 14779 14782 14641 14803 14808
refl 14776
law 14810
subst 14778 14770 14641 14809 14811
+ 1 14773
= 14774 14813
= 14772 1
* 1 4359
+ 52 14816
* 5 14739
+ 14780 14818
= 14819 1
+ 1 14816
+ 5 14818
= 14822 8
* 5 5283
+ 5707 59
= 14824 14825
spec 74 1 1266
spec 73 4358 14827
spec 14826 278 14828
refl 14821
law 14830
subst 14823 14816 14743 14829 14831
+ 1 14818
= 14819 14833
spec 53 1 1266
refl 14817
law 14836
subst 14834 52 1 14835 14837
subst 14820 14821 14744 14832 14838
* 5 233
+ 14780 59
= 14840 14841
spec 73 51 14827
spec 14842 4359 14843
subst 14815 14817 14744 14839 14844
refl 14771
law 14846
subst 14814 14769 14744 14845 14847
subst 14775 14776 14745 14812 14848
* 14738 1
+ 59 70
= 14850 14851
spec 80 1 1266
spec 79 5 14853
spec 14852 14736 14854
subst 14742 14771 14745 14849 14855
subst 14742 14745 14644 14768 14856
* 13 11131
* 14738 12884
= 14859 14850
= 12884 1
+ 4359 51
+ 14739 51
= 14863 1
+ 4358 3966
+ 4392 233
+ 51 5283
= 14866 14867
+ 4410 8
+ 4410 1
+ 5 14870
= 14869 14871
all 14872
spec 34 4358 1266
spec 14873 51 14874
spec 14868 278 14875
+ 4358 1547
+ 4392 4723
= 14878 5283
refl 14877
law 14880
subst 14879 1547 3966 5343 14881
+ 14739 1
+ 4392 4708
= 14883 14884
+ 4410 5
+ 14886 1
= 14887 14869
all 14888
spec 23 4358 1266
spec 14889 278 14890
spec 14885 51 14891
subst 14864 14877 14865 14882 14892
subst 14864 14865 14736 14876 14893
= 1 14863
+ 4359 0
s 14896
+ 14739 0
s 14898
= 14899 193
add0 4359
law 14901
refl 14897
law 14903
subst 14900 14896 4359 14902 14904
addS 4359 0
law 14906
subst 14864 14897 4360 14905 14907
refl 14862
law 14909
subst 14895 14862 4360 14908 14910
= 12884 193
= 12883 1
* 3399 278
* 3966 255
= 14915 1
+ 278 4358
spec 5341 4358 5342
+ 5318 4358
+ 10480 4392
= 14920 5284
spec 56 278 1266
refl 14919
law 14923
subst 14921 5318 278 14922 14924
spec 3990 278 3991
subst 14916 14919 14917 14925 14926
subst 14916 14917 4359 14918 14927
= 12883 1482
= 704 1
= 1 1547
= 1547 1
+ 278 0
s 14933
= 14934 193
add0 127
law 14936
refl 8419
law 14938
subst 14935 8418 127 14937 14939
addS 127 0
law 14941
subst 14932 8419 702 14940 14942
refl 1511
law 14944
subst 14931 1511 702 14943 14945
subst 14930 1511 3399 3998 14946
refl 11130
law 14948
subst 14929 702 3399 14947 14949
subst 14913 14914 4359 14928 14950
refl 11131
law 14952
subst 14912 11130 4359 14951 14953
subst 14861 4360 14862 14911 14954
subst 14861 14862 14736 14894 14955
refl 14858
law 14957
subst 14860 11131 14736 14956 14958
= 14612 12889
spec 6141 1 6142
refl 14608
law 14962
subst 14960 8 13 14961 14963
subst 14735 14858 14737 14959 14964
subst 14735 14737 14644 14857 14965
refl 14609
law 14967
subst 14734 14608 14644 14966 14968
subst 14639 14645 14637 14733 14969
subst 14638 14609 14637 14970 14968
+ 14634 14744
+ 5723 127
+ 14646 14973
+ 17 14974
+ 14975 14747
= 14976 1
+ 1158 14633
+ 14630 14978
+ 1 14979
+ 5 14980
+ 1478 14974
+ 5707 14982
+ 5 14983
+ 17 14984
= 14985 1
+ 5 14979
+ 1 14987
+ 17 14983
+ 5 14989
= 14990 8
= 14989 1
+ 5 14978
+ 14630 14993
+ 17 14982
+ 5707 14995
= 14996 14664
+ 17 5457
+ 1478 25
= 14998 14999
spec 7599 1158 7600
spec 15000 14633 15001
refl 14994
law 15003
subst 14997 14993 14635 15002 15004
+ 17 14664
+ 5707 25
= 15006 15007
spec 7599 14630 7600
spec 15008 14978 15009
subst 14992 14994 14636 15005 15010
refl 14988
law 15012
subst 14991 14987 14636 15011 15013
spec 7599 1 7600
spec 32 14979 15015
subst 14986 14988 14637 15014 15016
+ 14633 14744
+ 5 15018
+ 14974 14747
+ 17 15020
= 15021 25
= 15020 1
+ 1158 14632
+ 14630 15024
+ 1 15025
+ 14631 15026
+ 1478 14973
+ 5707 15028
+ 5 15029
+ 14646 15030
= 15031 1
+ 14631 15025
+ 1 15033
+ 14646 15029
+ 5 15035
= 15036 8
= 15035 1
+ 14631 15024
+ 14630 15039
+ 14646 15028
+ 5707 15041
= 15042 14664
+ 14646 5457
+ 14646 1
+ 1478 15045
= 15044 15046
+ 14682 1
+ 5 15048
= 14685 15049
all 15050
spec 34 14631 1266
spec 15051 1158 15052
spec 15047 14632 15053
refl 15040
law 15055
subst 15043 15039 14978 15054 15056
+ 14646 14664
+ 5707 15045
= 15058 15059
spec 15051 14630 15052
spec 15060 15024 15061
subst 15038 15040 14979 15057 15062
refl 15034
law 15064
subst 15037 15033 14979 15063 15065
+ 14646 8
+ 5 15045
= 15067 15068
spec 15051 1 15052
spec 15069 15025 15070
subst 15032 15034 14980 15066 15071
+ 14632 14744
+ 14631 15073
+ 14973 14747
+ 14646 15075
= 15076 15045
= 15075 1
+ 1158 112
+ 14630 15079
+ 1 15080
+ 1154 15081
+ 1478 127
+ 5707 15083
+ 5 15084
+ 5723 15085
= 15086 1
+ 1154 15080
+ 1 15088
+ 5723 15084
+ 5 15090
= 15091 8
= 15090 1
+ 1154 15079
+ 14630 15094
+ 5723 15083
+ 5707 15096
= 15097 14664
+ 5723 5457
+ 1478 14679
= 15099 15100
+ 6349 8
+ 6349 1
+ 5 15103
= 15102 15104
all 15105
spec 34 1154 1266
spec 15106 1158 15107
spec 15101 112 15108
refl 15095
law 15110
subst 15098 15094 15024 15109 15111
+ 5723 14664
+ 5707 14679
= 15113 15114
spec 15106 14630 15107
spec 15115 15079 15116
subst 15093 15095 15025 15112 15117
refl 15089
law 15119
subst 15092 15088 15025 15118 15120
+ 5723 8
+ 5 14679
= 15122 15123
spec 15106 1 15107
spec 15124 15080 15125
subst 15087 15089 15026 15121 15126
+ 112 14744
+ 1154 15128
+ 127 14747
+ 5723 15130
= 15131 14679
= 15130 1
+ 112 14743
+ 1 15134
+ 127 14746
+ 5 15136
= 15137 8
= 15136 1
+ 112 1158
+ 14630 15140
+ 127 1478
+ 5707 15142
= 15143 14664
spec 3456 1158 3457
refl 15141
law 15146
subst 15144 15140 15079 15145 15147
+ 127 14664
+ 5707 128
= 15149 15150
+ 278 8
+ 5 3849
= 15152 15153
all 15154
spec 34 112 1266
spec 15155 14630 15156
spec 15151 1158 15157
subst 15139 15141 15080 15148 15158
refl 15135
law 15160
subst 15138 15134 15080 15159 15161
spec 15155 1 15156
spec 4747 14743 15163
subst 15133 15135 15081 15162 15164
refl 15129
law 15166
subst 15132 15128 15081 15165 15167
+ 14973 1
+ 5723 128
= 15169 15170
+ 6349 5
+ 15172 1
= 15173 15102
all 15174
spec 23 1154 1266
spec 15175 112 15176
spec 15171 14744 15177
subst 15078 15129 15082 15168 15178
subst 15078 15082 15026 15127 15179
refl 15074
law 15181
subst 15077 15073 15026 15180 15182
+ 14974 1
+ 14646 15169
= 15184 15185
spec 14687 14632 14688
spec 15186 14744 15187
subst 15023 15074 15027 15183 15188
subst 15023 15027 14980 15072 15189
refl 15019
law 15191
subst 15022 15018 14980 15190 15192
+ 14975 1
+ 17 15184
= 15194 15195
spec 7625 14633 7626
spec 15196 14744 15197
subst 14977 15019 14981 15193 15198
subst 14977 14981 14637 15017 15199
+ 14634 13432
+ 14975 14622
= 15202 15194
= 14622 1
* 14736 1
* 14740 5
= 15206 1
* 4359 1
+ 55 15208
* 14739 5
+ 234 15210
= 15211 1
+ 1 15208
+ 5 15210
= 15214 8
= 15210 1
* 4358 1
+ 15217 1479
+ 6462 2209
= 15219 1
+ 14630 1479
+ 5707 2209
= 15222 14664
refl 15221
law 15224
subst 15223 1479 1158 5066 15225
+ 1 2209
= 15219 15227
= 6462 1
* 127 1158
= 5849 1
* 3239 278
* 1154 1
* 5 1479
= 15233 15234
spec 85 127 5074
spec 15235 278 15236
* 1155 278
= 5857 1482
spec 3724 1 3725
refl 15238
law 15241
subst 15239 1155 3239 15240 15242
= 1 5857
spec 3737 1 3738
spec 3254 278 15245
subst 15244 15238 15230 15246 15242
subst 15231 15238 15232 15243 15247
subst 15231 15232 14630 15237 15248
* 127 1479
= 6465 1479
refl 15250
law 15252
subst 15251 1479 1158 5066 15253
= 6419 6441
spec 3737 278 3738
spec 15255 1 15256
subst 15229 15250 15230 15254 15257
subst 15229 15230 14630 15249 15258
refl 15218
law 15260
subst 15228 15217 14630 15259 15261
subst 15220 15221 14743 15226 15262
* 14739 1
+ 6419 1517
= 15264 15265
* 14886 1
+ 5252 59
= 15267 15268
all 15269
spec 80 4358 1266
spec 15270 278 15271
spec 15266 1 15272
subst 15216 15218 14743 15263 15273
refl 15213
law 15275
subst 15215 15208 14743 15274 15276
+ 1 15210
= 15211 15278
spec 56 1 1266
refl 15209
law 15281
subst 15279 55 1 15280 15282
subst 15212 15213 14744 15277 15283
* 14740 1
+ 55 15264
= 15285 15286
spec 3657 4359 3658
spec 15287 1 15288
subst 15207 15209 14744 15284 15289
= 14622 64
subst 15291 11131 14736 14956 14625
subst 15204 15205 14744 15290 15292
refl 15201
law 15294
subst 15203 13432 14744 15293 15295
+ 1 14622
= 14628 15297
= 14619 1
= 14619 3455
= 14618 1
= 14618 70
refl 14615
law 15303
subst 15302 11131 14736 14956 15304
subst 15301 14770 14641 14809 15305
refl 14616
law 15307
subst 15300 14615 14641 15306 15308
subst 15299 14667 14634 14699 15309
+ 14616 13432
refl 15311
law 15312
subst 15298 14616 14634 15310 15313
subst 14629 15201 14972 15296 15314
subst 14629 14972 14637 15200 15315
subst 14629 14637 14609 14971 15316
subst 14621 13432 17 14627 15317
subst 14614 14616 255 14617 15318
mp 14610 14611 15319
intro 15320
mp 14607 1266 15321
intro 15322
gen 15323
mp 14601 1266 15324
intro 15325
dne 15326
mp 14598 1266 15327
intro 15328
gen 15329
mp 608 14593 15330
intro 15331
dne 15332
mp 622 14587 15333
intro 15334
intro 15335
intro 15336
gen 15337
gen 15338
gen 15339
gen 15340
gen 15341
mp 632 14580 15342
intro 15343
+ 4478 17
* 794 15345
+ 112 15346
= 15347 1
* 1 3213
* 1 4279
* 1 4461
+ 17 4279
+ 5 15352
+ 15351 15353
+ 15350 15354
+ 15349 15355
+ 64 15356
* 5 15345
+ 15358 112
* 15359 702
+ 15360 17
= 1 15361
= 15361 1
+ 15351 15352
+ 15350 15364
+ 15349 15365
+ 64 15366
+ 15367 5
* 5 3216
* 5 4281
* 112 1499
* 5 15371
+ 112 4281
+ 15372 15373
+ 15370 15374
+ 15369 15375
+ 6006 15376
+ 15377 17
= 15378 1
+ 15366 5
+ 64 15380
+ 15376 17
+ 6006 15382
+ 6006 1
= 15383 15384
= 15382 1
+ 15365 5
+ 15349 15387
+ 15375 17
+ 15369 15389
+ 15369 1
= 15390 15391
= 15389 1
+ 15364 5
+ 15350 15394
+ 15374 17
+ 15370 15396
+ 15370 1
= 15397 15398
= 15396 1
+ 15352 5
+ 15351 15401
+ 15373 17
+ 15372 15403
+ 15372 1
= 15404 15405
= 15403 1
+ 5 4279
+ 17 15408
+ 112 25
+ 17 113
= 15410 15411
spec 4748 5 4749
spec 15412 4279 15413
+ 4279 5
+ 17 15415
+ 4281 17
+ 112 15417
= 15418 113
+ 4281 1
= 15420 4312
spec 15 4279 1266
spec 15421 5 15422
refl 15416
law 15424
subst 15419 15415 15408 15423 15425
+ 15373 1
+ 112 15420
= 15427 15428
spec 4778 4279 4779
spec 15429 5 15430
subst 15407 15416 15409 15426 15431
subst 15407 15409 15353 15414 15432
refl 15402
law 15434
subst 15406 15401 15353 15433 15435
+ 15374 1
+ 15372 15427
= 15437 15438
* 127 1510
* 17 15440
+ 15441 5
+ 15442 1
+ 15441 8
= 15443 15444
all 15445
spec 23 15351 1266
spec 15446 15352 15447
spec 15439 5 15448
subst 15400 15402 15354 15436 15449
refl 15395
law 15451
subst 15399 15394 15354 15450 15452
+ 15375 1
+ 15370 15437
= 15454 15455
* 17 4358
+ 15457 5
+ 15458 1
+ 15457 8
= 15459 15460
all 15461
spec 23 15350 1266
spec 15462 15364 15463
spec 15456 5 15464
subst 15393 15395 15355 15453 15465
refl 15388
law 15467
subst 15392 15387 15355 15466 15468
+ 15376 1
+ 15369 15454
= 15470 15471
* 17 3408
+ 15473 5
+ 15474 1
+ 15473 8
= 15475 15476
all 15477
spec 23 15349 1266
spec 15478 15365 15479
spec 15472 5 15480
subst 15386 15388 15356 15469 15481
refl 15381
law 15483
subst 15385 15380 15356 15482 15484
+ 15377 1
+ 6006 15470
= 15486 15487
+ 15415 1
+ 4279 8
= 15489 15490
all 15491
spec 23 64 1266
spec 15492 15366 15493
spec 15488 5 15494
subst 15379 15381 15357 15485 15495
= 15361 42
= 15360 1
+ 15350 17
+ 64 15499
* 15500 3394
+ 15370 112
+ 6006 15502
* 15503 3399
= 15504 1
+ 64 15349
+ 15506 15365
+ 6006 15369
+ 15508 1
+ 6006 15391
= 15509 15510
spec 15492 15349 15493
spec 15511 15365 15512
* 64 3394
* 15499 3394
+ 15514 15515
* 6006 3399
* 15502 3399
+ 15517 15518
= 15519 1
+ 15506 15515
+ 15508 15518
= 15522 15509
= 15518 1
+ 15350 15351
+ 15525 15352
+ 15370 15372
+ 15527 1
+ 15370 15405
= 15528 15529
spec 15462 15351 15463
spec 15530 15352 15531
* 15350 3394
* 17 3394
+ 15533 15534
* 15370 3399
* 112 3399
+ 15536 15537
= 15538 1
+ 15525 15534
+ 15527 15537
= 15541 15528
= 15537 1
+ 4898 4279
+ 3582 4281
= 15545 4312
refl 15544
law 15547
subst 15546 4898 17 4902 15548
spec 4908 112 4914
subst 15543 15544 15352 15549 15550
refl 15540
law 15552
subst 15542 15534 15352 15551 15553
+ 1 15537
= 15538 15555
= 15536 1
* 15350 51
* 15350 112
+ 15558 15559
* 15370 51
* 15370 127
+ 15561 15562
= 15563 1
+ 15350 15559
+ 15370 15562
= 15566 15398
= 15562 1
* 1 4471
* 4281 127
* 5 15570
= 15571 59
refl 15569
law 15573
subst 15572 4471 4461 4476 15574
* 15370 1
* 5 4472
= 15576 15577
spec 85 4279 5074
spec 15578 112 15579
subst 15568 15569 15351 15575 15580
refl 15565
law 15582
subst 15567 15559 15351 15581 15583
+ 1 15562
= 15563 15585
spec 53 15350 1266
refl 15560
law 15588
subst 15586 15558 15350 15587 15589
subst 15564 15565 15525 15584 15590
* 15370 233
+ 15561 15576
= 15592 15593
* 15457 8
* 15457 5
* 15457 1
+ 15596 15597
= 15595 15598
all 15599
spec 74 15350 1266
spec 15600 51 15601
spec 15594 112 15602
subst 15557 15560 15525 15591 15603
refl 15535
law 15605
subst 15556 15533 15525 15604 15606
subst 15539 15540 15526 15554 15607
* 15502 1
+ 15576 386
= 15609 15610
* 15458 1
+ 15597 59
= 15612 15613
all 15614
spec 80 15350 1266
spec 15615 17 15616
spec 15611 3394 15617
subst 15524 15535 15526 15608 15618
subst 15524 15526 15365 15532 15619
refl 15521
law 15621
subst 15523 15515 15365 15620 15622
+ 1 15518
= 15519 15624
= 15517 1
* 64 51
* 64 112
+ 15627 15628
* 6006 51
* 6006 127
+ 15630 15631
= 15632 1
+ 64 15628
+ 6006 15631
= 15635 15384
spec 6009 112 6010
refl 15634
law 15638
subst 15636 15628 15349 15637 15639
+ 1 15631
= 15632 15641
spec 53 64 1266
refl 15629
law 15644
subst 15642 15627 64 15643 15645
subst 15633 15634 15506 15640 15646
* 6006 233
+ 15630 6007
= 15648 15649
* 4279 8
* 4279 5
* 4279 1
+ 15652 15653
= 15651 15654
all 15655
spec 74 64 1266
spec 15656 51 15657
spec 15650 112 15658
subst 15626 15629 15506 15647 15659
refl 15516
law 15661
subst 15625 15514 15506 15660 15662
subst 15520 15521 15507 15623 15663
* 15503 1
+ 6007 15609
= 15665 15666
* 15415 1
+ 15653 59
= 15668 15669
all 15670
spec 80 64 1266
spec 15671 15499 15672
spec 15667 3394 15673
subst 15505 15516 15507 15664 15674
subst 15505 15507 15367 15513 15675
* 15500 249
* 15503 702
= 15678 15665
refl 15677
law 15680
subst 15679 249 3394 8432 15681
* 1 702
= 15360 15683
= 15359 1
+ 64 15350
+ 15686 17
+ 6006 15370
+ 15688 1
+ 6006 15398
= 15689 15690
spec 15492 15350 15493
spec 15691 17 15692
= 15359 4326
= 15358 1
* 1 15408
* 5 25
+ 6006 59
= 15697 15698
spec 73 5 14827
spec 15699 4279 15700
= 15358 59
= 15345 1
= 15345 42
refl 589
law 15705
subst 15704 495 4279 4481 15706
subst 15703 15415 15408 15423 15707
refl 592
law 15709
subst 15702 589 15408 15708 15710
subst 15695 15696 15686 15701 15711
refl 593
law 15713
subst 15694 592 15686 15712 15714
subst 15685 15687 15500 15693 15715
refl 594
law 15717
subst 15684 593 15500 15716 15718
subst 15498 15677 15501 15682 15719
subst 15498 15501 15367 15676 15720
refl 595
law 15722
subst 15497 594 15367 15721 15723
subst 15363 15368 15357 15496 15724
subst 15362 595 15357 15725 15723
+ 15351 15408
+ 15350 15727
+ 15349 15728
+ 64 15729
+ 17 15730
+ 17 4281
+ 15372 15732
+ 15370 15733
+ 15369 15734
+ 6006 15735
+ 112 15736
= 15737 1
+ 17 15729
+ 64 15739
+ 112 15735
+ 6006 15741
= 15742 15384
= 15741 1
+ 17 15728
+ 15349 15745
+ 112 15734
+ 15369 15747
= 15748 15391
= 15747 1
+ 17 15727
+ 15350 15751
+ 112 15733
+ 15370 15753
= 15754 15398
= 15753 1
+ 15351 15409
+ 112 15732
+ 15372 15758
= 15759 15405
refl 15757
law 15761
subst 15760 15409 15353 15414 15762
+ 112 15405
+ 15372 113
= 15764 15765
spec 4748 15351 4749
spec 15766 15408 15767
subst 15756 15757 15354 15763 15768
refl 15752
law 15770
subst 15755 15751 15354 15769 15771
+ 112 15398
+ 15370 113
= 15773 15774
spec 4748 15350 4749
spec 15775 15727 15776
subst 15750 15752 15355 15772 15777
refl 15746
law 15779
subst 15749 15745 15355 15778 15780
+ 112 15391
+ 15369 113
= 15782 15783
spec 4748 15349 4749
spec 15784 15728 15785
subst 15744 15746 15356 15781 15786
refl 15740
law 15788
subst 15743 15739 15356 15787 15789
+ 112 15384
+ 6006 113
= 15791 15792
spec 4748 64 4749
spec 15793 15729 15794
subst 15738 15740 15357 15790 15795
= 15347 113
= 15346 1
+ 1 3771
+ 51 15799
* 15800 15408
+ 5 8919
+ 51 15802
* 15803 15732
= 15804 1
+ 15349 15525
+ 64 15806
+ 15408 15807
+ 15369 15527
+ 6006 15809
+ 15732 15810
= 15811 1
+ 15351 4279
+ 15350 15813
+ 15349 15814
+ 64 15815
+ 5 15816
+ 15372 4281
+ 15370 15818
+ 15369 15819
+ 6006 15820
+ 17 15821
= 15822 1
+ 5 15815
+ 64 15824
+ 17 15820
+ 6006 15826
= 15827 15384
= 15826 1
+ 5 15814
+ 15349 15830
+ 17 15819
+ 15369 15832
= 15833 15391
= 15832 1
+ 5 15813
+ 15350 15836
+ 17 15818
+ 15370 15838
= 15839 15398
+ 17 15405
+ 15372 25
= 15841 15842
spec 7599 15351 7600
spec 15843 4279 15844
refl 15837
law 15846
subst 15840 15836 15727 15845 15847
+ 17 15398
+ 15370 25
= 15849 15850
spec 7599 15350 7600
spec 15851 15813 15852
subst 15835 15837 15728 15848 15853
refl 15831
law 15855
subst 15834 15830 15728 15854 15856
+ 17 15391
+ 15369 25
= 15858 15859
spec 7599 15349 7600
spec 15860 15814 15861
subst 15829 15831 15729 15857 15862
refl 15825
law 15864
subst 15828 15824 15729 15863 15865
+ 17 15384
+ 6006 25
= 15867 15868
spec 7599 64 7600
spec 15869 15815 15870
subst 15823 15825 15730 15866 15871
+ 4279 15807
+ 5 15873
+ 4281 15810
+ 17 15875
= 15876 25
= 15875 1
+ 4279 15806
+ 64 15879
+ 4281 15809
+ 6006 15881
= 15882 15384
= 15881 1
+ 4279 15525
+ 15349 15885
+ 4281 15527
+ 15369 15887
= 15888 15391
= 15887 1
+ 4279 15351
+ 15350 15891
+ 4281 15372
+ 15370 15893
= 15894 15398
spec 15421 15351 15422
refl 15892
law 15897
subst 15895 15891 15813 15896 15898
+ 4281 15398
+ 15370 15420
= 15900 15901
+ 4358 8
+ 4358 1
+ 5 15904
= 15903 15905
all 15906
spec 34 4279 1266
spec 15907 15350 15908
spec 15902 15351 15909
subst 15890 15892 15814 15899 15910
refl 15886
law 15912
subst 15889 15885 15814 15911 15913
+ 4281 15391
+ 15369 15420
= 15915 15916
spec 15907 15349 15908
spec 15917 15525 15918
subst 15884 15886 15815 15914 15919
refl 15880
law 15921
subst 15883 15879 15815 15920 15922
+ 4281 15384
+ 6006 15420
= 15924 15925
spec 15907 64 15908
spec 15926 15806 15927
subst 15878 15880 15816 15923 15928
refl 15874
law 15930
subst 15877 15873 15816 15929 15931
+ 15732 1
+ 17 15420
= 15933 15934
spec 7625 4279 7626
spec 15935 15807 15936
subst 15812 15874 15817 15932 15937
subst 15812 15817 15730 15872 15938
* 51 15408
* 15799 15408
+ 15940 15941
* 51 15732
* 15802 15732
+ 15943 15944
= 15945 1
+ 15408 15941
+ 15732 15944
= 15948 15933
= 15944 1
+ 15349 15351
+ 15686 15951
+ 15369 15372
+ 15688 15953
= 15954 1
+ 15350 15951
+ 64 15956
+ 15370 15953
+ 6006 15958
= 15959 15384
+ 15370 15391
+ 15369 15398
= 15961 15962
+ 15457 1
+ 5 15964
= 15460 15965
all 15966
spec 34 15350 1266
spec 15967 15349 15968
spec 15963 15351 15969
refl 15957
law 15971
subst 15960 15956 15806 15970 15972
spec 15691 15951 15692
subst 15955 15957 15807 15973 15974
* 3771 15408
+ 15696 15976
* 5 15732
* 8919 15732
+ 15978 15979
= 15980 1
+ 15686 15976
+ 15688 15979
= 15983 15689
= 15979 1
* 3771 5
* 3771 4279
+ 15986 15987
* 8919 17
* 8919 4281
+ 15989 15990
= 15991 1
+ 15349 15987
+ 15369 15990
= 15994 15391
= 15990 1
* 1 4465
* 5 4467
= 15998 59
refl 15997
law 16000
subst 15999 4465 4461 4493 16001
* 8919 1
* 5 1155
= 16003 16004
spec 85 112 5074
spec 16005 4279 16006
subst 15996 15997 15351 16002 16007
refl 15993
law 16009
subst 15995 15987 15351 16008 16010
+ 1 15990
= 15991 16012
= 15989 1
* 1 148
* 5 146
= 16016 59
refl 16015
law 16018
subst 16017 148 3213 3243 16019
spec 16005 5 16006
subst 16014 16015 15349 16020 16021
refl 15988
law 16023
subst 16013 15986 15349 16022 16024
subst 15992 15993 15951 16011 16025
* 8919 25
+ 15989 16003
= 16027 16028
* 4097 8
* 4097 5
* 4097 1
+ 16031 16032
= 16030 16033
all 16034
spec 74 3771 1266
spec 16035 5 16036
spec 16029 4279 16037
subst 15985 15988 15951 16026 16038
refl 15982
law 16040
subst 15984 15976 15951 16039 16041
+ 1 15979
= 15980 16043
refl 15977
law 16045
subst 16044 15696 15686 15701 16046
subst 15981 15982 15952 16042 16047
* 15802 1
+ 59 16003
= 16049 16050
spec 79 3771 14853
spec 16051 15408 16052
subst 15950 15977 15952 16048 16053
subst 15950 15952 15807 15975 16054
refl 15947
law 16056
subst 15949 15941 15807 16055 16057
+ 1 15944
= 15945 16059
= 15943 1
* 51 4279
+ 234 16062
* 51 4281
+ 4826 16064
= 16065 1
+ 5 16062
+ 17 16064
= 16068 25
spec 56 4279 1266
refl 16067
law 16071
subst 16069 16062 4279 16070 16072
+ 1 16064
= 16065 16074
refl 16063
law 16076
subst 16075 234 5 8407 16077
subst 16066 16067 15408 16073 16078
* 51 25
+ 4826 55
= 16080 16081
spec 3642 5 3643
spec 16082 4279 16083
subst 16061 16063 15408 16079 16084
refl 15942
law 16086
subst 16060 15940 15408 16085 16087
subst 15946 15947 15808 16058 16088
* 15803 1
+ 55 16049
= 16090 16091
spec 3657 15799 3658
spec 16092 15408 16093
subst 15805 15942 15808 16089 16094
subst 15805 15808 15730 15939 16095
* 15800 589
* 15803 15345
= 16098 16090
refl 16097
law 16100
subst 16099 589 15408 15708 16101
* 1 15345
= 15346 16103
= 794 1
+ 15799 51
+ 15802 51
= 16107 1
+ 51 3771
+ 1 16109
+ 5 233
= 16111 3563
spec 34 1 1266
spec 33 51 16113
spec 16112 3771 16114
+ 3771 51
+ 1 16116
+ 8919 51
+ 5 16118
= 16119 8
+ 8919 1
+ 1 8919
= 16121 16122
spec 15 3771 1266
spec 16123 51 16124
refl 16117
law 16126
subst 16120 16116 16109 16125 16127
+ 15802 1
+ 5 16121
= 16129 16130
spec 22 3771 14730
spec 16131 51 16132
subst 16108 16117 16110 16128 16133
subst 16108 16110 15800 16115 16134
s 15799
= 1 16107
+ 15799 0
s 16138
+ 15802 0
s 16140
= 16141 193
add0 15799
law 16143
refl 16139
law 16145
subst 16142 16138 15799 16144 16146
addS 15799 0
law 16148
subst 16108 16139 16136 16147 16149
refl 16106
law 16151
subst 16137 16106 16136 16150 16152
= 794 193
= 709 1
* 3399 5
= 16156 1
+ 234 3714
= 16158 1
+ 1 386
+ 5 3714
= 16161 8
spec 3241 1 3242
refl 16160
law 16164
subst 16162 386 3771 16163 16165
+ 1 3714
= 16158 16167
refl 4319
law 16169
subst 16168 55 1 15280 16170
subst 16159 16160 15799 16166 16171
spec 3653 1 3659
subst 16157 4319 15799 16172 16173
= 709 64
refl 435
law 16176
subst 16175 249 3394 8432 16177
subst 16155 4318 15799 16174 16178
refl 588
law 16180
subst 16154 435 15799 16179 16181
subst 16105 16136 16106 16153 16182
subst 16105 16106 15800 16135 16183
refl 590
law 16185
subst 16104 588 15800 16184 16186
subst 15798 16097 15801 16102 16187
subst 15798 15801 15730 16096 16188
refl 591
law 16190
subst 15797 590 15730 16189 16191
subst 15348 15731 15357 15796 16192
subst 15348 15357 595 15726 16193
gen 16194
gen 16195
gen 16196
gen 16197
mp 600 15344 16198
intro 16199
imp 569 14185
all 16201
imp 16202 89
all 16203
imp 16204 89
imp 204 16205
all 16206
spec 16206 1 1266
mp 92 16208 8103
intro 16209
imp 434 14185
all 16211
imp 16212 89
all 16213
imp 16214 89
imp 525 16215
imp 16206 16216
all 16217
imp 1439 578
all 16219
imp 16220 89
all 16221
imp 16222 89
imp 97 16223
ind 16206
* 6 112
s 16226
* 16227 1
* 450 0
s 16229
= 16228 16230
imp 16231 89
all 16232
imp 16233 89
imp 1439 16234
all 16235
spec 16221 0 1266
mp 16236 16237 1467
intro 16238
intro 16239
mp 16224 16225 16240
mp 525 8115 1266
mp 204 1266 16242
= 7 702
imp 16244 89
all 16245
imp 16246 89
* 12884 17
s 16248
= 14195 16249
imp 16250 89
all 16251
imp 16252 89
imp 16247 16253
all 16254
imp 16255 89
all 16256
imp 16257 89
* 530 5
= 16259 14400
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
* 656 5
= 16266 14411
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
imp 1474 16273
imp 4372 16274
imp 12882 16275
imp 12875 16276
imp 12433 12932
imp 377 16278
all 16279
* 813 5
s 14436
= 16281 16282
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
imp 525 16289
imp 13013 16290
imp 16280 16291
imp 12928 16292
all 16293
= 233 262
imp 16295 89
all 16296
imp 16297 89
= 59 290
imp 16299 89
all 16300
imp 16301 89
imp 510 16302
imp 377 16303
all 16304
* 845 5
* 10211 1
s 16307
= 16306 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 525 16315
imp 521 16316
imp 16305 16317
imp 16298 16318
all 16319
all 16320
spec 546 112 1266
spec 16321 17 16322
spec 16294 17 16323
spec 16277 5 16324
mp 506 16325 1266
mp 517 16326 1266
spec 92 17 1266
mp 8092 16327 16328
mp 866 16329 1266
= 7 704
imp 16331 89
all 16332
imp 16333 89
* 14522 17
s 16335
= 14548 16336
imp 16337 89
all 16338
imp 16339 89
imp 16334 16340
all 16341
imp 16342 89
all 16343
imp 16344 89
= 7 933
imp 16346 89
all 16347
imp 16348 89
* 13151 1
* 13182 17
s 16351
= 16350 16352
imp 16353 89
all 16354
imp 16355 89
imp 16349 16356
all 16357
imp 16358 89
all 16359
imp 16360 89
* 127 16336
+ 16362 17
* 14522 16363
s 16364
= 14548 16365
imp 16366 89
all 16367
imp 16368 89
imp 16334 16369
all 16370
* 17 14400
+ 16372 1
spec 16359 16373 1266
* 845 1
= 16375 5
imp 16376 89
all 16377
imp 16378 89
s 14622
* 14244 16380
* 112 16380
+ 16382 5
* 12884 16383
s 16384
= 1 16365
* 14522 1
s 16387
* 127 16388
+ 16389 1
* 14522 16390
s 16391
* 14524 16388
= 16392 16393
* 13182 1
s 16395
* 5 16396
+ 16397 1
* 13182 16398
s 16399
* 13182 5
s 16401
* 16402 16396
= 16400 16403
all 16404
spec 557 12884 1266
spec 16405 112 16406
spec 16394 5 16407
refl 16385
law 16409
subst 16386 16385 16381 16408 16410
= 1 127
imp 16412 89
* 14524 16336
= 14548 16414
imp 16415 89
all 16416
imp 16417 89
* 13182 278
s 16419
= 16375 16420
imp 16421 89
all 16422
imp 16423 89
* 16420 5
= 16375 16425
imp 16426 89
all 16427
imp 16428 89
imp 16424 16429
= 14481 17
imp 16431 89
all 16432
imp 16433 89
= 14481 69
imp 16435 89
all 16436
imp 16437 89
imp 16434 16438
all 16439
* 193 255
s 16441
spec 397 16442 1266
spec 16440 14244 16443
spec 16430 16380 16444
= 16350 16420
imp 16446 89
all 16447
imp 16448 89
imp 4219 16449
spec 16450 1 1266
spec 209 127 14136
spec 400 1 1266
spec 399 127 16453
mp 16334 16454 1266
mp 12291 16452 16455
mp 16413 16456 1266
mp 1899 16451 16457
mp 14552 16445 16458
mp 16418 1266 16459
intro 16460
* 13182 112
s 16462
* 16420 16463
= 16350 16464
imp 16465 89
all 16466
imp 16467 89
subst 2883 1 127 1266 2969
* 933 290
s 16470
* 16471 1
= 16472 5
imp 16473 89
all 16474
imp 16475 89
* 16380 14244
= 1 16414
* 14524 1
* 1 14524
= 16479 16480
spec 66 14244 1266
spec 16481 16380 16482
refl 16381
law 16484
subst 16478 16381 16477 16483 16485
* 12129 1
= 16487 16336
imp 16488 89
all 16489
imp 16490 89
= 16472 16463
imp 16492 89
all 16493
imp 16494 89
* 16463 5
= 16472 16496
imp 16497 89
all 16498
imp 16499 89
imp 16495 16500
* 935 288
s 16502
* 16503 1
= 16504 17
imp 16505 89
all 16506
imp 16507 89
= 16504 69
imp 16509 89
all 16510
imp 16511 89
imp 16508 16512
all 16513
spec 397 12100 1266
spec 16514 16380 16515
spec 16501 14244 16516
* 12100 17
= 16518 16380
spec 16489 17 1266
mp 16519 16520 1266
intro 16521
mp 16491 16517 16522
subst 16476 16477 16381 16486 16523
subst 16468 127 1 16469 16524
mp 16418 1266 16525
intro 16526
mp 16413 16461 16527
intro 16528
dne 16529
subst 16379 16381 16385 16411 16530
intro 16531
gen 16532
mp 16371 16374 16533
intro 16534
mp 16361 1266 16535
intro 16536
gen 16537
mp 16262 1266 16538
intro 16539
dne 16540
mp 16345 1266 16541
intro 16542
gen 16543
mp 16265 16330 16544
intro 16545
dne 16546
mp 16258 1266 16547
intro 16548
gen 16549
mp 16204 16243 16550
intro 16551
dne 16552
intro 16553
intro 16554
gen 16555
mp 16218 16241 16556
mp 16207 16210 16557
intro 16558
intro 16559
gen 16560
gen 16561
mp 587 16200 16562
intro 16563
* 17 8217
+ 16565 5
* 112 16566
s 16567
= 16568 1
* 5 1096
* 1 16570
+ 3295 6006
+ 16571 16572
+ 51 16573
* 8135 8217
= 1 16575
= 16575 1
+ 51 6006
+ 51 3295
* 16578 16579
+ 51 4279
* 16581 8251
= 16582 1
+ 16571 6006
+ 16579 16584
* 5 4461
+ 16586 4279
+ 8251 16587
= 16588 1
+ 3295 16584
+ 51 16590
+ 3213 16587
+ 51 16592
= 16593 233
+ 16586 1
+ 3213 16595
+ 3213 1
+ 16586 16597
= 16596 16598
+ 3216 8
+ 5 8255
= 16600 16601
all 16602
spec 34 3295 1266
spec 16603 16571 16604
spec 16599 6006 16605
refl 16591
law 16607
subst 16594 16590 16573 16606 16608
+ 8251 1
+ 51 16597
= 16610 16611
spec 3565 3295 3566
spec 16612 16584 16613
subst 16589 16591 16574 16609 16614
* 51 16579
* 6006 16579
+ 16616 16617
* 51 8251
* 4279 8251
+ 16619 16620
= 16621 1
+ 16579 16617
+ 8251 16620
= 16624 16610
= 16620 1
+ 6006 16571
+ 4279 1
+ 1 4279
= 16628 16629
spec 15 6006 1266
spec 16630 16571 16631
* 6006 3295
+ 15630 16633
* 4279 51
* 4279 3213
+ 16635 16636
= 16637 1
+ 6006 16633
+ 4279 16636
= 16640 16628
= 16636 1
* 5 6513
* 17 3209
= 16644 1
* 64 1096
spec 6009 1096 6010
* 59 1096
* 69 1144
= 16649 3688
refl 16648
law 16651
subst 16650 59 64 6017 16652
= 1 16649
spec 84 1096 6022
subst 16654 16648 16643 16655 16652
subst 16645 16648 16646 16653 16656
subst 16645 16646 16571 16647 16657
* 17 3295
* 5 16659
* 17 3220
= 16661 70
= 3220 1
* 3295 17
* 3213 1
* 5 386
= 16665 16666
spec 85 17 5074
spec 16667 17 16668
* 70 17
= 3237 3771
= 386 3771
spec 66 17 1266
spec 16672 1 16673
refl 16670
law 16675
subst 16671 70 3295 16674 16676
= 1 3237
spec 3718 1 3719
spec 3232 17 16679
subst 16678 16670 16659 16680 16676
subst 16663 16670 16664 16677 16681
subst 16663 16664 6513 16669 16682
refl 16660
law 16684
subst 16662 16659 6513 16683 16685
* 17 386
= 15653 16687
spec 3233 17 3234
spec 16688 3295 16689
subst 16642 16660 16643 16686 16690
subst 16642 16643 16571 16658 16691
refl 16639
law 16693
subst 16641 16633 16571 16692 16694
+ 1 16636
= 16637 16696
spec 53 6006 1266
refl 16634
law 16699
subst 16697 15630 6006 16698 16700
subst 16638 16639 16627 16695 16701
* 4279 233
+ 16635 15653
= 16703 16704
* 4281 8
* 4281 5
+ 16707 4472
= 16706 16708
all 16709
spec 74 6006 1266
spec 16710 51 16711
spec 16705 3295 16712
subst 16626 16634 16627 16702 16713
subst 16626 16627 16584 16632 16714
refl 16623
law 16716
subst 16625 16617 16584 16715 16717
+ 1 16620
= 16621 16719
= 16619 1
* 51 3295
+ 2891 16722
* 51 3213
+ 2891 16724
= 16725 1
+ 51 16722
+ 51 16724
= 16728 233
spec 56 3295 1266
refl 16727
law 16731
subst 16729 16722 3295 16730 16732
+ 1 16724
= 16725 16734
refl 16723
law 16736
subst 16735 2891 51 2908 16737
subst 16726 16727 16579 16733 16738
spec 3638 3295 3644
subst 16721 16723 16579 16739 16740
refl 16618
law 16742
subst 16720 16616 16579 16741 16743
subst 16622 16623 16585 16718 16744
* 16581 1
+ 55 15653
= 16746 16747
spec 3657 6006 3658
spec 16748 16579 16749
subst 16583 16618 16585 16745 16750
subst 16583 16585 16574 16615 16751
* 16578 548
* 16581 8217
= 16754 16746
= 8217 1
+ 3295 51
+ 1 3213
= 16597 16758
spec 15 3295 1266
spec 16759 51 16760
s 3295
= 1 8254
= 8254 1
+ 3295 0
s 16765
= 8271 193
add0 3295
law 16768
refl 16766
law 16770
subst 16767 16765 3295 16769 16771
addS 3295 0
law 16773
subst 16764 16766 16762 16772 16774
refl 16757
law 16776
subst 16763 16757 16762 16775 16777
= 8217 193
refl 548
law 16780
subst 16779 70 3295 16674 16781
subst 16756 16762 16757 16778 16782
subst 16756 16757 16579 16761 16783
refl 16753
law 16785
subst 16755 548 16579 16784 16786
* 1 8217
= 16575 16788
= 8135 1
+ 6006 51
spec 16630 51 16631
+ 4279 51
= 1 16793
= 16793 1
+ 6006 0
s 16796
+ 4279 0
s 16798
= 16799 193
add0 6006
law 16801
refl 16797
law 16803
subst 16800 16796 6006 16802 16804
addS 6006 0
law 16806
subst 16795 16797 8043 16805 16807
refl 16791
law 16809
subst 16794 16791 8043 16808 16810
= 8135 193
spec 16672 5 16673
refl 553
law 16814
subst 16812 69 6006 16813 16815
subst 16790 8043 16791 16811 16816
subst 16790 16791 16578 16792 16817
refl 554
law 16819
subst 16789 553 16578 16818 16820
subst 16577 16753 16580 16787 16821
subst 16577 16580 16574 16752 16822
subst 16576 554 16574 16823 16820
+ 16573 51
+ 3213 4279
+ 16586 16826
+ 16827 51
= 16828 1
+ 51 16572
+ 16571 16830
+ 16586 233
+ 51 16595
= 16832 16833
* 17 15371
+ 16835 8
+ 16835 1
+ 5 16837
= 16836 16838
all 16839
spec 34 16571 1266
spec 16840 51 16841
spec 16834 16572 16842
+ 16572 51
+ 16571 16844
+ 16826 51
+ 16586 16846
= 16847 16595
= 16846 1
+ 3295 16578
+ 3213 233
= 16851 16611
spec 16603 51 16604
spec 16852 6006 16853
+ 3295 16791
+ 3213 16793
= 16856 16597
refl 16855
law 16858
subst 16857 16791 16578 16792 16859
+ 16826 1
+ 3213 16628
= 16861 16862
+ 3216 5
+ 16864 1
= 16865 16600
all 16866
spec 23 3295 1266
spec 16867 6006 16868
spec 16863 51 16869
subst 16849 16855 16850 16860 16870
subst 16849 16850 16830 16854 16871
refl 16845
law 16873
subst 16848 16844 16830 16872 16874
+ 16827 1
+ 16586 16861
= 16876 16877
+ 16835 5
+ 16879 1
= 16880 16836
all 16881
spec 23 16571 1266
spec 16882 16572 16883
spec 16878 51 16884
subst 16829 16845 16831 16875 16885
subst 16829 16831 16574 16843 16886
s 16573
= 1 16828
+ 16573 0
s 16890
+ 16827 0
s 16892
= 16893 193
add0 16573
law 16895
refl 16891
law 16897
subst 16894 16890 16573 16896 16898
addS 16573 0
law 16900
subst 16829 16891 16888 16899 16901
refl 16825
law 16903
subst 16889 16825 16888 16902 16904
= 16568 193
= 16567 1
* 1 6006
+ 16908 5
+ 1 16909
* 17 16910
* 5 4279
+ 16912 17
+ 5 16913
* 112 16914
= 16915 1
* 17 16909
+ 70 16917
* 112 16913
+ 148 16919
= 16920 1
+ 3295 16917
+ 3213 16919
= 16923 16597
= 16919 1
* 17 16908
+ 16926 69
* 112 16912
+ 16928 495
= 16929 1
+ 16571 69
+ 16586 495
= 16932 16595
refl 16931
law 16934
subst 16933 69 6006 16813 16935
+ 1 495
= 16929 16937
= 16928 1
* 17 6006
* 1 16940
* 5 4465
= 16942 59
= 4465 1
* 6006 17
spec 16688 17 16689
* 69 17
= 4477 3771
refl 16947
law 16949
subst 16948 69 6006 16813 16950
= 1 4477
* 495 1
* 112 70
= 16953 16954
spec 3718 5 3719
spec 16955 17 16956
subst 16952 16947 16940 16957 16950
subst 16944 16947 16945 16951 16958
subst 16944 16945 16570 16946 16959
refl 16941
law 16961
subst 16943 16940 16570 16960 16962
* 3295 6006
spec 16667 6006 16668
* 70 6006
* 148 4279
= 16967 15350
refl 16966
law 16969
subst 16968 70 3295 16674 16970
= 1 16967
spec 3232 6006 16679
subst 16972 16966 16926 16973 16970
subst 16939 16966 16964 16971 16974
subst 16939 16964 16941 16965 16975
subst 16939 16941 16571 16963 16976
refl 16927
law 16978
subst 16938 16926 16571 16977 16979
subst 16930 16931 16584 16936 16980
+ 16912 1
* 112 16982
+ 16928 386
= 16983 16984
spec 4912 16908 4913
spec 16985 5 16986
subst 16925 16927 16584 16981 16987
refl 16922
law 16989
subst 16924 16917 16584 16988 16990
+ 1 16919
= 16920 16992
refl 16918
law 16994
subst 16993 70 3295 16674 16995
subst 16921 16922 16590 16991 16996
spec 4912 1 4913
spec 6036 16909 16998
subst 16916 16918 16590 16997 16999
subst 16916 16590 16573 16606 17000
= 16567 386
= 16566 1
+ 16909 1
+ 16913 5
= 17005 1
+ 16908 13
+ 16912 8
+ 5 16982
= 17008 17009
* 17 4281
+ 17011 8
+ 17011 1
+ 5 17013
= 17012 17014
all 17015
spec 34 16908 1266
spec 17016 1 17017
spec 17010 5 17018
+ 16908 8
+ 16912 18
= 17021 16982
refl 17020
law 17023
subst 17022 8 13 14961 17024
+ 16913 1
+ 16912 25
= 17026 17027
+ 17011 5
+ 17029 1
= 17030 17012
all 17031
spec 23 16908 1266
spec 17032 5 17033
spec 17028 1 17034
subst 17006 17020 17007 17025 17035
subst 17006 17007 16910 17019 17036
= 16566 13
= 16565 1
* 5 16579
* 17 8251
= 17041 1
+ 5 16908
spec 6141 16908 6142
* 5 3295
+ 14780 17045
* 17 3213
+ 4898 17047
= 17048 1
+ 5 17045
+ 17 17047
= 17051 25
= 17047 1
* 64 17
spec 6009 17 6010
* 59 17
* 69 112
= 17057 3771
refl 17056
law 17059
subst 17058 59 64 6017 17060
= 1 17057
spec 84 17 6022
subst 17062 17056 17045 17063 17060
subst 17053 17056 17054 17061 17064
subst 17053 17054 16908 17055 17065
refl 17050
law 17067
subst 17052 17045 16908 17066 17068
+ 1 17047
= 17048 17070
refl 17046
law 17072
subst 17071 14780 5 14799 17073
subst 17049 17050 17043 17069 17074
spec 14806 3295 14807
subst 17042 17046 17043 17075 17076
subst 17042 17043 16909 17044 17077
= 16565 70
refl 549
law 17080
subst 17079 548 16579 16784 17081
subst 17039 17040 16909 17078 17082
refl 550
law 17084
subst 17038 549 16909 17083 17085
subst 17003 17004 16910 17037 17086
refl 551
law 17088
subst 17002 550 16910 17087 17089
subst 16907 16911 16573 17001 17090
refl 552
law 17092
subst 16906 551 16573 17091 17093
subst 16569 16888 16825 16905 17094
subst 16569 16825 16574 16887 17095
subst 16569 16574 554 16824 17096
gen 17097
gen 17098
gen 17099
mp 558 16564 17100
intro 17101
* 257 5
* 12100 1
s 17104
= 17103 17105
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
= 58 278
imp 17113 89
all 17114
spec 12881 193 1266
spec 368 1 1266
mp 368 17116 17117
imp 764 186
imp 12726 17119
spec 1456 17 1457
spec 17120 112 17121
+ 193 5
= 17123 17
spec 567 5 1266
+ 6 17
= 17126 1
+ 51 13
+ 168 5
= 1 17129
= 17129 1
+ 4304 5
= 17132 1
+ 51 18
= 17134 233
refl 3563
law 17136
subst 17135 8 13 14961 17137
+ 4304 1
+ 51 25
= 17139 17140
spec 3565 5 3566
spec 17141 1 17142
subst 17133 3563 17128 17138 17143
= 17129 13
= 168 1
+ 5 51
spec 6141 51 6142
= 1 1145
= 1145 1
+ 5 0
s 17151
= 4333 193
add0 5
law 17154
refl 17152
law 17156
subst 17153 17151 5 17155 17157
addS 5 0
law 17159
subst 17150 17152 6 17158 17160
refl 17147
law 17162
subst 17149 17147 6 17161 17163
subst 17146 17147 3561 17148 17164
refl 7
law 17166
subst 17145 6 3561 17165 17167
subst 17131 3562 17128 17144 17168
subst 17130 7 17128 17169 17167
+ 233 5
spec 3565 1 3566
spec 3564 5 17172
= 17126 42
= 6 1
spec 15 1 1266
spec 14 51 17176
= 1 17147
= 17147 1
+ 1 0
s 17180
= 17152 193
add0 1
law 17183
refl 17181
law 17185
subst 17182 17180 1 17184 17186
addS 1 0
law 17188
subst 17179 17181 193 17187 17189
refl 1188
law 17191
subst 17178 1188 193 17190 17192
subst 17175 1188 233 17177 17193
refl 17123
law 17195
subst 17174 193 233 17194 17196
subst 17127 17171 17128 17173 17197
subst 17127 17128 7 17170 17198
subst 17127 7 17 1266 17199
mp 17124 17125 17200
intro 17201
mp 569 17122 17202
mp 7795 17203 1266
mp 1474 17118 17204
* 10910 5
s 16487
= 17206 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
* 257 1
* 256 256
* 256 17216
s 17217
= 17215 17218
imp 17219 89
all 17220
= 233 256
imp 17222 89
all 17223
imp 17224 89
spec 493 526 1266
= 233 709
imp 17227 89
all 17228
imp 17229 89
imp 377 17230
imp 14348 17231
spec 384 168 1266
spec 17232 278 17233
mp 14344 17234 14379
mp 12928 17235 1266
mp 17225 17226 17236
* 704 290
s 17238
* 17239 5
s 16472
= 17240 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
* 702 10909
* 8176 17249
+ 17250 5
* 10910 17251
= 17252 17207
imp 17253 89
all 17254
imp 17255 89
* 249 256
* 8216 17257
+ 17258 1
spec 17246 17259 1266
* 257 17259
* 12100 17258
s 17262
= 17261 17263
spec 17254 17258 1266
= 17252 1
* 257 17258
+ 17267 17215
* 10910 17250
+ 17269 17206
= 17270 1
+ 17267 17218
* 10909 10909
* 10909 17273
s 17274
+ 17269 17275
= 17276 1
* 655 17258
s 17278
+ 17267 17279
* 10302 17250
s 17281
+ 17269 17282
= 17283 1
+ 257 655
* 17285 17258
s 17286
+ 10910 10302
* 17288 17250
s 17289
* 1 17250
s 17291
= 17290 17292
= 1 12129
= 12129 1
+ 249 168
* 17296 255
s 17297
+ 702 249
* 17299 262
s 17300
= 17301 1
+ 256 655
s 17303
= 1 17288
+ 10910 1
+ 10909 1
s 17307
= 17306 17308
spec 11 256 1266
spec 17309 655 17310
refl 17285
law 17312
subst 17305 17285 17304 17311 17313
= 17301 193
* 17299 1
+ 712 435
= 17316 17317
* 7945 1
+ 13609 59
= 17319 17320
all 17321
spec 80 249 1266
spec 17322 168 17323
spec 17318 255 17324
refl 17298
law 17326
subst 17315 17297 17303 17325 17327
subst 17302 17304 17285 17314 17328
s 1520
= 12129 17330
+ 249 17
s 17332
= 1 17299
addS 249 17
law 17335
refl 17296
law 17337
subst 17334 17296 17333 17336 17338
= 704 193
+ 702 112
= 1 17341
refl 17332
law 17343
subst 17342 17332 127 1266 17344
refl 702
law 17346
subst 17340 127 17332 17345 17347
subst 14930 17333 17296 17339 17348
refl 12100
law 17350
subst 17331 702 17296 17349 17351
subst 17295 17298 17285 17329 17352
subst 17294 12100 17285 17353 17351
refl 17287
law 17355
subst 17293 17285 12100 17354 17356
+ 17267 17278
s 17358
+ 17269 17281
s 17360
= 17361 193
= 1 17289
* 17288 1
* 10910 1
* 10302 1
+ 17365 17366
= 17364 17367
+ 17239 5
* 17369 1
* 17239 1
+ 17371 59
= 17370 17372
all 17373
spec 80 257 1266
spec 17374 655 17375
spec 17368 17258 17376
refl 17286
law 17378
subst 17363 17286 17358 17377 17379
refl 17359
law 17381
subst 17362 17358 17286 17380 17382
addS 17267 17278
law 17384
subst 17284 17359 17287 17383 17385
subst 17284 17287 17263 17357 17386
+ 17269 193
= 17276 17388
= 1 17281
= 17281 1
* 168 8216
* 255 17257
* 17392 17393
* 262 17249
* 1 17395
= 17396 17274
* 249 8176
= 1 17398
= 17398 1
* 168 5
* 249 17401
* 249 17
* 702 17403
= 17404 712
refl 17402
law 17406
subst 17405 17401 255 1266 17407
+ 16912 3213
+ 6006 17409
+ 5 17410
= 1 17404
= 17404 1
+ 5 6006
* 3394 17414
* 3399 15352
= 17416 1
+ 17414 17409
+ 15352 1
+ 17 16628
= 17419 17420
spec 7625 6006 7626
spec 17421 17409 17422
* 51 17414
* 112 17414
+ 17424 17425
* 51 15352
* 127 15352
+ 17427 17428
= 17429 1
+ 17414 17425
+ 15352 17428
= 17432 17419
= 17428 1
+ 3213 16912
spec 8257 16912 8258
* 112 6006
+ 148 17437
* 127 4279
+ 146 17439
= 17440 1
+ 3213 17437
+ 3216 17439
= 17443 8255
= 17439 1
* 5 495
* 17 4478
= 17447 70
refl 17446
law 17449
subst 17448 495 4279 4481 17450
* 3213 17
spec 3229 17 3235
* 148 17
* 146 112
= 17455 3771
refl 17454
law 17457
subst 17456 148 3213 3243 17458
= 1 17455
spec 3250 17 3257
subst 17460 17454 17437 17461 17458
subst 17445 17454 17452 17459 17462
subst 17445 17452 17446 17453 17463
subst 17445 17446 16912 17451 17464
refl 17442
law 17466
subst 17444 17437 16912 17465 17467
+ 1 17439
= 17440 17469
refl 17438
law 17471
subst 17470 148 3213 3243 17472
subst 17441 17442 17435 17468 17473
* 127 25
+ 146 1155
= 17475 17476
spec 3606 5 3607
spec 17477 6006 17478
subst 17434 17438 17435 17474 17479
subst 17434 17435 17409 17436 17480
refl 17431
law 17482
subst 17433 17425 17409 17481 17483
+ 1 17428
= 17429 17485
= 17427 1
* 51 6006
+ 234 17488
+ 4826 16062
= 17490 1
+ 5 17488
+ 17 16062
= 17493 25
spec 56 6006 1266
refl 17492
law 17496
subst 17494 17488 6006 17495 17497
+ 1 16062
= 17490 17499
refl 17489
law 17501
subst 17500 234 5 8407 17502
subst 17491 17492 17414 17498 17503
spec 16082 6006 16083
subst 17487 17489 17414 17504 17505
refl 17426
law 17507
subst 17486 17424 17414 17506 17508
subst 17430 17431 17418 17484 17509
spec 3653 17414 3659
subst 17417 17426 17418 17510 17511
subst 17417 17418 17411 17423 17512
* 3394 17401
* 3399 17403
= 17515 3651
= 17403 1
* 4304 5
* 3394 17
= 17519 1
+ 234 69
+ 4826 495
= 17522 1
+ 5 69
+ 17 495
= 17525 25
refl 17524
law 17527
subst 17526 69 6006 16813 17528
= 17522 16937
refl 17521
law 17531
subst 17530 234 5 8407 17532
subst 17523 17524 17414 17529 17533
spec 4320 5 4321
subst 17520 17521 17414 17534 17535
= 17403 3295
refl 17401
law 17538
subst 17537 168 4304 4348 17539
subst 17517 17518 17414 17536 17540
refl 17514
law 17542
subst 17516 17401 17414 17541 17543
* 1 17403
= 17404 17545
subst 17546 249 3394 8432 17407
subst 17413 17514 17415 17544 17547
subst 17413 17415 17411 17513 17548
subst 17412 17402 17411 17549 17407
* 4304 8390
+ 17 3216
* 3394 17552
= 17553 1
+ 6006 16912
+ 8390 17555
+ 4279 17011
+ 17552 17557
= 17558 1
+ 3213 17555
+ 5 17560
+ 3216 17557
+ 17 17562
= 17563 25
= 17562 1
+ 6006 17435
+ 3216 17011
+ 4279 17567
= 17568 16628
refl 17566
law 17570
subst 17569 17435 17409 17436 17571
+ 3216 16628
+ 4279 8255
= 17573 17574
+ 3408 8
+ 3408 1
+ 5 17577
= 17576 17578
all 17579
spec 34 3213 1266
spec 17580 6006 17581
spec 17575 16912 17582
subst 17565 17566 17410 17572 17583
refl 17561
law 17585
subst 17564 17560 17410 17584 17586
+ 17552 1
+ 17 8255
= 17588 17589
spec 7625 3213 7626
spec 17590 17555 17591
subst 17559 17561 17411 17587 17592
* 51 8390
* 17 8390
+ 17594 17595
* 51 17552
* 112 17552
+ 17597 17598
= 17599 1
+ 8390 17595
+ 17552 17598
= 17602 17588
= 17598 1
+ 69 17047
* 112 3216
+ 495 17606
= 17607 1
+ 6006 17047
+ 4279 17606
= 17610 16628
= 17606 1
* 6006 112
spec 16688 112 16689
* 495 127
= 17615 3239
refl 17057
law 17617
subst 17616 69 6006 16813 17618
= 1 17615
spec 16955 112 16956
subst 17620 17057 17047 17621 17618
subst 17612 17057 17613 17619 17622
subst 17612 17613 16912 17614 17623
refl 17609
law 17625
subst 17611 17047 16912 17624 17626
+ 1 17606
= 17607 17628
refl 17605
law 17630
subst 17629 69 6006 16813 17631
subst 17608 17609 17555 17627 17632
* 112 25
+ 495 386
= 17634 17635
spec 4912 5 4913
spec 17636 3213 17637
subst 17604 17605 17555 17633 17638
refl 17601
law 17640
subst 17603 17595 17555 17639 17641
+ 1 17598
= 17599 17643
= 17597 1
+ 234 16724
* 51 3216
+ 4826 17647
= 17648 1
+ 5 16724
+ 17 17647
= 17651 25
spec 56 3213 1266
refl 17650
law 17654
subst 17652 16724 3213 17653 17655
+ 1 17647
= 17648 17657
refl 17646
law 17659
subst 17658 234 5 8407 17660
subst 17649 17650 8390 17656 17661
spec 16082 3213 16083
subst 17645 17646 8390 17662 17663
refl 17596
law 17665
subst 17644 17594 8390 17664 17666
subst 17600 17601 17556 17642 17667
spec 4320 8390 4321
subst 17554 17596 17556 17668 17669
subst 17554 17556 17411 17593 17670
* 4304 8216
* 3394 8176
= 17673 4318
refl 17672
law 17675
subst 17674 8216 8390 8436 17676
* 1 8176
= 17398 17678
refl 17392
law 17680
subst 17679 168 4304 4348 17681
subst 17400 17672 17551 17677 17682
subst 17400 17551 17411 17671 17683
subst 17400 17411 17402 17550 17684
subst 17400 17402 256 17408 17685
subst 17399 17392 256 17686 17681
* 10909 1
= 17688 17274
= 1 17395
= 17395 1
* 255 249
* 17692 256
* 262 702
* 17694 10909
* 1 10909
= 17695 17696
spec 5246 249 5247
refl 17693
law 17699
subst 17697 17692 256 17698 17700
= 1 17695
* 17694 1
* 262 712
= 17703 17704
spec 5400 249 5401
spec 17705 256 17706
subst 17702 17693 17393 17707 17700
subst 17691 17693 17216 17701 17708
refl 17393
law 17710
subst 17690 17393 17216 17709 17711
refl 17217
law 17713
subst 17689 17216 17393 17712 17714
subst 17397 256 17392 17687 17715
* 8176 1
* 10302 17717
* 17398 1553
= 17718 17719
* 12059 59
* 709 5602
= 17721 17722
all 17723
* 13605 59
* 1217 70
= 17725 17726
all 17727
all 17728
spec 501 168 1266
spec 17729 255 17730
spec 17724 8216 17731
spec 17720 17257 17732
subst 17391 17394 17217 17716 17733
refl 17278
law 17735
subst 17390 17278 17217 17734 17736
refl 17272
law 17738
subst 17389 17217 17278 17737 17739
subst 17277 17280 17263 17387 17740
+ 17269 1
= 17270 17742
refl 17268
law 17744
subst 17743 17215 17218 1266 17745
subst 17271 17272 17263 17741 17746
+ 17250 1
* 10910 17748
+ 17269 17365
= 17749 17750
* 17239 8
+ 17240 17371
= 17752 17753
all 17754
spec 74 257 1266
spec 17755 17258 17756
spec 17751 1 17757
subst 17266 17268 17263 17747 17758
mp 17264 17265 17759
intro 17760
mp 17256 17260 17761
intro 17762
mp 17248 1266 17763
intro 17764
gen 17765
mp 17221 17237 17766
intro 17767
dne 17768
mp 17214 1266 17769
intro 17770
gen 17771
mp 17115 17205 17772
intro 17773
dne 17774
mp 17112 1266 17775
intro 17776
gen 17777
mp 524 1266 17778
intro 17779
dne 17780
intro 17781
intro 17782
intro 17783
intro 17784
gen 17785
gen 17786
gen 17787
gen 17788
mp 547 17102 17789
intro 17790
* 4478 69
= 17792 1
* 112 83
* 112 69
* 127 17795
= 17796 1
* 112 6008
* 146 148
= 1 17799
spec 3250 70 3257
refl 497
law 17802
subst 17800 497 17798 17801 17803
= 17796 1155
= 17795 1
* 17 148
= 1 17807
= 17807 1
= 17807 70
refl 6008
law 17811
subst 17810 70 3295 16674 17812
subst 17809 17045 16908 17066 17813
subst 17808 6008 16908 17814 17812
* 17 64
= 17437 1
* 1 69
= 17446 59
refl 17818
law 17820
subst 17819 69 6006 16813 17821
* 3295 5
spec 16667 5 16668
* 70 5
= 17454 3295
refl 17825
law 17827
subst 17826 70 3295 16674 17828
= 1 17454
spec 3232 5 16679
subst 17830 17825 17816 17831 17828
subst 17817 17825 17823 17829 17832
subst 17817 17823 17818 17824 17833
subst 17817 17818 16908 17822 17834
= 17795 386
refl 83
law 17837
subst 17836 59 64 6017 17838
subst 17806 17816 16908 17835 17839
subst 17806 16908 6008 17815 17840
refl 17794
law 17842
subst 17805 83 6008 17841 17843
subst 17797 17798 497 17804 17844
spec 4488 59 4489
subst 17793 17794 497 17845 17846
gen 17847
gen 17848
gen 17849
gen 17850
mp 502 17791 17851
intro 17852
spec 484 1 1266
mp 377 17854 1266
* 168 1
* 17 1096
s 17857
= 17856 17858
imp 17859 89
all 17860
imp 17861 89
s 59
* 6 17863
= 17864 488
spec 17860 17863 1266
* 193 8065
* 1 1147
s 17868
= 17867 17869
subst 2856 5 193 1266 2858
* 6 5
s 17872
* 11314 17873
= 17874 1
+ 1147 17868
+ 1147 17876
+ 1147 17877
+ 1 17878
+ 1 17879
+ 1 17880
+ 51 17881
+ 51 17882
* 193 193
* 193 17884
s 17885
* 6 6
* 6 17887
s 17888
= 1 17889
= 17889 1
+ 17882 51
+ 486 487
+ 486 17893
+ 486 17894
+ 5 17895
+ 5 17896
+ 5 17897
+ 51 17898
+ 17899 51
= 17900 1
+ 17881 51
+ 51 17902
+ 17898 51
+ 51 17904
= 17905 233
= 17904 1
+ 51 17880
+ 1 17908
spec 16112 17880 16114
+ 17880 51
+ 1 17911
+ 17897 51
+ 5 17913
= 17914 8
= 17913 1
+ 51 17879
+ 1 17917
spec 16112 17879 16114
+ 17879 51
+ 1 17920
+ 17896 51
+ 5 17922
= 17923 8
= 17922 1
+ 51 17878
+ 1 17926
spec 16112 17878 16114
+ 17878 51
+ 1 17929
+ 17895 51
+ 5 17931
= 17932 8
= 17931 1
+ 51 17877
+ 1147 17935
+ 486 233
+ 51 2890
= 17937 17938
+ 1096 8
+ 5 1097
= 17940 17941
all 17942
spec 34 1147 1266
spec 17943 51 17944
spec 17939 17877 17945
+ 17877 51
+ 1147 17947
+ 17894 51
+ 486 17949
= 17950 2890
= 17949 1
+ 51 17876
+ 1147 17953
spec 17939 17876 17945
+ 17876 51
+ 1147 17956
+ 17893 51
+ 486 17958
= 17959 2890
= 17958 1
+ 51 17868
+ 1147 17962
spec 17939 17868 17945
+ 17868 51
+ 1147 17965
+ 487 51
+ 486 17967
= 17968 2890
+ 487 1
+ 1 487
= 17970 17971
spec 15 17868 1266
spec 17972 51 17973
refl 17966
law 17975
subst 17969 17965 17962 17974 17976
+ 17893 1
+ 486 17970
= 17978 17979
+ 1096 5
+ 17981 1
= 17982 17940
all 17983
spec 23 1147 1266
spec 17984 17868 17985
spec 17980 51 17986
subst 17961 17966 17963 17977 17987
subst 17961 17963 17953 17964 17988
refl 17957
law 17990
subst 17960 17956 17953 17989 17991
+ 17894 1
+ 486 17978
= 17993 17994
spec 17984 17876 17985
spec 17995 51 17996
subst 17952 17957 17954 17992 17997
subst 17952 17954 17935 17955 17998
refl 17948
law 18000
subst 17951 17947 17935 17999 18001
+ 17895 1
+ 486 17993
= 18003 18004
spec 17984 17877 17985
spec 18005 51 18006
subst 17934 17948 17936 18002 18007
subst 17934 17936 17926 17946 18008
refl 17930
law 18010
subst 17933 17929 17926 18009 18011
+ 17896 1
+ 5 18003
= 18013 18014
spec 22 17878 14730
spec 18015 51 18016
subst 17925 17930 17927 18012 18017
subst 17925 17927 17917 17928 18018
refl 17921
law 18020
subst 17924 17920 17917 18019 18021
+ 17897 1
+ 5 18013
= 18023 18024
spec 22 17879 14730
spec 18025 51 18026
subst 17916 17921 17918 18022 18027
subst 17916 17918 17908 17919 18028
refl 17912
law 18030
subst 17915 17911 17908 18029 18031
+ 17898 1
+ 5 18023
= 18033 18034
spec 22 17880 14730
spec 18035 51 18036
subst 17907 17912 17909 18032 18037
subst 17907 17909 17882 17910 18038
refl 17903
law 18040
subst 17906 17902 17882 18039 18041
+ 17899 1
+ 51 18033
= 18043 18044
spec 3565 17881 3566
spec 18045 51 18046
subst 17901 17903 17883 18042 18047
s 17882
= 1 17900
+ 17882 0
s 18051
+ 17899 0
s 18053
= 18054 193
add0 17882
law 18056
refl 18052
law 18058
subst 18055 18051 17882 18057 18059
addS 17882 0
law 18061
subst 17901 18052 18049 18060 18062
refl 17892
law 18064
subst 18050 17892 18049 18063 18065
= 17889 193
= 17888 1
+ 1 1147
+ 1 18069
+ 51 18070
* 233 18071
+ 5 486
+ 5 18073
+ 51 18074
* 3561 18075
= 18076 1
+ 1 17877
+ 18071 18078
+ 5 17894
+ 18075 18080
= 18081 1
+ 18070 18078
+ 51 18083
+ 18074 18080
+ 51 18085
= 18086 233
= 18085 1
+ 18069 18078
+ 1 18089
+ 18073 18080
+ 5 18091
= 18092 8
= 18091 1
+ 1147 18078
+ 1 18095
+ 486 18080
+ 5 18097
= 18098 8
+ 486 8
+ 5 2890
= 18100 18101
spec 17943 1 17944
spec 18102 17877 18103
refl 18096
law 18105
subst 18099 18095 17879 18104 18106
+ 18073 1
= 18108 18101
spec 22 1147 14730
spec 18109 18078 18110
subst 18094 18096 17880 18107 18111
refl 18090
law 18113
subst 18093 18089 17880 18112 18114
+ 18074 1
+ 5 18108
= 18116 18117
spec 22 18069 14730
spec 18118 18078 18119
subst 18088 18090 17881 18115 18120
refl 18084
law 18122
subst 18087 18083 17881 18121 18123
+ 18075 1
+ 51 18116
= 18125 18126
spec 3565 18070 3566
spec 18127 18078 18128
subst 18082 18084 17882 18124 18129
* 51 18071
* 1 18071
+ 18131 18132
* 51 18075
* 5 18075
+ 18134 18135
= 18136 1
+ 18071 18132
+ 18075 18135
= 18139 18125
= 18135 1
* 1 18070
+ 52 18142
* 5 18074
+ 14780 18144
= 18145 1
+ 1 18142
+ 5 18144
= 18148 8
= 18144 1
* 1 18069
+ 1147 18151
* 5 18073
+ 486 18153
= 18154 2890
* 5 8
+ 486 59
= 18156 18157
spec 73 1 14827
spec 18158 1147 18159
refl 18152
law 18161
subst 18155 18151 17876 18160 18162
spec 18158 18069 18159
subst 18150 18152 17877 18163 18164
refl 18147
law 18166
subst 18149 18142 17877 18165 18167
+ 1 18144
= 18145 18169
refl 18143
law 18171
subst 18170 52 1 14835 18172
subst 18146 18147 18078 18168 18173
spec 14842 18070 14843
subst 18141 18143 18078 18174 18175
refl 18138
law 18177
subst 18140 18132 18078 18176 18178
+ 1 18135
= 18136 18180
= 18134 1
* 51 18070
+ 2891 18183
* 51 18074
+ 2891 18185
= 18186 1
+ 51 18183
+ 51 18185
= 18189 233
= 18185 1
* 51 18069
+ 55 18192
* 51 18073
+ 234 18194
= 18195 1
+ 1 18192
+ 5 18194
= 18198 8
= 18194 1
* 51 1147
+ 55 18201
+ 234 6937
= 18203 1
+ 1 18201
+ 5 6937
= 18206 8
spec 56 1147 1266
refl 18205
law 18209
subst 18207 18201 1147 18208 18210
+ 1 6937
= 18203 18212
refl 18202
law 18214
subst 18213 55 1 15280 18215
subst 18204 18205 18069 18211 18216
spec 3642 1 3643
spec 3641 1147 18218
subst 18200 18202 18069 18217 18219
refl 18197
law 18221
subst 18199 18192 18069 18220 18222
+ 1 18194
= 18195 18224
refl 18193
law 18226
subst 18225 55 1 15280 18227
subst 18196 18197 18070 18223 18228
spec 3641 18069 18218
subst 18191 18193 18070 18229 18230
refl 18188
law 18232
subst 18190 18183 18070 18231 18233
+ 1 18185
= 18186 18235
refl 18184
law 18237
subst 18236 2891 51 2908 18238
subst 18187 18188 18071 18234 18239
spec 3638 18070 3644
subst 18182 18184 18071 18240 18241
refl 18133
law 18243
subst 18181 18131 18071 18242 18244
subst 18137 18138 18079 18179 18245
spec 3657 1 3658
spec 3656 18071 18247
subst 18077 18133 18079 18246 18248
subst 18077 18079 17882 18130 18249
* 233 17884
* 3561 17887
= 18252 3654
= 17887 1
* 233 233
* 3561 3561
= 18256 1
+ 233 18069
spec 3564 18069 17172
* 1 233
+ 3636 18260
* 51 3561
* 5 3561
+ 18262 18263
= 18264 1
+ 233 18260
+ 3561 18263
= 18267 3562
= 18263 1
+ 52 1147
+ 14780 486
+ 1 486
= 18271 18272
refl 18270
law 18274
subst 18273 52 1 14835 18275
spec 14842 1 14843
subst 18269 18270 18069 18276 18277
refl 18266
law 18279
subst 18268 18260 18069 18278 18280
+ 1 18263
= 18264 18282
= 18262 1
+ 2891 234
= 18285 1
+ 51 55
+ 51 234
= 18288 233
refl 18287
law 18290
subst 18289 55 1 15280 18291
+ 1 234
= 18285 18293
refl 3637
law 18295
subst 18294 2891 51 2908 18296
subst 18286 18287 233 18292 18297
spec 3638 1 3644
subst 18284 3637 233 18298 18299
refl 18261
law 18301
subst 18283 3636 233 18300 18302
subst 18265 18266 18258 18281 18303
spec 3656 233 18247
subst 18257 18261 18258 18304 18305
subst 18257 18258 18071 18259 18306
* 233 193
* 3561 6
= 18309 3654
refl 18308
law 18311
subst 18310 193 233 17194 18312
* 1 6
= 17887 18314
refl 17884
law 18316
subst 18315 193 233 17194 18317
subst 18254 18308 18255 18313 18318
subst 18254 18255 18071 18307 18319
refl 18251
law 18321
subst 18253 17884 18071 18320 18322
* 1 17887
= 17888 18324
refl 17885
law 18326
subst 18325 193 233 17194 18327
subst 18068 18251 18072 18323 18328
subst 18068 18072 17882 18250 18329
refl 17886
law 18331
subst 18067 17885 17882 18330 18332
subst 17891 18049 17892 18066 18333
subst 17891 17892 17883 18048 18334
subst 17890 17886 17883 18335 18332
+ 51 233
+ 51 18069
* 18337 18338
+ 51 3561
+ 51 18073
* 18340 18341
= 18342 1
+ 1 18078
+ 51 18344
+ 18338 18345
+ 5 18080
+ 51 18347
+ 18341 18348
= 18349 1
+ 18069 18345
+ 51 18351
+ 18073 18348
+ 51 18353
= 18354 233
= 18353 1
+ 1147 18345
+ 1 18357
+ 486 18348
+ 5 18359
= 18360 8
= 18359 1
+ 1147 18344
+ 51 18363
+ 486 18347
+ 51 18365
= 18366 233
= 18365 1
spec 18102 18078 18103
subst 18368 18096 17880 18107 18369
refl 18364
law 18371
subst 18367 18363 17880 18370 18372
spec 17939 18344 17945
subst 18362 18364 17908 18373 18374
refl 18358
law 18376
subst 18361 18357 17908 18375 18377
spec 18109 18345 18110
subst 18356 18358 17909 18378 18379
subst 18356 17909 17882 17910 18380
refl 18352
law 18382
subst 18355 18351 17882 18381 18383
+ 18341 1
+ 51 18108
= 18385 18386
spec 3565 18069 3566
spec 18387 18345 18388
subst 18350 18352 17883 18384 18389
* 51 18338
* 233 18338
+ 18391 18392
* 51 18341
* 3561 18341
+ 18394 18395
= 18396 1
+ 18338 18392
+ 18341 18395
= 18399 18385
= 18395 1
+ 1 17876
+ 18338 18402
+ 5 17893
+ 18341 18404
= 18405 1
+ 18069 18402
+ 51 18407
+ 18073 18404
+ 51 18409
= 18410 233
= 18409 1
+ 1147 18402
+ 1 18413
+ 486 18404
+ 5 18415
= 18416 8
spec 18102 17876 18103
refl 18414
law 18419
subst 18417 18413 18078 18418 18420
spec 18109 18402 18110
subst 18412 18414 18344 18421 18422
refl 18408
law 18424
subst 18411 18407 18344 18423 18425
spec 18387 18402 18388
subst 18406 18408 18345 18426 18427
* 1 18338
+ 18391 18429
* 5 18341
+ 18394 18431
= 18432 1
+ 18338 18429
+ 18341 18431
= 18435 18385
= 18431 1
+ 52 18151
+ 14780 18153
= 18439 1
+ 1 18151
+ 5 18153
= 18442 8
refl 18441
law 18444
subst 18443 18151 17876 18160 18445
+ 1 18153
= 18439 18447
refl 18438
law 18449
subst 18448 52 1 14835 18450
subst 18440 18441 18402 18446 18451
spec 14842 18069 14843
subst 18437 18438 18402 18452 18453
refl 18434
law 18455
subst 18436 18429 18402 18454 18456
+ 1 18431
= 18432 18458
= 18394 1
+ 2891 18192
+ 2891 18194
= 18462 1
+ 51 18192
+ 51 18194
= 18465 233
refl 18464
law 18467
subst 18466 18192 18069 18220 18468
= 18462 18224
refl 18461
law 18471
subst 18470 2891 51 2908 18472
subst 18463 18464 18338 18469 18473
spec 3638 18069 3644
subst 18460 18461 18338 18474 18475
refl 18430
law 18477
subst 18459 18391 18338 18476 18478
subst 18433 18434 18403 18457 18479
spec 3656 18338 18247
subst 18401 18430 18403 18480 18481
subst 18401 18403 18345 18428 18482
refl 18398
law 18484
subst 18400 18392 18345 18483 18485
+ 1 18395
= 18396 18487
refl 18393
law 18489
subst 18488 18391 18338 18476 18490
subst 18397 18398 18346 18486 18491
* 18340 1
+ 55 3654
= 18493 18494
spec 3657 233 3658
spec 18495 18338 18496
subst 18343 18393 18346 18492 18497
subst 18343 18346 17883 18390 18498
* 193 1
s 18500
* 18337 18501
* 18340 17873
= 18503 18493
= 17873 1
+ 18069 51
+ 18073 51
= 18507 1
+ 51 1147
+ 1 18509
spec 16112 1147 16114
+ 1147 51
+ 1 18512
+ 486 51
+ 5 18514
= 18515 8
= 2890 18272
spec 15 1147 1266
spec 18517 51 18518
refl 18513
law 18520
subst 18516 18512 18509 18519 18521
spec 18109 51 18110
subst 18508 18513 18510 18522 18523
subst 18508 18510 18338 18511 18524
s 18069
= 1 18507
+ 18069 0
s 18528
+ 18073 0
s 18530
= 18531 193
add0 18069
law 18533
refl 18529
law 18535
subst 18532 18528 18069 18534 18536
addS 18069 0
law 18538
subst 18508 18529 18526 18537 18539
refl 18506
law 18541
subst 18527 18506 18526 18540 18542
= 17873 193
= 17872 1
* 233 1
* 3561 5
= 18547 1
+ 55 1147
+ 234 486
= 18550 18272
refl 18549
law 18552
subst 18551 55 1 15280 18553
spec 3656 1 18247
subst 18548 18549 18069 18554 18555
= 17872 64
refl 18500
law 18558
subst 18557 193 233 17194 18559
subst 18545 18546 18069 18556 18560
refl 18501
law 18562
subst 18544 18500 18069 18561 18563
subst 18505 18526 18506 18543 18564
subst 18505 18506 18338 18525 18565
refl 18502
law 18567
subst 18504 18501 18338 18566 18568
* 1 17873
= 17874 18570
s 193
= 11314 1
+ 233 51
+ 3561 51
= 18575 1
+ 51 1188
+ 51 17147
= 18578 233
refl 18577
law 18580
subst 18579 1188 233 17177 18581
spec 3564 51 17172
subst 18576 18577 18337 18582 18583
s 233
= 1 18575
+ 233 0
s 18587
+ 3561 0
s 18589
= 18590 193
add0 233
law 18592
refl 18588
law 18594
subst 18591 18587 233 18593 18595
addS 233 0
law 18597
subst 18576 18588 18585 18596 18598
refl 18574
law 18600
subst 18586 18574 18585 18599 18601
= 11314 193
refl 18572
law 18604
subst 18603 193 233 17194 18605
subst 18573 18585 18574 18602 18606
subst 18573 18574 18337 18584 18607
* 18572 18501
refl 18609
law 18610
subst 18571 18572 18337 18608 18611
subst 17875 18502 18339 18569 18612
subst 17875 18339 17883 18499 18613
subst 17875 17883 17886 18336 18614
subst 17870 193 5 17871 18615
mp 17865 17866 18616
intro 18617
mp 17862 1266 18618
intro 18619
gen 18620
mp 196 17855 18621
intro 18622
dne 18623
intro 18624
gen 18625
mp 494 17853 18626
intro 18627
spec 198 1 1266
imp 377 1625
spec 189 0 1266
spec 18630 1 18631
mp 377 18632 1266
subst 2883 1 0 1266 2969
mp 1624 18633 18634
intro 18635
mp 192 18629 18636
intro 18637
gen 18638
mp 485 18628 18639
intro 18640
imp 463 89
all 18642
= 13412 17
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
imp 277 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
* 193 5
spec 447 18654 1266
spec 18653 17 18655
imp 287 89
all 18657
imp 18658 89
spec 18657 1 1266
imp 13419 287
* 527 1
+ 18662 5
= 18663 255
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
imp 10449 18668
imp 18669 89
imp 18670 10458
all 18671
= 456 262
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
imp 454 18677
imp 18678 89
= 262 465
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 454 18684
imp 18685 89
imp 18679 18686
all 18687
all 18688
spec 476 112 1266
spec 18689 17 18690
spec 18672 5 18691
spec 18661 1 18692
mp 463 18693 1266
mp 472 18660 18694
intro 18695
mp 18659 1266 18696
intro 18697
gen 18698
mp 18643 18656 18699
intro 18700
dne 18701
gen 18702
gen 18703
gen 18704
mp 483 18641 18705
intro 18706
mp 462 1266 13546
intro 18708
dne 18709
mp 454 1266 18710
mp 460 1266 1266
intro 18712
intro 18713
mp 462 1266 18714
intro 18715
dne 18716
spec 607 1 1266
= 278 1
= 1 13559
subst 18720 456 127 1266 13570
subst 18719 456 465 13571 18721
mp 466 18718 18722
intro 18723
mp 609 1266 18724
intro 18725
gen 18726
mp 459 18717 18727
intro 18728
dne 18729
mp 469 18711 18730
intro 18731
intro 18732
gen 18733
gen 18734
gen 18735
gen 18736
mp 477 18707 18737
intro 18738
= 436 168
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
imp 434 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 446 18749
all 18750
+ 17856 5
= 18752 0
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 1352 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
ind 446
+ 58 0
= 18764 0
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 368 18769
imp 18770 89
spec 18760 0 1266
mp 368 1266 17117
* 193 0
+ 18774 0
= 18775 0
spec 18766 0 1266
* 6 0
+ 18778 0
= 18779 1
mul0 193
law 18781
add0 18774
law 18783
subst 18780 18774 0 18782 18784
mp 18776 18777 18785
intro 18786
mp 18768 18773 18787
intro 18788
mp 18771 18772 18789
intro 18790
mp 18762 18763 18791
+ 712 5
= 18793 249
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
imp 16247 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
mp 440 1266 1266
intro 18804
intro 18805
mp 442 1266 18806
intro 18807
dne 18808
+ 13609 5
= 18810 702
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 16334 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
= 6 249
imp 18821 89
s 168
+ 18823 1
= 18824 702
imp 18825 89
all 18826
imp 18827 89
+ 712 168
= 18829 249
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18828 18834
imp 18835 89
spec 18818 6 1266
imp 17146 89
= 10537 5
imp 18839 89
all 18840
imp 18841 89
imp 18838 18842
imp 1453 18843
spec 210 6 1266
spec 18844 249 18845
mp 12742 18846 1266
mp 18822 18847 1266
mp 18828 1266 18848
+ 435 6
= 18850 168
spec 18831 1 1266
+ 709 168
= 18853 1
s 436
s 13593
= 18856 193
refl 18855
law 18858
subst 18857 436 17 1266 18859
addS 435 5
law 18861
subst 18854 18855 168 18860 18862
mp 18851 18852 18863
intro 18864
mp 18833 18849 18865
intro 18866
mp 18836 18837 18867
intro 18868
mp 18820 1266 18869
intro 18870
+ 712 0
= 18872 249
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 14348 18877
imp 18878 89
spec 18818 0 1266
spec 368 112 1266
mp 14348 1266 18881
* 249 193
+ 18883 0
= 18884 168
spec 18874 193 1266
+ 14035 0
= 18887 1
+ 435 249
= 13876 1
+ 64 1
+ 64 168
= 18891 18892
= 1 702
= 1 168
refl 6
law 18896
subst 18895 6 249 1266 18897
refl 249
law 18899
subst 18894 249 6 18898 18900
+ 58 6
refl 18902
law 18903
subst 18893 6 249 18901 18904
subst 18890 18850 168 18863 18905
mulS 249 1
law 18907
add0 18883
law 18909
subst 18888 18883 18889 18908 18910
subst 18888 18889 168 18906 18911
mp 18885 18886 18912
intro 18913
mp 18876 18882 18914
intro 18915
mp 18879 18880 18916
intro 18917
mp 18820 1266 18918
intro 18919
mp 18822 18871 18920
intro 18921
dne 18922
mp 18820 1266 18923
intro 18924
gen 18925
mp 439 18809 18926
intro 18927
dne 18928
intro 18929
mp 442 1266 13767
intro 18931
dne 18932
mp 434 18930 18933
mp 18803 1266 18934
intro 18935
gen 18936
mp 445 1266 18937
intro 18938
dne 18939
intro 18940
gen 18941
mp 18751 18792 18942
gen 18943
mp 448 18739 18944
intro 18945
= 8 249
imp 18947 89
all 18948
imp 18949 89
imp 18950 416
imp 377 18951
all 18952
imp 18953 420
imp 18954 89
imp 18955 89
imp 377 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 428 18961
all 18962
= 8 0
imp 18964 89
all 18965
imp 18966 89
imp 18967 416
imp 377 18968
all 18969
imp 18970 200
imp 18971 89
imp 18972 89
imp 377 18973
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
ind 428
= 59 168
imp 18980 89
all 18981
imp 18982 89
imp 18967 18983
imp 377 18984
all 18985
imp 102 89
imp 18986 18987
imp 18988 89
imp 18989 89
imp 368 18990
imp 18991 89
spec 18976 193 1266
= 233 0
imp 18994 89
all 18995
imp 18996 89
spec 181 0 1266
spec 3104 1 3105
spec 3103 0 18999
mp 377 19000 1266
mp 18967 19001 1266
mp 18997 18998 19002
intro 19003
dne 19004
intro 19005
intro 19006
gen 19007
mp 18986 1266 19008
mp 102 19009 8114
intro 19010
mp 18989 18773 19011
intro 19012
mp 18992 18993 19013
intro 19014
mp 18978 18979 19015
= 8 702
imp 19017 89
all 19018
imp 19019 89
imp 19020 416
imp 377 19021
all 19022
imp 764 89
imp 19023 19024
imp 19025 89
imp 19026 89
imp 377 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
* 5 168
= 233 19033
imp 19034 89
all 19035
imp 19036 89
* 17 249
= 59 19038
imp 19039 89
all 19040
imp 19041 89
imp 18950 19042
imp 377 19043
all 19044
= 113 19033
imp 19046 89
all 19047
imp 19048 89
imp 19049 89
imp 19045 19050
imp 19051 89
imp 19052 89
imp 19037 19053
imp 19054 89
spec 19030 18314 1266
spec 384 1 1266
spec 383 6 19057
mp 377 19058 1266
spec 368 5 1266
mp 8153 19059 19060
mp 19037 1266 19061
imp 18895 89
= 70 112
imp 19064 89
all 19065
imp 19066 89
= 70 148
imp 19068 89
all 19069
imp 19070 89
imp 19067 19071
spec 397 1 1266
spec 396 5 19073
spec 19072 168 19074
imp 510 562
imp 377 19076
spec 19077 1 1266
mp 377 19078 1266
spec 399 17 16453
spec 209 168 14136
mp 18950 19081 1266
mp 19063 19082 1266
mp 434 19080 19083
mp 412 19079 19084
mp 416 19075 19085
mp 19042 1266 19086
intro 19087
= 64 19033
spec 19040 5 1266
= 3295 19038
subst 2883 1 168 1266 2969
= 435 4952
spec 66 168 1266
spec 19093 5 19094
subst 19091 168 1 19092 19095
mp 19089 19090 19096
intro 19097
mp 19042 1266 19098
intro 19099
mp 19063 19088 19100
intro 19101
dne 19102
intro 19103
intro 19104
gen 19105
mp 19045 1266 19106
= 8 19033
imp 19108 89
all 19109
imp 19110 89
spec 12542 1 12543
spec 14295 18314 19112
mp 121 19113 1266
spec 407 1 1266
spec 406 6 19115
mp 8153 19116 19060
mp 19111 19114 19117
mp 19049 19107 19118
intro 19119
mp 19052 19062 19120
intro 19121
mp 19055 19056 19122
intro 19123
intro 19124
mp 121 1266 1266
intro 19126
intro 19127
mp 421 1266 19128
intro 19129
dne 19130
mp 121 19125 19131
intro 19132
mp 419 1266 1266
intro 19134
intro 19135
mp 421 1266 19136
intro 19137
dne 19138
mp 419 19133 19139
intro 19140
mp 422 1266 1266
intro 19142
intro 19143
mp 424 1266 19144
intro 19145
dne 19146
mp 422 19141 19147
intro 19148
mp 424 1266 12704
intro 19150
dne 19151
mp 377 19149 19152
intro 19153
mp 425 19154 1266
mp 19032 1266 19155
intro 19156
gen 19157
mp 427 1266 19158
intro 19159
dne 19160
intro 19161
gen 19162
mp 18963 19016 19163
gen 19164
mp 430 18946 19165
intro 19166
+ 4898 1
= 19168 69
imp 19169 89
all 19170
imp 19171 89
= 25 4898
imp 19173 89
all 19174
imp 19175 89
= 113 3582
imp 19177 89
all 19178
imp 19179 89
+ 3582 1
= 19181 5
imp 19182 89
all 19183
imp 19184 89
imp 19185 121
imp 19180 19186
spec 14296 14780 14297
spec 19187 59 19188
= 5 14780
spec 14143 14780 14144
= 1 4898
refl 14780
law 19193
subst 19192 14780 5 14799 19194
mp 19190 19191 19195
mp 19176 19189 19196
= 19181 148
imp 19198 89
all 19199
imp 19200 89
imp 377 19201
imp 8092 19202
= 147 3714
imp 19204 89
all 19205
imp 19206 89
imp 108 19207
imp 4372 19208
all 19209
= 3849 112
imp 19211 89
all 19212
imp 19213 89
+ 3855 1
= 19215 148
imp 19216 89
all 19217
imp 19218 89
imp 108 19219
imp 19214 19220
all 19221
all 19222
spec 157 5 1266
spec 19223 5 19224
spec 19210 51 19225
spec 19203 1 19226
mp 8082 19227 8163
mp 377 19228 1266
mp 19172 19197 19229
intro 19230
gen 19231
gen 19232
mp 408 19167 19233
intro 19234
+ 1145 1
= 19236 17147
imp 19237 89
all 19238
imp 19239 89
= 4776 18
imp 19241 89
all 19242
imp 19243 89
imp 19244 14293
all 19245
spec 166 5 1266
spec 19246 1 19247
spec 164 51 19248
= 169 17147
imp 19250 89
all 19251
imp 19252 89
= 19236 168
imp 19254 89
all 19255
imp 19256 89
+ 1500 1
= 19258 249
imp 19259 89
all 19260
imp 19261 89
= 19258 5
imp 19263 89
all 19264
imp 19265 89
imp 1453 19266
imp 19262 19267
+ 1511 1
= 19269 17
imp 19270 89
all 19271
imp 19272 89
= 19269 5
imp 19274 89
all 19275
imp 19276 89
imp 108 19277
imp 19273 19278
all 19279
spec 125 17147 1266
spec 19280 6 19281
spec 19268 1188 19282
= 17147 6
imp 17150 19266
spec 110 17147 1266
spec 19285 6 19286
subst 18895 6 3561 17165 18897
subst 17150 3561 6 19288 17148
mp 19284 19287 19289
mp 19257 19283 19290
= 7 17147
imp 19292 89
all 19293
imp 19294 89
= 250 168
imp 19296 89
all 19297
imp 19298 89
imp 186 1453
imp 19299 19300
spec 12785 193 12786
spec 19301 1188 19302
mp 173 19303 1266
= 193 1188
imp 17175 186
spec 110 193 1266
spec 19306 1188 19307
subst 17178 1188 233 17177 17192
subst 17175 233 1188 19309 17194
mp 19305 19308 19310
mp 19295 19304 19311
mp 19253 19291 19312
mp 19240 19249 19313
intro 19314
gen 19315
gen 19316
mp 401 19235 19317
intro 19318
= 1155 495
imp 19320 89
all 19321
imp 19322 89
* 112 64
= 19324 69
spec 19321 64 1266
* 127 6006
= 19327 1
* 386 5
* 3714 17
= 19330 3295
refl 19329
law 19332
subst 19331 386 17 1266 19333
= 1 19330
spec 3255 1 3256
spec 3717 5 19336
subst 19335 19329 19324 19337 19333
subst 19328 19329 69 19334 19338
mp 19325 19326 19339
intro 19340
mp 19323 1266 19341
intro 19342
gen 19343
mp 389 1266 19344
intro 19345
dne 19346
intro 19347
gen 19348
gen 19349
gen 19350
mp 398 19319 19351
intro 19352
= 2943 69
imp 19354 89
all 19355
imp 19356 89
= 233 2891
imp 19358 89
all 19359
imp 19360 89
imp 2956 377
imp 19361 19362
spec 3104 2891 3105
spec 19363 59 19364
= 51 2891
= 51 1
imp 19367 377
spec 110 51 1266
spec 19368 2891 19369
mp 19366 19370 2911
mp 19361 19365 19371
= 2943 148
imp 19373 89
all 19374
imp 19375 89
imp 377 19376
imp 636 19377
= 14359 3714
imp 19379 89
all 19380
imp 19381 89
imp 108 19382
imp 506 19383
all 19384
spec 14374 5 14375
spec 19385 51 19386
spec 19378 1 19387
mp 373 19388 1266
mp 377 19389 1266
mp 19357 19372 19390
intro 19391
intro 19392
gen 19393
gen 19394
mp 385 19353 19395
intro 19396
gen 8159
mp 369 19397 19398
intro 19399
= 51 225
imp 19401 89
all 19402
imp 19403 89
imp 19404 89
imp 223 19405
imp 19406 89
= 51 264
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
imp 261 19412
imp 19413 89
+ 6110 4127
s 19415
+ 19416 1
= 19417 297
imp 19418 89
all 19419
imp 19420 89
+ 302 19415
= 51 19422
imp 19423 89
all 19424
imp 19425 89
imp 19426 89
imp 19421 19427
imp 19428 89
+ 17 1552
s 19430
+ 19431 1
= 19432 316
imp 19433 89
all 19434
imp 19435 89
+ 321 19430
= 278 19437
imp 19438 89
all 19439
imp 19440 89
imp 19441 89
imp 19436 19442
imp 19443 89
imp 19444 89
imp 19429 19445
imp 19446 89
imp 287 19447
imp 19414 19448
imp 254 19449
all 19450
all 19451
all 19452
imp 19407 339
imp 19454 89
imp 19455 89
imp 19453 19456
imp 19457 89
imp 19458 89
imp 248 19459
imp 19460 89
imp 19461 89
imp 19407 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
spec 360 51 1266
s 2891
= 217 19475
imp 19476 89
all 19477
imp 19478 89
* 1 19475
+ 19480 51
= 51 19481
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 19479 19486
imp 19487 89
* 249 51
s 19489
= 169 19490
imp 19491 89
all 19492
imp 19493 89
* 1 19490
+ 19495 17
= 51 19496
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
imp 19494 19501
imp 19502 89
s 2210
+ 19504 1
* 295 51
s 19506
= 19505 19507
imp 19508 89
all 19509
imp 19510 89
* 1 19507
+ 19512 2210
= 51 19513
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
imp 19511 19518
imp 19519 89
s 2155
+ 19521 1
= 19522 316
imp 19523 89
all 19524
imp 19525 89
+ 321 2155
= 278 19527
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 19526 19532
imp 19533 89
imp 19534 89
imp 19520 19535
imp 19536 89
imp 287 19537
imp 19503 19538
imp 254 19539
all 19540
all 19541
all 19542
imp 19488 339
imp 19544 89
imp 19545 89
imp 19543 19546
imp 19547 89
imp 19548 89
imp 248 19549
imp 19550 89
imp 19551 89
imp 19488 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
spec 19471 51 1266
= 0 241
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
imp 239 19566
imp 19567 89
= 0 280
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 277 19573
imp 19574 89
+ 5723 3251
s 19576
+ 19577 1
= 19578 19507
imp 19579 89
all 19580
imp 19581 89
+ 19512 19576
= 51 19583
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
imp 19582 19588
imp 19589 89
+ 17 1478
s 19591
+ 19592 1
= 19593 316
imp 19594 89
all 19595
imp 19596 89
+ 321 19591
= 0 19598
imp 19599 89
all 19600
imp 19601 89
imp 19602 89
imp 19597 19603
imp 19604 89
imp 19605 89
imp 19590 19606
imp 19607 89
imp 19575 19608
imp 19503 19609
imp 254 19610
all 19611
all 19612
all 19613
imp 19568 89
imp 19488 19615
imp 19616 89
imp 19617 89
imp 19614 19618
imp 19619 89
imp 19620 89
imp 19568 19621
imp 19622 89
imp 19623 89
imp 19488 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
spec 19558 0 1266
= 233 19475
imp 19631 89
all 19632
imp 19633 89
+ 19480 0
= 0 19635
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
imp 19634 19640
imp 19641 89
= 7 19490
imp 19643 89
all 19644
imp 19645 89
+ 19495 5
= 0 19647
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
imp 19646 19652
imp 19653 89
+ 4097 3714
s 19655
+ 19656 1
= 19657 19507
imp 19658 89
all 19659
imp 19660 89
+ 19512 19655
= 51 19662
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 19661 19667
imp 19668 89
+ 17 1154
s 19670
+ 19671 1
= 19672 19507
imp 19673 89
all 19674
imp 19675 89
+ 19512 19670
= 0 19677
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
imp 19676 19682
imp 19683 89
imp 19684 89
imp 19669 19685
imp 19686 89
imp 19654 19687
imp 19503 19688
imp 254 19689
all 19690
all 19691
all 19692
imp 19642 89
imp 19488 19694
imp 19695 89
imp 19696 89
imp 19693 19697
imp 19698 89
imp 19699 89
imp 19642 19700
imp 19701 89
imp 19702 89
imp 19488 19703
imp 19704 89
spec 19627 51 1266
+ 216 0
= 19707 19475
spec 19477 0 1266
= 19707 1
= 1 19475
= 19475 1
= 19475 193
refl 19475
law 19714
subst 19713 2891 51 2908 19715
subst 19712 216 4822 4865 19716
subst 19711 19475 4822 19717 19715
+ 4822 0
add0 4822
law 19720
= 19707 17180
refl 19707
law 19723
subst 19722 216 4822 4865 19724
subst 19710 19719 4822 19721 19725
subst 19710 4822 19475 19718 19726
mp 19708 19709 19727
intro 19728
mp 19479 1266 19729
* 0 19475
+ 19731 51
= 51 19732
spec 19483 0 1266
= 1 19732
= 19732 1
= 19732 1188
= 19731 1
* 0 4822
spec 49 4822 1266
= 19731 48
refl 19731
law 19742
subst 19741 19475 4822 19717 19743
subst 19738 19739 0 19740 19744
refl 19732
law 19746
subst 19737 19731 0 19745 19747
subst 19736 2917 51 2918 19748
subst 19735 19732 51 19749 19747
mp 19733 19734 19750
intro 19751
mp 19485 19730 19752
intro 19753
mp 19488 1266 19754
= 4822 19475
spec 19632 51 1266
mp 19756 19757 19718
intro 19758
mp 19634 1266 19759
+ 19731 0
= 0 19761
spec 19637 0 1266
= 1 19761
= 19761 1
+ 0 0
add0 0
law 19767
= 19761 17180
refl 19761
law 19770
subst 19769 19731 0 19745 19771
subst 19765 19766 0 19768 19772
subst 19764 19761 0 19773 19771
mp 19762 19763 19774
intro 19775
mp 19639 19760 19776
intro 19777
mp 19642 1266 19778
= 250 112
imp 19780 89
all 19781
imp 19782 89
spec 181 17 1266
= 2 112
imp 19785 89
all 19786
imp 19787 89
= 703 0
imp 19789 89
all 19790
imp 19791 89
imp 97 10609
imp 19792 19793
imp 108 13930
imp 7954 19795
all 19796
spec 125 168 1266
spec 19797 0 19798
spec 19794 17 19799
mp 254 19800 1266
spec 97 17 1266
mp 19788 19801 19802
mp 19783 19784 19803
intro 19804
dne 19805
intro 19806
intro 19807
intro 19808
gen 19809
gen 19810
gen 19811
mp 19693 1266 19812
mp 19642 19755 19778
intro 19814
mp 19696 19813 19815
intro 19816
mp 19699 19779 19817
intro 19818
mp 19702 19755 19819
intro 19820
mp 19705 19706 19821
intro 19822
mp 19629 19630 19823
intro 19824
mp 19560 19561 19825
intro 19826
mp 19473 19474 19827
intro 19828
gen 19829
gen 19830
mp 364 19400 19831
intro 19832
spec 12785 1 12786
spec 1455 5 19834
spec 13140 1 13141
mp 108 19836 1266
mp 187 19837 1266
mp 186 19835 19838
mp 204 19839 1266
mp 12775 12776 19840
intro 19841
dne 19842
intro 19843
intro 19844
gen 19845
gen 19846
mp 215 19833 19847
intro 19848
mp 192 18629 1266
spec 1080 1 1266
= 7938 1
= 1 133
refl 135
law 19854
subst 19853 135 17 1266 19855
subst 11351 17 135 19856 11353
= 7938 128
+ 51 4326
+ 112 193
+ 127 6
= 1 19861
= 19861 1
+ 127 3561
= 19864 1
+ 51 4775
= 19866 233
spec 3456 1 3457
refl 4743
law 19869
subst 19867 113 4326 19868 19870
+ 127 233
+ 51 128
= 19872 19873
spec 15155 51 15156
spec 19874 1 19875
subst 19865 4743 19859 19871 19876
= 19861 128
refl 19860
law 19879
subst 19878 193 233 17194 19880
subst 19863 4742 19859 19877 19881
subst 19862 19860 19859 19882 19880
+ 3399 5
= 19884 1
+ 3399 1
= 19886 19873
spec 3565 112 3566
spec 19887 1 19888
subst 19885 4743 19859 19871 19889
= 7938 13
refl 250
law 19892
subst 19891 249 3394 8432 19893
subst 19852 4883 19859 19890 19894
subst 19852 19859 19860 19883 19895
subst 19858 193 5 17871 19896
subst 19852 135 17 19857 19897
mp 1111 19851 19898
intro 19899
mp 1082 1266 19900
intro 19901
gen 19902
mp 196 19850 19903
intro 19904
dne 19905
mp 1114 1266 19906
intro 19907
= 112 113
= 1 4334
refl 4332
law 19911
subst 19910 4332 17 4338 19912
subst 19909 0 1 18634 19913
subst 11291 25 5 1266 19914
mp 37 1266 19915
intro 19916
dne 19917
mp 1114 1266 19918
intro 19919
mp 192 19908 19920
intro 19921
dne 19922
mp 1114 1266 19923
intro 19924
gen 19925
mp 107 1266 19926
intro 19927
dne 19928
intro 19929
intro 19930
gen 19931
gen 19932
mp 211 19849 19933
intro 19934
imp 186 89
= 8 168
imp 19937 89
all 19938
imp 19939 89
imp 19936 19940
all 19941
imp 206 19942
all 19943
imp 97 89
imp 19945 18967
all 19946
ind 206
mp 97 1266 1461
intro 19949
dne 19950
intro 19951
gen 19952
mp 19947 19948 19953
= 25 249
imp 19955 89
all 19956
imp 19957 89
spec 175 1 1266
spec 174 17 19959
imp 19024 510
spec 19961 1 1266
imp 764 11300
spec 175 17 1266
spec 19963 1 19964
mp 121 19965 1266
subst 10609 193 5 17871 19966
mp 1114 1266 19967
intro 19968
mp 420 19962 19969
mp 412 19960 19970
subst 19020 193 5 17871 19971
mp 19958 1266 19972
intro 19973
gen 19974
mp 196 19850 19975
intro 19976
dne 19977
mp 19940 1266 19978
intro 19979
spec 97 6 1266
subst 18950 0 1 18634 19981
mp 19940 1266 19982
intro 19983
mp 192 19980 19984
intro 19985
dne 19986
intro 19987
gen 19988
intro 19989
gen 19990
mp 19944 19954 19991
mp 207 19935 19992
intro 19993
= 193 0
imp 19995 89
= 6 193
imp 19997 89
all 19998
imp 19999 89
imp 19996 20000
imp 198 20001
all 20002
= 0 0
imp 20004 89
= 0 193
imp 20006 89
all 20007
imp 20008 89
imp 20005 20009
ind 198
mp 20004 1266 1633
intro 20012
dne 20013
intro 20014
mp 20010 20011 20015
= 193 193
spec 19998 1 1266
refl 193
law 20019
mp 20017 20018 20020
intro 20021
intro 20022
intro 20023
gen 20024
mp 20003 20016 20025
mp 199 19994 20026
intro 20027
mp 186 19835 1266
spec 110 1 1266
spec 109 5 20030
subst 2856 5 1 1266 2858
mp 2883 20031 20032
mp 204 20029 20033
mp 12775 12776 20034
intro 20035
intro 20036
gen 20037
gen 20038
mp 190 20028 20039
intro 20040
nz 1
law 20042
+ 5 193
= 20044 17151
+ 1 6
= 20046 17180
= 6 0
imp 20047 20048
+ 1 168
= 20050 13
= 168 5
imp 20051 20052
all 20053
spec 46 193 1266
spec 20054 0 20055
spec 20049 5 20056
+ 17 6
= 20058 1
= 1 4332
refl 17151
law 20061
subst 20060 17151 5 17155 20062
subst 17131 5 17151 20063 1266
+ 17 3561
= 20065 1
+ 17 233
= 20067 17140
spec 7599 51 7600
spec 20068 1 20069
subst 20066 3563 17128 17138 20070
= 20058 25
refl 20044
law 20073
subst 20072 193 233 17194 20074
subst 20059 16111 17128 20071 20075
subst 20059 17128 7 17170 20076
subst 20059 7 17151 20064 20077
mp 20045 20057 20078
mp 19995 20043 20079
mp 89 1266 20080
intro 20081
gen 20082
mp 179 1266 20083
intro 20084
dne 20085
intro 20086
gen 20087
mp 182 20041 20088
intro 20089
spec 19297 1 1266
= 7862 193
= 1 135
refl 25
law 20094
subst 20093 25 5 1266 20095
subst 2856 5 25 20096 2858
+ 51 42
= 1 1105
= 1105 1
+ 42 51
+ 5 112
+ 20102 51
= 20103 1
+ 1 4304
spec 16112 17 16114
+ 1 1145
+ 5 1500
= 20108 8
refl 20107
law 20110
subst 20109 1145 4304 4329 20111
+ 20102 1
= 20113 7597
spec 22 17 14730
spec 20114 51 20115
subst 20104 20107 20105 20112 20116
subst 20104 20105 20098 20106 20117
s 42
= 1 20103
+ 42 0
s 20121
+ 20102 0
s 20123
= 20124 193
add0 42
law 20126
refl 20122
law 20128
subst 20125 20121 42 20127 20129
addS 42 0
law 20131
subst 20104 20122 20119 20130 20132
refl 20101
law 20134
subst 20120 20101 20119 20133 20135
= 1105 193
spec 4327 1 4328
refl 7985
law 20139
subst 20137 25 42 20138 20140
subst 20100 20119 20101 20136 20141
subst 20100 20101 20098 20118 20142
subst 20099 7985 20098 20143 20140
+ 3394 5
= 20145 1
+ 51 135
= 20147 233
refl 17140
law 20149
subst 20148 25 42 20138 20150
spec 4884 1 4885
subst 20146 17140 20098 20151 20152
= 7862 13
refl 169
law 20155
subst 20154 168 4304 4348 20156
subst 7990 17139 20098 20153 20157
subst 7990 20098 7985 20144 20158
subst 20092 25 5 20097 20159
mp 170 20091 20160
intro 20161
mp 19299 1266 20162
intro 20163
gen 20164
mp 107 1266 20165
intro 20166
dne 20167
intro 20168
gen 20169
gen 20170
mp 176 20090 20171
intro 20172
spec 130 1 1266
+ 113 5
= 20175 18
= 4776 113
= 4775 112
imp 20177 20178
= 12224 8
= 12223 5
imp 20180 20181
all 20182
spec 40 113 1266
spec 20183 17 20184
spec 20179 5 20185
+ 4775 17
= 20187 1
+ 1 20102
+ 133 5
= 1 20190
= 20190 1
+ 17 127
+ 20193 5
= 20194 1
+ 5 4326
spec 32 112 15015
+ 17 4775
= 20198 25
refl 7597
law 20200
subst 20199 113 4326 19868 20201
+ 20193 1
+ 17 128
= 20203 20204
spec 7625 112 7626
spec 20205 1 20206
subst 20195 7597 20196 20202 20207
subst 20195 20196 20189 20197 20208
= 20190 13
spec 3456 5 3457
refl 159
law 20212
subst 20210 135 20102 20211 20213
subst 20192 20113 20189 20209 20214
subst 20191 159 20189 20215 20213
+ 4326 5
+ 5 127
+ 20218 17
= 20219 1
+ 1 135
+ 5 133
= 20222 8
refl 20221
law 20224
subst 20223 135 20102 20211 20225
+ 20218 1
= 20227 4746
spec 22 112 14730
spec 20228 5 20229
subst 20220 20221 20189 20226 20230
= 20187 42
refl 20175
law 20233
subst 20232 113 4326 19868 20234
subst 20188 20217 20189 20231 20235
subst 20188 20189 159 20216 20236
subst 20188 159 18 1266 20237
mp 20176 20186 20238
mp 114 20174 20239
intro 20240
mp 132 1266 20241
intro 20242
gen 20243
mp 162 1266 20244
intro 20245
dne 20246
intro 20247
gen 20248
gen 20249
gen 20250
mp 167 20173 20251
intro 20252
= 3151 146
imp 20254 89
all 20255
imp 20256 89
= 8348 3135
imp 20258 89
all 20259
imp 20260 89
+ 3213 1155
+ 3135 20262
= 20263 146
spec 20259 20262 1266
+ 3216 64
+ 3185 20266
= 20267 3771
= 1 14594
refl 618
law 20270
subst 20269 618 127 1266 20271
subst 13561 127 618 20272 13563
* 14594 5
+ 3216 20274
+ 3185 20275
* 14594 1
= 20276 20277
= 1 4775
refl 113
law 20280
subst 20279 113 17 1266 20281
subst 11351 17 113 20282 11353
= 20276 1
+ 3213 3408
+ 1158 20285
+ 64 20286
* 618 113
* 14594 4775
= 1 20289
= 20289 1
* 4256 4326
+ 17 255
* 20293 20218
= 20294 1
+ 64 3213
+ 1158 3408
+ 20296 20297
+ 6006 3216
+ 1478 4523
+ 20299 20300
= 20301 1
+ 3213 20297
+ 64 20303
+ 3216 20300
+ 6006 20305
= 20306 15384
+ 3216 5457
+ 1478 8255
= 20308 20309
spec 17580 1158 17581
spec 20310 3408 20311
refl 20304
law 20313
subst 20307 20303 20286 20312 20314
+ 20299 1
+ 6006 8255
= 20316 20317
spec 15492 3213 15493
spec 20318 20297 20319
subst 20302 20304 20287 20315 20320
* 5 4326
* 278 4326
+ 20322 20323
* 17 20218
* 255 20218
+ 20325 20326
= 20327 1
+ 20296 20323
+ 20299 20326
= 20330 20316
= 20326 1
+ 1479 3135
+ 2209 3185
= 20334 1
+ 1158 3135
+ 1478 3185
= 20337 5457
refl 20336
law 20339
subst 20338 3135 3408 4534 20340
= 20334 7490
refl 20333
law 20343
subst 20342 1479 1158 5066 20344
subst 20335 20336 20297 20341 20345
spec 5526 112 5532
subst 20332 20333 20297 20346 20347
refl 20329
law 20349
subst 20331 20323 20297 20348 20350
+ 1 20326
= 20327 20352
= 20325 1
+ 59 3213
+ 69 3216
= 20356 8256
refl 20355
law 20358
subst 20357 59 64 6017 20359
spec 6037 1 6038
spec 72 112 20361
subst 20354 20355 20296 20360 20362
refl 20324
law 20364
subst 20353 20322 20296 20363 20365
subst 20328 20329 20298 20351 20366
* 20293 1
+ 70 1517
= 20368 20369
* 135 1
+ 386 59
= 20371 20372
all 20373
spec 80 5 1266
spec 20374 278 20375
spec 20370 4326 20376
subst 20295 20324 20298 20367 20377
subst 20295 20298 20287 20321 20378
* 4256 113
* 20293 4775
= 20381 20368
refl 20380
law 20383
subst 20382 113 4326 19868 20384
* 1 4775
= 20289 20386
spec 5341 5 5342
refl 20288
law 20389
subst 20387 618 4256 20388 20390
subst 20291 20380 20292 20385 20391
subst 20291 20292 20287 20379 20392
subst 20290 20288 20287 20393 20390
+ 1158 3213
+ 64 20395
+ 3408 20396
+ 1478 3216
+ 6006 20398
+ 4523 20399
= 20400 1
+ 3408 20395
+ 64 20402
+ 4523 20398
+ 6006 20404
= 20405 15384
= 20404 1
+ 3408 3213
+ 1158 20408
+ 4523 3216
+ 1478 20410
= 20411 5457
spec 5615 3213 5616
refl 20409
law 20414
subst 20412 20408 20285 20413 20415
+ 4523 5457
+ 1478 5613
= 20417 20418
spec 7614 1158 7615
spec 20419 3213 20420
subst 20407 20409 20286 20416 20421
refl 20403
law 20423
subst 20406 20402 20286 20422 20424
+ 4523 15384
+ 6006 5613
= 20426 20427
spec 7614 64 7615
spec 20428 20395 20429
subst 20401 20403 20287 20425 20430
* 618 1
+ 3213 20432
+ 3408 20433
+ 4523 20275
= 20435 5613
= 20275 1
+ 64 1158
+ 3213 20438
+ 6006 1478
+ 3216 20440
= 20441 1
+ 3213 1158
+ 64 20443
+ 3216 1478
+ 6006 20445
= 20446 15384
spec 8257 1158 8258
refl 20444
law 20449
subst 20447 20443 20395 20448 20450
+ 3216 15384
= 20452 20317
spec 17580 64 17581
spec 20453 1158 20454
subst 20442 20444 20396 20451 20455
= 20275 8255
= 20274 1
* 4256 1
* 20293 5
= 20460 1
+ 59 1479
+ 69 2209
= 20463 1
+ 64 1479
+ 6006 2209
= 20466 15384
refl 20465
law 20468
subst 20467 1479 1158 5066 20469
= 20463 15227
refl 20462
law 20472
subst 20471 59 64 6017 20473
subst 20464 20465 20438 20470 20474
spec 20370 1 20376
subst 20461 20462 20438 20475 20476
= 20274 64
refl 20432
law 20479
subst 20478 618 4256 20388 20480
subst 20458 20459 20438 20477 20481
refl 20433
law 20483
subst 20457 20432 20438 20482 20484
subst 20437 20439 20396 20456 20485
refl 20434
law 20487
subst 20436 20433 20396 20486 20488
+ 1 20275
= 20276 20490
+ 3135 20433
refl 20492
law 20493
subst 20491 3135 3408 4534 20494
subst 20284 20434 20397 20489 20495
subst 20284 20397 20287 20431 20496
subst 20284 20287 20288 20394 20497
subst 20278 113 17 20283 20498
subst 20268 618 127 20273 20499
mp 20264 20265 20500
intro 20501
mp 20261 1266 20502
intro 20503
gen 20504
mp 116 1266 20505
intro 20506
dne 20507
mp 20257 1266 20508
intro 20509
gen 20510
mp 131 1266 20511
intro 20512
dne 20513
intro 20514
intro 20515
gen 20516
gen 20517
gen 20518
gen 20519
mp 158 20253 20520
intro 20521
+ 7829 1
= 20523 133
imp 20524 89
all 20525
imp 20526 89
+ 7848 1
= 20528 7829
imp 20529 89
all 20530
imp 20531 89
+ 7829 8
= 20533 133
spec 20530 8 1266
+ 7848 18
= 20536 4326
+ 14594 1
= 20536 20538
= 20536 1
+ 112 278
+ 5 20541
+ 1 20542
+ 618 113
+ 14594 4775
= 1 20545
= 20545 1
+ 4256 4326
+ 20293 20218
= 20549 1
+ 1 20541
+ 5 20551
spec 32 20541 15015
+ 278 4326
+ 5 20554
+ 255 20218
+ 17 20556
= 20557 25
= 20556 1
+ 1 7829
+ 5 7848
= 20561 8
spec 5341 112 5342
refl 20560
law 20564
subst 20562 7829 20541 20563 20565
+ 262 8
+ 5 4715
= 20567 20568
all 20569
spec 34 278 1266
spec 20570 1 20571
spec 5208 112 20572
subst 20559 20560 20551 20566 20573
refl 20555
law 20575
subst 20558 20554 20551 20574 20576
+ 20293 1
+ 17 4708
= 20578 20579
spec 7625 278 7626
spec 20580 4326 20581
subst 20550 20555 20552 20577 20582
subst 20550 20552 20543 20553 20583
+ 4256 113
+ 20293 4775
= 20586 20578
refl 20585
law 20588
subst 20587 113 4326 19868 20589
+ 1 4775
= 20545 20591
refl 20544
law 20593
subst 20592 618 4256 20388 20594
subst 20547 20585 20548 20590 20595
subst 20547 20548 20543 20584 20596
subst 20546 20544 20543 20597 20594
+ 20541 13
+ 127 255
+ 20600 14738
= 20601 1
+ 1 4256
+ 112 20603
+ 5 20293
+ 127 20605
= 20606 1
+ 112 4256
+ 1 20608
+ 127 20293
+ 5 20610
= 20611 8
+ 127 25
= 20613 20204
spec 15155 5 15156
spec 20614 278 20615
refl 20609
law 20617
subst 20612 20608 20542 20616 20618
spec 4747 4256 15163
subst 20607 20609 20543 20619 20620
+ 278 13
+ 112 20622
+ 255 14738
+ 127 20624
= 20625 128
= 20624 1
+ 1 618
+ 5 14594
= 20629 8
refl 20628
law 20631
subst 20630 618 4256 20388 20632
spec 5208 5 20572
subst 20627 20628 20603 20633 20634
refl 20623
law 20636
subst 20626 20622 20603 20635 20637
+ 20600 1
+ 127 4708
= 20639 20640
+ 618 1
= 20642 15152
all 20643
spec 23 112 1266
spec 20644 278 20645
spec 20641 13 20646
subst 20602 20623 20604 20638 20647
subst 20602 20604 20543 20621 20648
+ 20541 8
+ 20600 18
= 20651 20639
refl 20650
law 20653
subst 20652 8 13 14961 20654
+ 1 18
= 20536 20656
refl 20533
law 20658
subst 20657 7829 20541 20563 20659
subst 20540 20650 20599 20655 20660
subst 20540 20599 20543 20649 20661
subst 20540 20543 20544 20598 20662
subst 20539 113 17 20283 20663
subst 20537 618 127 20273 20664
mp 20534 20535 20665
intro 20666
mp 20532 1266 20667
intro 20668
gen 20669
mp 116 1266 20670
intro 20671
dne 20672
mp 20527 1266 20673
intro 20674
gen 20675
mp 131 1266 20676
intro 20677
dne 20678
intro 20679
intro 20680
gen 20681
gen 20682
gen 20683
gen 20684
mp 145 20522 20685
intro 20686
= 4745 17
spec 19212 8 1266
+ 278 18
= 20690 1
= 20690 13
= 1 12223
subst 20693 4775 112 1266 12370
refl 112
law 20695
subst 16412 112 4775 20694 20696
+ 1 20218
+ 12223 5
= 1 20699
= 20699 1
+ 12546 5
= 20702 1
+ 5 3455
spec 32 127 15015
+ 17 618
= 20706 25
refl 4746
law 20708
subst 20707 128 3455 4287 20709
+ 12546 1
+ 17 3849
= 20711 20712
spec 7625 127 7626
spec 20713 1 20714
subst 20703 4746 20704 20710 20715
subst 20703 20704 20698 20705 20716
= 20699 13
spec 3996 5 3997
refl 4776
law 20720
subst 20718 4775 20218 20719 20721
subst 20701 20227 20698 20717 20722
subst 20700 4776 20698 20723 20721
+ 127 13
+ 278 14738
= 20726 1
+ 5 12223
= 20728 8
refl 20591
law 20730
subst 20729 4775 20218 20719 20731
spec 5209 1 5210
spec 15154 5 20733
subst 20727 20591 20698 20732 20734
= 20690 3849
refl 4745
law 20737
subst 20736 8 13 14961 20738
subst 20691 20725 20698 20735 20739
subst 20691 20698 4776 20724 20740
subst 20692 4775 112 20697 20741
subst 20691 113 17 20283 20742
mp 20688 20689 20743
intro 20744
mp 19214 1266 20745
intro 20746
gen 20747
mp 116 1266 20748
intro 20749
dne 20750
mp 14293 1266 20751
intro 20752
gen 20753
mp 116 1266 20754
intro 20755
dne 20756
intro 20757
intro 20758
gen 20759
gen 20760
gen 20761
mp 126 20687 20762
intro 20763
= 17151 1
spec 106 0 1266
= 4332 1
subst 20767 5 1 1266 17155
mp 20765 20766 20768
intro 20769
intro 20770
gen 20771
gen 20772
mp 111 20764 20773
intro 20774
= 1188 193
spec 100 51 1266
= 1 6
subst 20778 193 233 17194 20020
subst 17179 233 193 20779 17177
mp 20776 20777 20780
intro 20781
gen 20782
mp 103 20775 20783
intro 20784
spec 95 1 1266
spec 3 1 1266
mp 3 20786 20787
intro 20788
gen 20789
mp 98 20785 20790
intro 20791
= 17180 1
spec 90 0 1266
mp 20793 20794 17184
intro 20795
gen 20796
mp 93 20792 20797
intro 20798
* 69 193
* 5 193
* 17 20801
= 20800 20802
imp 84 20803
all 20804
* 59 0
* 1 0
* 5 20807
= 20806 20808
ind 84
* 69 0
= 20811 1
* 5 0
* 17 0
= 20814 70
= 1 20813
mul0 1
law 20817
refl 20807
law 20819
subst 20816 20807 0 20818 20820
refl 20813
law 20822
subst 20815 0 20807 20821 20823
= 1 20814
mul0 5
law 20826
subst 20825 20813 0 20827 20823
subst 1624 20813 20808 20824 20828
mul0 59
law 20830
subst 20812 0 20808 20829 20831
mp 20809 20810 20832
* 495 6
= 20834 1
+ 82 69
* 495 5
+ 20837 495
= 20838 1
+ 83 69
+ 17795 495
= 20841 1
+ 59 5
* 17 20843
+ 69 17
* 112 20845
= 20846 386
* 17 6
= 1 20848
mulS 5 1
law 20850
refl 20801
law 20852
subst 20849 20801 20843 20851 20853
refl 20844
law 20855
subst 20847 20843 20801 20854 20856
= 1 20846
+ 69 1
* 112 20859
+ 17795 386
= 20860 20861
spec 4912 59 4913
spec 20862 5 20863
subst 20858 20844 20840 20864 20856
subst 20842 20844 20802 20857 20865
= 20838 16937
refl 20836
law 20868
subst 20867 82 83 1266 20869
subst 20839 20840 20802 20866 20870
mulS 69 1
law 20872
subst 20835 20836 20802 20871 20873
intro 20874
gen 20875
mp 20805 20833 20876
gen 20877
gen 20878
mp 87 20799 20879
intro 20880
+ 112 17
* 20882 5
= 20883 1
* 1 18
* 5 20882
= 20886 1
+ 3295 64
+ 3213 6006
= 20889 1
+ 70 64
+ 148 6006
+ 148 1
= 20892 20893
spec 66 1 1266
spec 65 5 20895
refl 20891
law 20897
subst 20894 64 59 20896 20898
+ 1 6006
= 20889 20900
spec 65 17 20895
refl 20888
law 20903
subst 20901 3295 70 20902 20904
subst 20890 20891 77 20899 20905
* 5 113
+ 3213 59
= 20907 20908
spec 73 17 14827
spec 20909 5 20910
subst 20887 20888 77 20906 20911
* 20882 1
* 1 20882
= 20913 20914
spec 66 18 1266
spec 20915 1 20916
subst 20884 20885 77 20912 20917
gen 20918
gen 20919
gen 20920
mp 81 20881 20921
intro 20922
* 17 20044
* 17 193
+ 69 20925
= 20924 20926
imp 72 20927
all 20928
* 5 17180
+ 59 20813
= 20930 20931
ind 72
* 17 17151
= 20934 1
= 69 1
+ 59 0
+ 69 0
= 20938 20859
refl 20937
law 20940
subst 20939 0 20813 20828 20941
= 1 20938
add0 59
law 20944
subst 20943 20937 59 20945 20941
subst 20936 20937 20931 20942 20946
= 20934 70
refl 20930
law 20949
subst 20948 17180 1 17184 20950
subst 20935 59 20931 20947 20951
mp 20932 20933 20952
* 112 20058
= 20954 1
* 17 9
* 112 4264
= 20957 1
+ 68 17
* 112 18
+ 20960 112
= 20961 1
+ 71 17
+ 495 148
+ 20964 112
= 20965 1
+ 70 17
+ 69 20967
+ 148 112
+ 495 20969
= 20970 7796
* 112 6
= 1 20972
mulS 17 1
law 20974
refl 20925
law 20976
subst 20973 20925 20967 20975 20977
refl 20968
law 20979
subst 20971 20967 20925 20978 20980
+ 20964 1
+ 495 20893
= 20982 20983
+ 4478 5
+ 20985 1
+ 4478 8
= 20986 20987
all 20988
spec 23 69 1266
spec 20989 70 20990
spec 20984 17 20991
subst 20966 20968 20926 20981 20992
= 20961 4326
refl 20959
law 20995
subst 20994 68 71 1266 20996
subst 20962 20963 20926 20993 20997
mulS 17 8
law 20999
subst 20958 20959 20926 20998 21000
= 20954 386
addS 5 1
law 21003
refl 20924
law 21005
subst 21002 20044 9 21004 21006
subst 20955 20956 20926 21001 21007
intro 21008
gen 21009
mp 20929 20953 21010
gen 21011
gen 21012
mp 75 20923 21013
intro 21014
= 20801 18654
imp 65 21016
all 21017
= 20807 48
ind 65
= 20813 1
* 0 5
= 1 21022
spec 49 1 1266
refl 48
law 21025
subst 21023 48 0 21024 21026
subst 21021 0 48 21027 20818
mp 21019 21020 21028
= 20848 1
= 20845 1
+ 64 5
* 6 17
= 1 21033
spec 62 1 1266
spec 61 5 21035
refl 18654
law 21037
subst 21034 18654 21032 21036 21038
= 20845 42
refl 20843
law 21041
subst 21040 59 64 1266 21042
subst 21031 21032 18654 21039 21043
subst 21030 20843 18654 21044 20851
intro 21045
gen 21046
mp 21018 21029 21047
gen 21048
mp 67 21015 21049
intro 21050
* 6 193
+ 20801 193
= 21052 21053
imp 61 21054
all 21055
+ 20807 0
= 18774 21057
ind 61
= 18778 1
+ 20813 0
= 1 21061
add0 20807
law 21063
refl 21057
law 21065
subst 21062 21057 20807 21064 21066
subst 1624 20807 21057 21067 20821
subst 21060 0 21057 21068 18782
mp 21058 21059 21069
* 168 6
= 21071 1
+ 17401 168
= 21073 1
+ 60 6
+ 69 5
+ 21076 168
= 21077 1
+ 60 5
s 21079
+ 21076 17
s 21081
= 21082 1
+ 20843 1
s 21084
+ 20845 5
s 21086
= 21087 1
+ 20843 193
+ 20845 6
= 21090 20046
refl 21089
law 21092
subst 21091 20843 20801 20854 21093
= 1 21090
addS 20843 1
law 21096
subst 21095 21089 21085 21097 21093
subst 21088 21089 21053 21094 21098
= 21082 193
+ 21076 1
+ 20859 5
= 21101 21102
+ 589 1
+ 7796 5
= 21104 21105
all 21106
spec 29 59 1266
spec 21107 1 21108
spec 21103 5 21109
refl 21080
law 21111
subst 21100 21079 21084 21110 21112
subst 21083 21085 21053 21099 21113
addS 60 5
law 21115
subst 21078 21080 21053 21114 21116
= 21073 20050
subst 21118 58 60 1266 18904
subst 21074 21075 21053 21117 21119
mulS 6 1
law 21121
subst 21072 18902 21053 21120 21122
intro 21123
gen 21124
mp 21056 21070 21125
gen 21126
mp 63 21051 21127
intro 21128
* 51 193
= 21130 193
imp 56 21131
all 21132
* 51 0
= 21134 0
ind 56
mul0 51
law 21137
mp 21135 21136 21138
* 51 6
= 21140 1
+ 55 51
+ 234 51
= 21143 1
+ 55 0
s 21145
+ 234 0
s 21147
= 21148 1
s 55
= 235 193
refl 21150
law 21152
subst 21151 55 1 1266 21153
= 21148 193
add0 55
law 21156
refl 21146
law 21158
subst 21155 21145 55 21157 21159
subst 21149 21150 193 21154 21160
addS 55 0
law 21162
subst 21144 21146 193 21161 21163
mulS 51 1
law 21165
subst 21141 21142 193 21164 21166
intro 21167
gen 21168
mp 21133 21139 21169
mp 57 21129 21170
intro 21171
= 14780 1
+ 20807 1
+ 20813 5
= 21175 1
= 21175 13
refl 21174
law 21178
subst 21177 20807 0 20818 21179
subst 21176 2 1 20787 21180
mulS 1 0
law 21182
subst 21173 21174 1 21181 21183
gen 21184
mp 54 21172 21185
intro 21186
* 0 193
= 21188 0
imp 49 21189
all 21190
= 2913 0
ind 49
mp 21192 21193 2927
* 0 6
= 21195 1
+ 48 0
+ 21022 0
= 21198 1
add0 48
law 21200
subst 21199 48 0 1266 21201
mulS 0 1
law 21203
subst 21196 21197 0 21202 21204
intro 21205
gen 21206
mp 21191 21194 21207
mp 50 21187 21208
intro 21209
= 113 25
imp 21211 13592
= 128 8
= 127 5
imp 21213 21214
all 21215
spec 40 17 1266
spec 21216 5 21217
spec 21212 1 21218
= 135 1
= 20102 1
spec 14 5 17176
subst 21221 13 8 21222 1266
subst 21220 42 8 21223 20138
mp 36 21219 21224
intro 21225
gen 21226
gen 21227
gen 21228
mp 47 21210 21229
intro 21230
+ 17 193
= 21232 20044
imp 21233 37
imp 38 21234
all 21235
= 17151 17180
imp 21237 104
ind 38
subst 20767 17180 1 17184 1266
subst 13137 17151 1 21240 20063
intro 21241
mp 21238 21239 21242
= 7985 9
inj 25 8
law 21245
+ 112 6
= 21247 1
subst 21248 20044 9 21004 1266
= 1 21247
addS 17 1
law 21251
refl 21232
law 21253
subst 21250 21232 7985 21252 21254
subst 20100 21232 9 21249 21255
mp 21244 21246 21256
mp 36 1266 21257
intro 21258
intro 21259
gen 21260
mp 21236 21243 21261
gen 21262
gen 21263
mp 41 21231 21264
intro 21265
+ 112 18
= 21267 1
+ 20882 5
= 21269 1
+ 14738 1
+ 17 112
+ 21272 1
= 21273 15411
spec 7625 17 7626
spec 21274 1 21275
= 21269 13
spec 4327 5 4328
refl 19
law 21279
subst 21277 18 14738 21278 21280
subst 21270 21271 31 21276 21281
= 1 21269
+ 20882 1
= 21284 15410
spec 4778 5 4779
spec 21285 1 21286
subst 21283 19 20 21287 21280
subst 21268 19 31 21282 21288
gen 21289
gen 21290
gen 21291
mp 35 21266 21292
intro 21293
+ 17 13
+ 135 17
= 1 21296
spec 4778 1 4779
spec 7624 5 21298
refl 26
law 21300
subst 21297 26 21295 21299 21301
= 21267 113
refl 20
law 21304
subst 21303 8 13 14961 21305
subst 21268 21295 26 21302 21306
subst 21270 20 26 21307 21287
gen 21308
gen 21309
gen 21310
mp 30 21294 21311
intro 21312
+ 18 193
+ 17 20044
= 21314 21315
imp 21 21316
all 21317
+ 8 0
+ 5 17180
= 21319 21320
ind 21
+ 18 0
= 21323 1
= 18 25
= 1 17151
refl 17180
law 21327
subst 21326 17180 1 17184 21328
refl 8
law 21330
subst 21325 1 17180 21329 21331
add0 8
law 21333
subst 21324 8 21320 21332 21334
mp 21321 21322 21335
+ 20882 6
= 21337 1
s 19
s 21269
= 21340 1
s 20
s 21267
= 21343 1
+ 17 9
+ 112 4264
= 21346 113
= 1 20058
subst 21348 20044 9 21004 20074
refl 21345
law 21350
subst 21347 9 20044 21349 21351
= 1 21346
addS 17 8
law 21354
subst 21353 21345 21342 21355 21351
subst 21344 21345 21315 21352 21356
= 21340 193
refl 21339
law 21359
subst 21358 19 20 1266 21360
subst 21341 21342 21315 21357 21361
addS 18 1
law 21363
subst 21338 21339 21315 21362 21364
intro 21365
gen 21366
mp 21318 21336 21367
gen 21368
gen 21369
mp 24 21313 21370
intro 21371
= 20044 17123
imp 14 21373
all 21374
= 17180 2
ind 14
+ 0 5
= 1 21378
refl 2
law 21380
subst 21379 2 1 20787 21381
subst 20765 1 2 21382 17184
mp 21376 21377 21383
= 4264 1
s 13
= 1 17126
spec 11 1 1266
spec 10 5 21388
subst 21387 17123 21386 21389 17196
= 4264 193
refl 9
law 21392
subst 21391 8 13 1266 21393
subst 21385 21386 17123 21390 21394
subst 20059 9 17123 21395 21004
intro 21396
gen 21397
mp 21375 21384 21398
gen 21399
mp 16 21372 21400
intro 21401
+ 6 193
s 20044
= 21403 21404
imp 10 21405
all 21406
+ 193 0
= 21408 17181
ind 10
+ 6 0
= 21411 1
subst 19997 1 17180 21329 20020
add0 193
law 21414
subst 21412 193 17181 21413 21415
mp 21409 21410 21416
+ 168 6
= 21418 1
s 7
s 17129
= 21421 1
s 9
s 4264
= 21424 193
refl 21423
law 21426
subst 21425 9 20044 21349 21427
= 21421 193
refl 21420
law 21430
subst 21429 7 9 1266 21431
subst 21422 21423 21404 21428 21432
addS 6 1
law 21434
subst 21419 21420 21404 21433 21435
intro 21436
gen 21437
mp 21407 21417 21438
gen 21439
mp 12 21402 21440
intro 21441
+ 0 193
= 21443 193
imp 3 21444
all 21445
= 19766 0
ind 3
mp 21447 21448 19768
+ 0 6
= 21450 1
s 2
s 21378
= 21453 193
refl 21452
law 21455
subst 21454 2 1 1266 21456
addS 0 1
law 21458
subst 21451 21452 193 21457 21459
intro 21460
gen 21461
mp 21446 21449 21462
mp 4 21442 21463"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (((n3 * n3) = ((n1 * (n2 * n2)) + (Nat.succ 0))) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (((n3 * n3) = ((n1 * (n2 * n2)) + (Nat.succ 0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n4) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n2))))))))))))))))))))) :=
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
