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
v n17
+ 0 1
* 2 2
+ 3 0
v n16
v n15
v n14
+ 6 7
* 8 8
+ 9 6
+ 5 10
* 11 11
+ 12 5
+ 4 13
* 14 14
+ 15 4
v n13
v n12
+ 17 18
* 19 19
+ 20 17
v n11
v n10
v n9
+ 23 24
* 25 25
+ 26 23
+ 22 27
* 28 28
+ 29 22
+ 21 30
* 31 31
+ 32 21
+ 16 33
* 34 34
+ 35 16
v n8
+ 0 37
* 38 38
+ 39 0
v n7
v n6
v n5
+ 42 43
* 44 44
+ 45 42
+ 41 46
* 47 47
+ 48 41
+ 40 49
* 50 50
+ 51 40
v n4
v n3
+ 53 54
* 55 55
+ 56 53
v n2
v n1
v n0
+ 59 60
* 61 61
+ 62 59
+ 58 63
* 64 64
+ 65 58
+ 57 66
* 67 67
+ 68 57
+ 52 69
* 70 70
+ 71 52
= 36 72
bot
imp 73 74
all 75
imp 76 74
imp 77 74
all 78
imp 79 74
imp 80 74
all 81
imp 82 74
imp 83 74
all 84
imp 85 74
imp 86 74
all 87
imp 88 74
imp 89 74
all 90
imp 91 74
imp 92 74
all 93
imp 94 74
imp 95 74
all 96
imp 97 74
imp 98 74
all 99
imp 100 74
all 101
all 102
all 103
all 104
all 105
all 106
all 107
all 108
all 109
s 0
+ 111 60
= 112 18
imp 113 74
all 114
imp 115 74
s 59
+ 117 60
= 118 18
imp 119 74
all 120
imp 121 74
* 22 59
+ 123 60
= 124 42
imp 125 74
imp 122 126
imp 127 74
v n23
v n22
+ 129 130
* 131 131
+ 132 129
v n21
v n20
v n19
+ 135 136
* 137 137
+ 138 135
+ 134 139
* 140 140
+ 141 134
+ 133 142
* 143 143
+ 144 133
v n18
+ 146 1
* 147 147
+ 148 146
+ 149 13
* 150 150
+ 151 149
+ 145 152
* 153 153
+ 154 145
+ 22 23
* 156 156
+ 157 22
+ 37 41
* 159 159
+ 160 37
+ 24 161
* 162 162
+ 163 24
+ 158 164
* 165 165
+ 166 158
+ 54 58
* 168 168
+ 169 54
+ 53 170
* 171 171
+ 172 53
+ 46 173
* 174 174
+ 175 46
+ 167 176
* 177 177
+ 178 167
= 155 179
* 17 134
+ 1 181
+ 18 182
* 183 183
+ 184 18
* 17 130
+ 5 186
* 17 136
+ 6 188
* 17 135
+ 7 190
+ 189 191
* 192 192
+ 193 189
+ 187 194
* 195 195
+ 196 187
+ 185 197
* 198 198
+ 199 185
+ 200 145
* 201 201
+ 202 200
* 59 24
+ 43 204
+ 60 205
* 206 206
+ 207 60
* 59 23
+ 53 209
* 59 41
+ 54 211
* 59 37
+ 58 213
+ 212 214
* 215 215
+ 216 212
+ 210 217
* 218 218
+ 219 210
+ 208 220
* 221 221
+ 222 208
+ 223 167
* 224 224
+ 225 223
= 203 226
imp 128 74
imp 116 228
imp 229 74
imp 230 74
imp 227 231
imp 232 74
imp 233 74
imp 180 234
imp 235 74
imp 236 74
all 237
imp 238 74
imp 239 74
all 240
imp 241 74
imp 242 74
all 243
imp 244 74
imp 245 74
all 246
imp 247 74
imp 248 74
all 249
imp 250 74
imp 251 74
all 252
imp 253 74
imp 254 74
all 255
imp 256 74
imp 257 74
all 258
imp 259 74
imp 260 74
all 261
imp 262 74
imp 263 74
all 264
imp 265 74
imp 266 74
all 267
imp 268 74
imp 269 74
all 270
imp 271 74
imp 128 272
imp 116 273
all 274
all 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
all 285
= 24 72
imp 287 74
all 288
imp 289 74
imp 290 74
all 291
imp 292 74
imp 293 74
all 294
imp 295 74
imp 296 74
all 297
imp 298 74
imp 299 74
all 300
imp 301 74
imp 302 74
all 303
imp 304 74
imp 305 74
all 306
imp 307 74
imp 308 74
all 309
imp 310 74
imp 311 74
all 312
imp 313 74
= 18 72
imp 315 74
all 316
imp 317 74
imp 318 74
all 319
imp 320 74
imp 321 74
all 322
imp 323 74
imp 324 74
all 325
imp 326 74
imp 327 74
all 328
imp 329 74
imp 330 74
all 331
imp 332 74
imp 333 74
all 334
imp 335 74
imp 336 74
all 337
imp 338 74
imp 339 74
all 340
imp 341 74
s 53
+ 343 60
* 111 59
s 345
= 344 346
imp 347 74
all 348
imp 349 74
* 60 346
+ 351 53
= 58 352
imp 353 74
all 354
imp 355 74
imp 356 74
imp 350 357
imp 358 74
s 54
* 360 59
s 361
= 344 362
imp 363 74
all 364
imp 365 74
* 60 362
+ 367 53
= 58 368
imp 369 74
all 370
imp 371 74
imp 372 74
imp 366 373
imp 374 74
+ 360 60
= 376 42
imp 377 74
all 378
imp 379 74
s 58
+ 381 60
s 360
* 383 53
s 384
= 382 385
imp 386 74
all 387
imp 388 74
* 60 385
+ 390 58
= 43 391
imp 392 74
all 393
imp 394 74
imp 395 74
imp 389 396
imp 397 74
* 360 53
s 399
= 118 400
imp 401 74
all 402
imp 403 74
* 60 400
+ 405 59
= 43 406
imp 407 74
all 408
imp 409 74
imp 410 74
imp 404 411
imp 412 74
= 17 179
= 18 226
imp 415 231
imp 416 74
imp 417 74
imp 414 418
imp 419 74
imp 420 74
all 421
imp 422 74
imp 423 74
all 424
imp 425 74
imp 426 74
all 427
imp 428 74
imp 429 74
all 430
imp 431 74
imp 432 74
all 433
imp 434 74
imp 435 74
all 436
imp 437 74
imp 438 74
all 439
imp 440 74
imp 441 74
all 442
imp 443 74
imp 444 74
all 445
imp 446 74
imp 447 74
all 448
imp 449 74
imp 450 74
all 451
imp 452 74
imp 453 74
all 454
imp 455 74
imp 413 456
imp 398 457
imp 380 458
all 459
all 460
all 461
imp 462 74
imp 375 463
imp 464 74
imp 465 74
imp 359 466
imp 467 74
imp 468 74
imp 342 469
imp 470 74
imp 471 74
all 472
imp 473 74
imp 474 74
all 475
imp 476 74
imp 477 74
all 478
imp 479 74
imp 314 480
all 481
= 7 179
= 17 226
imp 484 231
imp 485 74
imp 486 74
imp 483 487
imp 488 74
imp 489 74
all 490
imp 491 74
imp 492 74
all 493
imp 494 74
imp 495 74
all 496
imp 497 74
imp 498 74
all 499
imp 500 74
imp 501 74
all 502
imp 503 74
imp 504 74
all 505
imp 506 74
imp 507 74
all 508
imp 509 74
imp 510 74
all 511
imp 512 74
imp 513 74
all 514
imp 515 74
imp 516 74
all 517
imp 518 74
imp 519 74
all 520
imp 521 74
imp 522 74
all 523
imp 524 74
s 43
+ 526 60
= 527 362
imp 528 74
all 529
imp 530 74
+ 367 43
= 58 532
imp 533 74
all 534
imp 535 74
imp 536 74
imp 531 537
imp 538 74
imp 539 463
imp 540 74
imp 541 74
imp 359 542
imp 543 74
imp 544 74
imp 342 545
imp 546 74
imp 547 74
all 548
imp 549 74
imp 550 74
all 551
imp 552 74
imp 553 74
all 554
imp 555 74
s 42
+ 557 60
= 558 362
imp 559 74
all 560
imp 561 74
+ 367 42
= 58 563
imp 564 74
all 565
imp 566 74
imp 567 74
imp 562 568
imp 569 74
imp 570 463
imp 571 74
imp 572 74
imp 359 573
imp 574 74
imp 575 74
imp 342 576
imp 577 74
imp 578 74
all 579
imp 580 74
imp 581 74
all 582
imp 583 74
imp 584 74
all 585
imp 586 74
imp 556 587
imp 525 588
all 589
all 590
all 591
* 22 41
+ 24 593
* 23 43
+ 594 595
* 22 37
* 23 42
+ 597 598
= 596 599
* 22 58
+ 53 601
* 23 60
+ 602 603
* 22 54
* 23 59
+ 605 606
= 604 607
+ 136 146
* 609 609
+ 610 136
+ 5 6
* 612 612
+ 613 5
+ 1 614
* 615 615
+ 616 1
+ 611 617
* 618 618
+ 619 611
+ 7 17
* 621 621
+ 622 7
+ 18 158
* 624 624
+ 625 18
+ 623 626
* 627 627
+ 628 623
+ 620 629
* 630 630
+ 631 620
+ 24 37
* 633 633
+ 634 24
+ 635 49
* 636 636
+ 637 635
+ 638 69
* 639 639
+ 640 638
= 632 641
* 134 41
+ 24 643
* 135 43
+ 644 645
* 134 37
* 135 42
+ 647 648
= 646 649
* 134 58
+ 53 651
* 135 60
+ 652 653
* 134 54
* 135 59
+ 655 656
= 654 657
imp 658 74
imp 650 659
imp 660 74
imp 661 74
imp 642 662
imp 663 74
imp 664 74
all 665
imp 666 74
imp 667 74
all 668
imp 669 74
imp 670 74
all 671
imp 672 74
imp 673 74
all 674
imp 675 74
imp 676 74
all 677
imp 678 74
imp 679 74
all 680
imp 681 74
imp 682 74
all 683
imp 684 74
imp 685 74
all 686
imp 687 74
imp 688 74
all 689
imp 690 74
imp 691 74
all 692
imp 693 74
imp 608 694
imp 600 695
all 696
all 697
all 698
all 699
all 700
all 701
all 702
all 703
all 704
all 705
all 706
all 707
imp 608 74
imp 600 709
imp 710 74
imp 694 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
all 723
= 22 641
* 17 41
+ 24 726
* 18 43
+ 727 728
* 17 37
* 18 42
+ 730 731
= 729 732
* 17 58
+ 53 734
* 18 60
+ 735 736
* 17 54
* 18 59
+ 738 739
= 737 740
imp 741 74
imp 733 742
imp 743 74
imp 744 74
imp 725 745
imp 746 74
imp 747 74
all 748
imp 749 74
imp 750 74
all 751
imp 752 74
imp 753 74
all 754
imp 755 74
imp 756 74
all 757
imp 758 74
imp 759 74
all 760
imp 761 74
imp 762 74
all 763
imp 764 74
imp 765 74
all 766
imp 767 74
imp 768 74
all 769
imp 770 74
imp 771 74
all 772
imp 773 74
imp 774 74
all 775
imp 776 74
= 23 641
imp 778 745
imp 779 74
imp 780 74
all 781
imp 782 74
imp 783 74
all 784
imp 785 74
imp 786 74
all 787
imp 788 74
imp 789 74
all 790
imp 791 74
imp 792 74
all 793
imp 794 74
imp 795 74
all 796
imp 797 74
imp 798 74
all 799
imp 800 74
imp 801 74
all 802
imp 803 74
imp 804 74
all 805
imp 806 74
imp 807 74
all 808
imp 809 74
imp 777 810
imp 556 811
all 812
all 813
all 814
all 815
imp 816 74
imp 724 817
imp 818 74
imp 819 74
imp 708 820
imp 821 74
imp 822 74
imp 592 823
imp 824 74
imp 825 74
imp 482 826
imp 827 74
imp 828 74
imp 286 829
imp 830 74
imp 831 74
imp 110 832
imp 833 74"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 8 6
imp 105 89
all 106
imp 107 89
all 108
= 5 1
= 25 5
imp 111 89
all 112
imp 113 89
imp 110 114
all 115
all 116
v n3
+ 118 1
= 119 17
imp 120 89
all 121
imp 122 89
= 119 5
imp 124 89
all 125
imp 126 89
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 1
= 134 118
imp 135 89
all 136
imp 137 89
+ 133 17
+ 139 1
+ 118 5
= 140 141
imp 142 89
all 143
imp 144 89
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 17
+ 152 1
* 118 5
= 153 154
imp 155 89
all 156
imp 157 89
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 1
= 165 18
imp 166 89
all 167
imp 168 89
imp 169 123
all 170
all 171
all 172
s 17
+ 174 1
= 175 6
imp 176 89
all 177
imp 178 89
imp 114 179
all 180
all 181
= 7 5
imp 183 89
all 184
imp 185 89
imp 186 89
all 187
= 175 5
imp 189 89
all 190
imp 191 89
imp 110 89
imp 192 193
all 194
all 195
= 1 0
imp 197 89
s 1
= 5 199
imp 200 89
all 201
imp 202 89
imp 198 203
all 204
imp 114 89
= 8 17
imp 207 89
all 208
imp 209 89
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
+ 133 118
s 222
+ 223 1
= 224 18
imp 225 89
all 226
imp 227 89
* 222 222
+ 229 133
s 230
+ 231 1
* 18 18
+ 233 17
= 232 234
imp 235 89
all 236
imp 237 89
imp 228 238
all 239
all 240
all 241
all 242
+ 118 17
* 244 244
+ 245 118
* 8 8
+ 247 5
= 246 248
= 244 8
imp 249 250
all 251
all 252
all 253
all 254
= 118 5
= 17 1
imp 257 89
imp 256 258
imp 259 89
imp 249 260
all 261
all 262
all 263
all 264
v n17
+ 0 266
* 267 267
+ 268 0
v n16
v n15
v n14
+ 271 272
* 273 273
+ 274 271
+ 270 275
* 276 276
+ 277 270
+ 269 278
* 279 279
+ 280 269
v n13
v n12
+ 282 283
* 284 284
+ 285 282
v n11
v n10
v n9
+ 288 289
* 290 290
+ 291 288
+ 287 292
* 293 293
+ 294 287
+ 286 295
* 296 296
+ 297 286
+ 281 298
* 299 299
+ 300 281
v n8
+ 0 302
* 303 303
+ 304 0
v n7
v n6
v n5
+ 307 308
* 309 309
+ 310 307
+ 306 311
* 312 312
+ 313 306
+ 305 314
* 315 315
+ 316 305
+ 17 248
* 318 318
+ 319 17
+ 230 320
* 321 321
+ 322 230
+ 317 323
* 324 324
+ 325 317
= 301 326
imp 327 89
all 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 336 89
all 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
all 354
all 355
all 356
all 357
all 358
all 359
all 360
all 361
all 362
+ 51 1
= 364 283
imp 365 89
all 366
imp 367 89
= 7 283
imp 369 89
all 370
imp 371 89
* 287 5
+ 373 1
= 374 307
imp 375 89
imp 372 376
imp 377 89
v n23
v n22
+ 379 380
* 381 381
+ 382 379
v n21
v n20
v n19
+ 385 386
* 387 387
+ 388 385
+ 384 389
* 390 390
+ 391 384
+ 383 392
* 393 393
+ 394 383
v n18
+ 396 266
* 397 397
+ 398 396
+ 399 278
* 400 400
+ 401 399
+ 395 402
* 403 403
+ 404 395
+ 287 288
* 406 406
+ 407 287
+ 302 306
* 409 409
+ 410 302
+ 289 411
* 412 412
+ 413 289
+ 408 414
* 415 415
+ 416 408
+ 133 246
* 418 418
+ 419 133
+ 311 420
* 421 421
+ 422 311
+ 417 423
* 424 424
+ 425 417
= 405 426
* 282 384
+ 266 428
+ 283 429
* 430 430
+ 431 283
* 282 380
+ 270 433
* 282 386
+ 271 435
* 282 385
+ 272 437
+ 436 438
* 439 439
+ 440 436
+ 434 441
* 442 442
+ 443 434
+ 432 444
* 445 445
+ 446 432
+ 447 395
* 448 448
+ 449 447
* 5 289
+ 308 451
+ 1 452
* 453 453
+ 454 1
* 5 288
+ 133 456
* 5 306
+ 118 458
* 5 302
+ 17 460
+ 459 461
* 462 462
+ 463 459
+ 457 464
* 465 465
+ 466 457
+ 455 467
* 468 468
+ 469 455
+ 470 417
* 471 471
+ 472 470
= 450 473
imp 378 89
imp 368 475
imp 476 89
imp 477 89
imp 474 478
imp 479 89
imp 480 89
imp 427 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 378 519
imp 368 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
all 532
= 289 326
imp 534 89
all 535
imp 536 89
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
= 287 326
imp 562 89
all 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
s 118
+ 590 1
* 51 5
s 592
= 591 593
imp 594 89
all 595
imp 596 89
* 1 593
+ 598 118
= 17 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
= 591 0
imp 607 89
all 608
imp 609 89
s 590
* 611 133
s 612
= 175 613
imp 614 89
all 615
imp 616 89
* 1 613
+ 618 17
= 308 619
imp 620 89
all 621
imp 622 89
imp 623 89
imp 617 624
imp 625 89
* 590 133
s 627
= 7 628
imp 629 89
all 630
imp 631 89
* 1 628
+ 633 5
= 308 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 632 639
imp 640 89
= 282 426
= 283 473
imp 643 478
imp 644 89
imp 645 89
imp 642 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
imp 681 89
all 682
imp 683 89
imp 641 684
imp 626 685
imp 610 686
all 687
all 688
all 689
imp 690 89
imp 606 691
imp 692 89
imp 693 89
imp 606 694
imp 695 89
imp 696 89
imp 589 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 561 705
all 706
= 283 326
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 89
all 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 732 89
all 733
imp 734 89
s 133
+ 736 1
= 737 593
imp 738 89
all 739
imp 740 89
+ 598 133
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
* 590 5
s 750
= 737 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 133
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
= 591 307
imp 765 89
all 766
imp 767 89
imp 768 686
all 769
all 770
all 771
imp 772 89
imp 764 773
imp 774 89
imp 775 89
imp 749 776
imp 777 89
imp 778 89
imp 735 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 561 790
all 791
= 364 6
imp 793 89
all 794
imp 795 89
all 796
= 364 17
imp 798 89
all 799
imp 800 89
= 364 5
imp 802 89
all 803
imp 804 89
= 364 69
imp 806 89
all 807
imp 808 89
imp 805 809
imp 801 810
all 811
all 812
* 118 1
= 814 17
imp 815 89
all 816
imp 817 89
= 814 69
imp 819 89
all 820
imp 821 89
imp 818 822
all 823
all 824
all 825
imp 179 114
all 827
all 828
= 25 69
imp 830 89
all 831
imp 832 89
imp 805 833
all 834
all 835
= 8 118
imp 837 89
all 838
imp 839 89
= 59 17
imp 841 89
all 842
imp 843 89
imp 840 844
imp 805 845
all 846
imp 127 89
imp 847 848
imp 849 89
imp 850 89
imp 805 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
= 7 590
imp 859 89
all 860
imp 861 89
* 590 1
+ 863 5
= 864 17
imp 865 89
all 866
imp 867 89
imp 868 89
imp 862 869
imp 870 89
imp 871 89
all 872
imp 873 89
all 874
all 875
* 174 118
s 877
= 7 878
imp 879 89
all 880
imp 881 89
* 878 1
+ 883 5
= 884 133
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
* 1 878
+ 892 5
= 133 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 882 898
imp 899 89
imp 891 900
all 901
all 902
all 903
all 904
imp 900 89
all 906
imp 907 89
all 908
all 909
all 910
imp 805 203
all 912
* 5 5
* 5 914
s 915
= 58 916
imp 917 89
all 918
imp 919 89
imp 805 920
all 921
* 118 17
* 923 59
* 154 70
= 924 925
all 926
all 927
all 928
all 929
= 364 133
imp 931 89
all 932
imp 933 89
= 8 133
imp 935 89
all 936
imp 937 89
= 59 308
imp 939 89
all 940
imp 941 89
imp 938 942
imp 805 943
all 944
= 25 118
imp 946 89
all 947
imp 948 89
= 7 17
imp 950 89
all 951
imp 952 89
* 174 308
s 954
* 955 5
* 590 308
s 957
* 958 1
s 959
= 956 960
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 953 967
imp 949 968
imp 945 969
imp 934 970
all 971
all 972
all 973
all 974
s 70
* 5 976
+ 977 1
* 17 978
s 979
s 69
* 981 976
= 980 982
all 983
all 984
all 985
= 59 118
imp 987 89
all 988
imp 989 89
imp 210 990
imp 805 991
all 992
= 7 118
imp 994 89
all 995
imp 996 89
* 6 133
s 998
* 999 1
* 628 17
s 1001
= 1000 1002
imp 1003 89
all 1004
imp 1005 89
imp 997 1006
all 1007
imp 1008 89
all 1009
imp 1010 89
imp 993 1011
imp 801 1012
all 1013
all 1014
s 863
+ 923 5
* 1016 1017
+ 17 1018
* 1 1017
+ 1020 17
* 1021 590
+ 1022 5
= 1019 1023
all 1024
all 1025
all 1026
all 1027
= 175 628
imp 1029 89
all 1030
imp 1031 89
+ 633 17
= 308 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
* 628 1
= 1041 5
imp 1042 89
all 1043
imp 1044 89
+ 308 5
= 1046 1033
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1032 1051
imp 1052 89
imp 1045 1053
imp 1040 1054
all 1055
all 1056
all 1057
all 1058
all 1059
= 364 118
imp 1061 89
all 1062
imp 1063 89
= 59 133
imp 1065 89
all 1066
imp 1067 89
imp 840 1068
imp 805 1069
all 1070
= 5 1033
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1032 1076
imp 1077 89
= 175 308
imp 1079 89
all 1080
imp 1081 89
* 174 307
s 1083
= 7 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 5
= 306 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
= 118 1090
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1088 1102
imp 1103 89
imp 1097 1104
imp 1082 1105
all 1106
all 1107
imp 1108 89
imp 1078 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 840 1114
imp 1071 1115
imp 1064 1116
all 1117
all 1118
all 1119
all 1120
imp 900 938
all 1122
all 1123
all 1124
all 1125
imp 206 953
all 1127
all 1128
s 308
= 737 1130
imp 1131 89
all 1132
imp 1133 89
* 736 5
+ 1135 118
= 1136 308
* 736 1
+ 1138 17
= 1139 308
imp 1140 210
imp 1137 1141
imp 1134 1142
all 1143
all 1144
all 1145
all 1146
all 1147
all 1148
= 175 590
imp 1150 89
all 1151
imp 1152 89
+ 863 17
= 1154 133
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1153 1159
imp 1160 89
= 864 133
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 862 1166
imp 1167 89
imp 1168 110
imp 1161 1169
all 1170
all 1171
all 1172
all 1173
imp 900 891
all 1175
all 1176
all 1177
all 1178
imp 641 110
imp 1040 1180
all 1181
all 1182
all 1183
all 1184
all 1185
= 134 5
imp 1187 89
all 1188
imp 1189 89
* 174 133
s 1191
= 7 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 5
= 118 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
imp 1097 1205
imp 1082 1206
all 1207
all 1208
imp 1209 89
all 1210
imp 1211 89
imp 1190 1212
imp 847 1213
imp 805 1214
all 1215
all 1216
all 1217
all 1218
s 1135
= 591 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 118
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
= 175 307
imp 1234 89
all 1235
imp 1236 89
* 174 306
s 1238
= 7 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 5
= 302 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1252 900
imp 1237 1253
all 1254
all 1255
imp 1256 89
imp 1233 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
all 1265
all 1266
all 1267
all 1268
= 271 426
= 272 473
imp 1271 478
imp 1272 89
imp 1273 89
imp 1270 1274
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
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
+ 1130 1
= 1313 751
imp 1314 89
all 1315
imp 1316 89
+ 756 308
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1317 1323
imp 1324 89
imp 1325 773
imp 1326 89
imp 1327 89
imp 749 1328
imp 1329 89
imp 1330 89
imp 735 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
s 307
+ 1340 1
* 611 5
s 1342
= 1341 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 307
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
= 591 1340
imp 1357 89
all 1358
imp 1359 89
imp 1360 686
all 1361
all 1362
all 1363
imp 1364 89
imp 1356 1365
imp 1366 89
imp 1367 89
imp 749 1368
imp 1369 89
imp 1370 89
imp 735 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1339 1379
imp 1312 1380
all 1381
all 1382
all 1383
all 1384
= 272 426
= 282 473
imp 1387 478
imp 1388 89
imp 1389 89
imp 1386 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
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
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1339 89
all 1429
imp 1430 89
= 1341 751
imp 1432 89
all 1433
imp 1434 89
+ 756 307
= 17 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1443 773
imp 1444 89
imp 1445 89
imp 749 1446
imp 1447 89
imp 1448 89
imp 735 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1431 1460
imp 1428 1461
all 1462
all 1463
all 1464
* 287 306
+ 289 1466
* 288 308
+ 1467 1468
* 287 302
* 288 307
+ 1470 1471
= 1469 1472
* 287 17
+ 133 1474
* 288 1
+ 1475 1476
* 287 118
* 288 5
+ 1478 1479
= 1477 1480
+ 386 396
* 1482 1482
+ 1483 386
+ 270 271
* 1485 1485
+ 1486 270
+ 266 1487
* 1488 1488
+ 1489 266
+ 1484 1490
* 1491 1491
+ 1492 1484
+ 272 282
* 1494 1494
+ 1495 272
+ 283 408
* 1497 1497
+ 1498 283
+ 1496 1499
* 1500 1500
+ 1501 1496
+ 1493 1502
* 1503 1503
+ 1504 1493
+ 289 302
* 1506 1506
+ 1507 289
+ 1508 314
* 1509 1509
+ 1510 1508
+ 1511 323
* 1512 1512
+ 1513 1511
= 1505 1514
* 384 306
+ 289 1516
* 385 308
+ 1517 1518
* 384 302
* 385 307
+ 1520 1521
= 1519 1522
* 384 17
+ 133 1524
* 385 1
+ 1525 1526
* 384 118
* 385 5
+ 1528 1529
= 1527 1530
imp 1531 89
imp 1523 1532
imp 1533 89
imp 1534 89
imp 1515 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1481 1567
imp 1473 1568
all 1569
all 1570
all 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 386 289
= 396 302
= 266 306
= 270 307
= 271 308
= 272 133
= 282 118
= 283 17
= 287 5
= 288 1
imp 1591 89
imp 1590 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 1597 89
imp 1588 1598
imp 1599 89
imp 1600 89
imp 1587 1601
imp 1602 89
imp 1603 89
imp 1586 1604
imp 1605 89
imp 1606 89
imp 1585 1607
imp 1608 89
imp 1609 89
imp 1584 1610
imp 1611 89
imp 1612 89
imp 1583 1613
imp 1614 89
imp 1615 89
imp 1582 1616
imp 1617 89
imp 1515 1618
all 1619
all 1620
all 1621
all 1622
all 1623
all 1624
all 1625
all 1626
all 1627
all 1628
all 1629
all 1630
all 1631
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
all 1638
imp 1481 89
imp 1473 1640
imp 1641 89
imp 1567 1642
all 1643
all 1644
all 1645
all 1646
all 1647
all 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
imp 749 691
imp 1656 89
imp 1657 89
imp 606 1658
imp 1659 89
imp 1660 89
imp 589 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 110
all 1670
all 1671
= 1313 1343
imp 1673 89
all 1674
imp 1675 89
+ 1348 308
= 17 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 1365
imp 1685 89
imp 1686 89
imp 749 1687
imp 1688 89
imp 1689 89
imp 735 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1270 646
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 282 326
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
= 1313 593
imp 1765 89
all 1766
imp 1767 89
+ 598 308
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
= 591 306
imp 1777 89
all 1778
imp 1779 89
imp 1780 686
all 1781
all 1782
all 1783
imp 1784 89
imp 1233 1785
imp 1786 89
imp 1787 89
imp 1776 1788
imp 1789 89
imp 1790 89
imp 1764 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1736 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1698 1805
all 1806
all 1807
all 1808
* 282 289
+ 287 1810
* 283 306
+ 1811 1812
* 282 288
* 283 302
+ 1814 1815
= 1813 1816
* 282 133
+ 307 1818
* 283 17
+ 1819 1820
* 282 308
* 283 118
+ 1822 1823
= 1821 1824
* 282 457
+ 1 1826
* 283 461
+ 1827 1828
* 282 452
* 283 459
+ 1830 1831
= 1829 1832
imp 378 1833
imp 1825 1834
imp 1817 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
all 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
= 287 1514
* 282 306
+ 289 1852
* 283 308
+ 1853 1854
* 282 302
* 283 307
+ 1856 1857
= 1855 1858
* 282 17
+ 133 1860
* 283 1
+ 1861 1862
* 282 118
* 283 5
+ 1864 1865
= 1863 1866
imp 1867 89
imp 1859 1868
imp 1869 89
imp 1870 89
imp 1851 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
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
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
= 288 1514
imp 1904 1871
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 684 1936
imp 1903 1937
all 1938
all 1939
all 1940
all 1941
* 1130 5
s 1943
= 737 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 133
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
= 591 302
imp 1958 89
all 1959
imp 1960 89
imp 1961 686
all 1962
all 1963
all 1964
imp 1965 89
imp 1957 1966
imp 1967 89
imp 1968 89
imp 606 1969
imp 1970 89
imp 1971 89
imp 589 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
* 272 306
+ 289 1981
+ 1982 1822
* 272 302
* 282 307
+ 1984 1985
= 1983 1986
* 272 17
+ 133 1988
* 282 1
+ 1989 1990
* 272 118
* 282 5
+ 1992 1993
= 1991 1994
imp 1995 89
imp 1987 1996
imp 1997 89
imp 1998 89
imp 1851 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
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
imp 1904 1999
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2031 2063
imp 1980 2064
all 2065
all 2066
all 2067
all 2068
all 2069
imp 1903 1936
imp 1431 2071
all 2072
all 2073
all 2074
all 2075
imp 2076 89
imp 1655 2077
imp 2078 89
imp 2079 89
imp 1581 2080
imp 2081 89
imp 2082 89
imp 1465 2083
imp 2084 89
imp 2085 89
imp 792 2086
imp 2087 89
imp 2088 89
imp 533 2089
imp 2090 89
hyp
mp 363 2092 2092
mp 533 2092 2092
mp 792 2092 2092
mp 1465 2092 2092
mp 1581 2092 2092
mp 1655 2092 2092
mp 2076 2098 2092
intro 2099
mp 2079 2097 2100
intro 2101
mp 2082 2096 2102
intro 2103
mp 2085 2095 2104
intro 2105
mp 2088 2094 2106
intro 2107
mp 2091 2093 2108
intro 2109
intro 2110
= 283 1514
imp 2112 1999
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
= 1341 1220
imp 2145 89
all 2146
imp 2147 89
+ 1225 307
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 1785
imp 2157 89
imp 2158 89
imp 606 2159
imp 2160 89
imp 2161 89
imp 589 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
= 282 1514
* 271 306
+ 289 2172
* 272 308
+ 2173 2174
* 271 302
* 272 307
+ 2176 2177
= 2175 2178
* 271 17
+ 133 2180
* 272 1
+ 2181 2182
* 271 118
* 272 5
+ 2184 2185
= 2183 2186
imp 2187 89
imp 2179 2188
imp 2189 89
imp 2190 89
imp 2171 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 1904 2191
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2223 2255
imp 2170 2256
* 270 306
+ 289 2258
* 271 308
+ 2259 2260
* 270 302
* 271 307
+ 2262 2263
= 2261 2264
* 270 17
+ 133 2266
* 271 1
+ 2267 2268
* 270 118
* 271 5
+ 2270 2271
= 2269 2272
imp 2273 89
imp 2265 2274
imp 2275 89
imp 2276 89
imp 1851 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 1904 2277
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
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
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2309 2341
imp 1980 2342
all 2343
* 266 306
+ 289 2345
* 270 308
+ 2346 2347
* 266 302
* 270 307
+ 2349 2350
= 2348 2351
* 266 17
+ 133 2353
* 270 1
+ 2354 2355
* 266 118
* 270 5
+ 2357 2358
= 2356 2359
imp 2360 89
imp 2352 2361
imp 2362 89
imp 2363 89
imp 1851 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 1904 2364
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2396 2428
imp 1980 2429
all 2430
all 2431
* 396 306
+ 289 2433
+ 2434 1822
* 396 302
+ 2436 1985
= 2435 2437
* 396 17
+ 133 2439
+ 2440 1990
* 396 118
+ 2442 1993
= 2441 2443
imp 2444 89
imp 2438 2445
imp 2446 89
imp 2447 89
imp 1851 2448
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
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 1904 2448
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2480 2512
imp 1980 2513
all 2514
all 2515
all 2516
spec 2069 133 2092
spec 2517 118 2518
spec 2432 1 2519
spec 2344 17 2520
spec 2257 5 2521
mp 1339 2522 2092
mp 2144 2523 2092
mp 2031 2092 2524
intro 2525
gen 2526
mp 1430 2092 2527
intro 2528
dne 2529
intro 2530
intro 2531
gen 2532
gen 2533
gen 2534
gen 2535
mp 2076 2111 2536
intro 2537
s 1130
* 2539 5
s 2540
= 737 2541
imp 2542 89
all 2543
imp 2544 89
* 1 2541
+ 2546 133
= 17 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2545 2552
imp 2553 89
s 302
= 591 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 686
all 2560
all 2561
all 2562
imp 2563 89
imp 2554 2564
imp 2565 89
imp 2566 89
imp 606 2567
imp 2568 89
imp 2569 89
imp 589 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 2064
all 2579
all 2580
imp 2067 2581
all 2582
imp 1669 2071
all 2584
all 2585
ind 2067
imp 1776 691
imp 2588 89
imp 2589 89
imp 606 2590
imp 2591 89
imp 2592 89
imp 589 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 257
spec 1671 5 2092
spec 2602 1 2603
mp 1669 2604 2092
subst 2063 5 1 2605 2092
intro 2606
intro 2607
gen 2608
gen 2609
mp 2586 2587 2610
imp 1386 646
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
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
* 1340 5
s 2650
= 591 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 118
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
= 591 289
imp 2665 89
all 2666
imp 2667 89
imp 2668 686
all 2669
all 2670
all 2671
imp 2672 89
imp 2664 2673
imp 2674 89
imp 2675 89
imp 749 2676
imp 2677 89
imp 2678 89
imp 735 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2649 2688
imp 2689 89
imp 2690 89
all 2691
= 270 426
imp 2693 646
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 1800
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 1379 2736
all 2737
spec 1808 5 2092
spec 2738 1 2739
spec 1806 17 2740
mp 2578 2741 2092
imp 1851 2191
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
s 306
* 2775 5
s 2776
= 737 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 133
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
= 591 288
imp 2791 89
all 2792
imp 2793 89
imp 2794 686
all 2795
all 2796
all 2797
imp 2798 89
imp 2790 2799
imp 2800 89
imp 2801 89
imp 606 2802
imp 2803 89
imp 2804 89
imp 589 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 2342
* 2555 5
s 2815
= 737 2816
imp 2817 89
all 2818
imp 2819 89
* 1 2816
+ 2821 133
= 17 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2820 2827
imp 2828 89
= 591 287
imp 2830 89
all 2831
imp 2832 89
imp 2833 686
all 2834
all 2835
all 2836
imp 2837 89
imp 2829 2838
imp 2839 89
imp 2840 89
imp 606 2841
imp 2842 89
imp 2843 89
imp 589 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 2429
all 2853
spec 2854 1 2092
spec 2814 5 2855
mp 2687 2856 2092
imp 2112 2191
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2171 2277
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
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
imp 1736 2341
imp 2921 2922
imp 684 2428
imp 2396 2924
all 2925
+ 2434 1854
+ 2436 1857
= 2927 2928
+ 2440 1862
+ 2442 1865
= 2930 2931
imp 2932 89
imp 2929 2933
imp 2934 89
imp 2935 89
imp 1851 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 1904 2936
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 684 3000
imp 2968 3001
all 3002
all 3003
spec 1941 308 2092
spec 3004 133 3005
spec 2926 17 3006
spec 2923 1 3007
mp 2889 3008 2092
mp 2649 3009 2092
mp 2255 2857 3010
intro 3011
mp 2687 2092 2092
intro 3013
intro 3014
mp 2689 2092 3015
intro 3016
dne 3017
mp 2687 3012 3018
intro 3019
mp 2649 2092 2092
intro 3021
intro 3022
mp 2689 2092 3023
intro 3024
dne 3025
mp 2649 3020 3026
intro 3027
mp 2690 3028 2092
mp 2774 2092 3029
intro 3030
gen 3031
mp 2692 2742 3032
intro 3033
dne 3034
intro 3035
intro 3036
gen 3037
gen 3038
intro 3039
gen 3040
mp 2583 2611 3041
gen 3042
gen 3043
mp 2070 2538 3044
intro 3045
= 272 1514
imp 3047 2364
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 271 1514
* 266 308
+ 2434 3081
* 266 307
+ 2436 3083
= 3082 3084
* 266 1
+ 2440 3086
* 266 5
+ 2442 3088
= 3087 3089
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 89
imp 3080 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
= 270 1514
* 386 306
+ 289 3128
* 396 308
+ 3129 3130
* 386 302
* 396 307
+ 3132 3133
= 3131 3134
* 386 17
+ 133 3136
* 396 1
+ 3137 3138
* 386 118
* 396 5
+ 3140 3141
= 3139 3142
imp 3143 89
imp 3135 3144
imp 3145 89
imp 3146 89
imp 3127 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 266 1514
* 385 306
+ 289 3181
* 386 308
+ 3182 3183
* 385 302
* 386 307
+ 3185 3186
= 3184 3187
* 385 17
+ 133 3189
* 386 1
+ 3190 3191
* 385 118
* 386 5
+ 3193 3194
= 3192 3195
imp 3196 89
imp 3188 3197
imp 3198 89
imp 3199 89
imp 3180 3200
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
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
= 396 1514
imp 3233 1535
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
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 386 1514
* 380 306
+ 289 3267
* 384 308
+ 3268 3269
* 380 302
* 384 307
+ 3271 3272
= 3270 3273
* 380 17
+ 133 3275
* 384 1
+ 3276 3277
* 380 118
* 384 5
+ 3279 3280
= 3278 3281
imp 3282 89
imp 3274 3283
imp 3284 89
imp 3285 89
imp 3266 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 385 1514
* 379 306
+ 289 3320
* 380 308
+ 3321 3322
* 379 302
* 380 307
+ 3324 3325
= 3323 3326
* 379 17
+ 133 3328
* 380 1
+ 3329 3330
* 379 118
* 380 5
+ 3332 3333
= 3331 3334
imp 3335 89
imp 3327 3336
imp 3337 89
imp 3338 89
imp 3319 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
= 379 426
= 380 473
imp 3373 478
imp 3374 89
imp 3375 89
imp 3372 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
= 384 1514
v n24
* 3415 306
+ 289 3416
* 379 308
+ 3417 3418
* 3415 302
* 379 307
+ 3420 3421
= 3419 3422
* 3415 17
+ 133 3424
* 379 1
+ 3425 3426
* 3415 118
* 379 5
+ 3428 3429
= 3427 3430
imp 3431 89
imp 3423 3432
imp 3433 89
imp 3434 89
imp 3414 3435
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
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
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
= 380 1514
v n25
* 3469 306
+ 289 3470
* 3415 308
+ 3471 3472
* 3469 302
* 3415 307
+ 3474 3475
= 3473 3476
* 3469 17
+ 133 3478
* 3415 1
+ 3479 3480
* 3469 118
* 3415 5
+ 3482 3483
= 3481 3484
imp 3485 89
imp 3477 3486
imp 3487 89
imp 3488 89
imp 3468 3489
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
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 379 1514
v n26
* 3523 306
+ 289 3524
* 3469 308
+ 3525 3526
* 3523 302
* 3469 307
+ 3528 3529
= 3527 3530
* 3523 17
+ 133 3532
* 3469 1
+ 3533 3534
* 3523 118
* 3469 5
+ 3536 3537
= 3535 3538
imp 3539 89
imp 3531 3540
imp 3541 89
imp 3542 89
imp 3522 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
= 3415 1514
v n27
* 3577 306
+ 289 3578
* 3523 308
+ 3579 3580
* 3577 302
* 3523 307
+ 3582 3583
= 3581 3584
* 3577 17
+ 133 3586
* 3523 1
+ 3587 3588
* 3577 118
* 3523 5
+ 3590 3591
= 3589 3592
imp 3593 89
imp 3585 3594
imp 3595 89
imp 3596 89
imp 3576 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
= 3469 1514
v n28
* 3631 306
+ 289 3632
* 3577 308
+ 3633 3634
* 3631 302
* 3577 307
+ 3636 3637
= 3635 3638
* 3631 17
+ 133 3640
* 3577 1
+ 3641 3642
* 3631 118
* 3577 5
+ 3644 3645
= 3643 3646
imp 3647 89
imp 3639 3648
imp 3649 89
imp 3650 89
imp 3630 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 3523 1514
v n29
* 3685 306
+ 289 3686
* 3631 308
+ 3687 3688
* 3685 302
* 3631 307
+ 3690 3691
= 3689 3692
* 3685 17
+ 133 3694
* 3631 1
+ 3695 3696
* 3685 118
* 3631 5
+ 3698 3699
= 3697 3700
imp 3701 89
imp 3693 3702
imp 3703 89
imp 3704 89
imp 3684 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
= 3577 1514
v n30
* 3739 306
+ 289 3740
* 3685 308
+ 3741 3742
* 3739 302
* 3685 307
+ 3744 3745
= 3743 3746
* 3739 17
+ 133 3748
* 3685 1
+ 3749 3750
* 3739 118
* 3685 5
+ 3752 3753
= 3751 3754
imp 3755 89
imp 3747 3756
imp 3757 89
imp 3758 89
imp 3738 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
= 3631 1514
v n31
* 3793 306
+ 289 3794
* 3739 308
+ 3795 3796
* 3793 302
* 3739 307
+ 3798 3799
= 3797 3800
* 3793 17
+ 133 3802
* 3739 1
+ 3803 3804
* 3793 118
* 3739 5
+ 3806 3807
= 3805 3808
imp 3809 89
imp 3801 3810
imp 3811 89
imp 3812 89
imp 3792 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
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
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
= 3685 1514
v n32
* 3847 306
+ 289 3848
* 3793 308
+ 3849 3850
* 3847 302
* 3793 307
+ 3852 3853
= 3851 3854
* 3847 17
+ 133 3856
* 3793 1
+ 3857 3858
* 3847 118
* 3793 5
+ 3860 3861
= 3859 3862
imp 3863 89
imp 3855 3864
imp 3865 89
imp 3866 89
imp 3846 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
= 3739 1514
v n33
* 3901 306
+ 289 3902
* 3847 308
+ 3903 3904
* 3901 302
* 3847 307
+ 3906 3907
= 3905 3908
* 3901 17
+ 133 3910
* 3847 1
+ 3911 3912
* 3901 118
* 3847 5
+ 3914 3915
= 3913 3916
imp 3917 89
imp 3909 3918
imp 3919 89
imp 3920 89
imp 3900 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
= 3793 1514
v n34
* 3955 306
+ 289 3956
* 3901 308
+ 3957 3958
* 3955 302
* 3901 307
+ 3960 3961
= 3959 3962
* 3955 17
+ 133 3964
* 3901 1
+ 3965 3966
* 3955 118
* 3901 5
+ 3968 3969
= 3967 3970
imp 3971 89
imp 3963 3972
imp 3973 89
imp 3974 89
imp 3954 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 3847 1514
v n35
* 4009 306
+ 289 4010
* 3955 308
+ 4011 4012
* 4009 302
* 3955 307
+ 4014 4015
= 4013 4016
* 4009 17
+ 133 4018
* 3955 1
+ 4019 4020
* 4009 118
* 3955 5
+ 4022 4023
= 4021 4024
imp 4025 89
imp 4017 4026
imp 4027 89
imp 4028 89
imp 4008 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
= 384 287
= 385 288
imp 1589 89
imp 1588 4064
imp 4065 89
imp 4066 89
imp 1587 4067
imp 4068 89
imp 4069 89
imp 1586 4070
imp 4071 89
imp 4072 89
imp 1585 4073
imp 4074 89
imp 4075 89
imp 1584 4076
imp 4077 89
imp 4078 89
imp 1583 4079
imp 4080 89
imp 4081 89
imp 1582 4082
imp 4083 89
imp 4084 89
imp 4063 4085
imp 4086 89
imp 4087 89
imp 4062 4088
imp 4089 89
spec 4059 1 2092
* 289 266
+ 282 4092
+ 302 4093
* 4094 4094
+ 4095 302
+ 4096 314
* 4097 4097
+ 4098 4096
+ 4099 323
* 4100 4100
+ 4101 4099
= 3739 4102
+ 302 3902
+ 4104 3904
* 3901 4093
+ 4106 3907
= 4105 4107
imp 4108 3918
imp 4109 89
imp 4110 89
imp 4103 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
spec 4002 452 2092
* 302 270
+ 283 4139
+ 306 4140
* 4141 4141
+ 4142 306
* 302 266
+ 287 4144
+ 4145 311
* 4146 4146
+ 4147 4145
+ 4143 4148
* 4149 4149
+ 4150 4143
+ 4151 323
* 4152 4152
+ 4153 4151
= 3685 4154
* 3847 4145
+ 306 4156
+ 4157 3850
* 3847 4140
+ 4159 3853
= 4158 4160
imp 4161 3864
imp 4162 89
imp 4163 89
imp 4155 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
spec 4135 457 2092
* 306 271
+ 287 4189
+ 307 4190
* 4191 4191
+ 4192 307
* 306 270
+ 288 4194
* 306 282
+ 289 4196
+ 4197 308
* 4198 4198
+ 4199 4197
+ 4195 4200
* 4201 4201
+ 4202 4195
+ 4193 4203
* 4204 4204
+ 4205 4193
+ 4206 323
* 4207 4207
+ 4208 4206
= 3631 4209
* 3793 4195
+ 307 4211
+ 4212 3796
* 3793 4190
* 3739 4197
+ 4214 4215
= 4213 4216
imp 4217 3810
imp 4218 89
imp 4219 89
imp 4210 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
spec 4185 459 2092
* 307 272
+ 288 4242
+ 308 4243
* 4244 4244
+ 4245 308
* 307 271
+ 289 4247
* 307 283
+ 302 4249
* 307 282
+ 306 4251
+ 4250 4252
* 4253 4253
+ 4254 4250
+ 4248 4255
* 4256 4256
+ 4257 4248
+ 4246 4258
* 4259 4259
+ 4260 4246
+ 4261 323
* 4262 4262
+ 4263 4261
= 3577 4264
* 3739 4248
+ 308 4266
* 3685 4252
+ 4267 4268
* 3739 4243
* 3685 4250
+ 4270 4271
= 4269 4272
imp 4273 3756
imp 4274 89
imp 4275 89
imp 4265 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
spec 4238 461 2092
* 308 282
+ 289 4295
+ 133 4296
* 4297 4297
+ 4298 133
* 308 272
+ 302 4300
* 308 287
+ 306 4302
* 308 283
+ 307 4304
+ 4303 4305
* 4306 4306
+ 4307 4303
+ 4301 4308
* 4309 4309
+ 4310 4301
+ 4299 4311
* 4312 4312
+ 4313 4299
+ 271 118
* 4315 4315
+ 4316 271
+ 4317 320
* 4318 4318
+ 4319 4317
+ 4314 4320
* 4321 4321
+ 4322 4314
= 3523 4323
* 3685 4301
+ 133 4325
* 3631 4305
+ 4326 4327
* 3685 4296
* 3631 4303
+ 4329 4330
= 4328 4331
+ 271 3694
+ 4333 3696
= 4334 3700
imp 4335 89
imp 4332 4336
imp 4337 89
imp 4338 89
imp 4324 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
spec 4291 287 2092
* 133 283
+ 302 4355
+ 118 4356
* 4357 4357
+ 4358 118
* 133 282
+ 306 4360
* 133 288
+ 307 4362
* 133 287
+ 308 4364
+ 4363 4365
* 4366 4366
+ 4367 4363
+ 4361 4368
* 4369 4369
+ 4370 4361
+ 4359 4371
* 4372 4372
+ 4373 4359
+ 1496 320
* 4375 4375
+ 4376 1496
+ 4374 4377
* 4378 4378
+ 4379 4374
= 3469 4380
* 3631 4361
+ 118 4382
* 3577 4365
+ 4383 4384
* 3631 4356
* 3577 4363
+ 4386 4387
= 4385 4388
+ 272 3640
+ 4390 3642
* 3631 282
+ 4392 3645
= 4391 4393
imp 4394 89
imp 4389 4395
imp 4396 89
imp 4397 89
imp 4381 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
spec 4351 288 2092
* 118 287
+ 306 4411
+ 17 4412
* 4413 4413
+ 4414 17
* 118 283
+ 307 4416
* 118 289
+ 308 4418
* 118 288
+ 133 4420
+ 4419 4421
* 4422 4422
+ 4423 4419
+ 4417 4424
* 4425 4425
+ 4426 4417
+ 4415 4427
* 4428 4428
+ 4429 4415
+ 287 248
* 4431 4431
+ 4432 287
+ 286 4433
* 4434 4434
+ 4435 286
+ 4430 4436
* 4437 4437
+ 4438 4430
= 3415 4439
* 3577 4417
+ 17 4441
* 3523 4421
+ 4442 4443
* 3577 4412
* 3523 4419
+ 4445 4446
= 4444 4447
* 3577 287
+ 282 4449
+ 4450 3588
* 3577 283
+ 4452 3591
= 4451 4453
imp 4454 89
imp 4448 4455
imp 4456 89
imp 4457 89
imp 4440 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
spec 4407 289 2092
* 17 288
+ 307 4468
+ 5 4469
* 4470 4470
+ 4471 5
* 17 287
+ 308 4473
* 17 302
+ 133 4475
* 17 289
+ 118 4477
+ 4476 4478
* 4479 4479
+ 4480 4476
+ 4474 4481
* 4482 4482
+ 4483 4474
+ 4472 4484
* 4485 4485
+ 4486 4472
+ 283 287
* 4488 4488
+ 4489 283
+ 289 1
* 4491 4491
+ 4492 289
+ 288 4493
* 4494 4494
+ 4495 288
+ 4490 4496
* 4497 4497
+ 4498 4490
+ 4487 4499
* 4500 4500
+ 4501 4487
= 379 4502
* 3523 4474
+ 5 4504
* 3469 4478
+ 4505 4506
* 3523 4469
* 3469 4476
+ 4508 4509
= 4507 4510
* 3523 288
+ 283 4512
+ 4513 3534
* 3523 287
* 3469 289
+ 4515 4516
= 4514 4517
imp 4518 89
imp 4511 4519
imp 4520 89
imp 4521 89
imp 4503 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
spec 4464 302 2092
* 3469 457
+ 1 4529
* 3415 461
+ 4530 4531
* 3469 452
* 3415 459
+ 4533 4534
= 4532 4535
+ 287 4516
+ 4537 3416
* 3469 288
+ 4539 3420
= 4538 4540
imp 4541 89
imp 4536 4542
imp 4543 89
imp 4544 89
imp 3373 4545
imp 4546 89
spec 4525 306 2092
mp 3373 2092 2092
* 3469 133
+ 307 4550
+ 4551 3424
+ 3526 3428
= 4552 4553
+ 4513 3474
= 4555 4517
+ 306 3580
+ 4557 3482
+ 3583 4550
= 4558 4559
= 7 282
imp 4561 89
all 4562
imp 4563 89
+ 1820 1
= 4565 306
imp 4566 89
imp 4564 4567
imp 4568 89
+ 1 4504
+ 4570 4506
= 4571 4510
imp 4569 4572
imp 4560 4573
imp 4556 4574
* 3523 289
+ 4450 4576
+ 4452 4512
= 4577 4578
+ 302 3637
* 3523 133
+ 4580 4581
+ 3578 3580
= 4582 4583
= 7 272
imp 4585 89
all 4586
imp 4587 89
+ 1993 1
= 4589 302
imp 4590 89
imp 4588 4591
imp 4592 89
* 5 283
+ 307 4594
* 3577 4595
+ 1 4596
* 3523 457
+ 4597 4598
* 5 287
+ 306 4600
* 3577 4601
* 3523 452
+ 4602 4603
= 4599 4604
imp 4593 4605
imp 4584 4606
imp 4579 4607
all 4608
* 3631 283
+ 272 4610
* 3577 288
+ 4611 4612
+ 4392 4449
= 4613 4614
+ 3633 3586
= 4616 3638
= 7 271
imp 4618 89
all 4619
imp 4620 89
+ 2185 1
= 4622 289
imp 4623 89
imp 4621 4624
imp 4625 89
* 5 282
+ 306 4627
* 3631 4628
+ 1 4629
+ 17 4600
* 3577 4631
+ 4630 4632
+ 302 4594
* 3631 4634
+ 307 456
* 3577 4636
+ 4635 4637
= 4633 4638
imp 4626 4639
imp 4617 4640
imp 4615 4641
all 4642
all 4643
* 3685 282
+ 271 4645
* 3631 287
+ 4646 4647
* 3685 272
+ 4649 4610
= 4648 4650
+ 288 3690
+ 4652 3640
* 3685 289
+ 4654 3644
= 4653 4655
= 7 270
imp 4657 89
all 4658
imp 4659 89
+ 2271 1
= 4661 288
imp 4662 89
imp 4660 4663
imp 4664 89
* 5 272
+ 302 4666
* 3685 4667
+ 1 4668
+ 17 4594
* 3631 4670
+ 4669 4671
+ 289 4627
* 3685 4673
+ 118 4600
* 3631 4675
+ 4674 4676
= 4672 4677
imp 4665 4678
imp 4656 4679
imp 4651 4680
all 4681
all 4682
all 4683
* 3739 272
+ 270 4685
* 3685 283
+ 4686 4687
* 3739 271
+ 4689 4645
= 4688 4690
* 3739 133
+ 287 4692
+ 4693 3694
* 3739 288
+ 4695 3698
= 4694 4696
= 7 266
imp 4698 89
all 4699
imp 4700 89
+ 2358 1
= 4702 287
imp 4703 89
imp 4701 4704
imp 4705 89
* 5 271
+ 133 4707
* 3739 4708
+ 1 4709
+ 17 4627
* 3685 4711
+ 4710 4712
+ 288 4666
* 3739 4714
+ 118 4594
* 3685 4716
+ 4715 4717
= 4713 4718
imp 4706 4719
imp 4697 4720
imp 4691 4721
all 4722
all 4723
all 4724
all 4725
* 3793 271
+ 266 4727
* 3739 282
+ 4728 4729
* 3793 270
+ 4731 4685
= 4730 4732
* 3793 133
+ 283 4734
+ 4735 3748
+ 3850 3752
= 4736 4737
= 7 396
imp 4739 89
all 4740
imp 4741 89
+ 3088 1
= 4743 283
imp 4744 89
imp 4742 4745
imp 4746 89
* 5 270
+ 133 4748
* 3793 4749
+ 1 4750
+ 17 4666
* 3739 4752
+ 4751 4753
+ 308 4707
* 3793 4755
+ 118 4627
* 3739 4757
+ 4756 4758
= 4754 4759
imp 4747 4760
imp 4738 4761
imp 4733 4762
all 4763
all 4764
all 4765
all 4766
all 4767
* 3847 270
+ 396 4769
* 3793 272
+ 4770 4771
* 3847 266
+ 4773 4727
= 4772 4774
* 3847 133
+ 307 4776
+ 4777 3802
+ 3904 3806
= 4778 4779
= 7 386
imp 4781 89
all 4782
imp 4783 89
+ 3141 1
= 4785 307
imp 4786 89
imp 4784 4787
imp 4788 89
* 5 266
+ 133 4790
* 3847 4791
+ 1 4792
+ 17 4707
* 3793 4794
+ 4793 4795
+ 308 4748
* 3847 4797
+ 118 4666
* 3793 4799
+ 4798 4800
= 4796 4801
imp 4789 4802
imp 4780 4803
imp 4775 4804
all 4805
all 4806
all 4807
all 4808
all 4809
all 4810
* 3901 266
+ 386 4812
+ 4813 3848
* 3901 396
+ 4815 4769
= 4814 4816
* 3901 133
+ 307 4818
+ 4819 3856
+ 3958 3860
= 4820 4821
= 7 385
imp 4823 89
all 4824
imp 4825 89
+ 3194 1
= 4827 307
imp 4828 89
imp 4826 4829
imp 4830 89
* 5 396
+ 133 4832
* 3901 4833
+ 1 4834
+ 17 4748
* 3847 4836
+ 4835 4837
+ 308 4790
* 3901 4839
* 3847 459
+ 4840 4841
= 4838 4842
imp 4831 4843
imp 4822 4844
imp 4817 4845
all 4846
all 4847
all 4848
all 4849
all 4850
all 4851
all 4852
* 3955 396
+ 385 4854
+ 4855 3902
* 3955 386
+ 4857 3906
= 4856 4858
* 3955 133
+ 307 4860
+ 4861 3910
+ 4012 3914
= 4862 4863
= 7 384
imp 4865 89
all 4866
imp 4867 89
+ 1529 1
= 4869 307
imp 4870 89
imp 4868 4871
imp 4872 89
* 5 386
+ 133 4874
* 3955 4875
+ 1 4876
* 3901 461
+ 4877 4878
+ 308 4832
* 3955 4880
* 3901 459
+ 4881 4882
= 4879 4883
imp 4873 4884
imp 4864 4885
imp 4859 4886
all 4887
all 4888
all 4889
all 4890
all 4891
all 4892
all 4893
all 4894
* 4009 289
+ 384 4896
+ 4897 3956
* 4009 385
+ 4899 3960
= 4898 4900
* 4009 133
+ 307 4902
+ 4903 3964
* 4009 308
+ 4905 3968
= 4904 4906
= 7 380
imp 4908 89
all 4909
imp 4910 89
+ 3280 1
= 4912 307
imp 4913 89
imp 4911 4914
imp 4915 89
* 5 385
+ 133 4917
* 4009 4918
+ 1 4919
* 3955 461
+ 4920 4921
* 4009 452
* 3955 459
+ 4923 4924
= 4922 4925
imp 4916 4926
imp 4907 4927
imp 4901 4928
all 4929
all 4930
all 4931
all 4932
all 4933
all 4934
all 4935
all 4936
all 4937
v n36
* 4939 289
+ 380 4940
+ 4941 4010
* 4939 288
+ 4943 4014
= 4942 4944
* 4939 133
+ 307 4946
+ 4947 4018
* 4939 308
+ 4949 4022
= 4948 4950
= 7 379
imp 4952 89
all 4953
imp 4954 89
+ 3333 1
= 4956 307
imp 4957 89
imp 4955 4958
imp 4959 89
* 4939 457
+ 1 4961
* 4009 461
+ 4962 4963
* 4939 452
* 4009 459
+ 4965 4966
= 4964 4967
imp 4960 4968
imp 4951 4969
imp 4945 4970
all 4971
all 4972
all 4973
all 4974
all 4975
all 4976
all 4977
all 4978
all 4979
all 4980
v n37
* 4982 289
+ 287 4983
* 4939 306
+ 4984 4985
* 4982 288
* 4939 302
+ 4987 4988
= 4986 4989
* 4982 133
+ 307 4991
* 4939 17
+ 4992 4993
* 4982 308
* 4939 118
+ 4995 4996
= 4994 4997
* 4982 457
+ 1 4999
* 4939 461
+ 5000 5001
* 4982 452
* 4939 459
+ 5003 5004
= 5002 5005
imp 378 5006
imp 4998 5007
imp 4990 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
all 5015
all 5016
all 5017
all 5018
all 5019
v n38
* 5021 289
+ 287 5022
+ 5023 1812
* 5021 288
+ 5025 1815
= 5024 5026
* 5021 133
+ 307 5028
+ 5029 1820
* 5021 308
+ 5031 1823
= 5030 5032
* 5021 457
+ 1 5034
+ 5035 1828
* 5021 452
+ 5037 1831
= 5036 5038
imp 378 5039
imp 5033 5040
imp 5027 5041
all 5042
all 5043
all 5044
all 5045
all 5046
all 5047
all 5048
all 5049
all 5050
all 5051
all 5052
all 5053
spec 1849 3469 2092
spec 5054 3415 5055
spec 5020 287 5056
spec 4981 288 5057
spec 4938 289 5058
spec 4895 302 5059
spec 4853 306 5060
spec 4811 307 5061
spec 4768 308 5062
spec 4726 133 5063
spec 4684 118 5064
spec 4644 17 5065
spec 4609 5 5066
spec 4575 1 5067
+ 1 4512
+ 5069 3474
= 5070 4517
= 1 283
= 1 380
refl 384
law 5074
subst 5073 384 287 2092 5075
refl 287
law 5077
subst 5072 287 384 5076 5078
+ 380 4512
+ 5080 3474
+ 3588 4516
= 5081 5082
= 1 287
= 1 384
refl 385
law 5086
subst 5085 385 288 2092 5087
refl 288
law 5089
subst 5084 288 385 5088 5090
+ 380 3588
+ 5092 3474
* 3523 384
+ 5094 4516
= 5093 5095
= 1 288
= 1 385
refl 386
law 5099
subst 5098 386 289 2092 5100
refl 289
law 5102
subst 5097 289 386 5101 5103
* 3523 385
+ 380 5105
+ 5106 3474
+ 5094 3534
= 5107 5108
= 1 289
= 1 386
refl 396
law 5112
subst 5111 396 302 2092 5113
refl 302
law 5115
subst 5110 302 396 5114 5116
+ 5106 3534
* 3469 386
+ 5094 5119
= 5118 5120
= 1 302
= 1 396
refl 266
law 5124
subst 5123 266 306 2092 5125
refl 306
law 5127
subst 5122 306 266 5126 5128
subst 5121 266 306 5129 2092
subst 5109 396 302 5117 5130
subst 5096 386 289 5104 5131
subst 5083 385 288 5091 5132
subst 5071 384 287 5079 5133
mp 4541 5068 5134
+ 1 3580
+ 5136 3482
= 5137 4559
= 1 306
= 1 266
refl 270
law 5141
subst 5140 270 307 2092 5142
refl 307
law 5144
subst 5139 307 270 5143 5145
+ 266 3580
+ 5147 3482
+ 3588 4550
= 5148 5149
= 1 307
= 1 270
refl 271
law 5153
subst 5152 271 308 2092 5154
refl 308
law 5156
subst 5151 308 271 5155 5157
+ 266 3588
+ 5159 3482
* 3523 270
+ 5161 4550
= 5160 5162
= 1 308
= 1 271
refl 272
law 5166
subst 5165 272 133 2092 5167
refl 133
law 5169
subst 5164 133 272 5168 5170
* 3523 271
+ 266 5172
+ 5173 3482
+ 5161 3534
= 5174 5175
= 1 133
= 1 272
refl 282
law 5179
subst 5178 282 118 2092 5180
refl 118
law 5182
subst 5177 118 282 5181 5183
+ 5173 3534
* 3469 272
+ 5161 5186
= 5185 5187
= 1 118
= 1 282
refl 283
law 5191
subst 5190 283 17 2092 5192
refl 17
law 5194
subst 5189 17 283 5193 5195
subst 5188 283 17 5196 2092
subst 5176 282 118 5184 5197
subst 5163 272 133 5171 5198
subst 5150 271 308 5158 5199
subst 5138 270 307 5146 5200
mp 4554 5135 5201
mp 378 5202 2092
mp 4536 2092 5203
mp 4541 5204 5134
intro 5205
mp 4544 4549 5206
intro 5207
mp 4547 4548 5208
intro 5209
mp 4527 4528 5210
intro 5211
mp 4466 4467 5212
intro 5213
mp 4409 4410 5214
intro 5215
mp 4353 4354 5216
intro 5217
mp 4293 4294 5218
intro 5219
mp 4240 4241 5220
intro 5221
mp 4187 4188 5222
intro 5223
mp 4137 4138 5224
intro 5225
mp 4004 4091 5226
intro 5227
intro 5228
mp 1589 2092 2092
intro 5230
intro 5231
mp 4065 2092 5232
intro 5233
dne 5234
mp 1589 5229 5235
intro 5236
mp 1588 2092 2092
intro 5238
intro 5239
mp 4065 2092 5240
intro 5241
dne 5242
mp 1588 5237 5243
intro 5244
mp 4066 2092 2092
intro 5246
intro 5247
mp 4068 2092 5248
intro 5249
dne 5250
mp 4066 5245 5251
intro 5252
mp 1587 2092 2092
intro 5254
intro 5255
mp 4068 2092 5256
intro 5257
dne 5258
mp 1587 5253 5259
intro 5260
mp 4069 2092 2092
intro 5262
intro 5263
mp 4071 2092 5264
intro 5265
dne 5266
mp 4069 5261 5267
intro 5268
mp 1586 2092 2092
intro 5270
intro 5271
mp 4071 2092 5272
intro 5273
dne 5274
mp 1586 5269 5275
intro 5276
mp 4072 2092 2092
intro 5278
intro 5279
mp 4074 2092 5280
intro 5281
dne 5282
mp 4072 5277 5283
intro 5284
mp 1585 2092 2092
intro 5286
intro 5287
mp 4074 2092 5288
intro 5289
dne 5290
mp 1585 5285 5291
intro 5292
mp 4075 2092 2092
intro 5294
intro 5295
mp 4077 2092 5296
intro 5297
dne 5298
mp 4075 5293 5299
intro 5300
mp 1584 2092 2092
intro 5302
intro 5303
mp 4077 2092 5304
intro 5305
dne 5306
mp 1584 5301 5307
intro 5308
mp 4078 2092 2092
intro 5310
intro 5311
mp 4080 2092 5312
intro 5313
dne 5314
mp 4078 5309 5315
intro 5316
mp 1583 2092 2092
intro 5318
intro 5319
mp 4080 2092 5320
intro 5321
dne 5322
mp 1583 5317 5323
intro 5324
mp 4081 2092 2092
intro 5326
intro 5327
mp 4083 2092 5328
intro 5329
dne 5330
mp 4081 5325 5331
intro 5332
mp 1582 2092 2092
intro 5334
intro 5335
mp 4083 2092 5336
intro 5337
dne 5338
mp 1582 5333 5339
intro 5340
mp 4084 2092 2092
intro 5342
intro 5343
mp 4086 2092 5344
intro 5345
dne 5346
mp 4084 5341 5347
intro 5348
mp 4063 2092 2092
intro 5350
intro 5351
mp 4086 2092 5352
intro 5353
dne 5354
mp 4063 5349 5355
intro 5356
mp 4087 2092 2092
intro 5358
intro 5359
mp 4089 2092 5360
intro 5361
dne 5362
mp 4087 5357 5363
intro 5364
mp 4062 2092 2092
intro 5366
intro 5367
mp 4089 2092 5368
intro 5369
dne 5370
mp 4062 5365 5371
intro 5372
+ 384 385
* 5374 5374
+ 5375 384
+ 386 399
* 5377 5377
+ 5378 386
+ 5376 5379
* 5380 5380
+ 5381 5376
+ 272 286
* 5383 5383
+ 5384 272
+ 1487 5385
* 5386 5386
+ 5387 1487
+ 5382 5388
* 5389 5389
+ 5390 5382
= 5391 426
+ 380 384
* 5393 5393
+ 5394 380
+ 385 1484
* 5396 5396
+ 5397 385
+ 5395 5398
* 5399 5399
+ 5400 5395
+ 266 270
* 5402 5402
+ 5403 266
+ 271 1496
* 5405 5405
+ 5406 271
+ 5404 5407
* 5408 5408
+ 5409 5404
+ 5401 5410
* 5411 5411
+ 5412 5401
+ 288 1508
* 5414 5414
+ 5415 288
+ 4490 5416
* 5417 5417
+ 5418 4490
+ 306 307
* 5420 5420
+ 5421 306
* 134 134
+ 5423 133
+ 308 5424
* 5425 5425
+ 5426 308
+ 5422 5427
* 5428 5428
+ 5429 5422
+ 5419 5430
* 5431 5431
+ 5432 5419
= 5413 5433
= 380 283
= 282 1
imp 5436 89
imp 1587 5437
imp 5438 89
imp 5439 89
imp 1586 5440
imp 5441 89
imp 5442 89
imp 1585 5443
imp 5444 89
imp 5445 89
imp 1584 5446
imp 5447 89
imp 5448 89
imp 1583 5449
imp 5450 89
imp 5451 89
imp 1582 5452
imp 5453 89
imp 5454 89
imp 4063 5455
imp 5456 89
imp 5457 89
imp 4062 5458
imp 5459 89
imp 5460 89
imp 5435 5461
imp 5462 89
imp 5434 5463
+ 307 248
* 5465 5465
+ 5466 307
+ 411 5467
* 5468 5468
+ 5469 411
+ 298 5470
* 5471 5471
+ 5472 298
= 405 5473
= 379 282
= 271 5
= 272 1
imp 5477 89
imp 5476 5478
imp 5479 89
imp 5480 89
imp 1585 5481
imp 5482 89
imp 5483 89
imp 1584 5484
imp 5485 89
imp 5486 89
imp 1583 5487
imp 5488 89
imp 5489 89
imp 1582 5490
imp 5491 89
imp 5492 89
imp 4063 5493
imp 5494 89
imp 5495 89
imp 4062 5496
imp 5497 89
imp 5498 89
imp 5435 5499
imp 5500 89
imp 5501 89
imp 5475 5502
imp 5503 89
imp 5474 5504
all 5505
+ 3415 379
* 5507 5507
+ 5508 3415
+ 380 5376
* 5510 5510
+ 5511 380
+ 5509 5512
* 5513 5513
+ 5514 5509
+ 5515 1493
* 5516 5516
+ 5517 5515
+ 1508 320
* 5519 5519
+ 5520 1508
+ 1502 5521
* 5522 5522
+ 5523 1502
= 5518 5524
= 3415 272
= 266 17
= 270 5
= 271 1
imp 5529 89
imp 5528 5530
imp 5531 89
imp 5532 89
imp 5527 5533
imp 5534 89
imp 5535 89
imp 1583 5536
imp 5537 89
imp 5538 89
imp 1582 5539
imp 5540 89
imp 5541 89
imp 4063 5542
imp 5543 89
imp 5544 89
imp 4062 5545
imp 5546 89
imp 5547 89
imp 5435 5548
imp 5549 89
imp 5550 89
imp 5475 5551
imp 5552 89
imp 5553 89
imp 5526 5554
imp 5555 89
imp 5525 5556
all 5557
all 5558
+ 3469 3415
* 5560 5560
+ 5561 3469
+ 379 5395
* 5563 5563
+ 5564 379
+ 5562 5565
* 5566 5566
+ 5567 5562
+ 396 5404
* 5569 5569
+ 5570 396
+ 389 5571
* 5572 5572
+ 5573 389
+ 5568 5574
* 5575 5575
+ 5576 5568
+ 282 4490
* 5578 5578
+ 5579 282
+ 275 5580
* 5581 5581
+ 5582 275
+ 288 118
* 5584 5584
+ 5585 288
+ 5586 320
* 5587 5587
+ 5588 5586
+ 5583 5589
* 5590 5590
+ 5591 5583
= 5577 5592
= 3469 271
= 386 118
= 396 17
= 266 5
= 270 1
imp 5598 89
imp 5597 5599
imp 5600 89
imp 5601 89
imp 5596 5602
imp 5603 89
imp 5604 89
imp 5595 5605
imp 5606 89
imp 5607 89
imp 4063 5608
imp 5609 89
imp 5610 89
imp 4062 5611
imp 5612 89
imp 5613 89
imp 5435 5614
imp 5615 89
imp 5616 89
imp 5475 5617
imp 5618 89
imp 5619 89
imp 5526 5620
imp 5621 89
imp 5622 89
imp 5594 5623
imp 5624 89
imp 5593 5625
all 5626
all 5627
all 5628
+ 3523 3469
* 5630 5630
+ 5631 3523
+ 3415 383
* 5633 5633
+ 5634 3415
+ 5632 5635
* 5636 5636
+ 5637 5632
+ 5638 5382
* 5639 5639
+ 5640 5638
+ 5388 323
* 5642 5642
+ 5643 5388
= 5641 5644
= 3523 270
= 384 133
= 385 118
= 386 17
= 396 5
= 266 1
imp 5651 89
imp 5650 5652
imp 5653 89
imp 5654 89
imp 5649 5655
imp 5656 89
imp 5657 89
imp 5648 5658
imp 5659 89
imp 5660 89
imp 5647 5661
imp 5662 89
imp 5663 89
imp 5435 5664
imp 5665 89
imp 5666 89
imp 5475 5667
imp 5668 89
imp 5669 89
imp 5526 5670
imp 5671 89
imp 5672 89
imp 5594 5673
imp 5674 89
imp 5675 89
imp 5646 5676
imp 5677 89
imp 5645 5678
all 5679
all 5680
all 5681
all 5682
+ 3577 3523
* 5684 5684
+ 5685 3577
+ 3469 5509
* 5687 5687
+ 5688 3469
+ 5686 5689
* 5690 5690
+ 5691 5686
+ 5692 5401
* 5693 5693
+ 5694 5692
+ 272 308
* 5696 5696
+ 5697 272
+ 271 5698
* 5699 5699
+ 5700 271
+ 5404 5701
* 5702 5702
+ 5703 5404
+ 5704 323
* 5705 5705
+ 5706 5704
= 5695 5707
= 3577 266
= 379 308
= 380 133
= 384 118
= 385 17
= 386 5
= 396 1
imp 5715 89
imp 5714 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 89
imp 5712 5722
imp 5723 89
imp 5724 89
imp 5711 5725
imp 5726 89
imp 5727 89
imp 5710 5728
imp 5729 89
imp 5730 89
imp 5526 5731
imp 5732 89
imp 5733 89
imp 5594 5734
imp 5735 89
imp 5736 89
imp 5646 5737
imp 5738 89
imp 5739 89
imp 5709 5740
imp 5741 89
imp 5708 5742
all 5743
all 5744
all 5745
all 5746
all 5747
+ 3631 3577
* 5749 5749
+ 5750 3631
+ 3523 5562
* 5752 5752
+ 5753 3523
+ 5751 5754
* 5755 5755
+ 5756 5751
+ 5757 395
* 5758 5758
+ 5759 5757
+ 270 311
* 5761 5761
+ 5762 270
+ 399 5763
* 5764 5764
+ 5765 399
+ 5766 323
* 5767 5767
+ 5768 5766
= 5760 5769
= 3631 396
= 3469 307
= 3415 308
= 379 133
= 380 118
= 384 17
= 385 5
= 386 1
imp 5778 89
imp 5777 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 89
imp 5775 5785
imp 5786 89
imp 5787 89
imp 5774 5788
imp 5789 89
imp 5790 89
imp 5773 5791
imp 5792 89
imp 5793 89
imp 5772 5794
imp 5795 89
imp 5796 89
imp 5646 5797
imp 5798 89
imp 5799 89
imp 5709 5800
imp 5801 89
imp 5802 89
imp 5771 5803
imp 5804 89
imp 5770 5805
all 5806
all 5807
all 5808
all 5809
all 5810
all 5811
+ 3685 3631
* 5813 5813
+ 5814 3685
+ 3577 5632
* 5816 5816
+ 5817 3577
+ 5815 5818
* 5819 5819
+ 5820 5815
+ 5821 5515
* 5822 5822
+ 5823 5821
+ 1484 314
* 5825 5825
+ 5826 1484
+ 5827 323
* 5828 5828
+ 5829 5827
= 5824 5830
= 3685 386
= 3577 306
= 3523 307
= 3469 308
= 3415 133
= 379 118
= 380 17
= 384 5
= 385 1
imp 5840 89
imp 5839 5841
imp 5842 89
imp 5843 89
imp 5838 5844
imp 5845 89
imp 5846 89
imp 5837 5847
imp 5848 89
imp 5849 89
imp 5836 5850
imp 5851 89
imp 5852 89
imp 5835 5853
imp 5854 89
imp 5855 89
imp 5834 5856
imp 5857 89
imp 5858 89
imp 5833 5859
imp 5860 89
imp 5861 89
imp 5771 5862
imp 5863 89
imp 5864 89
imp 5832 5865
imp 5866 89
imp 5831 5867
all 5868
all 5869
all 5870
all 5871
all 5872
all 5873
all 5874
+ 3739 3685
* 5876 5876
+ 5877 3739
+ 3631 5686
* 5879 5879
+ 5880 3631
+ 5878 5881
* 5882 5882
+ 5883 5878
+ 5884 5568
* 5885 5885
+ 5886 5884
+ 385 302
* 5888 5888
+ 5889 385
+ 5890 314
* 5891 5891
+ 5892 5890
+ 5893 323
* 5894 5894
+ 5895 5893
= 5887 5896
= 3739 385
= 3685 302
= 3631 306
= 3577 307
= 3523 308
= 3469 133
= 3415 118
= 379 17
= 380 5
= 384 1
imp 5907 89
imp 5906 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
imp 5913 89
imp 5904 5914
imp 5915 89
imp 5916 89
imp 5903 5917
imp 5918 89
imp 5919 89
imp 5902 5920
imp 5921 89
imp 5922 89
imp 5901 5923
imp 5924 89
imp 5925 89
imp 5900 5926
imp 5927 89
imp 5928 89
imp 5899 5929
imp 5930 89
imp 5931 89
imp 5898 5932
imp 5933 89
imp 5897 5934
all 5935
all 5936
all 5937
all 5938
all 5939
all 5940
all 5941
all 5942
+ 3793 3739
* 5944 5944
+ 5945 3793
+ 3685 5751
* 5947 5947
+ 5948 3685
+ 5946 5949
* 5950 5950
+ 5951 5946
+ 5952 5638
* 5953 5953
+ 5954 5952
= 5955 1514
= 3793 289
= 3739 302
= 3685 306
= 3631 307
= 3577 308
= 3523 133
= 3469 118
= 3415 17
= 379 5
= 380 1
imp 5966 89
imp 5965 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
imp 5972 89
imp 5963 5973
imp 5974 89
imp 5975 89
imp 5962 5976
imp 5977 89
imp 5978 89
imp 5961 5979
imp 5980 89
imp 5981 89
imp 5960 5982
imp 5983 89
imp 5984 89
imp 5959 5985
imp 5986 89
imp 5987 89
imp 5958 5988
imp 5989 89
imp 5990 89
imp 5957 5991
imp 5992 89
imp 5956 5993
all 5994
all 5995
all 5996
all 5997
all 5998
all 5999
all 6000
all 6001
all 6002
+ 3847 3793
* 6004 6004
+ 6005 3847
+ 3739 5815
* 6007 6007
+ 6008 3739
+ 6006 6009
* 6010 6010
+ 6011 6006
+ 3415 288
* 6013 6013
+ 6014 3415
+ 3469 6015
* 6016 6016
+ 6017 3469
+ 5686 6018
* 6019 6019
+ 6020 5686
+ 6012 6021
* 6022 6022
+ 6023 6012
= 6024 1514
= 3847 289
= 3793 302
= 3739 306
= 3685 307
= 3631 308
= 3577 133
= 3523 118
= 3469 17
= 3415 5
imp 6034 1592
imp 6035 89
imp 6036 89
imp 6033 6037
imp 6038 89
imp 6039 89
imp 6032 6040
imp 6041 89
imp 6042 89
imp 6031 6043
imp 6044 89
imp 6045 89
imp 6030 6046
imp 6047 89
imp 6048 89
imp 6029 6049
imp 6050 89
imp 6051 89
imp 6028 6052
imp 6053 89
imp 6054 89
imp 6027 6055
imp 6056 89
imp 6057 89
imp 6026 6058
imp 6059 89
imp 6025 6060
all 6061
all 6062
all 6063
all 6064
all 6065
all 6066
all 6067
all 6068
all 6069
all 6070
+ 3901 3847
* 6072 6072
+ 6073 3901
+ 3793 5878
* 6075 6075
+ 6076 3793
+ 6074 6077
* 6078 6078
+ 6079 6074
+ 3523 408
* 6081 6081
+ 6082 3523
+ 5751 6083
* 6084 6084
+ 6085 5751
+ 6080 6086
* 6087 6087
+ 6088 6080
= 6089 1514
= 3901 289
= 3847 302
= 3793 306
= 3739 307
= 3685 308
= 3631 133
= 3577 118
= 3523 17
imp 6098 1595
imp 6099 89
imp 6100 89
imp 6097 6101
imp 6102 89
imp 6103 89
imp 6096 6104
imp 6105 89
imp 6106 89
imp 6095 6107
imp 6108 89
imp 6109 89
imp 6094 6110
imp 6111 89
imp 6112 89
imp 6093 6113
imp 6114 89
imp 6115 89
imp 6092 6116
imp 6117 89
imp 6118 89
imp 6091 6119
imp 6120 89
imp 6090 6121
all 6122
all 6123
all 6124
all 6125
all 6126
all 6127
all 6128
all 6129
all 6130
all 6131
all 6132
+ 3955 3901
* 6134 6134
+ 6135 3955
+ 3847 5946
* 6137 6137
+ 6138 3847
+ 6136 6139
* 6140 6140
+ 6141 6136
+ 5815 1499
* 6143 6143
+ 6144 5815
+ 6142 6145
* 6146 6146
+ 6147 6142
= 6148 1514
= 3955 289
= 3901 302
= 3847 306
= 3793 307
= 3739 308
= 3685 133
= 3631 118
imp 6156 1598
imp 6157 89
imp 6158 89
imp 6155 6159
imp 6160 89
imp 6161 89
imp 6154 6162
imp 6163 89
imp 6164 89
imp 6153 6165
imp 6166 89
imp 6167 89
imp 6152 6168
imp 6169 89
imp 6170 89
imp 6151 6171
imp 6172 89
imp 6173 89
imp 6150 6174
imp 6175 89
imp 6149 6176
all 6177
all 6178
all 6179
all 6180
all 6181
all 6182
all 6183
all 6184
all 6185
all 6186
all 6187
all 6188
+ 4009 3955
* 6190 6190
+ 6191 4009
+ 3901 6006
* 6193 6193
+ 6194 3901
+ 6192 6195
* 6196 6196
+ 6197 6192
+ 3739 282
* 6199 6199
+ 6200 3739
+ 6201 1499
* 6202 6202
+ 6203 6201
+ 6198 6204
* 6205 6205
+ 6206 6198
= 6207 1514
= 4009 289
= 3955 302
= 3901 306
= 3847 307
= 3793 308
= 3739 133
imp 6214 1601
imp 6215 89
imp 6216 89
imp 6213 6217
imp 6218 89
imp 6219 89
imp 6212 6220
imp 6221 89
imp 6222 89
imp 6211 6223
imp 6224 89
imp 6225 89
imp 6210 6226
imp 6227 89
imp 6228 89
imp 6209 6229
imp 6230 89
imp 6208 6231
all 6232
all 6233
all 6234
all 6235
all 6236
all 6237
all 6238
all 6239
all 6240
all 6241
all 6242
all 6243
all 6244
+ 4939 4009
* 6246 6246
+ 6247 4939
+ 3955 6074
* 6249 6249
+ 6250 3955
+ 6248 6251
* 6252 6252
+ 6253 6248
+ 6254 1502
* 6255 6255
+ 6256 6254
= 6257 1514
= 4939 289
= 4009 302
= 3955 306
= 3901 307
= 3847 308
imp 6263 1604
imp 6264 89
imp 6265 89
imp 6262 6266
imp 6267 89
imp 6268 89
imp 6261 6269
imp 6270 89
imp 6271 89
imp 6260 6272
imp 6273 89
imp 6274 89
imp 6259 6275
imp 6276 89
imp 6258 6277
all 6278
all 6279
all 6280
all 6281
all 6282
all 6283
all 6284
all 6285
all 6286
all 6287
all 6288
all 6289
all 6290
all 6291
+ 4982 4939
* 6293 6293
+ 6294 4982
+ 3955 271
* 6296 6296
+ 6297 3955
+ 4009 6298
* 6299 6299
+ 6300 4009
+ 6295 6301
* 6302 6302
+ 6303 6295
+ 6304 1502
* 6305 6305
+ 6306 6304
= 6307 1514
= 4982 289
= 4939 302
= 4009 306
= 3955 307
imp 6312 1607
imp 6313 89
imp 6314 89
imp 6311 6315
imp 6316 89
imp 6317 89
imp 6310 6318
imp 6319 89
imp 6320 89
imp 6309 6321
imp 6322 89
imp 6308 6323
all 6324
all 6325
all 6326
all 6327
all 6328
all 6329
all 6330
all 6331
all 6332
all 6333
all 6334
all 6335
all 6336
all 6337
all 6338
+ 5021 4982
* 6340 6340
+ 6341 5021
+ 4939 1487
* 6343 6343
+ 6344 4939
+ 6342 6345
* 6346 6346
+ 6347 6342
+ 6348 1502
* 6349 6349
+ 6350 6348
= 6351 1514
= 5021 289
= 4982 302
= 4939 306
imp 6355 1610
imp 6356 89
imp 6357 89
imp 6354 6358
imp 6359 89
imp 6360 89
imp 6353 6361
imp 6362 89
imp 6352 6363
all 6364
all 6365
all 6366
all 6367
all 6368
all 6369
all 6370
all 6371
all 6372
all 6373
all 6374
all 6375
all 6376
all 6377
all 6378
all 6379
v n39
+ 6381 5021
* 6382 6382
+ 6383 6381
+ 6384 1490
* 6385 6385
+ 6386 6384
+ 6387 1502
* 6388 6388
+ 6389 6387
= 6390 1514
= 6381 289
= 5021 302
imp 6393 1613
imp 6394 89
imp 6395 89
imp 6392 6396
imp 6397 89
imp 6391 6398
all 6399
all 6400
all 6401
all 6402
all 6403
all 6404
all 6405
all 6406
all 6407
all 6408
all 6409
all 6410
all 6411
all 6412
all 6413
all 6414
all 6415
v n40
+ 6417 396
* 6418 6418
+ 6419 6417
+ 6420 1490
* 6421 6421
+ 6422 6420
+ 6423 1502
* 6424 6424
+ 6425 6423
= 6426 1514
= 6417 289
imp 6428 1616
imp 6429 89
imp 6427 6430
all 6431
all 6432
all 6433
all 6434
all 6435
all 6436
all 6437
all 6438
all 6439
all 6440
all 6441
all 6442
all 6443
all 6444
all 6445
all 6446
all 6447
all 6448
spec 1638 384 2092
spec 6449 385 6450
spec 6416 386 6451
spec 6380 396 6452
spec 6339 266 6453
spec 6292 270 6454
spec 6245 271 6455
spec 6189 272 6456
spec 6133 282 6457
spec 6071 283 6458
spec 6003 287 6459
spec 5943 288 6460
spec 5875 289 6461
spec 5812 302 6462
spec 5748 306 6463
spec 5683 307 6464
spec 5629 308 6465
spec 5559 133 6466
spec 5506 118 6467
spec 5464 17 6468
= 5413 1
= 1 3415
refl 379
law 6472
subst 6471 379 5391 2092 6473
subst 6470 379 426 2092 6474
mp 5392 6469 6475
mp 4090 5373 6476
intro 6477
mp 378 2092 2092
intro 6479
intro 6480
mp 476 2092 6481
intro 6482
dne 6483
mp 378 6478 6484
intro 6485
mp 368 2092 2092
intro 6487
intro 6488
mp 476 2092 6489
intro 6490
dne 6491
mp 368 6486 6492
intro 6493
mp 477 2092 2092
intro 6495
intro 6496
mp 3374 2092 6497
intro 6498
dne 6499
mp 477 6494 6500
intro 6501
intro 4549
intro 6503
mp 3374 2092 6504
intro 6505
dne 6506
mp 3373 6502 6507
intro 6508
mp 3375 2092 2092
intro 6510
intro 6511
mp 3377 2092 6512
intro 6513
dne 6514
mp 3375 6509 6515
intro 6516
mp 3372 2092 2092
intro 6518
intro 6519
mp 3377 2092 6520
intro 6521
dne 6522
mp 3372 6517 6523
intro 6524
mp 3378 6525 2092
mp 4061 2092 6526
intro 6527
gen 6528
mp 3380 2092 6529
intro 6530
dne 6531
mp 4007 2092 6532
intro 6533
gen 6534
mp 3383 2092 6535
intro 6536
dne 6537
mp 3953 2092 6538
intro 6539
gen 6540
mp 3386 2092 6541
intro 6542
dne 6543
mp 3899 2092 6544
intro 6545
gen 6546
mp 3389 2092 6547
intro 6548
dne 6549
mp 3845 2092 6550
intro 6551
gen 6552
mp 3392 2092 6553
intro 6554
dne 6555
mp 3791 2092 6556
intro 6557
gen 6558
mp 3395 2092 6559
intro 6560
dne 6561
mp 3737 2092 6562
intro 6563
gen 6564
mp 3398 2092 6565
intro 6566
dne 6567
mp 3683 2092 6568
intro 6569
gen 6570
mp 3401 2092 6571
intro 6572
dne 6573
mp 3629 2092 6574
intro 6575
gen 6576
mp 3404 2092 6577
intro 6578
dne 6579
mp 3575 2092 6580
intro 6581
gen 6582
mp 3407 2092 6583
intro 6584
dne 6585
mp 3521 2092 6586
intro 6587
gen 6588
mp 3410 2092 6589
intro 6590
dne 6591
mp 3467 2092 6592
intro 6593
gen 6594
mp 3413 2092 6595
intro 6596
dne 6597
intro 6598
mp 1867 2092 2092
intro 6600
intro 6601
mp 1869 2092 6602
intro 6603
dne 6604
mp 1867 6599 6605
intro 6606
mp 1859 2092 2092
intro 6608
intro 6609
mp 1869 2092 6610
intro 6611
dne 6612
mp 1859 6607 6613
intro 6614
mp 1870 2092 2092
intro 6616
intro 6617
mp 1872 2092 6618
intro 6619
dne 6620
mp 1870 6615 6621
intro 6622
mp 1851 2092 2092
intro 6624
intro 6625
mp 1872 2092 6626
intro 6627
dne 6628
mp 1851 6623 6629
intro 6630
mp 1873 6631 2092
mp 3371 2092 6632
intro 6633
gen 6634
mp 1875 2092 6635
intro 6636
dne 6637
mp 3318 2092 6638
intro 6639
gen 6640
mp 1878 2092 6641
intro 6642
dne 6643
mp 3265 2092 6644
intro 6645
gen 6646
mp 1881 2092 6647
intro 6648
dne 6649
mp 3232 2092 6650
intro 6651
gen 6652
mp 1884 2092 6653
intro 6654
dne 6655
mp 3179 2092 6656
intro 6657
gen 6658
mp 1887 2092 6659
intro 6660
dne 6661
mp 3126 2092 6662
intro 6663
gen 6664
mp 1890 2092 6665
intro 6666
dne 6667
mp 3079 2092 6668
intro 6669
gen 6670
mp 1893 2092 6671
intro 6672
dne 6673
mp 2921 2092 6674
intro 6675
gen 6676
mp 1896 2092 6677
intro 6678
dne 6679
mp 2889 2092 6680
intro 6681
gen 6682
mp 1899 2092 6683
intro 6684
dne 6685
mp 2031 2092 6686
intro 6687
gen 6688
mp 1902 2092 6689
intro 6690
dne 6691
intro 6692
intro 6693
gen 6694
gen 6695
gen 6696
gen 6697
mp 1942 3046 6698
intro 6699
* 272 4474
+ 5 6701
* 282 4478
+ 6702 6703
= 6704 1
+ 1818 1820
+ 1 6706
* 5 1816
+ 6707 6708
+ 2174 1864
+ 5 6710
* 272 287
+ 6712 1810
* 17 6713
+ 6711 6714
= 6715 1
* 5 1813
+ 6707 6717
* 272 288
+ 283 6719
+ 6720 1856
* 17 6721
+ 6711 6722
= 6723 1
+ 1810 1812
* 5 6725
+ 6706 6726
+ 374 6727
+ 1820 5
+ 6719 1856
* 17 6730
+ 6710 6731
+ 6729 6732
= 6733 1
+ 307 6727
+ 306 6732
= 6736 1
+ 1821 6726
+ 306 2174
+ 6739 1864
+ 6740 6731
= 6741 1
+ 1824 6726
+ 2177 1818
+ 6744 6731
= 6745 1
* 306 283
* 5 6747
* 289 282
* 5 6749
+ 4416 4295
+ 6750 6751
+ 6748 6752
* 272 4469
* 282 4476
+ 6754 6755
= 1 6756
= 6756 1
+ 6750 4295
+ 6748 4416
+ 6759 6760
* 288 272
* 17 6762
+ 6763 4242
* 302 282
* 17 6765
+ 6766 4360
+ 6764 6767
= 6768 1
+ 6748 6751
+ 6750 6770
+ 6766 1
+ 6763 6772
+ 6763 1
+ 6766 6774
= 6773 6775
* 287 271
* 118 6777
+ 6778 8
+ 6778 1
+ 5 6780
= 6779 6781
all 6782
spec 34 6750 2092
spec 6783 6748 6784
spec 6776 6751 6785
+ 4295 6760
+ 6750 6787
+ 4242 6767
+ 6763 6789
= 6790 6774
= 6789 1
+ 4295 4416
+ 6748 6793
+ 4242 4360
+ 6766 6795
= 6796 6772
+ 4242 1
+ 1 4242
= 6798 6799
spec 15 4295 2092
spec 6800 4416 6801
refl 6794
law 6803
subst 6797 6793 6751 6802 6804
+ 4242 6772
+ 6766 6798
= 6806 6807
+ 4189 8
+ 4189 1
+ 5 6810
= 6809 6811
all 6812
spec 34 4295 2092
spec 6813 6748 6814
spec 6808 4416 6815
subst 6792 6794 6770 6805 6816
refl 6788
law 6818
subst 6791 6787 6770 6817 6819
+ 6764 1
+ 6763 6798
= 6821 6822
+ 6778 5
+ 6824 1
= 6825 6779
all 6826
spec 23 6750 2092
spec 6827 4295 6828
spec 6823 6760 6829
subst 6769 6788 6771 6820 6830
subst 6769 6771 6753 6786 6831
+ 6759 1831
+ 6764 6755
= 6834 6821
= 6755 1
+ 458 118
* 283 6837
+ 4475 133
* 282 6839
= 6840 1
* 283 458
+ 6842 1823
* 282 4475
+ 6844 1818
= 6845 1
+ 6748 1823
+ 6766 1818
= 6848 6772
* 1 282
= 1990 6850
spec 66 283 2092
spec 6851 118 6852
refl 6847
law 6854
subst 6849 1823 4416 6853 6855
+ 1 1818
= 6845 6857
= 6844 1
* 5 1812
* 17 1856
= 6861 70
spec 6851 306 6852
refl 6860
law 6864
subst 6862 1812 6747 6863 6865
* 4594 306
* 17 282
* 6868 1
* 17 1990
= 6869 6870
* 154 1
* 118 59
= 6872 6873
all 6874
spec 86 5 2092
spec 6875 283 6876
spec 6871 306 6877
* 1865 306
* 1860 302
* 1 302
= 6880 6881
spec 6851 5 6852
refl 6879
law 6884
subst 6882 1865 4594 6883 6885
= 1 6880
* 1860 1
* 282 70
= 6888 6889
* 2185 1
* 272 59
= 6891 6892
all 6893
spec 86 283 2092
spec 6894 5 6895
spec 6890 306 6896
subst 6887 6879 6842 6897 6885
subst 6859 6879 6867 6886 6898
subst 6859 6867 6860 6878 6899
subst 6859 6860 6748 6866 6900
refl 6843
law 6902
subst 6858 6842 6748 6901 6903
subst 6846 6847 6760 6856 6904
+ 4475 1
* 282 6906
+ 6844 1990
= 6907 6908
* 272 8
+ 2185 2182
= 6910 6911
all 6912
spec 74 283 2092
spec 6913 458 6914
spec 6909 118 6915
subst 6841 6843 6760 6905 6916
= 6755 1990
+ 1 133
= 134 6919
spec 15 118 2092
spec 6920 458 6921
refl 1831
law 6923
subst 6918 459 6837 6922 6924
subst 6836 6838 6760 6917 6925
refl 6833
law 6927
subst 6835 1831 6760 6926 6928
+ 1 6755
= 6756 6930
= 6754 1
+ 451 308
* 282 6933
+ 4468 307
* 272 6935
= 6936 1
* 282 451
+ 6938 1822
* 272 4468
+ 6940 2177
= 6941 1
+ 6750 1822
+ 6763 2177
= 6944 6774
* 1 272
= 2182 6946
spec 66 282 2092
spec 6947 308 6948
refl 6943
law 6950
subst 6945 1822 4295 6949 6951
+ 1 2177
= 6941 6953
= 6940 1
* 5 1810
* 17 6719
= 6957 70
spec 6947 289 6948
refl 6956
law 6960
subst 6958 1810 6749 6959 6961
* 4627 289
* 17 272
* 6964 1
* 17 2182
= 6965 6966
spec 6875 282 6876
spec 6967 289 6968
* 1993 289
* 1988 288
* 1 288
= 6971 6972
spec 6947 5 6948
refl 6970
law 6975
subst 6973 1993 4627 6974 6976
= 1 6971
* 1988 1
* 272 70
= 6979 6980
* 2271 1
* 271 59
= 6982 6983
all 6984
spec 86 282 2092
spec 6985 5 6986
spec 6981 289 6987
subst 6978 6970 6938 6988 6976
subst 6955 6970 6963 6977 6989
subst 6955 6963 6956 6969 6990
subst 6955 6956 6750 6962 6991
refl 6939
law 6993
subst 6954 6938 6750 6992 6994
subst 6942 6943 6759 6952 6995
+ 4468 1
* 272 6997
+ 6940 2182
= 6998 6999
* 271 8
+ 2271 2268
= 7001 7002
all 7003
spec 74 282 2092
spec 7004 451 7005
spec 7000 308 7006
subst 6937 6939 6759 6996 7007
= 6754 2182
+ 307 1
+ 1 307
= 7010 7011
spec 15 308 2092
spec 7012 451 7013
refl 1830
law 7015
subst 7009 452 6933 7014 7016
subst 6932 6934 6759 7008 7017
refl 1832
law 7019
subst 6931 1830 6759 7018 7020
subst 6758 6833 6761 6929 7021
subst 6758 6761 6753 6832 7022
subst 6757 1832 6753 7023 7020
+ 6748 6750
+ 6751 7025
+ 4360 4242
+ 6766 6763
+ 7027 7028
= 7029 1
+ 6748 6759
+ 4416 7031
+ 6766 6764
+ 4360 7033
= 7034 1
+ 4416 6759
+ 6748 7036
+ 4360 6764
+ 6766 7038
= 7039 6772
+ 4360 6774
+ 4360 1
+ 6763 7042
= 7041 7043
+ 4300 8
+ 4300 1
+ 5 7046
= 7045 7047
all 7048
spec 34 4416 2092
spec 7049 6750 7050
spec 7044 4295 7051
refl 7037
law 7053
subst 7040 7036 6752 7052 7054
+ 4360 6772
+ 6766 7042
= 7056 7057
spec 7049 6748 7050
spec 7058 6759 7059
subst 7035 7037 6753 7055 7060
+ 4295 7025
+ 4416 7062
+ 4242 7028
+ 4360 7064
= 7065 7042
= 7064 1
+ 4295 6750
+ 6748 7068
+ 4242 6763
+ 6766 7070
= 7071 6772
spec 6800 6750 6801
refl 7069
law 7074
subst 7072 7068 6759 7073 7075
spec 6808 6750 6815
subst 7067 7069 7031 7076 7077
refl 7063
law 7079
subst 7066 7062 7031 7078 7080
+ 7027 1
+ 4360 6798
= 7082 7083
+ 4300 5
+ 7085 1
= 7086 7045
all 7087
spec 23 4416 2092
spec 7088 4295 7089
spec 7084 7025 7090
subst 7030 7063 7032 7081 7091
subst 7030 7032 6753 7061 7092
+ 6751 6726
+ 7027 6731
= 7095 7082
= 6731 1
+ 6747 6749
* 5 7098
+ 6765 1
* 17 7100
+ 6766 70
= 7101 7102
* 118 8
+ 154 814
= 7104 7105
all 7106
spec 74 5 2092
spec 7107 6747 7108
spec 7103 6749 7109
= 6731 70
= 6730 1
+ 6749 6747
+ 6762 1
+ 1 6762
= 7114 7115
spec 15 6749 2092
spec 7116 6747 7117
+ 6749 1812
+ 6762 1856
= 7120 7114
refl 7119
law 7122
subst 7121 1812 6747 6863 7123
+ 1 1856
= 6730 7125
refl 6725
law 7127
subst 7126 1810 6749 6959 7128
subst 7112 7119 7113 7124 7129
subst 7112 7113 7098 7118 7130
refl 6726
law 7132
subst 7111 6725 7098 7131 7133
subst 7097 7099 7025 7110 7134
refl 7094
law 7136
subst 7096 6726 7025 7135 7137
+ 1 6731
= 6745 7139
= 6744 1
+ 4295 1823
+ 4242 1818
= 7143 6798
refl 7142
law 7145
subst 7144 1823 4416 6853 7146
= 6744 6857
refl 1824
law 7149
subst 7148 1822 4295 6949 7150
subst 7141 7142 6793 7147 7151
subst 7141 6793 6751 6802 7152
refl 6743
law 7154
subst 7140 1824 6751 7153 7155
subst 6746 7094 7026 7138 7156
subst 6746 7026 6753 7093 7157
subst 6746 6753 1832 7024 7158
= 7139 6745
= 1 6740
refl 1821
law 7162
subst 7161 1821 1824 2092 7163
subst 7160 1824 1821 7164 7155
subst 6742 6743 1832 7159 7165
* 17 283
+ 4360 307
+ 7167 7168
+ 6750 7169
+ 6748 7170
= 1 6741
+ 7169 7025
* 118 282
+ 4300 306
+ 7174 7175
+ 7176 7028
= 7177 1
+ 6750 7168
+ 6748 7179
+ 7167 7180
+ 6763 7175
+ 6766 7182
+ 7174 7183
= 7184 1
+ 7167 7179
+ 6748 7186
+ 7174 7182
+ 6766 7188
= 7189 6772
+ 7174 6774
+ 7174 1
+ 6763 7192
= 7191 7193
* 133 272
+ 7195 8
+ 7195 1
+ 5 7197
= 7196 7198
all 7199
spec 34 7167 2092
spec 7200 6750 7201
spec 7194 7168 7202
refl 7187
law 7204
subst 7190 7186 7170 7203 7205
+ 7174 6772
+ 6766 7192
= 7207 7208
spec 7200 6748 7201
spec 7209 7179 7210
subst 7185 7187 7171 7206 7211
+ 7168 7025
+ 7167 7213
+ 7175 7028
+ 7174 7215
= 7216 7192
= 7215 1
+ 6750 307
+ 6748 7219
+ 4360 7220
+ 6763 306
+ 6766 7222
+ 4300 7223
= 7224 1
+ 4360 7219
+ 6748 7226
+ 4300 7222
+ 6766 7228
= 7229 6772
+ 4300 6774
+ 6763 7046
= 7231 7232
+ 4247 8
+ 4247 1
+ 5 7235
= 7234 7236
all 7237
spec 34 4360 2092
spec 7238 6750 7239
spec 7233 307 7240
refl 7227
law 7242
subst 7230 7226 7179 7241 7243
+ 4300 6772
+ 6766 7046
= 7245 7246
spec 7238 6748 7239
spec 7247 7219 7248
subst 7225 7227 7180 7244 7249
+ 307 7025
+ 4360 7251
+ 306 7028
+ 4300 7253
= 7254 7046
= 7253 1
+ 307 6750
+ 6748 7257
+ 306 6763
+ 6766 7259
= 7260 6772
+ 306 1
+ 1 306
= 7262 7263
spec 15 307 2092
spec 7264 6750 7265
refl 7258
law 7267
subst 7261 7257 7219 7266 7268
+ 306 6772
+ 6766 7262
= 7270 7271
+ 302 8
+ 302 1
+ 5 7274
= 7273 7275
all 7276
spec 34 307 2092
spec 7277 6748 7278
spec 7272 6750 7279
subst 7256 7258 7220 7269 7280
refl 7252
law 7282
subst 7255 7251 7220 7281 7283
+ 7175 1
+ 4300 7262
= 7285 7286
+ 4247 5
+ 7288 1
= 7289 7234
all 7290
spec 23 4360 2092
spec 7291 307 7292
spec 7287 7025 7293
subst 7218 7252 7221 7284 7294
subst 7218 7221 7180 7250 7295
refl 7214
law 7297
subst 7217 7213 7180 7296 7298
+ 7176 1
+ 7174 7285
= 7300 7301
+ 7195 5
+ 7303 1
= 7304 7196
all 7305
spec 23 7167 2092
spec 7306 7168 7307
spec 7302 7025 7308
subst 7178 7214 7181 7299 7309
subst 7178 7181 7171 7212 7310
+ 7169 6726
+ 7176 6731
= 7313 7300
refl 7312
law 7315
subst 7314 6726 7025 7135 7316
= 6741 7139
= 6740 1
+ 7168 7167
+ 7175 7174
= 7321 1
+ 7167 307
+ 4360 7323
+ 4300 7192
+ 7174 7046
= 7325 7326
spec 7238 7167 7239
spec 7327 307 7328
+ 307 7167
+ 4360 7330
+ 306 7174
+ 4300 7332
= 7333 7046
spec 7264 7167 7265
refl 7331
law 7336
subst 7334 7330 7323 7335 7337
spec 7287 7167 7293
subst 7322 7331 7324 7338 7339
subst 7322 7324 7169 7329 7340
+ 7168 1820
+ 7175 1864
= 7343 7285
spec 6851 17 6852
refl 7342
law 7346
subst 7344 1820 7167 7345 7347
+ 1 1864
= 6740 7349
= 6739 1
+ 307 4360
spec 7264 4360 7265
= 6739 7262
spec 6947 133 6948
refl 1819
law 7356
subst 7354 1818 4360 7355 7357
subst 7351 7352 7168 7353 7358
subst 7350 1819 7168 7359 7163
subst 7319 7342 7320 7348 7360
subst 7319 7320 7169 7341 7361
refl 6738
law 7363
subst 7318 1821 7169 7362 7364
subst 6742 7312 7173 7317 7365
subst 6742 7173 7171 7311 7366
subst 7172 6738 7171 7367 7364
+ 7167 4360
+ 6750 7369
+ 6748 7370
+ 307 7371
+ 7174 4300
+ 6763 7373
+ 6766 7374
+ 306 7375
= 7376 1
+ 307 7370
+ 6748 7378
+ 306 7374
+ 6766 7380
= 7381 6772
= 7380 1
+ 307 7369
+ 6750 7384
+ 306 7373
+ 6763 7386
= 7387 6774
= 7386 1
+ 7167 7352
+ 306 4300
+ 7174 7391
= 7392 7192
refl 7390
law 7394
subst 7393 7352 7168 7353 7395
+ 306 7192
+ 7174 7262
= 7397 7398
spec 7277 7167 7278
spec 7399 4360 7400
subst 7389 7390 7169 7396 7401
refl 7385
law 7403
subst 7388 7384 7169 7402 7404
+ 306 6774
+ 6763 7262
= 7406 7407
spec 7277 6750 7278
spec 7408 7369 7409
subst 7383 7385 7170 7405 7410
refl 7379
law 7412
subst 7382 7378 7170 7411 7413
spec 7272 7370 7279
subst 7377 7379 7171 7414 7415
= 6736 7262
= 6732 1
+ 7369 7025
+ 7373 7028
= 7420 1
+ 6750 4360
+ 6748 7422
+ 7167 7423
+ 6763 4300
+ 6766 7425
+ 7174 7426
= 7427 1
+ 7167 7422
+ 6748 7429
+ 7174 7425
+ 6766 7431
= 7432 6772
spec 7194 4360 7202
refl 7430
law 7435
subst 7433 7429 7370 7434 7436
spec 7209 7422 7210
subst 7428 7430 7371 7437 7438
+ 4360 7025
+ 7167 7440
+ 4300 7028
+ 7174 7442
= 7443 7192
= 7442 1
+ 4360 6750
+ 6748 7446
+ 4300 6763
+ 6766 7448
= 7449 6772
+ 1 4300
= 7046 7451
spec 15 4360 2092
spec 7452 6750 7453
refl 7447
law 7455
subst 7450 7446 7422 7454 7456
spec 7247 6750 7248
subst 7445 7447 7423 7457 7458
refl 7441
law 7460
subst 7444 7440 7423 7459 7461
+ 7373 1
= 7463 7326
spec 7306 4360 7307
spec 7464 7025 7465
subst 7421 7441 7424 7462 7466
subst 7421 7424 7371 7439 7467
+ 7369 6726
+ 7373 6731
= 7470 7463
refl 7469
law 7472
subst 7471 6726 7025 7135 7473
= 6732 7139
= 6710 1
+ 4360 7167
spec 7452 7167 7453
+ 4360 1820
+ 4300 1864
= 7480 7046
refl 7479
law 7482
subst 7481 1820 7167 7345 7483
= 6710 7349
refl 6706
law 7486
subst 7485 1818 4360 7355 7487
subst 7476 7479 7477 7484 7488
subst 7476 7477 7369 7478 7489
refl 6727
law 7491
subst 7475 6706 7369 7490 7492
subst 7418 7469 7419 7474 7493
subst 7418 7419 7371 7468 7494
refl 6735
law 7496
subst 7417 6727 7371 7495 7497
subst 6737 7372 7171 7416 7498
subst 6737 7171 6738 7368 7499
subst 6737 6738 1832 7166 7500
+ 1 6732
= 7502 6736
= 1 6729
mp 375 2092 2092
intro 7505
intro 7506
mp 377 2092 7507
intro 7508
dne 7509
refl 374
law 7511
subst 7504 374 307 7510 7512
subst 7503 307 374 7513 7497
subst 6734 6735 1832 7501 7514
+ 4600 7369
+ 6750 7516
+ 6748 7517
+ 1 7518
= 1 6733
+ 1 4600
+ 7521 7371
+ 5 7167
+ 7523 7375
= 7524 1
+ 4600 7371
+ 1 7526
+ 7167 7375
+ 5 7528
= 7529 8
= 7528 1
+ 4600 7370
+ 6748 7532
+ 7167 7374
+ 6766 7534
= 7535 6772
+ 7167 6774
+ 7167 1
+ 6763 7538
= 7537 7539
+ 7174 8
+ 5 7192
= 7541 7542
all 7543
spec 34 4600 2092
spec 7544 6750 7545
spec 7540 7369 7546
refl 7533
law 7548
subst 7536 7532 7517 7547 7549
+ 7167 6772
+ 6766 7538
= 7551 7552
spec 7544 6748 7545
spec 7553 7370 7554
subst 7531 7533 7518 7550 7555
refl 7527
law 7557
subst 7530 7526 7518 7556 7558
+ 7523 1
+ 5 7538
= 7560 7561
spec 23 1 2092
spec 22 4600 7563
spec 7562 7371 7564
subst 7525 7527 7519 7559 7565
+ 7521 6727
+ 7523 6732
= 7568 7560
refl 7567
law 7570
subst 7569 6727 7371 7495 7571
= 6733 7502
= 6729 1
+ 4600 1
+ 1 7167
= 7538 7576
spec 15 4600 2092
spec 7577 1 7578
= 6729 13
* 1 283
= 1862 7581
spec 66 287 2092
spec 7582 5 7583
subst 7580 373 4600 7584 7512
subst 7574 7575 7521 7579 7585
refl 6728
law 7587
subst 7573 374 7521 7586 7588
subst 6734 7567 7522 7572 7589
subst 6734 7522 7519 7566 7590
subst 7520 6728 7519 7591 7588
+ 1 7369
+ 6750 4600
+ 6748 7594
+ 7593 7595
+ 5 7373
+ 6763 7167
+ 6766 7598
+ 7597 7599
= 7600 1
+ 7369 7595
+ 1 7602
+ 7373 7599
+ 5 7604
= 7605 8
= 7604 1
+ 4600 4360
+ 6750 7608
+ 6748 7609
+ 7167 7610
+ 7167 4300
+ 6763 7612
+ 6766 7613
+ 7174 7614
= 7615 1
+ 7167 7609
+ 6748 7617
+ 7174 7613
+ 6766 7619
= 7620 6772
= 7619 1
+ 7167 7608
+ 6750 7623
+ 7174 7612
+ 6763 7625
= 7626 6774
+ 7174 7538
+ 7167 7192
= 7628 7629
spec 7200 4600 7201
spec 7630 4360 7631
refl 7624
law 7633
subst 7627 7623 7516 7632 7634
spec 7194 7608 7202
subst 7622 7624 7517 7635 7636
refl 7618
law 7638
subst 7621 7617 7517 7637 7639
spec 7209 7609 7210
subst 7616 7618 7518 7640 7641
+ 4360 7595
+ 7167 7643
+ 4300 7599
+ 7174 7645
= 7646 7192
= 7645 1
+ 4360 7594
+ 6748 7649
+ 4300 7598
+ 6766 7651
= 7652 6772
= 7651 1
+ 4360 4600
+ 6750 7655
+ 4300 7167
+ 6763 7657
= 7658 6774
spec 7452 4600 7453
refl 7656
law 7661
subst 7659 7655 7608 7660 7662
spec 7233 4600 7240
subst 7654 7656 7609 7663 7664
refl 7650
law 7666
subst 7653 7649 7609 7665 7667
spec 7247 7594 7248
subst 7648 7650 7610 7668 7669
refl 7644
law 7671
subst 7647 7643 7610 7670 7672
spec 7464 7595 7465
subst 7607 7644 7611 7673 7674
subst 7607 7611 7518 7642 7675
refl 7603
law 7677
subst 7606 7602 7518 7676 7678
+ 7597 1
+ 5 7463
= 7680 7681
spec 22 7369 7563
spec 7682 7595 7683
subst 7601 7603 7519 7679 7684
+ 7593 6717
+ 7597 6722
= 7687 7680
= 6722 1
+ 6749 287
+ 6747 7690
* 5 7691
+ 6762 283
+ 6765 7693
* 17 7694
= 7695 1
* 5 7690
+ 6748 7697
* 17 7693
+ 6766 7699
= 7700 6772
* 17 7114
+ 6763 70
= 7702 7703
spec 7107 6749 7108
spec 7704 287 7705
refl 7698
law 7707
subst 7701 7697 7594 7706 7708
spec 7103 7690 7109
subst 7696 7698 7595 7709 7710
= 6722 70
= 6721 1
+ 7690 6747
+ 7693 6765
= 7715 1
+ 6747 287
+ 6749 7717
+ 6762 7100
+ 6765 7114
= 7719 7720
+ 6777 8
+ 6777 1
+ 5 7723
= 7722 7724
all 7725
spec 34 6749 2092
spec 7726 6747 7727
spec 7721 287 7728
+ 287 6747
+ 6749 7730
+ 283 6765
+ 6762 7732
= 7733 7114
+ 283 1
+ 1 283
= 7735 7736
spec 15 287 2092
spec 7737 6747 7738
refl 7731
law 7740
subst 7734 7730 7717 7739 7741
+ 7693 1
+ 6762 7735
= 7743 7744
+ 6777 5
+ 7746 1
= 7747 7722
all 7748
spec 23 6749 2092
spec 7749 287 7750
spec 7745 6747 7751
subst 7716 7731 7718 7742 7752
subst 7716 7718 7691 7729 7753
+ 7690 1812
+ 7693 1856
= 7756 7743
refl 7755
law 7758
subst 7757 1812 6747 6863 7759
= 6721 7125
= 6720 1
+ 287 6749
spec 7737 6749 7738
= 6720 7735
refl 1811
law 7766
subst 7765 1810 6749 6959 7767
subst 7762 7763 7690 7764 7768
refl 1813
law 7770
subst 7761 1811 7690 7769 7771
subst 7713 7755 7714 7760 7772
subst 7713 7714 7691 7754 7773
refl 6717
law 7775
subst 7712 1813 7691 7774 7776
subst 7689 7692 7595 7711 7777
refl 7686
law 7779
subst 7688 6717 7595 7778 7780
+ 1 6722
= 6723 7782
= 6711 8
refl 6707
law 7785
subst 7784 6706 7369 7490 7786
refl 6718
law 7788
subst 7783 6707 7593 7787 7789
subst 6724 7686 7596 7781 7790
subst 6724 7596 7519 7685 7791
subst 6724 7519 6728 7592 7792
subst 6724 6728 1832 7515 7793
+ 6711 70
= 7795 6723
= 1 6713
= 1 6721
subst 7798 1813 1816 2092 7771
refl 1816
law 7800
subst 7797 1816 1813 7799 7801
subst 7796 1813 1816 7802 7789
subst 6716 6718 1832 7794 7803
* 302 283
* 5 7805
* 288 282
* 5 7807
+ 7808 7369
+ 7806 7809
+ 1 7810
= 1 6715
+ 7806 7808
+ 7593 7813
* 17 6749
* 287 272
* 17 7816
+ 7815 7817
+ 7597 7818
= 7819 1
+ 7369 7813
+ 1 7821
+ 7373 7818
+ 5 7823
= 7824 8
= 7823 1
+ 7808 4360
+ 7806 7827
+ 7167 7828
+ 7817 4300
+ 7815 7830
+ 7174 7831
= 7832 1
+ 7167 7827
+ 7806 7834
+ 7174 7830
+ 7815 7836
+ 7815 1
= 7837 7838
+ 7817 1
+ 7174 7840
+ 7817 7192
= 7841 7842
spec 7200 7808 7201
spec 7843 4360 7844
refl 7835
law 7846
subst 7839 7834 7809 7845 7847
+ 7174 7838
+ 7815 7192
= 7849 7850
spec 7200 7806 7201
spec 7851 7827 7852
subst 7833 7835 7810 7848 7853
+ 4360 7813
+ 7167 7855
+ 4300 7818
+ 7174 7857
= 7858 7192
= 7857 1
+ 4360 7808
+ 7806 7861
+ 4300 7817
+ 7815 7863
= 7864 7838
spec 7452 7808 7453
refl 7862
law 7867
subst 7865 7861 7827 7866 7868
+ 4300 7838
+ 7815 7046
= 7870 7871
spec 7238 7806 7239
spec 7872 7808 7873
subst 7860 7862 7828 7869 7874
refl 7856
law 7876
subst 7859 7855 7828 7875 7877
spec 7464 7813 7465
subst 7826 7856 7829 7878 7879
subst 7826 7829 7810 7854 7880
refl 7822
law 7882
subst 7825 7821 7810 7881 7883
spec 7682 7813 7683
subst 7820 7822 7811 7884 7885
+ 7593 6708
+ 7597 6714
= 7888 7680
= 6714 1
+ 7805 7807
* 5 7891
+ 6749 1
* 17 7893
+ 7815 70
= 7894 7895
spec 7107 7805 7108
spec 7896 7807 7897
= 6714 70
= 6713 1
+ 7807 7805
+ 7816 1
+ 1 7816
= 7902 7903
spec 15 7807 2092
spec 7904 7805 7905
+ 7807 1815
+ 7816 1810
= 7908 7902
spec 6851 302 6852
refl 7907
law 7911
subst 7909 1815 7805 7910 7912
+ 1 1810
= 6713 7914
spec 6947 288 6948
subst 7915 1814 7807 7916 7801
subst 7900 7907 7901 7913 7917
subst 7900 7901 7891 7906 7918
refl 6708
law 7920
subst 7899 1816 7891 7919 7921
subst 7890 7892 7813 7898 7922
refl 7887
law 7924
subst 7889 6708 7813 7923 7925
+ 1 6714
= 6715 7927
refl 6709
law 7929
subst 7928 6707 7593 7787 7930
subst 6716 7887 7814 7926 7931
subst 6716 7814 7811 7886 7932
subst 7812 6709 7811 7933 7930
+ 1 7827
+ 7806 7167
+ 7935 7936
+ 5 7830
+ 7815 7174
+ 7938 7939
= 7940 1
+ 7827 7936
+ 1 7942
+ 7830 7939
+ 5 7944
= 7945 8
= 7944 1
+ 7806 7369
+ 7808 7948
+ 7817 7838
+ 7815 7840
= 7950 7951
* 283 271
* 118 7953
+ 7954 8
+ 7954 1
+ 5 7956
= 7955 7957
all 7958
spec 34 7808 2092
spec 7959 7806 7960
spec 7952 7369 7961
+ 4360 7936
+ 7808 7963
+ 4300 7939
+ 7817 7965
= 7966 7840
= 7965 1
+ 7806 7477
+ 4300 7174
+ 7815 7970
= 7971 7838
refl 7969
law 7973
subst 7972 7477 7369 7478 7974
spec 7872 7167 7873
subst 7968 7969 7948 7975 7976
refl 7964
law 7978
subst 7967 7963 7948 7977 7979
+ 7830 1
+ 7817 7046
= 7981 7982
+ 7954 5
+ 7984 1
= 7985 7955
all 7986
spec 23 7808 2092
spec 7987 4360 7988
spec 7983 7936 7989
subst 7947 7964 7949 7980 7990
subst 7947 7949 7810 7962 7991
refl 7943
law 7993
subst 7946 7942 7810 7992 7994
+ 7938 1
+ 5 7981
= 7996 7997
spec 22 7827 7563
spec 7998 7936 7999
subst 7941 7943 7811 7995 8000
+ 7935 1828
+ 7938 6703
= 8003 7996
= 6703 1
+ 460 17
* 283 8006
+ 4477 118
* 282 8008
= 8009 1
* 283 460
+ 8011 1820
* 282 4477
+ 8013 1864
= 8014 1
+ 7806 1820
+ 7815 1864
= 8017 7838
refl 8016
law 8019
subst 8018 1820 7167 7345 8020
= 8014 7349
= 8013 1
* 5 1815
* 17 1810
= 8025 70
refl 8024
law 8027
subst 8026 1815 7805 7910 8028
* 4594 302
spec 6871 302 6877
* 1865 302
* 1860 289
* 1 289
= 8033 8034
refl 8032
law 8036
subst 8035 1865 4594 6883 8037
= 1 8033
spec 6890 302 6896
subst 8039 8032 8011 8040 8037
subst 8023 8032 8030 8038 8041
subst 8023 8030 8024 8031 8042
subst 8023 8024 7806 8029 8043
refl 8012
law 8045
subst 8022 8011 7806 8044 8046
subst 8015 8016 7936 8021 8047
+ 4477 1
* 282 8049
+ 8013 1990
= 8050 8051
spec 6913 460 6914
spec 8052 17 8053
subst 8010 8012 7936 8048 8054
= 6703 1990
+ 1 118
= 119 8057
spec 15 17 2092
spec 8058 460 8059
refl 1828
law 8061
subst 8056 461 8006 8060 8062
subst 8005 8007 7936 8055 8063
refl 8002
law 8065
subst 8004 1828 7936 8064 8066
+ 1 6703
= 6704 8068
= 6702 8
= 6701 1
+ 456 133
* 282 8072
+ 4473 308
* 272 8074
= 8075 1
* 282 456
+ 8077 1818
* 272 4473
+ 8079 2174
= 8080 1
+ 7808 1818
+ 7817 2174
= 8083 7840
refl 8082
law 8085
subst 8084 1818 4360 7355 8086
+ 1 2174
= 8080 8088
= 8079 1
* 5 1814
* 17 6712
= 8092 70
refl 8091
law 8094
subst 8093 1814 7807 7916 8095
* 4627 288
spec 6967 288 6968
* 1993 288
* 1988 287
* 1 287
= 8100 8101
refl 8099
law 8103
subst 8102 1993 4627 6974 8104
= 1 8100
spec 6981 288 6987
subst 8106 8099 8077 8107 8104
subst 8090 8099 8097 8105 8108
subst 8090 8097 8091 8098 8109
subst 8090 8091 7808 8096 8110
refl 8078
law 8112
subst 8089 8077 7808 8111 8113
subst 8081 8082 7827 8087 8114
+ 4473 1
* 272 8116
+ 8079 2182
= 8117 8118
spec 7004 456 7005
spec 8119 133 8120
subst 8076 8078 7827 8115 8121
= 6701 2182
+ 308 1
+ 1 308
= 8124 8125
spec 15 133 2092
spec 8126 456 8127
refl 1826
law 8129
subst 8123 457 8072 8128 8130
subst 8071 8073 7827 8122 8131
refl 1827
law 8133
subst 8070 1826 7827 8132 8134
refl 1829
law 8136
subst 8069 1827 7935 8135 8137
subst 6705 8002 7937 8067 8138
subst 6705 7937 7811 8001 8139
subst 6705 7811 6709 7934 8140
subst 6705 6709 1832 7804 8141
intro 8142
intro 8143
intro 8144
gen 8145
gen 8146
gen 8147
gen 8148
gen 8149
gen 8150
gen 8151
gen 8152
gen 8153
gen 8154
gen 8155
gen 8156
gen 8157
gen 8158
mp 1850 6700 8159
intro 8160
= 272 326
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
= 1341 593
imp 8190 89
all 8191
imp 8192 89
+ 598 307
= 17 8194
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 8193 8199
imp 8200 89
= 591 1944
imp 8202 89
all 8203
imp 8204 89
+ 1949 118
= 17 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 1966
imp 8214 89
imp 8215 89
imp 8201 8216
imp 8217 89
imp 8218 89
imp 8189 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 2731 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
= 266 426
imp 8234 646
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
= 271 326
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
+ 2775 1
= 8301 593
imp 8302 89
all 8303
imp 8304 89
+ 598 306
= 17 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
imp 8313 2676
imp 8314 89
imp 8315 89
imp 8300 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8272 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
* 736 17
s 8331
= 7 8332
imp 8333 89
all 8334
imp 8335 89
* 1 8332
+ 8337 5
= 118 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8336 8343
imp 8344 89
imp 8345 89
all 8346
= 308 893
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 882 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
all 8357
spec 910 5 2092
spec 8358 1 8359
spec 908 17 8360
= 396 426
imp 8362 646
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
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
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
= 270 326
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
+ 2555 1
= 8429 593
imp 8430 89
all 8431
imp 8432 89
+ 598 302
= 17 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
= 591 2777
imp 8442 89
all 8443
imp 8444 89
+ 2782 118
= 17 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8445 8451
imp 8452 89
imp 8453 2799
imp 8454 89
imp 8455 89
imp 8441 8456
imp 8457 89
imp 8458 89
imp 8428 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8400 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
spec 8471 1 2092
s 736
* 8475 17
s 8476
= 1341 8477
imp 8478 89
all 8479
imp 8480 89
* 1 8477
+ 8482 307
= 118 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
= 737 736
imp 8491 89
all 8492
imp 8493 89
= 1313 1130
imp 8495 89
all 8496
imp 8497 89
* 2539 118
s 8499
= 8301 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 306
= 133 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
* 1130 118
s 8514
= 7 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 5
= 133 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
imp 8528 8400
imp 8513 8529
imp 8498 8530
= 1341 1340
imp 8532 89
all 8533
imp 8534 89
s 1340
* 8536 133
s 8537
= 175 8538
imp 8539 89
all 8540
imp 8541 89
* 1 8538
+ 8543 17
= 308 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8542 8549
imp 8550 89
* 1340 133
s 8552
= 7 8553
imp 8554 89
all 8555
imp 8556 89
* 1 8553
+ 8558 5
= 308 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
imp 8566 684
imp 8551 8567
imp 8535 8568
all 8569
= 591 2775
imp 8571 89
all 8572
imp 8573 89
* 611 308
s 8575
= 175 8576
imp 8577 89
all 8578
imp 8579 89
* 1 8576
+ 8581 17
= 307 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8580 8587
imp 8588 89
= 7 958
imp 8590 89
all 8591
imp 8592 89
* 1 958
+ 8594 5
= 307 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8593 8600
imp 8601 89
imp 8602 684
imp 8589 8603
imp 8574 8604
all 8605
all 8606
spec 8607 118 2092
spec 8570 308 8608
spec 8531 1 8609
spec 92 590 2092
mp 8494 8610 8611
mp 8490 8612 2092
mp 8345 8613 2092
mp 8272 2092 8614
= 133 8194
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8193 8620
imp 8621 89
= 175 1944
imp 8623 89
all 8624
imp 8625 89
+ 1949 17
= 133 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8626 8632
imp 8633 89
= 306 619
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 617 8639
imp 8640 89
= 306 634
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 632 8646
imp 8647 89
imp 8648 684
imp 8641 8649
imp 1961 8650
all 8651
all 8652
all 8653
imp 8654 89
imp 8634 8655
imp 8656 89
imp 8657 89
imp 8622 8658
imp 8659 89
imp 8660 89
imp 8189 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
spec 8322 17 2092
* 51 17
s 8668
= 1313 8669
imp 8670 89
all 8671
imp 8672 89
* 1 8669
+ 8674 308
= 118 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8673 8680
imp 8681 89
imp 1780 8604
all 8683
all 8684
all 8685
imp 8686 89
imp 8345 8687
imp 8688 89
imp 8689 89
imp 8682 8690
imp 8691 89
imp 8692 89
imp 1764 8693
imp 8694 89
spec 8664 5 2092
mp 1764 2092 2092
mp 8682 2092 2092
mp 8345 2092 2092
= 737 2555
imp 8700 89
all 8701
imp 8702 89
* 8475 307
s 8704
= 591 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 118
= 306 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
* 736 307
s 8719
= 7 8720
imp 8721 89
all 8722
imp 8723 89
* 1 8720
+ 8725 5
= 306 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8724 8731
imp 8732 89
imp 8733 2649
imp 8718 8734
imp 8703 8735
s 289
= 1313 8737
imp 8738 89
all 8739
imp 8740 89
* 2539 306
s 8742
= 175 8743
imp 8744 89
all 8745
imp 8746 89
* 1 8743
+ 8748 17
= 302 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8747 8754
imp 8755 89
* 1130 306
s 8757
= 7 8758
imp 8759 89
all 8760
imp 8761 89
* 1 8758
+ 8763 5
= 302 8764
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8762 8769
imp 8770 89
imp 8771 684
imp 8756 8772
imp 8741 8773
all 8774
s 288
= 591 8776
imp 8777 89
all 8778
imp 8779 89
* 611 302
s 8781
= 175 8782
imp 8783 89
all 8784
imp 8785 89
* 1 8782
+ 8787 17
= 289 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8786 8793
imp 8794 89
* 590 302
s 8796
= 7 8797
imp 8798 89
all 8799
imp 8800 89
* 1 8797
+ 8802 5
= 289 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8801 8808
imp 8809 89
imp 8810 684
imp 8795 8811
imp 8780 8812
all 8813
all 8814
spec 8815 17 2092
spec 8775 5 8816
spec 8736 1 8817
= 7262 2775
imp 8819 89
all 8820
imp 8821 89
= 737 302
imp 8823 89
all 8824
imp 8825 89
= 7274 5
imp 8827 89
all 8828
imp 8829 89
= 737 5
imp 8831 89
all 8832
imp 8833 89
imp 8830 8834
imp 8826 8835
= 1313 17
imp 8837 89
all 8838
imp 8839 89
= 1313 5
imp 8841 89
all 8842
imp 8843 89
imp 114 8844
imp 8840 8845
all 8846
spec 131 174 2092
spec 8847 307 8848
spec 8836 1340 8849
mp 1780 8850 2092
spec 108 307 2092
mp 8822 8851 8852
mp 8574 8818 8853
mp 8589 8854 2092
mp 8602 8855 2092
intro 8856
intro 8857
intro 8858
gen 8859
gen 8860
gen 8861
mp 8686 8699 8862
intro 8863
mp 8689 8698 8864
intro 8865
mp 8692 8697 8866
intro 8867
mp 8695 8696 8868
intro 8869
mp 8666 8667 8870
intro 8871
mp 8324 8615 8872
intro 8873
mp 8327 8474 8874
intro 8875
mp 8473 2092 8876
intro 8877
gen 8878
mp 8347 8361 8879
intro 8880
dne 8881
intro 8882
mp 1364 2092 2092
intro 8884
intro 8885
mp 1685 2092 8886
intro 8887
dne 8888
mp 1364 8883 8889
intro 8890
mp 1684 2092 2092
intro 8892
intro 8893
mp 1685 2092 8894
intro 8895
dne 8896
mp 1684 8891 8897
intro 8898
mp 1686 2092 2092
intro 8900
intro 8901
mp 1688 2092 8902
intro 8903
dne 8904
mp 1686 8899 8905
intro 8906
mp 749 2092 2092
intro 8908
intro 8909
mp 1688 2092 8910
intro 8911
dne 8912
mp 749 8907 8913
intro 8914
mp 1689 2092 2092
intro 8916
intro 8917
mp 1691 2092 8918
intro 8919
dne 8920
mp 1689 8915 8921
intro 8922
mp 735 2092 2092
intro 8924
intro 8925
mp 1691 2092 8926
intro 8927
dne 8928
mp 735 8923 8929
intro 8930
mp 1692 8931 2092
mp 8330 2092 8932
intro 8933
gen 8934
mp 1694 2092 8935
intro 8936
dne 8937
mp 8233 2092 8938
intro 8939
gen 8940
mp 1697 2092 8941
intro 8942
dne 8943
intro 8944
gen 8945
gen 8946
gen 8947
mp 1809 8161 8948
intro 8949
= 118 17
= 7 8669
imp 8952 89
all 8953
imp 8954 89
+ 8674 5
= 118 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8955 8961
imp 8962 89
= 133 1
imp 8963 8964
imp 8682 8965
* 51 118
s 8967
= 175 8968
imp 8969 89
all 8970
imp 8971 89
* 1 8968
+ 8973 17
= 133 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8972 8979
imp 8980 89
= 7 8968
imp 8982 89
all 8983
imp 8984 89
+ 8973 5
= 133 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
imp 8993 110
imp 8981 8994
all 8995
= 307 1033
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 1032 9001
imp 9002 89
= 307 634
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 632 9008
imp 9009 89
imp 9010 110
imp 9003 9011
all 9012
all 9013
all 9014
spec 1185 5 2092
spec 9015 1 9016
spec 1183 0 9017
spec 8996 118 9018
spec 8966 17 9019
mp 749 9020 2092
mp 606 9021 2092
intro 9022
mp 690 2092 2092
intro 9024
intro 9025
mp 1656 2092 9026
intro 9027
dne 9028
mp 690 9023 9029
intro 9030
mp 1656 2092 8910
intro 9032
dne 9033
mp 749 9031 9034
intro 9035
mp 1657 2092 2092
intro 9037
intro 9038
mp 1659 2092 9039
intro 9040
dne 9041
mp 1657 9036 9042
intro 9043
mp 606 2092 2092
intro 9045
intro 9046
mp 1659 2092 9047
intro 9048
dne 9049
mp 606 9044 9050
intro 9051
mp 1660 2092 2092
intro 9053
intro 9054
mp 1662 2092 9055
intro 9056
dne 9057
mp 1660 9052 9058
intro 9059
mp 589 2092 2092
intro 9061
intro 9062
mp 1662 2092 9063
intro 9064
dne 9065
mp 589 9060 9066
intro 9067
mp 1663 9068 2092
mp 8951 2092 9069
intro 9070
gen 9071
mp 1665 2092 9072
intro 9073
dne 9074
mp 37 2092 9075
intro 9076
gen 9077
mp 1668 2092 9078
intro 9079
dne 9080
intro 9081
gen 9082
gen 9083
mp 1672 8950 9084
intro 9085
+ 288 1815
* 287 307
+ 9087 9088
* 283 289
+ 9090 1466
= 9089 9091
+ 308 1823
+ 9093 373
* 283 133
+ 9095 1474
= 9094 9096
imp 9097 89
imp 9092 9098
imp 9099 89
imp 1825 89
imp 1817 9101
imp 9102 89
= 6721 6713
= 6740 6744
imp 9105 89
imp 9104 9106
imp 9107 89
* 271 287
+ 282 9109
* 272 289
+ 9110 9111
* 271 283
+ 9113 6719
= 9112 9114
+ 302 2263
* 272 133
+ 9116 9117
+ 2172 2174
= 9118 9119
imp 9120 89
imp 9115 9121
imp 9122 89
* 270 283
+ 272 9124
* 271 288
+ 9125 9126
* 270 282
+ 9128 9109
= 9127 9129
imp 2265 89
imp 9130 9131
imp 9132 89
* 266 282
+ 271 9134
* 270 287
+ 9135 9136
* 266 272
+ 9138 9124
= 9137 9139
+ 288 2349
+ 9141 2350
* 266 289
+ 9143 2258
= 9142 9144
imp 9145 89
imp 9140 9146
imp 9147 89
* 396 272
+ 270 9149
* 266 283
+ 9150 9151
* 396 271
+ 9153 9134
= 9152 9154
* 396 289
+ 287 9156
+ 9157 2345
* 396 288
+ 9159 2349
= 9158 9160
imp 9161 89
imp 9155 9162
imp 9163 89
* 386 271
+ 266 9165
* 396 282
+ 9166 9167
* 386 270
+ 9169 9149
= 9168 9170
* 386 288
+ 283 9172
+ 9173 2436
* 386 287
+ 9175 9156
= 9174 9176
imp 9177 89
imp 9171 9178
imp 9179 89
* 385 270
+ 396 9181
* 386 272
+ 9182 9183
* 385 266
+ 9185 9165
= 9184 9186
* 385 287
+ 282 9188
* 386 289
+ 9189 9190
* 385 283
+ 9192 9172
= 9191 9193
imp 9194 89
imp 9187 9195
imp 9196 89
* 384 266
+ 386 9198
* 385 271
+ 9199 9200
* 384 396
+ 9202 9181
= 9201 9203
* 384 283
+ 272 9205
* 385 288
+ 9206 9207
* 384 282
+ 9209 9188
= 9208 9210
imp 9211 89
imp 9204 9212
imp 9213 89
* 380 396
+ 1 9215
* 384 270
+ 9216 9217
* 380 386
+ 9219 9198
= 9218 9220
+ 288 9215
+ 9222 9217
+ 3330 9198
= 9223 9224
+ 288 3330
+ 9226 9217
* 380 289
+ 9228 9198
= 9227 9229
+ 288 3271
+ 9231 9217
+ 9228 3277
= 9232 9233
+ 9231 3277
+ 9228 1516
= 9235 9236
subst 9237 308 271 5155 2092
subst 9234 307 270 5143 9238
subst 9230 306 266 5126 9239
subst 9225 302 396 5114 9240
subst 9221 289 386 5101 9241
mp 9204 2092 9242
* 380 282
+ 1 9244
* 384 287
+ 9245 9246
* 380 272
+ 9248 9205
= 9247 9249
+ 308 9244
+ 9251 9246
+ 3330 9205
= 9252 9253
+ 308 3330
+ 9255 9246
* 380 133
+ 9257 9205
= 9256 9258
+ 308 3279
+ 9260 9246
+ 9257 3277
= 9261 9262
subst 5072 287 5 2092 5078
+ 9260 3277
+ 9257 1524
= 9265 9266
subst 5084 288 1 2092 5090
subst 9267 1 288 9268 2092
subst 9263 5 287 9264 9269
subst 9259 17 283 5193 9270
subst 9254 118 282 5181 9271
subst 9250 133 272 5168 9272
mp 9211 9243 9273
intro 9274
intro 9275
mp 1591 2092 2092
intro 9277
intro 9278
mp 1593 2092 9279
intro 9280
dne 9281
mp 1591 9276 9282
intro 9283
mp 1590 2092 2092
intro 9285
intro 9286
mp 1593 2092 9287
intro 9288
dne 9289
mp 1590 9284 9290
intro 9291
mp 1594 2092 2092
intro 9293
intro 9294
mp 1596 2092 9295
intro 9296
dne 9297
mp 1594 9292 9298
intro 9299
mp 1596 2092 5232
intro 9301
dne 9302
mp 1589 9300 9303
intro 9304
mp 1597 2092 2092
intro 9306
intro 9307
mp 1599 2092 9308
intro 9309
dne 9310
mp 1597 9305 9311
intro 9312
mp 1599 2092 5240
intro 9314
dne 9315
mp 1588 9313 9316
intro 9317
mp 1600 2092 2092
intro 9319
intro 9320
mp 1602 2092 9321
intro 9322
dne 9323
mp 1600 9318 9324
intro 9325
mp 1602 2092 5256
intro 9327
dne 9328
mp 1587 9326 9329
intro 9330
mp 1603 2092 2092
intro 9332
intro 9333
mp 1605 2092 9334
intro 9335
dne 9336
mp 1603 9331 9337
intro 9338
mp 1605 2092 5272
intro 9340
dne 9341
mp 1586 9339 9342
intro 9343
mp 1606 2092 2092
intro 9345
intro 9346
mp 1608 2092 9347
intro 9348
dne 9349
mp 1606 9344 9350
intro 9351
mp 1608 2092 5288
intro 9353
dne 9354
mp 1585 9352 9355
intro 9356
mp 1609 2092 2092
intro 9358
intro 9359
mp 1611 2092 9360
intro 9361
dne 9362
mp 1609 9357 9363
intro 9364
mp 1611 2092 5304
intro 9366
dne 9367
mp 1584 9365 9368
intro 9369
mp 1612 2092 2092
intro 9371
intro 9372
mp 1614 2092 9373
intro 9374
dne 9375
mp 1612 9370 9376
intro 9377
mp 1614 2092 5320
intro 9379
dne 9380
mp 1583 9378 9381
intro 9382
mp 1615 2092 2092
intro 9384
intro 9385
mp 1617 2092 9386
intro 9387
dne 9388
mp 1615 9383 9389
intro 9390
mp 1617 2092 5336
intro 9392
dne 9393
mp 1582 9391 9394
intro 9395
+ 5574 5583
* 9397 9397
+ 9398 5574
+ 302 5422
* 9400 9400
+ 9401 302
+ 292 9402
* 9403 9403
+ 9404 292
+ 308 133
* 9406 9406
+ 9407 308
* 25 25
+ 9409 17
+ 118 9410
* 9411 9411
+ 9412 118
+ 9408 9413
* 9414 9414
+ 9415 9408
+ 9405 9416
* 9417 9417
+ 9418 9405
= 9399 9419
= 287 1
imp 9421 89
imp 1589 9422
imp 9423 89
imp 9424 89
imp 1588 9425
imp 9426 89
imp 9427 89
imp 1587 9428
imp 9429 89
imp 9430 89
imp 1586 9431
imp 9432 89
imp 9433 89
imp 1585 9434
imp 9435 89
imp 9436 89
imp 1584 9437
imp 9438 89
imp 9439 89
imp 1583 9440
imp 9441 89
imp 9442 89
imp 1582 9443
imp 9444 89
imp 9445 89
imp 4063 9446
imp 9447 89
imp 9420 9448
+ 133 248
* 9450 9450
+ 9451 133
+ 311 9452
* 9453 9453
+ 9454 311
+ 417 9455
* 9456 9456
+ 9457 417
= 5391 9458
= 282 5
= 283 1
imp 9461 89
imp 9460 9462
imp 9463 89
imp 9464 89
imp 1587 9465
imp 9466 89
imp 9467 89
imp 1586 9468
imp 9469 89
imp 9470 89
imp 1585 9471
imp 9472 89
imp 9473 89
imp 1584 9474
imp 9475 89
imp 9476 89
imp 1583 9477
imp 9478 89
imp 9479 89
imp 1582 9480
imp 9481 89
imp 9482 89
imp 4063 9483
imp 9484 89
imp 9485 89
imp 4062 9486
imp 9487 89
imp 9459 9488
all 9489
+ 5422 320
* 9491 9491
+ 9492 5422
+ 5419 9493
* 9494 9494
+ 9495 5419
= 5413 9496
= 271 17
= 272 5
imp 9499 5437
imp 9500 89
imp 9501 89
imp 9498 9502
imp 9503 89
imp 9504 89
imp 1585 9505
imp 9506 89
imp 9507 89
imp 1584 9508
imp 9509 89
imp 9510 89
imp 1583 9511
imp 9512 89
imp 9513 89
imp 1582 9514
imp 9515 89
imp 9516 89
imp 4063 9517
imp 9518 89
imp 9519 89
imp 4062 9520
imp 9521 89
imp 9522 89
imp 5435 9523
imp 9524 89
imp 9497 9525
all 9526
all 9527
+ 302 118
* 9529 9529
+ 9530 302
+ 9531 320
* 9532 9532
+ 9533 9531
+ 298 9534
* 9535 9535
+ 9536 298
= 405 9537
= 266 118
= 270 17
imp 9540 5481
imp 9541 89
imp 9542 89
imp 9539 9543
imp 9544 89
imp 9545 89
imp 1583 9546
imp 9547 89
imp 9548 89
imp 1582 9549
imp 9550 89
imp 9551 89
imp 4063 9552
imp 9553 89
imp 9554 89
imp 4062 9555
imp 9556 89
imp 9557 89
imp 5435 9558
imp 9559 89
imp 9560 89
imp 5475 9561
imp 9562 89
imp 9538 9563
all 9564
all 9565
all 9566
+ 1502 323
* 9568 9568
+ 9569 1502
= 5518 9570
= 386 133
= 396 118
imp 9573 5536
imp 9574 89
imp 9575 89
imp 9572 9576
imp 9577 89
imp 9578 89
imp 4063 9579
imp 9580 89
imp 9581 89
imp 4062 9582
imp 9583 89
imp 9584 89
imp 5435 9585
imp 9586 89
imp 9587 89
imp 5475 9588
imp 9589 89
imp 9590 89
imp 5526 9591
imp 9592 89
imp 9571 9593
all 9594
all 9595
all 9596
all 9597
+ 283 308
* 9599 9599
+ 9600 283
+ 282 9601
* 9602 9602
+ 9603 282
+ 275 9604
* 9605 9605
+ 9606 275
+ 9607 323
* 9608 9608
+ 9609 9607
= 5577 9610
= 384 308
= 385 133
imp 9613 5608
imp 9614 89
imp 9615 89
imp 9612 9616
imp 9617 89
imp 9618 89
imp 5435 9619
imp 9620 89
imp 9621 89
imp 5475 9622
imp 9623 89
imp 9624 89
imp 5526 9625
imp 9626 89
imp 9627 89
imp 5594 9628
imp 9629 89
imp 9611 9630
all 9631
all 9632
all 9633
all 9634
all 9635
+ 272 311
* 9637 9637
+ 9638 272
+ 1487 9639
* 9640 9640
+ 9641 1487
+ 9642 323
* 9643 9643
+ 9644 9642
= 5641 9645
= 379 307
= 380 308
imp 9648 5664
imp 9649 89
imp 9650 89
imp 9647 9651
imp 9652 89
imp 9653 89
imp 5526 9654
imp 9655 89
imp 9656 89
imp 5594 9657
imp 9658 89
imp 9659 89
imp 5646 9660
imp 9661 89
imp 9646 9662
all 9663
all 9664
all 9665
all 9666
all 9667
all 9668
+ 5404 314
* 9670 9670
+ 9671 5404
+ 9672 323
* 9673 9673
+ 9674 9672
= 5695 9675
= 3469 306
= 3415 307
imp 9678 5731
imp 9679 89
imp 9680 89
imp 9677 9681
imp 9682 89
imp 9683 89
imp 5646 9684
imp 9685 89
imp 9686 89
imp 5709 9687
imp 9688 89
imp 9676 9689
all 9690
all 9691
all 9692
all 9693
all 9694
all 9695
all 9696
+ 396 302
* 9698 9698
+ 9699 396
+ 9700 314
* 9701 9701
+ 9702 9700
+ 9703 323
* 9704 9704
+ 9705 9703
= 5760 9706
= 3577 302
= 3523 306
imp 9709 5797
imp 9710 89
imp 9711 89
imp 9708 9712
imp 9713 89
imp 9714 89
imp 5771 9715
imp 9716 89
imp 9707 9717
all 9718
all 9719
all 9720
all 9721
all 9722
all 9723
all 9724
all 9725
= 5824 1514
= 3685 289
= 3631 302
imp 9729 5862
imp 9730 89
imp 9731 89
imp 9728 9732
imp 9733 89
imp 9727 9734
all 9735
all 9736
all 9737
all 9738
all 9739
all 9740
all 9741
all 9742
all 9743
+ 380 288
* 9745 9745
+ 9746 380
+ 379 9747
* 9748 9748
+ 9749 379
+ 5562 9750
* 9751 9751
+ 9752 5562
+ 5884 9753
* 9754 9754
+ 9755 5884
= 9756 1514
= 3739 289
imp 5906 1592
imp 9759 89
imp 9760 89
imp 5905 9761
imp 9762 89
imp 9763 89
imp 5904 9764
imp 9765 89
imp 9766 89
imp 5903 9767
imp 9768 89
imp 9769 89
imp 5902 9770
imp 9771 89
imp 9772 89
imp 5901 9773
imp 9774 89
imp 9775 89
imp 5900 9776
imp 9777 89
imp 9778 89
imp 5899 9779
imp 9780 89
imp 9781 89
imp 9758 9782
imp 9783 89
imp 9757 9784
all 9785
all 9786
all 9787
all 9788
all 9789
all 9790
all 9791
all 9792
all 9793
all 9794
+ 3415 408
* 9796 9796
+ 9797 3415
+ 5632 9798
* 9799 9799
+ 9800 5632
+ 5952 9801
* 9802 9802
+ 9803 5952
= 9804 1514
imp 5964 1595
imp 9806 89
imp 9807 89
imp 5963 9808
imp 9809 89
imp 9810 89
imp 5962 9811
imp 9812 89
imp 9813 89
imp 5961 9814
imp 9815 89
imp 9816 89
imp 5960 9817
imp 9818 89
imp 9819 89
imp 5959 9820
imp 9821 89
imp 9822 89
imp 5958 9823
imp 9824 89
imp 9825 89
imp 5957 9826
imp 9827 89
imp 9805 9828
all 9829
all 9830
all 9831
all 9832
all 9833
all 9834
all 9835
all 9836
all 9837
all 9838
all 9839
+ 5686 1499
* 9841 9841
+ 9842 5686
+ 6012 9843
* 9844 9844
+ 9845 6012
= 9846 1514
imp 6032 1598
imp 9848 89
imp 9849 89
imp 6031 9850
imp 9851 89
imp 9852 89
imp 6030 9853
imp 9854 89
imp 9855 89
imp 6029 9856
imp 9857 89
imp 9858 89
imp 6028 9859
imp 9860 89
imp 9861 89
imp 6027 9862
imp 9863 89
imp 9864 89
imp 6026 9865
imp 9866 89
imp 9847 9867
all 9868
all 9869
all 9870
all 9871
all 9872
all 9873
all 9874
all 9875
all 9876
all 9877
all 9878
all 9879
+ 3631 282
* 9881 9881
+ 9882 3631
+ 9883 1499
* 9884 9884
+ 9885 9883
+ 6080 9886
* 9887 9887
+ 9888 6080
= 9889 1514
imp 6096 1601
imp 9891 89
imp 9892 89
imp 6095 9893
imp 9894 89
imp 9895 89
imp 6094 9896
imp 9897 89
imp 9898 89
imp 6093 9899
imp 9900 89
imp 9901 89
imp 6092 9902
imp 9903 89
imp 9904 89
imp 6091 9905
imp 9906 89
imp 9890 9907
all 9908
all 9909
all 9910
all 9911
all 9912
all 9913
all 9914
all 9915
all 9916
all 9917
all 9918
all 9919
all 9920
+ 6142 1502
* 9922 9922
+ 9923 6142
= 9924 1514
imp 6154 1604
imp 9926 89
imp 9927 89
imp 6153 9928
imp 9929 89
imp 9930 89
imp 6152 9931
imp 9932 89
imp 9933 89
imp 6151 9934
imp 9935 89
imp 9936 89
imp 6150 9937
imp 9938 89
imp 9925 9939
all 9940
all 9941
all 9942
all 9943
all 9944
all 9945
all 9946
all 9947
all 9948
all 9949
all 9950
all 9951
all 9952
all 9953
+ 3847 271
* 9955 9955
+ 9956 3847
+ 3901 9957
* 9958 9958
+ 9959 3901
+ 6192 9960
* 9961 9961
+ 9962 6192
+ 9963 1502
* 9964 9964
+ 9965 9963
= 9966 1514
imp 6212 1607
imp 9968 89
imp 9969 89
imp 6211 9970
imp 9971 89
imp 9972 89
imp 6210 9973
imp 9974 89
imp 9975 89
imp 6209 9976
imp 9977 89
imp 9967 9978
all 9979
all 9980
all 9981
all 9982
all 9983
all 9984
all 9985
all 9986
all 9987
all 9988
all 9989
all 9990
all 9991
all 9992
all 9993
+ 3955 1487
* 9995 9995
+ 9996 3955
+ 6248 9997
* 9998 9998
+ 9999 6248
+ 10000 1502
* 10001 10001
+ 10002 10000
= 10003 1514
imp 6261 1610
imp 10005 89
imp 10006 89
imp 6260 10007
imp 10008 89
imp 10009 89
imp 6259 10010
imp 10011 89
imp 10004 10012
all 10013
all 10014
all 10015
all 10016
all 10017
all 10018
all 10019
all 10020
all 10021
all 10022
all 10023
all 10024
all 10025
all 10026
all 10027
all 10028
+ 6295 1490
* 10030 10030
+ 10031 6295
+ 10032 1502
* 10033 10033
+ 10034 10032
= 10035 1514
imp 6310 1613
imp 10037 89
imp 10038 89
imp 6309 10039
imp 10040 89
imp 10036 10041
all 10042
all 10043
all 10044
all 10045
all 10046
all 10047
all 10048
all 10049
all 10050
all 10051
all 10052
all 10053
all 10054
all 10055
all 10056
all 10057
all 10058
+ 5021 396
* 10060 10060
+ 10061 5021
+ 10062 1490
* 10063 10063
+ 10064 10062
+ 10065 1502
* 10066 10066
+ 10067 10065
= 10068 1514
imp 6353 1616
imp 10070 89
imp 10069 10071
all 10072
all 10073
all 10074
all 10075
all 10076
all 10077
all 10078
all 10079
all 10080
all 10081
all 10082
all 10083
all 10084
all 10085
all 10086
all 10087
all 10088
all 10089
spec 1638 386 2092
spec 10090 396 10091
spec 10059 266 10092
spec 10029 270 10093
spec 9994 271 10094
spec 9954 272 10095
spec 9921 282 10096
spec 9880 283 10097
spec 9840 287 10098
spec 9795 288 10099
spec 9744 289 10100
spec 9726 302 10101
spec 9697 306 10102
spec 9669 307 10103
spec 9636 308 10104
spec 9598 133 10105
spec 9567 118 10106
spec 9528 17 10107
spec 9490 5 10108
spec 9449 1 10109
mp 1515 10110 2092
mp 1618 9396 10111
intro 10112
mp 1531 2092 2092
intro 10114
intro 10115
mp 1533 2092 10116
intro 10117
dne 10118
mp 1531 10113 10119
intro 10120
mp 1523 2092 2092
intro 10122
intro 10123
mp 1533 2092 10124
intro 10125
dne 10126
mp 1523 10121 10127
intro 10128
mp 1534 2092 2092
intro 10130
intro 10131
mp 1536 2092 10132
intro 10133
dne 10134
mp 1534 10129 10135
intro 10136
mp 1515 2092 2092
intro 10138
intro 10139
mp 1536 2092 10140
intro 10141
dne 10142
mp 1515 10137 10143
intro 10144
mp 1537 10145 2092
mp 9214 2092 10146
intro 10147
gen 10148
mp 1539 2092 10149
intro 10150
dne 10151
mp 9197 2092 10152
intro 10153
gen 10154
mp 1542 2092 10155
intro 10156
dne 10157
mp 9180 2092 10158
intro 10159
gen 10160
mp 1545 2092 10161
intro 10162
dne 10163
mp 9164 2092 10164
intro 10165
gen 10166
mp 1548 2092 10167
intro 10168
dne 10169
mp 9148 2092 10170
intro 10171
gen 10172
mp 1551 2092 10173
intro 10174
dne 10175
mp 9133 2092 10176
intro 10177
gen 10178
mp 1554 2092 10179
intro 10180
dne 10181
mp 9123 2092 10182
intro 10183
gen 10184
mp 1557 2092 10185
intro 10186
dne 10187
mp 9108 2092 10188
intro 10189
gen 10190
mp 1560 2092 10191
intro 10192
dne 10193
mp 9103 2092 10194
intro 10195
gen 10196
mp 1563 2092 10197
intro 10198
dne 10199
mp 9100 2092 10200
intro 10201
gen 10202
mp 1566 2092 10203
intro 10204
dne 10205
intro 10206
gen 10207
gen 10208
gen 10209
gen 10210
gen 10211
gen 10212
gen 10213
gen 10214
gen 10215
gen 10216
gen 10217
gen 10218
mp 1655 9086 10219
intro 10220
imp 1583 89
imp 1582 10222
= 1484 1508
+ 288 1
* 10225 10225
+ 10226 288
= 389 10227
imp 4063 5779
imp 10229 89
imp 10228 10230
= 5376 248
imp 10232 5843
all 10233
+ 380 17
* 10235 10235
+ 10236 380
= 10237 248
imp 5906 258
imp 10239 89
imp 10238 10240
all 10241
all 10242
spec 264 386 2092
spec 10243 396 10244
spec 10234 289 10245
spec 10231 302 10246
= 1490 314
imp 10248 89
imp 10224 10249
= 1493 1511
+ 292 1
* 10252 10252
+ 10253 292
= 5574 10254
= 389 292
= 5571 1
imp 10257 89
imp 10256 10258
imp 10259 89
imp 10255 10260
= 5382 248
= 5376 5
= 5379 1
imp 10264 89
imp 10263 10265
imp 10266 89
imp 10262 10267
all 10268
+ 5395 17
* 10270 10270
+ 10271 5395
= 10272 248
= 5395 5
imp 10274 258
imp 10275 89
imp 10273 10276
all 10277
all 10278
spec 264 1484 2092
spec 10279 1490 10280
spec 10269 1508 10281
spec 10261 314 10282
= 1502 323
imp 10284 89
imp 10251 10285
+ 9405 1
* 10287 10287
+ 10288 9405
= 9399 10289
= 5574 9405
= 5583 1
imp 10292 89
imp 10291 10293
imp 10294 89
imp 10290 10295
= 5391 248
= 5382 5
= 5388 1
imp 10299 89
imp 10298 10300
imp 10301 89
imp 10297 10302
all 10303
+ 5401 17
* 10305 10305
+ 10306 5401
= 10307 248
= 5401 5
imp 10309 258
imp 10310 89
imp 10308 10311
all 10312
all 10313
spec 264 1493 2092
spec 10314 1502 10315
spec 10304 1511 10316
spec 10296 323 10317
mp 1515 10318 2092
mp 10251 2092 2092
intro 10320
intro 10321
mp 10286 10319 10322
intro 10323
dne 10324
mp 10251 10283 10325
mp 10224 2092 2092
intro 10327
intro 10328
mp 10250 10326 10329
intro 10330
dne 10331
mp 10224 10247 10332
mp 10223 10333 5336
intro 10334
dne 10335
mp 1582 2092 10336
mp 10223 10333 5320
intro 10338
dne 10339
mp 1583 2092 10340
= 1487 311
imp 10342 89
imp 1584 10343
* 7274 7274
+ 10345 302
= 5571 10346
= 5404 1
imp 10348 89
imp 1583 10349
imp 10350 89
imp 10347 10351
= 5379 248
= 399 1
imp 10354 89
imp 5714 10355
imp 10356 89
imp 10353 10357
all 10358
+ 385 17
* 10360 10360
+ 10361 385
= 10362 248
imp 5777 258
imp 10364 89
imp 10363 10365
all 10366
all 10367
spec 264 266 2092
spec 10368 1487 10369
spec 10359 306 10370
spec 10352 311 10371
mp 10248 2092 2092
intro 10373
intro 10374
mp 10250 10326 10375
intro 10376
dne 10377
mp 10248 10372 10378
mp 10344 10379 5304
intro 10380
dne 10381
mp 1584 2092 10382
imp 1586 89
imp 1585 10384
* 7262 7262
+ 10386 306
= 5404 10387
imp 1584 5599
imp 10389 89
imp 10388 10390
= 399 248
imp 10392 5654
all 10393
+ 386 17
* 10395 10395
+ 10396 386
= 10397 248
imp 5714 258
imp 10399 89
imp 10398 10400
all 10401
all 10402
spec 264 270 2092
spec 10403 271 10404
spec 10394 307 10405
spec 10391 308 10406
mp 10342 2092 2092
intro 10408
intro 10409
mp 10344 10379 10410
intro 10411
dne 10412
mp 10342 10407 10413
mp 10385 10414 5288
intro 10415
dne 10416
mp 1585 2092 10417
mp 10385 10414 5272
intro 10419
dne 10420
mp 1586 2092 10421
imp 1588 89
imp 1587 10423
= 1496 230
* 8124 8124
+ 10426 308
= 275 10427
imp 1586 5478
imp 10429 89
imp 10428 10430
= 1487 248
imp 10432 5532
all 10433
+ 266 17
* 10435 10435
+ 10436 266
= 10437 248
imp 5597 258
imp 10439 89
imp 10438 10440
all 10441
all 10442
spec 264 272 2092
spec 10443 282 10444
spec 10434 133 10445
spec 10431 118 10446
= 1499 320
imp 10448 89
imp 10425 10449
+ 9408 1
* 10451 10451
+ 10452 9408
= 5583 10453
= 275 9408
= 5580 1
imp 10456 89
imp 10455 10457
imp 10458 89
imp 10454 10459
= 5388 248
= 1487 5
= 5385 1
imp 10463 89
imp 10462 10464
imp 10465 89
imp 10461 10466
all 10467
+ 5404 17
* 10469 10469
+ 10470 5404
= 10471 248
= 5404 5
imp 10473 258
imp 10474 89
imp 10472 10475
all 10476
all 10477
spec 264 1496 2092
spec 10478 1499 10479
spec 10468 230 10480
spec 10460 320 10481
mp 10284 2092 2092
intro 10483
intro 10484
mp 10286 10319 10485
intro 10486
dne 10487
mp 10284 10482 10488
mp 10425 2092 2092
intro 10490
intro 10491
mp 10450 10489 10492
intro 10493
dne 10494
mp 10425 10447 10495
mp 10424 10496 5256
intro 10497
dne 10498
mp 1587 2092 10499
mp 10424 10496 5240
intro 10501
dne 10502
mp 1588 2092 10503
= 408 248
imp 10505 89
imp 1589 10506
* 119 119
+ 10508 118
= 5580 10509
= 4490 1
imp 10511 89
imp 1588 10512
imp 10513 89
imp 10510 10514
= 5385 248
= 286 1
imp 10517 89
imp 9499 10518
imp 10519 89
imp 10516 10520
all 10521
+ 271 17
* 10523 10523
+ 10524 271
= 10525 248
imp 5476 258
imp 10527 89
imp 10526 10528
all 10529
all 10530
spec 264 283 2092
spec 10531 408 10532
spec 10522 17 10533
spec 10515 248 10534
mp 10448 2092 2092
intro 10536
intro 10537
mp 10450 10489 10538
intro 10539
dne 10540
mp 10448 10535 10541
mp 10507 10542 5232
intro 10543
dne 10544
mp 1589 2092 10545
= 4490 9410
imp 10547 9424
= 286 248
imp 10549 9464
all 10550
+ 272 17
* 10552 10552
+ 10553 272
= 10554 248
imp 9499 258
imp 10556 89
imp 10555 10557
all 10558
all 10559
spec 264 287 2092
spec 10560 288 10561
spec 10551 5 10562
spec 10548 1 10563
mp 10505 2092 2092
intro 10565
intro 10566
mp 10507 10542 10567
intro 10568
dne 10569
mp 10505 10564 10570
mp 1593 10571 9287
intro 10572
dne 10573
mp 1590 2092 10574
mp 1593 10571 9279
intro 10576
dne 10577
mp 1591 10575 10578
intro 10579
mp 1594 10546 10580
intro 10581
mp 1597 10504 10582
intro 10583
mp 1600 10500 10584
intro 10585
mp 1603 10422 10586
intro 10587
mp 1606 10418 10588
intro 10589
mp 1609 10383 10590
intro 10591
mp 1612 10341 10592
intro 10593
mp 1615 10337 10594
intro 10595
intro 10596
gen 10597
gen 10598
gen 10599
gen 10600
gen 10601
gen 10602
gen 10603
gen 10604
gen 10605
gen 10606
gen 10607
gen 10608
gen 10609
gen 10610
gen 10611
gen 10612
gen 10613
gen 10614
gen 10615
gen 10616
mp 1639 10221 10617
intro 10618
+ 402 298
* 10620 10620
+ 10621 402
= 10622 9706
+ 396 3181
+ 10624 3183
= 10625 3187
imp 10626 3197
imp 10627 89
imp 10628 89
imp 10623 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
spec 1565 289 2092
+ 5410 5419
* 10660 10660
+ 10661 5410
= 10662 9675
+ 266 3128
+ 10664 3130
+ 9169 3133
= 10665 10666
imp 10667 3144
imp 10668 89
imp 10669 89
imp 10663 10670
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
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
spec 10656 302 2092
+ 5388 417
* 10698 10698
+ 10699 5388
= 10700 9645
+ 9150 3081
+ 9153 3083
= 10702 10703
imp 10704 3091
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
spec 10694 306 2092
+ 5583 9405
* 10732 10732
+ 10733 5583
= 10734 9610
+ 9135 2347
= 10736 9139
imp 10737 2361
imp 10738 89
imp 10739 89
imp 10735 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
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
spec 10728 307 2092
+ 1502 1511
* 10762 10762
+ 10763 1502
= 10764 9570
imp 9130 2274
imp 10766 89
imp 10767 89
imp 10765 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
spec 10758 308 2092
+ 307 9408
* 10787 10787
+ 10788 307
+ 411 10789
* 10790 10790
+ 10791 411
+ 298 10792
* 10793 10793
+ 10794 298
= 10795 9537
+ 302 2180
+ 10797 2182
= 10798 2186
imp 10799 89
imp 9115 10800
imp 10801 89
imp 10802 89
imp 10796 10803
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
imp 10814 89
all 10815
imp 10816 89
spec 10783 133 2092
+ 308 230
* 10819 10819
+ 10820 308
+ 5422 10821
* 10822 10822
+ 10823 5422
+ 5419 10824
* 10825 10825
+ 10826 5419
= 10827 9496
+ 306 1988
+ 10829 1990
+ 2177 1993
= 10830 10831
imp 10832 89
imp 9104 10833
imp 10834 89
imp 10835 89
imp 10828 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
spec 10815 118 2092
= 426 9458
+ 1819 1862
+ 1822 1865
= 10850 10851
imp 10852 89
imp 1817 10853
imp 10854 89
imp 10855 89
imp 10849 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
spec 10845 17 2092
+ 118 234
* 10866 10866
+ 10867 118
+ 9408 10868
* 10869 10869
+ 10870 9408
+ 9405 10871
* 10872 10872
+ 10873 9405
= 10874 9419
* 287 1
+ 9093 10876
= 10877 9096
imp 10878 89
imp 9092 10879
imp 10880 89
imp 10881 89
imp 10875 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
spec 10862 5 2092
= 1514 1514
imp 1642 89
imp 10889 10890
imp 10891 89
spec 10885 1 2092
refl 1514
law 10894
mp 10889 2092 10895
mp 1473 2092 2092
mp 1481 10897 2092
intro 10898
mp 1642 10896 10899
intro 10900
mp 10892 10893 10901
intro 10902
mp 10887 10888 10903
intro 10904
mp 10864 10865 10905
intro 10906
mp 10847 10848 10907
intro 10908
mp 10817 10818 10909
intro 10910
mp 10785 10786 10911
intro 10912
mp 10760 10761 10913
intro 10914
mp 10730 10731 10915
intro 10916
mp 10696 10697 10917
intro 10918
mp 10658 10659 10919
intro 10920
intro 10921
intro 10922
gen 10923
gen 10924
gen 10925
gen 10926
gen 10927
gen 10928
gen 10929
gen 10930
gen 10931
gen 10932
gen 10933
gen 10934
mp 1581 10619 10935
intro 10936
= 8301 751
imp 10938 89
all 10939
imp 10940 89
+ 756 306
= 17 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 773
imp 10950 89
imp 10951 89
imp 1776 10952
imp 10953 89
imp 10954 89
imp 1764 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
spec 10964 199 2092
= 271 473
imp 10968 478
imp 10969 89
imp 10970 89
imp 2693 10971
imp 10972 89
imp 10973 89
all 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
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
imp 1776 1446
imp 11010 89
imp 11011 89
imp 1764 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
= 8301 1343
imp 11021 89
all 11022
imp 11023 89
+ 1348 306
= 17 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11024 11030
imp 11031 89
imp 11032 1365
imp 11033 89
imp 11034 89
imp 1776 11035
imp 11036 89
imp 11037 89
imp 1764 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11020 11046
imp 11009 11047
= 270 473
imp 11049 478
imp 11050 89
imp 11051 89
imp 8234 11052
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
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 749 10952
imp 11091 89
imp 11092 89
imp 735 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
= 8429 1343
imp 11102 89
all 11103
imp 11104 89
+ 1348 302
= 17 11106
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 11105 11111
imp 11112 89
imp 11113 1365
imp 11114 89
imp 11115 89
imp 749 11116
imp 11117 89
imp 11118 89
imp 735 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11101 11127
imp 11090 11128
all 11129
imp 8362 1274
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
+ 8737 1
= 11169 1343
imp 11170 89
all 11171
imp 11172 89
+ 1348 289
= 17 11174
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11173 11179
imp 11180 89
imp 11181 1365
imp 11182 89
imp 11183 89
imp 749 11184
imp 11185 89
imp 11186 89
imp 735 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 1339 11195
imp 11168 11196
all 11197
all 11198
spec 1384 118 2092
spec 11199 17 11200
spec 11130 5 11201
spec 11048 1 11202
mp 1312 11203 2092
mp 1339 11204 2092
mp 1379 10967 11205
intro 11206
mp 10966 2092 11207
intro 11208
gen 11209
mp 1430 2092 11210
intro 11211
dne 11212
intro 11213
intro 11214
gen 11215
gen 11216
gen 11217
mp 1465 10937 11218
intro 11219
* 8475 5
s 11221
= 8301 11222
imp 11223 89
all 11224
imp 11225 89
* 1 11222
+ 11227 306
= 17 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11226 11233
imp 11234 89
imp 8574 686
all 11236
all 11237
all 11238
imp 11239 89
imp 11235 11240
imp 11241 89
imp 11242 89
imp 1776 11243
imp 11244 89
imp 11245 89
imp 1764 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
= 8429 2541
imp 11255 89
all 11256
imp 11257 89
+ 2546 302
= 17 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11258 11264
imp 11265 89
imp 11266 2564
imp 11267 89
imp 11268 89
imp 8201 11269
imp 11270 89
imp 11271 89
imp 8189 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
= 175 2775
imp 11281 89
all 11282
imp 11283 89
= 7 955
imp 11285 89
all 11286
imp 11287 89
* 1 955
+ 11289 5
= 307 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11288 11295
imp 11296 89
imp 11297 900
imp 11284 11298
all 11299
all 11300
imp 11301 89
imp 11266 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
all 11308
* 8536 5
s 11310
= 591 11311
imp 11312 89
all 11313
imp 11314 89
* 1 11311
+ 11316 118
= 17 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11315 11322
imp 11323 89
= 175 2555
imp 11325 89
all 11326
imp 11327 89
imp 1097 900
imp 11328 11329
all 11330
all 11331
imp 11332 89
imp 11324 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
= 289 1245
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 1243 11346
imp 11347 89
imp 11348 900
imp 1237 11349
all 11350
all 11351
imp 11352 89
imp 1233 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
all 11361
all 11362
spec 1268 5 2092
spec 11363 1 11364
spec 1266 174 11365
spec 11341 308 11366
= 11169 11311
imp 11368 89
all 11369
imp 11370 89
+ 11316 289
= 17 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
= 591 8737
imp 11380 89
all 11381
imp 11382 89
imp 11383 686
all 11384
all 11385
all 11386
imp 11387 89
imp 11379 11388
imp 11389 89
imp 11390 89
imp 8313 11391
imp 11392 89
imp 11393 89
imp 8300 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
+ 8776 1
s 2775
* 11404 5
s 11405
= 11403 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 288
= 17 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
imp 8780 686
all 11420
all 11421
all 11422
imp 11423 89
imp 11419 11424
imp 11425 89
imp 11426 89
imp 8441 11427
imp 11428 89
imp 11429 89
imp 8428 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
= 118 8306
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 8305 11443
imp 11444 89
= 118 11372
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11371 11450
imp 11451 89
= 307 619
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 617 11457
imp 11458 89
imp 9010 684
imp 11459 11460
imp 11383 11461
all 11462
all 11463
all 11464
imp 11465 89
imp 11452 11466
imp 11467 89
imp 11468 89
imp 11445 11469
imp 11470 89
imp 11471 89
imp 8300 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
spec 11436 5 2092
spec 11475 1 2092
mp 8189 2092 2092
= 1341 8968
imp 11481 89
all 11482
imp 11483 89
+ 8973 307
= 133 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 11484 11490
imp 11491 89
= 364 1130
imp 11493 89
all 11494
imp 11495 89
= 364 1340
imp 11497 89
all 11498
imp 11499 89
* 51 133
s 11501
= 7 11502
imp 11503 89
all 11504
imp 11505 89
* 1 11502
+ 11507 5
= 308 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11506 11513
imp 11514 89
imp 11515 8963
imp 11500 11516
spec 11300 0 2092
spec 11517 308 11518
= 0 736
imp 11520 89
= 2 1130
imp 11522 89
all 11523
imp 11524 89
= 0 1
imp 11526 89
imp 11527 805
imp 97 11528
spec 216 0 2092
spec 11529 736 11530
spec 97 736 2092
mp 11525 11531 11532
= 736 0
nz 133
law 11535
refl 0
law 11537
subst 197 0 736 2092 11538
mp 11534 11536 11539
intro 11540
mp 11521 11533 11541
mp 11496 11519 11542
mp 11492 11543 2092
mp 8201 2092 11544
mp 11266 2092 2092
= 17 306
imp 11547 89
* 590 307
s 11549
= 7 11550
imp 11551 89
all 11552
imp 11553 89
* 1 11550
+ 11555 5
= 306 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11554 11561
imp 11562 89
* 611 307
s 11564
= 175 11565
imp 11566 89
all 11567
imp 11568 89
* 1 11565
+ 11570 17
= 306 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11569 11576
imp 11577 89
= 737 289
imp 11579 89
all 11580
imp 11581 89
* 8475 306
s 11583
= 591 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 118
= 302 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
* 736 306
s 11598
= 7 11599
imp 11600 89
all 11601
imp 11602 89
* 1 11599
+ 11604 5
= 302 11605
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 11603 11610
imp 11611 89
imp 11612 2649
imp 11597 11613
imp 11582 11614
= 1313 288
imp 11616 89
all 11617
imp 11618 89
* 2539 302
s 11620
= 175 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 17
= 289 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
* 1130 302
s 11635
= 7 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 5
= 289 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
imp 11649 684
imp 11634 11650
imp 11619 11651
all 11652
* 611 289
s 11654
= 175 11655
imp 11656 89
all 11657
imp 11658 89
* 1 11655
+ 11660 17
= 288 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
* 590 289
s 11669
= 7 11670
imp 11671 89
all 11672
imp 11673 89
* 1 11670
+ 11675 5
= 288 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11674 11681
imp 11682 89
imp 11683 684
imp 11668 11684
imp 2833 11685
all 11686
all 11687
spec 11688 17 2092
spec 11653 5 11689
spec 11615 1 11690
mp 1961 11691 2092
= 7 11584
imp 11693 89
all 11694
imp 11695 89
+ 11589 5
= 302 11697
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 11696 11702
imp 11703 89
imp 11704 89
all 11705
* 174 302
s 11707
= 7 11708
imp 11709 89
all 11710
imp 11711 89
* 1 11708
+ 11713 5
= 289 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 11712 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
= 288 893
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 882 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
all 11734
spec 910 307 2092
spec 11735 308 11736
spec 11724 174 11737
= 7 11621
imp 11739 89
all 11740
imp 11741 89
+ 11626 5
= 289 11743
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
imp 11742 11748
imp 11749 89
* 8475 308
s 11751
= 591 11752
imp 11753 89
all 11754
imp 11755 89
* 1 11752
+ 11757 118
= 307 11758
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 11756 11763
imp 11764 89
= 7 11752
imp 11766 89
all 11767
imp 11768 89
+ 11757 5
= 307 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11769 11775
imp 11776 89
* 2539 307
s 11778
= 175 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 17
= 306 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
= 7 11779
imp 11793 89
all 11794
imp 11795 89
+ 11784 5
= 306 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11796 11802
imp 11803 89
imp 11804 110
imp 11792 11805
* 8536 306
s 11807
= 175 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 17
= 302 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
= 7 11808
imp 11822 89
all 11823
imp 11824 89
+ 11813 5
= 302 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11825 11831
imp 11832 89
imp 11833 110
imp 11821 11834
all 11835
= 175 8797
imp 11837 89
all 11838
imp 11839 89
+ 8802 17
= 289 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
imp 8810 110
imp 11848 11849
all 11850
all 11851
= 288 1033
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 1032 11857
imp 11858 89
= 288 634
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 632 11864
imp 11865 89
imp 11866 110
imp 11859 11867
all 11868
all 11869
all 11870
spec 1185 308 2092
spec 11871 133 11872
spec 11852 590 11873
spec 11836 1 11874
spec 11806 17 11875
+ 8475 1
= 11877 8737
imp 11878 89
all 11879
imp 11880 89
+ 2539 1
= 11882 8776
imp 11883 89
all 11884
imp 11885 89
imp 11750 11804
imp 11886 11887
s 287
= 175 11889
imp 11890 89
all 11891
imp 11892 89
* 174 289
s 11894
= 7 11895
imp 11896 89
all 11897
imp 11898 89
* 1 11895
+ 11900 5
= 288 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11899 11906
imp 11907 89
imp 11908 1252
imp 11893 11909
all 11910
spec 11911 590 2092
spec 11888 1 11912
= 11882 6
imp 11914 89
all 11915
imp 11916 89
imp 8844 11917
spec 181 590 2092
spec 11918 302 11919
mp 11582 11920 2092
mp 11881 11913 11921
mp 11704 11922 2092
mp 11777 11876 11923
mp 11765 11924 2092
subst 11750 1 17 11925 2092
mp 11597 2092 11926
intro 11927
gen 11928
mp 11706 11738 11929
intro 11930
dne 11931
mp 11578 11692 11932
imp 11612 89
all 11934
spec 11724 17 11737
= 175 11599
imp 11937 89
all 11938
imp 11939 89
+ 11604 17
= 302 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11940 11946
imp 11947 89
* 736 308
s 11949
= 175 11950
imp 11951 89
all 11952
imp 11953 89
* 1 11950
+ 11955 17
= 307 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11954 11961
imp 11962 89
= 7 11950
imp 11964 89
all 11965
imp 11966 89
+ 11955 5
= 307 11968
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 11967 11973
imp 11974 89
* 1130 307
s 11976
= 175 11977
imp 11978 89
all 11979
imp 11980 89
* 1 11977
+ 11982 17
= 306 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11981 11988
imp 11989 89
= 7 11977
imp 11991 89
all 11992
imp 11993 89
+ 11982 5
= 306 11995
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11994 12000
imp 12001 89
imp 12002 110
imp 11990 12003
* 1340 306
s 12005
= 175 12006
imp 12007 89
all 12008
imp 12009 89
* 1 12006
+ 12011 17
= 302 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12010 12017
imp 12018 89
= 7 12006
imp 12020 89
all 12021
imp 12022 89
+ 12011 5
= 302 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 12023 12029
imp 12030 89
imp 12031 110
imp 12019 12032
all 12033
spec 11852 118 11873
spec 12034 1 12035
spec 12004 5 12036
= 737 8737
imp 12038 89
all 12039
imp 12040 89
= 1313 8776
imp 12042 89
all 12043
imp 12044 89
imp 11649 12002
imp 12045 12046
spec 11911 118 2092
spec 12047 1 12048
= 4491 8737
imp 12050 89
all 12051
imp 12052 89
= 10225 5
imp 12054 89
all 12055
imp 12056 89
imp 12057 8844
imp 11619 12058
= 1341 17
imp 12060 89
all 12061
imp 12062 89
= 1341 5
imp 12064 89
all 12065
imp 12066 89
imp 114 12067
imp 12063 12068
all 12069
spec 131 590 2092
spec 12070 302 12071
spec 12059 2555 12072
mp 11582 12073 2092
spec 108 302 2092
mp 12053 12074 12075
mp 12041 12049 12076
mp 11612 12077 2092
mp 11975 12037 12078
mp 11963 12079 2092
subst 11649 1 5 12080 2092
mp 11948 2092 12081
intro 12082
gen 12083
mp 11935 11936 12084
intro 12085
dne 12086
mp 11563 11933 12087
intro 12088
= 119 302
imp 12090 89
all 12091
imp 12092 89
= 118 1
imp 12094 89
imp 12095 8834
imp 1190 12096
spec 216 17 2092
spec 12097 306 12098
= 737 6
imp 12100 89
all 12101
imp 12102 89
imp 12103 1190
spec 828 17 2092
spec 12104 306 12105
mp 2559 12106 2092
mp 12093 12099 12107
mp 11548 12108 2092
mp 1961 12089 12109
mp 684 2092 12110
intro 12111
= 283 426
imp 12113 1390
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
all 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
s 2555
* 12152 133
s 12153
= 175 12154
imp 12155 89
all 12156
imp 12157 89
* 1 12154
+ 12159 17
= 308 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12158 12165
imp 12166 89
+ 11889 1
= 12168 12154
imp 12169 89
all 12170
imp 12171 89
+ 12159 287
= 308 12173
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 12172 12178
imp 12179 89
s 283
+ 12181 1
s 8737
* 12183 308
s 12184
= 12182 12185
imp 12186 89
all 12187
imp 12188 89
* 1 12185
+ 12190 283
= 307 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12189 12196
imp 12197 89
= 7 12185
imp 12199 89
all 12200
imp 12201 89
+ 12190 5
= 307 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12202 12208
imp 12209 89
imp 12210 9421
imp 12198 12211
s 8776
* 12213 307
s 12214
= 175 12215
imp 12216 89
all 12217
imp 12218 89
* 1 12215
+ 12220 17
= 306 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12219 12226
imp 12227 89
= 7 12215
imp 12229 89
all 12230
imp 12231 89
+ 12220 5
= 306 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12232 12238
imp 12239 89
imp 12240 110
imp 12228 12241
all 12242
* 590 306
s 12244
= 175 12245
imp 12246 89
all 12247
imp 12248 89
* 1 12245
+ 12250 17
= 302 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12249 12256
imp 12257 89
= 7 12245
imp 12259 89
all 12260
imp 12261 89
+ 12250 5
= 302 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12262 12268
imp 12269 89
imp 12270 110
imp 12258 12271
all 12272
all 12273
= 289 1033
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 1032 12279
imp 12280 89
= 289 634
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 632 12286
imp 12287 89
imp 12288 110
imp 12281 12289
all 12290
all 12291
all 12292
spec 1185 133 2092
spec 12293 118 12294
spec 12274 2775 12295
spec 12243 288 12296
spec 12212 5 12297
mp 12180 12298 2092
s 6
* 12300 308
s 12301
= 591 12302
imp 12303 89
all 12304
imp 12305 89
* 1 12302
+ 12307 118
= 307 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12306 12313
imp 12314 89
subst 12315 17 306 2092 2092
mp 12167 12299 12316
imp 3372 646
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
* 2555 133
s 12356
= 7 12357
imp 12358 89
all 12359
imp 12360 89
* 1 12357
+ 12362 5
= 308 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12361 12368
imp 12369 89
= 11403 12357
imp 12371 89
all 12372
imp 12373 89
+ 12362 288
= 308 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
* 8737 308
s 12383
= 12168 12384
imp 12385 89
all 12386
imp 12387 89
* 1 12384
+ 12389 287
= 307 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12388 12395
imp 12396 89
= 7 12384
imp 12398 89
all 12399
imp 12400 89
+ 12389 5
= 307 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12401 12407
imp 12408 89
imp 12409 1591
imp 12397 12410
* 8776 307
s 12412
= 175 12413
imp 12414 89
all 12415
imp 12416 89
* 1 12413
+ 12418 17
= 306 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12417 12424
imp 12425 89
= 7 12413
imp 12427 89
all 12428
imp 12429 89
+ 12418 5
= 306 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
imp 12438 110
imp 12426 12439
all 12440
spec 12274 306 12295
spec 12441 289 12442
spec 12411 1 12443
* 2555 307
s 12445
= 11403 12446
imp 12447 89
all 12448
imp 12449 89
* 1 12446
+ 12451 288
= 306 12452
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 12450 12457
imp 12458 89
= 8429 2555
imp 12460 89
all 12461
imp 12462 89
= 11169 8737
imp 12464 89
all 12465
imp 12466 89
* 8737 306
s 12468
= 7 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 5
= 302 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
imp 12482 12409
imp 12467 12483
= 175 8776
imp 12485 89
all 12486
imp 12487 89
imp 11721 1097
imp 12488 12489
all 12490
spec 12491 306 2092
spec 12484 289 12492
spec 92 2775 2092
mp 12463 12493 12494
mp 12459 12495 2092
mp 12382 12444 12496
* 6 308
s 12498
= 175 12499
imp 12500 89
all 12501
imp 12502 89
* 1 12499
+ 12504 17
= 307 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12503 12510
imp 12511 89
subst 12512 17 306 2092 2092
mp 12370 12497 12513
subst 12355 289 1 12514 2092
subst 12151 288 5 12317 12515
mp 684 2092 12516
intro 12517
mp 11548 12112 12518
intro 12519
dne 12520
intro 12521
intro 12522
intro 12523
gen 12524
gen 12525
gen 12526
mp 2563 11546 12527
intro 12528
mp 11268 11545 12529
intro 12530
mp 11271 11480 12531
intro 12532
mp 11274 11479 12533
intro 12534
mp 11477 11478 12535
intro 12536
intro 12537
mp 11301 2092 2092
intro 12539
intro 12540
mp 11303 2092 12541
intro 12542
dne 12543
mp 11301 12538 12544
intro 12545
intro 11546
intro 12547
mp 11303 2092 12548
intro 12549
dne 12550
mp 11266 12546 12551
intro 12552
mp 11304 12553 2092
mp 11438 2092 12554
intro 12555
gen 12556
mp 11306 2092 12557
intro 12558
dne 12559
mp 11402 2092 12560
intro 12561
gen 12562
mp 11309 11367 12563
intro 12564
dne 12565
intro 12566
mp 772 2092 2092
intro 12568
intro 12569
mp 1326 2092 12570
intro 12571
dne 12572
mp 772 12567 12573
intro 12574
mp 1325 2092 2092
intro 12576
intro 12577
mp 1326 2092 12578
intro 12579
dne 12580
mp 1325 12575 12581
intro 12582
mp 1327 2092 2092
intro 12584
intro 12585
mp 1329 2092 12586
intro 12587
dne 12588
mp 1327 12583 12589
intro 12590
mp 1329 2092 8910
intro 12592
dne 12593
mp 749 12591 12594
intro 12595
mp 1330 2092 2092
intro 12597
intro 12598
mp 1332 2092 12599
intro 12600
dne 12601
mp 1330 12596 12602
intro 12603
mp 1332 2092 8926
intro 12605
dne 12606
mp 735 12604 12607
intro 12608
mp 1333 12609 2092
mp 11280 2092 12610
intro 12611
gen 12612
mp 1335 2092 12613
intro 12614
dne 12615
mp 11254 2092 12616
intro 12617
gen 12618
mp 1338 2092 12619
intro 12620
dne 12621
intro 12622
intro 12623
gen 12624
gen 12625
gen 12626
gen 12627
mp 1385 11220 12628
intro 12629
imp 938 844
imp 805 12631
all 12632
+ 308 17
+ 12634 1
= 12635 5
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
imp 12642 89
imp 805 12643
imp 12644 89
imp 12645 89
all 12646
+ 307 118
+ 12648 1
= 12649 5
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 847 12654
imp 12655 89
imp 12656 89
imp 805 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
spec 857 119 2092
spec 12662 5 12663
= 175 306
imp 12665 89
all 12666
imp 12667 89
imp 11721 900
imp 12668 12669
all 12670
all 12671
imp 12672 89
imp 1957 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 1252 1205
imp 1237 12682
all 12683
all 12684
imp 12685 89
all 12686
= 8124 5
imp 12688 89
all 12689
imp 12690 89
= 8 308
imp 12692 89
all 12693
imp 12694 89
imp 12695 844
imp 805 12696
all 12697
= 7010 5
imp 12699 89
all 12700
imp 12701 89
imp 11721 1205
imp 12668 12703
all 12704
all 12705
imp 12706 89
all 12707
imp 12708 89
imp 12702 12709
imp 12698 12710
imp 805 12711
= 7262 5
imp 12713 89
all 12714
imp 12715 89
imp 11908 1205
imp 1082 12717
all 12718
all 12719
imp 12720 89
all 12721
imp 12722 89
imp 12716 12723
imp 847 12724
imp 805 12725
all 12726
= 287 1090
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 1088 12732
imp 12733 89
imp 12734 1205
imp 1082 12735
all 12736
all 12737
imp 12738 89
all 12739
imp 12740 89
imp 8830 12741
imp 847 12742
imp 805 12743
all 12744
all 12745
spec 1218 133 2092
spec 12746 118 12747
spec 12727 17 12748
spec 12712 1 12749
mp 805 12750 2092
mp 12633 12751 2092
= 8124 12634
imp 12753 89
all 12754
imp 12755 89
= 7010 12648
imp 12757 89
all 12758
imp 12759 89
imp 12653 12702
imp 12760 12761
= 7262 17
imp 12763 89
all 12764
imp 12765 89
imp 114 12716
imp 12766 12767
all 12768
+ 133 5
spec 131 133 2092
spec 12769 12770 12771
spec 12762 1 12772
= 12770 12770
spec 12754 5 2092
refl 12770
law 12776
mp 12774 12775 12777
intro 12778
mp 12756 12773 12779
mp 12639 12780 2092
mp 12691 12752 12781
= 1313 2651
imp 12783 89
all 12784
imp 12785 89
+ 2656 308
= 17 12787
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 12786 12792
imp 12793 89
= 175 302
imp 12795 89
all 12796
imp 12797 89
imp 11908 900
imp 12798 12799
all 12800
all 12801
imp 12802 89
imp 12794 12803
imp 12804 89
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
all 12809
imp 12810 89
= 737 8515
imp 12812 89
all 12813
imp 12814 89
+ 8520 133
= 5 12816
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
imp 12815 12821
imp 12822 89
= 133 11290
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 11288 12828
imp 12829 89
= 118 11290
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 11288 12835
imp 12836 89
imp 12830 12837
imp 12668 12838
all 12839
all 12840
imp 12841 89
imp 12823 12842
imp 12843 89
imp 12844 89
all 12845
imp 12695 990
imp 805 12847
all 12848
= 8 307
imp 12850 89
all 12851
imp 12852 89
imp 12853 1068
imp 805 12854
all 12855
= 175 8553
imp 12857 89
all 12858
imp 12859 89
+ 8558 17
= 5 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12860 12866
imp 12867 89
= 308 1090
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 1088 12873
imp 12874 89
imp 12875 1104
imp 12798 12876
all 12877
all 12878
imp 12879 89
imp 12868 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 840 12885
imp 12856 12886
imp 1064 12887
imp 840 942
imp 805 12889
all 12890
= 175 958
imp 12892 89
all 12893
imp 12894 89
+ 8594 17
= 5 12896
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 12895 12901
imp 12902 89
= 307 1245
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 1243 12908
imp 12909 89
= 118 1245
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 1243 12915
imp 12916 89
imp 12910 12917
imp 1082 12918
all 12919
all 12920
imp 12921 89
imp 12903 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 938 12927
imp 12891 12928
imp 934 12929
all 12930
spec 1120 1 2092
spec 1119 5 12932
spec 12931 118 12933
spec 12888 17 12934
mp 801 12935 2092
mp 12849 12936 2092
= 12649 17
imp 12938 89
all 12939
imp 12940 89
= 119 12648
imp 12942 89
all 12943
imp 12944 89
+ 306 133
= 134 12946
imp 12947 89
all 12948
imp 12949 89
+ 12946 1
= 12951 5
imp 12952 89
all 12953
imp 12954 89
imp 12955 1190
imp 12950 12956
= 8124 17
imp 12958 89
all 12959
imp 12960 89
imp 114 12691
imp 12961 12962
all 12963
spec 131 17 2092
spec 12964 12634 12965
spec 12957 5 12966
+ 17 308
= 12968 12634
spec 12943 308 2092
spec 8058 308 8059
mp 12969 12970 12971
intro 12972
mp 12945 12967 12973
mp 12941 12974 2092
mp 123 12937 12975
= 1341 2777
imp 12977 89
all 12978
imp 12979 89
+ 2782 307
= 17 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12980 12986
imp 12987 89
= 175 289
imp 12989 89
all 12990
imp 12991 89
* 174 288
s 12993
= 7 12994
imp 12995 89
all 12996
imp 12997 89
* 1 12994
+ 12999 5
= 287 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12998 13005
imp 13006 89
imp 13007 900
imp 12992 13008
all 13009
all 13010
imp 13011 89
imp 12988 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
spec 13018 1 2092
imp 11721 12837
imp 12668 13022
all 13023
all 13024
imp 13025 89
imp 12823 13026
imp 13027 89
spec 12806 17 2092
mp 12823 2092 2092
= 308 11556
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 11554 13035
imp 13036 89
= 133 11556
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 11554 13042
imp 13043 89
imp 13037 13044
imp 1961 13045
= 308 1245
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 1243 13051
imp 13052 89
imp 12910 13053
imp 12992 13054
all 13055
spec 13056 5 2092
spec 13046 1 13057
mp 12668 13058 2092
imp 11683 13037
imp 1961 13060
imp 13007 12910
imp 12992 13062
all 13063
spec 13064 5 2092
spec 13061 1 13065
mp 12668 13066 2092
mp 11721 13067 2092
mp 12830 13059 13068
intro 13069
intro 13070
gen 13071
gen 13072
mp 13025 13030 13073
intro 13074
mp 13028 13029 13075
intro 13076
mp 12808 13021 13077
intro 13078
intro 13079
mp 12841 2092 2092
intro 13081
intro 13082
mp 12843 2092 13083
intro 13084
dne 13085
mp 12841 13080 13086
intro 13087
intro 13030
intro 13089
mp 12843 2092 13090
intro 13091
dne 13092
mp 12823 13088 13093
intro 13094
mp 12844 13095 2092
mp 13020 2092 13096
intro 13097
gen 13098
mp 12846 12976 13099
intro 13100
dne 13101
mp 12811 2092 13102
intro 13103
gen 13104
mp 12687 12782 13105
intro 13106
dne 13107
intro 13108
mp 12639 2092 2092
intro 13110
intro 13111
mp 12641 2092 13112
intro 13113
dne 13114
mp 12639 13109 13115
intro 13116
mp 12633 2092 2092
intro 13118
intro 13119
mp 12641 2092 13120
intro 13121
dne 13122
mp 12633 13117 13123
intro 13124
mp 12642 2092 2092
intro 13126
intro 13127
mp 12644 2092 13128
intro 13129
dne 13130
mp 12642 13125 13131
intro 13132
mp 805 2092 2092
intro 13134
intro 13135
mp 12644 2092 13136
intro 13137
dne 13138
mp 805 13133 13139
intro 13140
mp 12645 13141 2092
mp 12681 2092 13142
intro 13143
gen 13144
mp 12647 12664 13145
intro 13146
dne 13147
gen 13148
gen 13149
gen 13150
gen 13151
mp 1269 12630 13152
intro 13153
= 175 133
imp 13155 89
all 13156
imp 13157 89
imp 1252 12837
imp 13158 13159
all 13160
all 13161
imp 13162 89
all 13163
imp 13164 89
imp 840 13165
all 13166
= 25 17
imp 13168 89
all 13169
imp 13170 89
spec 13166 5 2092
spec 92 5 2092
mp 13171 13172 13173
intro 13174
= 175 736
imp 13176 89
all 13177
imp 13178 89
imp 13179 13159
all 13180
all 13181
imp 13182 89
all 13183
imp 13184 89
imp 997 13185
imp 13166 13186
all 13187
= 2 17
imp 13189 89
all 13190
imp 13191 89
= 175 0
imp 13193 89
all 13194
imp 13195 89
imp 13196 1206
all 13197
all 13198
imp 13199 89
all 13200
imp 13201 89
imp 13192 13202
ind 13166
= 0 893
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 882 13209
imp 13210 89
imp 11297 13211
imp 13196 13212
all 13213
all 13214
spec 13200 0 2092
= 175 17
imp 13217 89
all 13218
imp 13219 89
spec 187 5 2092
= 591 5
imp 13222 89
all 13223
imp 13224 89
imp 97 13225
imp 610 13226
= 737 17
imp 13228 89
all 13229
imp 13230 89
imp 114 8834
imp 13231 13232
all 13233
spec 131 6 2092
spec 13234 0 13235
spec 13227 5 13236
mp 13196 13237 2092
spec 97 5 2092
mp 13192 13238 13239
mp 13220 13221 13240
intro 13241
dne 13242
intro 13243
intro 13244
gen 13245
gen 13246
mp 13215 13216 13247
intro 13248
intro 13249
mp 13203 13204 13250
mp 840 2092 2092
= 175 1130
imp 13253 89
all 13254
imp 13255 89
imp 11721 1104
imp 13256 13257
all 13258
all 13259
imp 13260 89
all 13261
imp 13262 89
imp 11563 89
all 13264
imp 1252 89
all 13266
imp 13267 89
= 289 893
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 882 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
all 13278
spec 910 308 2092
spec 13279 133 13280
spec 13268 5 13281
= 175 1340
imp 13283 89
all 13284
imp 13285 89
imp 11908 12917
imp 13286 13287
all 13288
all 13289
imp 13290 89
all 13291
imp 13292 89
= 5 11956
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 11954 13298
imp 13299 89
imp 13053 12917
imp 1237 13301
all 13302
all 13303
imp 13304 89
imp 13300 13305
imp 13306 89
imp 13307 89
all 13308
= 364 308
imp 13310 89
all 13311
imp 13312 89
= 59 307
imp 13314 89
all 13315
imp 13316 89
imp 12695 13317
imp 805 13318
all 13319
= 5 11983
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 11981 13325
imp 13326 89
= 307 11714
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 11712 13332
imp 13333 89
= 118 11714
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 11712 13339
imp 13340 89
imp 13334 13341
imp 12668 13342
all 13343
all 13344
imp 13345 89
imp 13327 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 12695 13351
imp 13320 13352
imp 13313 13353
= 364 307
imp 13355 89
all 13356
imp 13357 89
= 59 306
imp 13359 89
all 13360
imp 13361 89
imp 840 13362
imp 805 13363
all 13364
= 5 12251
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 12249 13370
imp 13371 89
= 306 11901
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 11899 13377
imp 13378 89
= 118 11901
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 11899 13384
imp 13385 89
imp 13379 13386
imp 1082 13387
all 13388
all 13389
imp 13390 89
imp 13372 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 12853 13396
imp 13365 13397
imp 13358 13398
all 13399
= 302 1090
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 1088 13405
imp 13406 89
imp 13407 1104
imp 1082 13408
all 13409
all 13410
imp 13411 89
imp 1078 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 840 13417
imp 1071 13418
imp 1064 13419
all 13420
all 13421
spec 1120 5 2092
spec 13422 118 13423
spec 13400 17 13424
spec 13354 1 13425
mp 934 13426 2092
= 8 306
imp 13428 89
all 13429
imp 13430 89
imp 13431 13317
imp 805 13432
spec 13433 1 2092
mp 805 13434 2092
= 134 307
imp 13436 89
all 13437
imp 13438 89
= 25 308
imp 13440 89
all 13441
imp 13442 89
imp 12691 114
imp 13443 13444
spec 131 1 2092
spec 130 118 13446
spec 13445 308 13447
mp 938 13448 2092
mp 13439 13449 2092
mp 12853 13435 13450
intro 13451
intro 13452
gen 13453
mp 945 13427 13454
= 7262 133
imp 13456 89
all 13457
imp 13458 89
= 25 302
imp 13460 89
all 13461
imp 13462 89
imp 8830 114
imp 13463 13464
spec 130 307 13446
spec 13465 118 13466
= 8 302
imp 13468 89
all 13469
imp 13470 89
imp 11612 13471
= 8 289
imp 13473 89
all 13474
imp 13475 89
imp 11721 13476
all 13477
= 8 288
imp 13479 89
all 13480
imp 13481 89
imp 11731 13482
all 13483
all 13484
spec 1125 307 2092
spec 13485 308 13486
spec 13478 17 13487
spec 13472 1 13488
mp 11563 13489 2092
mp 13431 13467 13490
mp 13459 13491 2092
mp 938 13455 13492
imp 13007 13341
imp 11284 13494
all 13495
all 13496
imp 13497 89
all 13498
imp 13499 89
spec 13498 1 2092
= 5 308
imp 13502 89
= 307 8803
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 8801 13508
imp 13509 89
= 133 8803
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 8801 13515
imp 13516 89
imp 13510 13517
imp 1780 13518
= 308 11901
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 11899 13524
imp 13525 89
imp 13379 13526
imp 12798 13527
all 13528
spec 13529 5 2092
spec 13519 1 13530
mp 1237 13531 2092
* 590 288
s 13533
= 7 13534
imp 13535 89
all 13536
imp 13537 89
* 1 13534
+ 13539 5
= 287 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 13538 13545
imp 13546 89
imp 13547 13510
imp 1780 13548
* 174 287
s 13550
= 7 13551
imp 13552 89
all 13553
imp 13554 89
* 1 13551
+ 13556 5
= 283 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13555 13562
imp 13563 89
imp 13564 13379
imp 12798 13565
all 13566
spec 13567 5 2092
spec 13549 1 13568
mp 1237 13569 2092
mp 11908 13570 2092
mp 13053 13532 13571
intro 13572
= 25 307
imp 13574 89
all 13575
imp 13576 89
imp 258 13225
imp 127 13578
spec 216 5 2092
spec 13579 308 13580
= 591 6
imp 13582 89
all 13583
imp 13584 89
imp 13585 127
spec 828 5 2092
spec 13586 308 13587
mp 13286 13588 2092
mp 13577 13581 13589
mp 13503 13590 2092
mp 1237 13573 13591
mp 12917 2092 13592
intro 13593
* 6 302
s 13595
= 175 13596
imp 13597 89
all 13598
imp 13599 89
* 1 13596
+ 13601 17
= 133 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13600 13607
imp 13608 89
= 1 17
refl 5
law 13611
subst 13610 5 308 2092 13612
* 1340 289
s 13614
= 7 13615
imp 13616 89
all 13617
imp 13618 89
* 1 13615
+ 13620 5
= 288 13621
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 13619 13626
imp 13627 89
* 2775 302
s 13629
= 7 13630
imp 13631 89
all 13632
imp 13633 89
* 1 13630
+ 13635 5
= 133 13636
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 13634 13641
imp 13642 89
= 737 13615
imp 13644 89
all 13645
imp 13646 89
+ 13620 133
= 288 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13647 13653
imp 13654 89
* 2775 288
s 13656
= 1313 13657
imp 13658 89
all 13659
imp 13660 89
* 1 13657
+ 13662 308
= 287 13663
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13661 13668
imp 13669 89
= 7 13657
imp 13671 89
all 13672
imp 13673 89
+ 13662 5
= 287 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 13674 13680
imp 13681 89
imp 13682 8964
imp 13670 13683
* 2555 287
s 13685
= 175 13686
imp 13687 89
all 13688
imp 13689 89
* 1 13686
+ 13691 17
= 283 13692
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 13690 13697
imp 13698 89
= 7 13686
imp 13700 89
all 13701
imp 13702 89
+ 13691 5
= 283 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13703 13709
imp 13710 89
imp 13711 110
imp 13699 13712
all 13713
* 590 283
s 13715
= 175 13716
imp 13717 89
all 13718
imp 13719 89
* 1 13716
+ 13721 17
= 282 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 13720 13727
imp 13728 89
= 7 13716
imp 13730 89
all 13731
imp 13732 89
+ 13721 5
= 282 13734
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 13733 13739
imp 13740 89
imp 13741 110
imp 13729 13742
all 13743
all 13744
= 272 1033
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
imp 1032 13750
imp 13751 89
= 272 634
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 632 13757
imp 13758 89
imp 13759 110
imp 13752 13760
all 13761
all 13762
all 13763
spec 1185 289 2092
spec 13764 302 13765
spec 13745 308 13766
spec 13714 118 13767
spec 13684 1 13768
mp 13655 13769 2092
mp 13628 13770 2092
subst 13643 118 1 13771 2092
intro 13772
* 6 288
s 13774
= 175 13775
imp 13776 89
all 13777
imp 13778 89
* 1 13775
+ 13780 17
= 287 13781
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
subst 5151 308 5 13613 5157
subst 13788 5 308 13789 2092
mp 13628 13773 13790
subst 13609 308 5 13613 13791
mp 12917 2092 13792
intro 13793
mp 13503 13594 13794
intro 13795
dne 13796
intro 13797
intro 13798
gen 13799
gen 13800
mp 13290 13501 13801
intro 13802
intro 13803
mp 13304 2092 2092
intro 13805
intro 13806
mp 13306 2092 13807
intro 13808
dne 13809
mp 13304 13804 13810
intro 13811
mp 13300 2092 2092
intro 13813
intro 13814
mp 13306 2092 13815
intro 13816
dne 13817
mp 13300 13812 13818
intro 13819
mp 13307 13820 2092
mp 13500 2092 13821
intro 13822
gen 13823
mp 13309 13493 13824
intro 13825
dne 13826
mp 13293 2092 13827
intro 13828
gen 13829
mp 13265 13282 13830
intro 13831
dne 13832
mp 13263 2092 13833
intro 13834
gen 13835
mp 13164 13252 13836
intro 13837
dne 13838
intro 13839
= 25 174
imp 13841 89
all 13842
imp 13843 89
imp 192 114
imp 13844 13845
spec 130 199 13446
spec 13846 17 13847
spec 108 1 2092
mp 108 13848 13849
mp 997 13850 2092
mp 840 13840 13851
intro 13852
intro 13853
gen 13854
mp 13188 13251 13855
mp 13167 13175 13856
intro 13857
intro 13858
intro 13859
gen 13860
gen 13861
gen 13862
gen 13863
mp 1219 13154 13864
intro 13865
+ 1041 5
= 13867 308
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 632 13872
imp 13873 89
+ 1041 17
= 13875 308
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 1032 13880
imp 13881 89
= 591 11950
imp 13883 89
all 13884
imp 13885 89
* 11950 1
+ 13887 118
= 13888 307
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13886 13893
imp 13894 89
+ 13887 5
= 13896 307
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 11967 13901
imp 13902 89
imp 13903 257
imp 13895 13904
* 11977 1
+ 13906 17
= 13907 306
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 11981 13912
imp 13913 89
+ 13906 5
= 13915 306
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 11994 13920
imp 13921 89
imp 13922 110
imp 13914 13923
all 13924
= 1154 302
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
imp 1153 13930
imp 13931 89
= 864 302
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 862 13937
imp 13938 89
imp 13939 110
imp 13932 13940
all 13941
all 13942
spec 1173 133 2092
spec 13943 877 13944
spec 13925 5 13945
spec 13905 1 13946
imp 11975 13903
* 1084 1
+ 13949 5
= 13950 306
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 1088 13955
imp 13956 89
imp 1097 13957
all 13958
= 302 893
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 882 13964
imp 13965 89
= 884 302
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 882 13971
imp 13972 89
imp 13966 13973
all 13974
all 13975
spec 1178 133 2092
spec 13976 118 13977
spec 13959 17 13978
spec 13948 5 13979
mp 1040 13980 2092
mp 13882 13947 13981
spec 13948 1 13979
mp 641 13983 2092
mp 13874 13982 13984
intro 13985
intro 13986
gen 13987
gen 13988
gen 13989
gen 13990
gen 13991
mp 1186 13866 13992
intro 13993
mp 882 2092 2092
intro 13995
intro 13996
mp 899 2092 13997
intro 13998
dne 13999
mp 882 2092 14000
mp 897 2092 2092
intro 14002
intro 14003
mp 899 2092 14004
intro 14005
dne 14006
spec 13877 1 2092
* 628 5
+ 14009 17
= 14010 1
subst 5164 133 893 2092 5170
= 14010 42
= 1041 633
spec 66 878 2092
spec 14014 1 14015
refl 884
law 14017
subst 14013 883 892 14016 14018
subst 14011 893 133 14012 14019
mp 885 14008 14020
intro 14021
mp 13879 2092 14022
intro 14023
gen 14024
mp 896 14007 14025
intro 14026
dne 14027
mp 888 14001 14028
intro 14029
intro 14030
gen 14031
gen 14032
gen 14033
gen 14034
mp 1179 13994 14035
intro 14036
imp 1140 89
all 14038
+ 1135 17
= 1136 14040
= 6919 8057
= 133 118
imp 14042 14043
= 8125 13
= 308 5
imp 14045 14046
all 14047
spec 46 118 2092
spec 14048 17 14049
spec 14044 1135 14050
* 1130 17
+ 14052 133
= 14053 1
= 307 1
* 1130 1
+ 14056 118
+ 14052 118
= 14057 14058
= 1 5
imp 840 257
imp 127 14061
spec 220 5 2092
spec 14062 1 14063
= 591 1130
imp 14065 89
all 14066
imp 14067 89
= 737 1340
imp 14069 89
all 14070
imp 14071 89
+ 1943 118
= 14073 307
+ 14056 133
= 14075 307
imp 14076 210
imp 14074 14077
imp 14072 14078
= 1313 2775
imp 14080 89
all 14081
imp 14082 89
+ 2650 133
= 14084 306
* 1340 1
+ 14086 308
= 14087 306
imp 14088 210
imp 14085 14089
imp 14083 14090
all 14091
= 1341 2555
imp 14093 89
all 14094
imp 14095 89
+ 2776 308
= 14097 302
* 2775 1
+ 14099 17
= 14100 302
imp 14101 210
imp 14098 14102
imp 14096 14103
all 14104
all 14105
+ 2815 118
= 14107 289
* 2555 1
+ 14109 17
= 14110 289
imp 14111 210
imp 14108 14112
imp 12041 14113
all 14114
all 14115
all 14116
= 1136 288
= 1139 288
imp 14119 210
imp 14118 14120
imp 1134 14121
all 14122
all 14123
all 14124
all 14125
spec 1148 308 2092
spec 14126 133 14127
spec 14117 17 14128
spec 14106 118 14129
spec 14092 1 14130
spec 14079 5 14131
mp 14068 14132 2092
mp 1140 14133 2092
mp 1137 14134 2092
mp 114 14064 14135
= 1313 1340
imp 14137 89
all 14138
imp 14139 89
= 14053 307
= 14057 307
imp 14142 840
imp 14141 14143
imp 14140 14144
= 1341 2775
imp 14146 89
all 14147
imp 14148 89
+ 2650 308
= 14150 306
+ 14086 133
= 14152 306
imp 14153 210
imp 14151 14154
imp 14149 14155
all 14156
= 8301 2555
imp 14158 89
all 14159
imp 14160 89
+ 2776 307
= 14162 302
imp 14163 14102
imp 14161 14164
all 14165
all 14166
spec 14117 118 14128
spec 14167 17 14168
spec 14157 5 14169
spec 14145 1 14170
mp 1134 14171 2092
mp 1137 14172 2092
mp 1140 14173 2092
mp 210 14136 14174
subst 13610 5 1 14175 13612
refl 1
law 14177
subst 14060 1 5 14176 14178
refl 14040
law 14180
subst 14059 5 1 14179 14181
= 1 14073
refl 1139
law 14184
subst 14183 1139 308 2092 14185
subst 14055 1139 14040 14182 14186
subst 14054 308 14040 14187 2092
mp 14041 14051 14188
mp 8951 2092 14189
intro 14190
gen 14191
mp 14039 2092 14192
intro 14193
dne 14194
mp 37 2092 14195
intro 14196
gen 14197
mp 1157 2092 14198
intro 14199
dne 14200
intro 14201
mp 1165 2092 2092
intro 14203
intro 14204
mp 1167 2092 14205
intro 14206
dne 14207
mp 1165 14202 14208
intro 14209
mp 862 2092 2092
intro 14211
intro 14212
mp 1167 2092 14213
intro 14214
dne 14215
mp 862 14210 14216
intro 14217
mp 1168 14218 2092
intro 14219
mp 1158 2092 2092
intro 14221
intro 14222
mp 1160 2092 14223
intro 14224
dne 14225
mp 1158 14220 14226
intro 14227
mp 1153 2092 2092
intro 14229
intro 14230
mp 1160 2092 14231
intro 14232
dne 14233
mp 1153 14228 14234
intro 14235
mp 1161 14236 2092
intro 14237
intro 14238
gen 14239
gen 14240
gen 14241
gen 14242
mp 1174 14037 14243
intro 14244
s 14053
+ 14246 1
= 14247 14053
imp 14248 89
all 14249
imp 14250 89
spec 187 1136 2092
+ 14073 1
= 14253 14053
imp 14254 89
all 14255
imp 14256 89
= 14247 14073
imp 14258 89
all 14259
imp 14260 89
* 1340 118
+ 14262 308
s 14263
+ 14264 1
* 1340 17
+ 14266 133
= 14265 14267
imp 14268 89
all 14269
imp 14270 89
+ 14267 1
= 14272 5
imp 14273 89
all 14274
imp 14275 89
= 14265 5
imp 14277 89
all 14278
imp 14279 89
imp 14276 14280
imp 14271 14281
* 2775 133
+ 14283 307
s 14284
+ 14285 1
= 14286 17
imp 14287 89
all 14288
imp 14289 89
= 14286 5
imp 14291 89
all 14292
imp 14293 89
imp 114 14294
imp 14290 14295
all 14296
s 1136
spec 131 14298 2092
spec 14297 1139 14299
spec 14282 1136 14300
+ 14052 1130
+ 14302 1
= 14303 14073
imp 14304 89
all 14305
imp 14306 89
= 14247 14302
imp 14308 89
all 14309
imp 14310 89
+ 14262 1340
= 14265 14312
imp 14313 89
all 14314
imp 14315 89
+ 14312 1
= 14317 5
imp 14318 89
all 14319
imp 14320 89
imp 14321 14280
imp 14316 14322
+ 1135 736
spec 14297 14324 14299
spec 14323 1139 14325
+ 14052 736
+ 14327 1
= 14328 14302
imp 14329 89
all 14330
imp 14331 89
= 14247 14327
imp 14333 89
all 14334
imp 14335 89
+ 14262 1130
= 14265 14337
imp 14338 89
all 14339
imp 14340 89
+ 14337 1
= 14342 5
imp 14343 89
all 14344
imp 14345 89
imp 14346 14280
imp 14341 14347
+ 1135 590
spec 14297 14349 14299
spec 14348 14324 14350
= 14298 14349
= 14246 1
imp 14353 14280
spec 116 14298 2092
spec 14354 14349 14355
= 1 14327
addS 1135 118
law 14358
refl 14349
law 14360
subst 14357 14349 14298 14359 14361
mp 14352 14356 14362
mp 14336 14351 14363
+ 14052 1
= 14365 14052
imp 14366 89
all 14367
imp 14368 89
+ 14262 1
= 14370 14262
imp 14371 89
all 14372
imp 14373 89
+ 14262 5
= 14342 14375
imp 14376 89
all 14377
imp 14378 89
imp 8844 14379
imp 14374 14380
+ 14283 1
= 14382 14283
imp 14383 89
all 14384
imp 14385 89
+ 14283 17
+ 14387 1
+ 14283 5
= 14388 14389
imp 14390 89
all 14391
imp 14392 89
imp 114 14393
imp 14386 14394
all 14395
* 2555 308
+ 14397 1
= 14398 118
imp 14399 89
all 14400
imp 14401 89
+ 14397 17
+ 14403 1
= 14404 141
imp 14405 89
all 14406
imp 14407 89
imp 114 14408
imp 14402 14409
all 14410
all 14411
spec 150 1135 2092
spec 14412 1135 14413
spec 14396 590 14414
spec 14381 736 14415
spec 92 1135 2092
mp 14369 14416 14417
mp 1134 14418 2092
mp 14332 14364 14419
mp 14311 14326 14420
+ 1943 1
= 14422 14073
imp 14423 89
all 14424
imp 14425 89
= 14303 1943
imp 14427 89
all 14428
imp 14429 89
= 14317 14266
imp 14431 89
all 14432
imp 14433 89
+ 14266 1
= 14435 5
imp 14436 89
all 14437
imp 14438 89
imp 14439 14321
imp 14434 14440
+ 14283 2775
+ 14442 1
= 14443 17
imp 14444 89
all 14445
imp 14446 89
= 14443 5
imp 14448 89
all 14449
imp 14450 89
imp 114 14451
imp 14447 14452
all 14453
spec 131 14324 2092
spec 14454 1138 14455
spec 14441 1139 14456
* 1130 174
+ 14458 1
= 14459 1943
imp 14460 89
all 14461
imp 14462 89
= 14303 14458
imp 14464 89
all 14465
imp 14466 89
* 1340 590
= 14317 14468
imp 14469 89
all 14470
imp 14471 89
+ 14468 1
= 14473 5
imp 14474 89
all 14475
imp 14476 89
imp 14477 14321
imp 14472 14478
* 736 6
spec 14454 14480 14455
spec 14479 1138 14481
= 14324 14480
= 14302 1
imp 14484 14321
spec 116 14324 2092
spec 14485 14480 14486
= 1 14458
mulS 736 5
law 14489
refl 14480
law 14491
subst 14488 14480 14324 14490 14492
mp 14483 14487 14493
mp 14467 14482 14494
= 14473 2650
imp 14496 89
all 14497
imp 14498 89
imp 13225 14499
imp 8535 14500
= 8301 2775
imp 14502 89
all 14503
imp 14504 89
* 2775 17
+ 14506 1
= 14507 2776
imp 14508 89
all 14509
imp 14510 89
imp 114 14511
imp 14505 14512
all 14513
= 8429 118
imp 14515 89
all 14516
imp 14517 89
* 2555 17
+ 14519 1
= 14520 154
imp 14521 89
all 14522
imp 14523 89
imp 114 14524
imp 14518 14525
all 14526
all 14527
spec 163 736 2092
spec 14528 736 14529
spec 14514 6 14530
spec 14501 1 14531
spec 92 736 2092
mp 8498 14532 14533
mp 192 14534 2092
mp 14463 14495 14535
mp 14430 14457 14536
= 1139 1139
spec 14424 17 2092
mp 14538 14539 14185
intro 14540
mp 14426 14537 14541
mp 14307 14421 14542
mp 14261 14301 14543
= 1139 1136
= 14073 1
imp 14546 14276
spec 116 1139 2092
spec 14547 1136 14548
= 1 14053
refl 1136
law 14551
subst 14550 1136 308 2092 14552
subst 14546 308 1136 14553 2092
mp 14545 14549 14554
mp 14257 14544 14555
mp 14251 14252 14556
intro 14557
imp 210 89
spec 1128 1 2092
spec 1127 5 14560
mp 14559 14561 2092
mp 192 14558 14562
intro 14563
dne 14564
intro 14565
intro 14566
intro 14567
gen 14568
gen 14569
gen 14570
gen 14571
gen 14572
gen 14573
mp 1149 14245 14574
intro 14575
imp 14060 89
spec 216 1 2092
spec 215 5 14578
imp 848 840
spec 212 5 2092
spec 14580 1 14581
mp 206 14582 2092
mp 210 14579 14583
imp 257 127
spec 116 5 2092
spec 14585 1 14586
subst 14060 1 5 2092 14178
mp 110 14587 14588
mp 114 2092 14589
intro 14590
mp 14577 14584 14591
intro 14592
gen 14593
gen 14594
mp 1129 14576 14595
intro 14596
+ 5 892
= 14598 133
spec 13441 892 2092
* 5 628
+ 17 14601
= 14602 1
= 25 42
spec 15 5 2092
spec 14604 892 14605
subst 14603 893 133 14012 14606
mp 14599 14600 14607
intro 14608
mp 13443 2092 14609
intro 14610
gen 14611
mp 896 14007 14612
intro 14613
dne 14614
intro 14615
gen 14616
gen 14617
gen 14618
gen 14619
mp 1126 14597 14620
intro 14621
= 7 133
imp 14623 89
all 14624
imp 14625 89
* 12499 1
* 11950 17
s 14628
= 14627 14629
imp 14630 89
all 14631
imp 14632 89
imp 14626 14633
all 14634
imp 14635 89
all 14636
imp 210 942
imp 805 14638
all 14639
* 6 307
s 14641
* 14642 1
* 11550 17
s 14644
= 14643 14645
imp 14646 89
all 14647
imp 14648 89
imp 997 14649
all 14650
imp 14651 89
all 14652
imp 14653 89
imp 14640 14654
imp 934 14655
spec 1014 17 2092
spec 14656 5 14657
mp 1064 14658 2092
mp 1071 14659 2092
+ 11955 118
= 5 14661
imp 14662 89
all 14663
imp 14664 89
imp 14665 89
imp 13886 14666
imp 14667 89
imp 1252 12917
imp 1237 14669
all 14670
all 14671
imp 14672 89
imp 14668 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
s 14009
* 627 308
+ 14680 17
* 14679 14681
+ 308 14682
= 14683 1033
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 1032 14688
imp 14689 89
* 11977 118
s 14691
* 11976 306
+ 14693 133
* 14692 14694
+ 306 14695
= 14696 1090
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 1088 14701
imp 14702 89
imp 1097 14703
imp 1082 14704
all 14705
all 14706
imp 14707 89
imp 14690 14708
imp 14709 89
s 883
* 877 133
+ 14712 5
* 14711 14713
+ 133 14714
spec 14676 14715 2092
= 25 627
imp 14717 89
all 14718
imp 14719 89
imp 127 13585
spec 181 5 2092
spec 14721 877 14722
= 134 627
imp 14724 89
all 14725
imp 14726 89
= 25 133
imp 14728 89
all 14729
imp 14730 89
= 119 308
imp 14732 89
all 14733
imp 14734 89
imp 12691 127
imp 14735 14736
= 134 17
imp 14738 89
all 14739
imp 14740 89
imp 114 1190
imp 14741 14742
all 14743
spec 131 5 2092
spec 14744 118 14745
spec 14737 877 14746
mp 14731 14747 2092
+ 11501 1
= 14749 627
imp 14750 89
all 14751
imp 14752 89
= 134 11501
imp 14754 89
all 14755
imp 14756 89
* 51 308
= 8124 14758
imp 14759 89
all 14760
imp 14761 89
+ 14758 1
= 14763 5
imp 14764 89
all 14765
imp 14766 89
imp 14767 12691
imp 14762 14768
= 7010 17
imp 14770 89
all 14771
imp 14772 89
imp 114 12702
imp 14773 14774
all 14775
spec 131 118 2092
spec 14776 8967 14777
spec 14769 877 14778
= 118 8967
imp 8964 12691
spec 116 118 2092
spec 14781 8967 14782
= 1 11501
spec 56 118 2092
refl 8967
law 14786
subst 14784 8967 118 14785 14787
mp 14780 14783 14788
mp 14757 14779 14789
= 134 133
imp 14791 89
all 14792
imp 14793 89
= 364 590
imp 14795 89
all 14796
imp 14797 89
= 364 736
imp 14799 89
all 14800
imp 14801 89
= 14763 1135
imp 14803 89
all 14804
imp 14805 89
imp 12691 14806
imp 14802 14807
+ 8668 1
= 14809 1943
imp 14810 89
all 14811
imp 14812 89
imp 114 14813
imp 11496 14814
all 14815
= 14809 154
imp 14817 89
all 14818
imp 14819 89
imp 114 14820
imp 1064 14821
all 14822
all 14823
spec 163 51 2092
spec 14824 174 14825
spec 14816 118 14826
spec 14808 118 14827
spec 796 17 2092
mp 14798 14828 14829
spec 92 118 2092
mp 14794 14830 14831
mp 14753 14790 14832
mp 14727 14748 14833
mp 14720 14723 14834
mp 1032 2092 14835
* 1 14713
+ 14837 133
* 14838 878
+ 14839 5
= 14715 14840
spec 14685 14838 2092
s 1041
* 14843 14681
+ 308 14844
* 1 14681
+ 14846 308
* 14847 628
+ 14848 17
= 14845 14849
s 13887
* 11949 307
+ 14852 5
* 14851 14853
+ 307 14854
* 1 14853
+ 14856 307
* 14857 11950
+ 14858 5
= 14855 14859
all 14860
s 13906
* 11976 17
+ 14863 5
* 14862 14864
+ 17 14865
* 1 14864
+ 14867 17
* 14868 11977
+ 14869 5
= 14866 14870
all 14871
all 14872
spec 1027 877 2092
spec 14873 133 14874
spec 14861 5 14875
spec 14850 1 14876
mp 14841 14842 14877
intro 14878
mp 14687 14836 14879
intro 14880
mp 14690 2092 14881
= 13949 14695
imp 14883 89
all 14884
imp 14885 89
* 12245 1
= 14887 5
imp 14888 89
all 14889
imp 14890 89
+ 302 5
= 14892 12251
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 12249 14897
imp 14898 89
imp 14891 14899
imp 12258 14900
+ 14852 118
* 14629 14902
* 736 302
s 14904
= 175 14905
imp 14906 89
all 14907
imp 14908 89
* 1 14905
+ 14910 17
= 289 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 14909 14916
imp 14917 89
* 14905 1
= 14919 5
imp 14920 89
all 14921
imp 14922 89
+ 289 5
= 14924 14911
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14909 14929
imp 14930 89
imp 14923 14931
imp 14918 14932
all 14933
= 175 11670
imp 14935 89
all 14936
imp 14937 89
+ 11675 17
= 288 14939
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14938 14944
imp 14945 89
* 11670 1
= 14947 5
imp 14948 89
all 14949
imp 14950 89
+ 288 5
= 14952 14939
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14938 14957
imp 14958 89
imp 14951 14959
imp 14946 14960
all 14961
all 14962
= 287 1033
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 1032 14968
imp 14969 89
+ 287 5
= 14971 1033
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 1032 14976
imp 14977 89
imp 1045 14978
imp 14970 14979
all 14980
all 14981
all 14982
spec 1059 307 2092
spec 14983 308 14984
spec 14963 5 14985
spec 14934 1 14986
spec 14901 14903 14987
mp 1097 14988 2092
= 13949 14692
imp 14990 89
all 14991
imp 14992 89
* 12006 133
s 14994
= 14887 14995
imp 14996 89
all 14997
imp 14998 89
* 14995 5
= 14887 15000
imp 15001 89
all 15002
imp 15003 89
imp 14999 15004
= 14919 17
imp 15006 89
all 15007
imp 15008 89
= 14919 69
imp 15010 89
all 15011
imp 15012 89
imp 15009 15013
all 15014
spec 825 12499 2092
spec 15015 14629 15016
spec 15005 14902 15017
= 7 307
imp 15019 89
all 15020
imp 15021 89
* 6 306
s 15023
* 15024 1
= 15025 14995
imp 15026 89
all 15027
imp 15028 89
imp 15022 15029
spec 15030 5 2092
mp 1082 15031 2092
mp 14993 15018 15032
mp 14886 14989 15033
intro 15034
intro 15035
gen 15036
gen 15037
mp 14707 14882 15038
intro 15039
mp 14710 14716 15040
intro 15041
mp 14678 2092 15042
intro 15043
gen 15044
mp 14637 14660 15045
intro 15046
dne 15047
intro 15048
intro 15049
intro 15050
gen 15051
gen 15052
gen 15053
gen 15054
mp 1121 14622 15055
intro 15056
mp 1032 2092 2092
intro 15058
intro 15059
mp 1039 2092 15060
intro 15061
dne 15062
mp 1032 2092 15063
mp 1037 2092 2092
intro 15065
intro 15066
mp 1039 2092 15067
intro 15068
dne 15069
+ 307 17
= 15071 14661
imp 15072 89
all 15073
imp 15074 89
= 13887 17
imp 15076 89
all 15077
+ 306 118
+ 11982 133
= 15079 15080
imp 15081 89
all 15082
imp 15083 89
* 8 11950
+ 15085 118
= 15071 15086
spec 15082 8 2092
* 18 11977
+ 15089 133
= 8057 15090
* 5 11950
+ 15092 118
subst 5139 307 15093 2092 5145
* 17 11977
+ 15095 133
+ 15096 1
= 15097 15090
* 11977 5
= 1 15099
refl 13887
law 15101
subst 15100 13887 17 2092 15102
subst 5189 17 13887 15103 5195
+ 15096 15099
= 15105 1
* 133 308
* 1 15107
* 1 308
* 5 15107
* 5 308
+ 15111 118
+ 15110 15112
+ 5 15113
+ 15109 15114
+ 15108 15115
+ 1 15116
= 1 15090
= 15090 1
+ 15110 15111
+ 5 15120
+ 15109 15121
+ 15108 15122
+ 1 15123
+ 15124 118
* 308 307
* 5 15126
* 5 307
* 17 15126
* 17 307
+ 15129 15130
+ 17 15131
+ 15128 15132
+ 15127 15133
+ 5 15134
+ 15135 133
= 15136 1
+ 15123 118
+ 1 15138
+ 15134 133
+ 5 15140
= 15141 8
= 15140 1
+ 15122 118
+ 15108 15144
+ 15133 133
+ 15127 15146
+ 15127 1
= 15147 15148
= 15146 1
+ 15121 118
+ 15109 15151
+ 15132 133
+ 15128 15153
+ 15128 1
= 15154 15155
= 15153 1
+ 15120 118
+ 5 15158
+ 15131 133
+ 17 15160
= 15161 25
+ 15131 1
+ 15130 1
+ 15129 15164
= 15163 15165
* 307 306
* 118 15167
+ 15168 5
+ 15169 1
+ 15168 8
= 15170 15171
all 15172
spec 23 15110 2092
spec 15173 15111 15174
spec 15166 118 15175
refl 15159
law 15177
subst 15162 15158 15113 15176 15178
+ 15132 1
+ 17 15163
= 15180 15181
+ 118 8
= 165 15183
all 15184
spec 23 5 2092
spec 15185 15120 15186
spec 15182 118 15187
subst 15157 15159 15114 15179 15188
refl 15152
law 15190
subst 15156 15151 15114 15189 15191
+ 15133 1
+ 15128 15180
= 15193 15194
* 17 306
+ 15196 5
+ 15197 1
+ 15196 8
= 15198 15199
all 15200
spec 23 15109 2092
spec 15201 15121 15202
spec 15195 118 15203
subst 15150 15152 15115 15192 15204
refl 15145
law 15206
subst 15149 15144 15115 15205 15207
+ 15134 1
+ 15127 15193
= 15209 15210
* 17 15167
+ 15212 5
+ 15213 1
+ 15212 8
= 15214 15215
all 15216
spec 23 15108 2092
spec 15217 15122 15218
spec 15211 118 15219
subst 15143 15145 15116 15208 15220
refl 15139
law 15222
subst 15142 15138 15116 15221 15223
+ 15135 1
+ 5 15209
= 15225 15226
spec 22 15123 7563
spec 15227 118 15228
subst 15137 15139 15117 15224 15229
= 15090 6919
= 15089 1
+ 15107 308
+ 51 15233
* 13 15234
+ 5 17
+ 15126 307
+ 51 15237
* 15236 15238
= 15239 1
+ 15108 15109
+ 1 15241
+ 15242 15121
+ 15127 15128
+ 5 15244
+ 15245 15132
= 15246 1
+ 15241 15121
+ 1 15248
+ 15244 15132
+ 5 15250
= 15251 8
+ 15244 1
+ 15127 15155
= 15253 15254
spec 15217 15109 15218
spec 15255 15121 15256
refl 15249
law 15258
subst 15252 15248 15123 15257 15259
+ 15245 1
+ 5 15253
= 15261 15262
spec 22 15241 7563
spec 15263 15121 15264
subst 15247 15249 15124 15260 15265
* 1 15234
* 5 15234
+ 15267 15268
* 5 15238
* 17 15238
+ 15270 15271
= 15272 1
+ 15242 15268
+ 15245 15271
= 15275 15261
= 15271 1
* 5 51
* 5 15233
+ 15278 15279
* 17 51
* 17 15237
+ 15281 15282
= 15283 1
+ 5 15279
+ 17 15282
= 15286 25
+ 15126 1
* 17 15288
+ 15129 70
= 15289 15290
spec 7107 15107 7108
spec 15291 308 15292
refl 15285
law 15294
subst 15287 15279 15120 15293 15295
+ 1 15282
= 15283 15297
spec 53 5 2092
refl 15280
law 15300
subst 15298 15278 5 15299 15301
subst 15284 15285 15121 15296 15302
* 17 364
+ 15281 70
= 15304 15305
spec 7107 51 7108
spec 15306 15233 15307
subst 15277 15280 15121 15303 15308
refl 15274
law 15310
subst 15276 15268 15121 15309 15311
+ 1 15271
= 15272 15313
= 15270 1
* 1 15233
+ 52 15316
* 5 15237
+ 15278 15318
= 15319 1
+ 1 15316
+ 5 15318
= 15322 8
* 5 15288
+ 15127 59
= 15324 15325
spec 74 1 2092
spec 73 15107 15327
spec 15326 308 15328
refl 15321
law 15330
subst 15323 15316 15241 15329 15331
+ 1 15318
= 15319 15333
spec 53 1 2092
refl 15317
law 15336
subst 15334 52 1 15335 15337
subst 15320 15321 15242 15332 15338
* 5 364
+ 15278 59
= 15340 15341
spec 73 51 15327
spec 15342 15233 15343
subst 15315 15317 15242 15339 15344
refl 15269
law 15346
subst 15314 15267 15242 15345 15347
subst 15273 15274 15243 15312 15348
* 15236 1
+ 59 70
= 15350 15351
spec 80 1 2092
spec 79 5 15353
spec 15352 15234 15354
subst 15240 15269 15243 15349 15355
subst 15240 15243 15124 15266 15356
* 13 11950
* 15236 11977
= 15359 15350
= 11977 1
+ 15233 51
+ 15237 51
= 15363 1
+ 51 308
+ 15107 15365
+ 15126 364
+ 51 15288
= 15367 15368
+ 15167 8
+ 15167 1
+ 5 15371
= 15370 15372
all 15373
spec 34 15107 2092
spec 15374 51 15375
spec 15369 308 15376
+ 308 51
+ 15107 15378
+ 307 51
+ 15126 15380
= 15381 15288
spec 7012 51 7013
refl 15379
law 15384
subst 15382 15378 15365 15383 15385
+ 15237 1
+ 15126 7010
= 15387 15388
+ 15167 5
+ 15390 1
= 15391 15370
all 15392
spec 23 15107 2092
spec 15393 308 15394
spec 15389 51 15395
subst 15364 15379 15366 15386 15396
subst 15364 15366 15234 15377 15397
s 15233
= 1 15363
+ 15233 0
s 15401
+ 15237 0
s 15403
= 15404 199
add0 15233
law 15406
refl 15402
law 15408
subst 15405 15401 15233 15407 15409
addS 15233 0
law 15411
subst 15364 15402 15399 15410 15412
refl 15362
law 15414
subst 15400 15362 15399 15413 15415
= 11977 199
= 11976 1
+ 51 133
* 15419 308
* 15365 307
= 15421 1
+ 308 15107
spec 7012 15107 7013
+ 14758 15107
* 51 307
+ 15426 15126
+ 1 15126
= 15427 15428
spec 56 308 2092
refl 15425
law 15431
subst 15429 14758 308 15430 15432
* 15365 1
* 308 1
+ 55 15435
= 15434 15436
+ 51 5
* 15438 1
+ 55 59
= 15439 15440
all 15441
spec 80 51 2092
spec 15442 133 15443
spec 15437 308 15444
subst 15422 15425 15423 15433 15445
subst 15422 15423 15233 15424 15446
* 1 307
= 11976 15448
= 1130 1
+ 133 51
spec 8126 51 8127
= 1 15378
= 15378 1
+ 133 0
s 15455
+ 308 0
s 15457
= 15458 199
add0 133
law 15460
refl 15456
law 15462
subst 15459 15455 133 15461 15463
addS 133 0
law 15465
subst 15454 15456 736 15464 15466
refl 15451
law 15468
subst 15453 15451 736 15467 15469
subst 15450 15451 15419 15452 15470
refl 11949
law 15472
subst 15449 736 15419 15471 15473
subst 15418 15420 15233 15447 15474
refl 11950
law 15476
subst 15417 11949 15233 15475 15477
subst 15361 15399 15362 15416 15478
subst 15361 15362 15234 15398 15479
refl 15358
law 15481
subst 15360 11950 15234 15480 15482
= 15089 11982
spec 14604 1 14605
refl 15085
law 15486
subst 15484 8 13 15485 15487
subst 15232 15358 15235 15483 15488
subst 15232 15235 15124 15357 15489
refl 15086
law 15491
subst 15231 15085 15124 15490 15492
subst 15119 15125 15117 15230 15493
subst 15118 15086 15117 15494 15492
+ 15114 15242
+ 15130 133
+ 15129 15497
+ 17 15498
+ 15499 15245
= 15500 1
+ 15109 15113
+ 15108 15502
+ 1 15503
+ 5 15504
+ 15128 15498
+ 15127 15506
+ 5 15507
+ 17 15508
= 15509 1
+ 5 15503
+ 1 15511
+ 17 15507
+ 5 15513
= 15514 8
= 15513 1
+ 5 15502
+ 15108 15517
+ 17 15506
+ 15127 15519
= 15520 15148
+ 17 15155
+ 15128 25
= 15522 15523
+ 5 119
= 15183 15525
all 15526
spec 34 5 2092
spec 15527 15109 15528
spec 15524 15113 15529
refl 15518
law 15531
subst 15521 15517 15115 15530 15532
+ 17 15148
+ 15127 25
= 15534 15535
spec 15527 15108 15528
spec 15536 15502 15537
subst 15516 15518 15116 15533 15538
refl 15512
law 15540
subst 15515 15511 15116 15539 15541
spec 15527 1 15528
spec 32 15503 15543
subst 15510 15512 15117 15542 15544
+ 15113 15242
+ 5 15546
+ 15498 15245
+ 17 15548
= 15549 25
= 15548 1
+ 15109 15112
+ 15108 15552
+ 1 15553
+ 15110 15554
+ 15128 15497
+ 15127 15556
+ 5 15557
+ 15129 15558
= 15559 1
+ 15110 15553
+ 1 15561
+ 15129 15557
+ 5 15563
= 15564 8
= 15563 1
+ 15110 15552
+ 15108 15567
+ 15129 15556
+ 15127 15569
= 15570 15148
+ 15129 15155
+ 15129 1
+ 15128 15573
= 15572 15574
+ 15168 1
+ 5 15576
= 15171 15577
all 15578
spec 34 15110 2092
spec 15579 15109 15580
spec 15575 15112 15581
refl 15568
law 15583
subst 15571 15567 15502 15582 15584
+ 15129 15148
+ 15127 15573
= 15586 15587
spec 15579 15108 15580
spec 15588 15552 15589
subst 15566 15568 15503 15585 15590
refl 15562
law 15592
subst 15565 15561 15503 15591 15593
+ 15129 8
+ 5 15573
= 15595 15596
spec 15579 1 15580
spec 15597 15553 15598
subst 15560 15562 15504 15594 15599
+ 15112 15242
+ 15110 15601
+ 15497 15245
+ 15129 15603
= 15604 15573
= 15603 1
+ 15109 118
+ 15108 15607
+ 1 15608
+ 15111 15609
+ 15128 133
+ 15127 15611
+ 5 15612
+ 15130 15613
= 15614 1
+ 15111 15608
+ 1 15616
+ 15130 15612
+ 5 15618
= 15619 8
= 15618 1
+ 15111 15607
+ 15108 15622
+ 15130 15611
+ 15127 15624
= 15625 15148
+ 15130 15155
+ 15128 15164
= 15627 15628
* 118 306
+ 15630 8
+ 15630 1
+ 5 15632
= 15631 15633
all 15634
spec 34 15111 2092
spec 15635 15109 15636
spec 15629 118 15637
refl 15623
law 15639
subst 15626 15622 15552 15638 15640
+ 15130 15148
+ 15127 15164
= 15642 15643
spec 15635 15108 15636
spec 15644 15607 15645
subst 15621 15623 15553 15641 15646
refl 15617
law 15648
subst 15620 15616 15553 15647 15649
+ 15130 8
+ 5 15164
= 15651 15652
spec 15635 1 15636
spec 15653 15608 15654
subst 15615 15617 15554 15650 15655
+ 118 15242
+ 15111 15657
+ 133 15245
+ 15130 15659
= 15660 15164
= 15659 1
+ 118 15241
+ 1 15663
+ 133 15244
+ 5 15665
= 15666 8
= 15665 1
+ 118 15109
+ 15108 15669
+ 133 15128
+ 15127 15671
= 15672 15148
spec 6920 15109 6921
refl 15670
law 15675
subst 15673 15669 15607 15674 15676
+ 133 15148
+ 15127 134
= 15678 15679
+ 308 8
+ 5 8124
= 15681 15682
all 15683
spec 34 118 2092
spec 15684 15108 15685
spec 15680 15109 15686
subst 15668 15670 15608 15677 15687
refl 15664
law 15689
subst 15667 15663 15608 15688 15690
+ 133 8
+ 5 134
= 15692 15693
spec 15684 1 15685
spec 15694 15241 15695
subst 15662 15664 15609 15691 15696
refl 15658
law 15698
subst 15661 15657 15609 15697 15699
+ 15497 1
+ 15130 134
= 15701 15702
+ 15630 5
+ 15704 1
= 15705 15631
all 15706
spec 23 15111 2092
spec 15707 118 15708
spec 15703 15242 15709
subst 15606 15658 15610 15700 15710
subst 15606 15610 15554 15656 15711
refl 15602
law 15713
subst 15605 15601 15554 15712 15714
+ 15498 1
+ 15129 15701
= 15716 15717
spec 15173 15112 15174
spec 15718 15242 15719
subst 15551 15602 15555 15715 15720
subst 15551 15555 15504 15600 15721
refl 15547
law 15723
subst 15550 15546 15504 15722 15724
+ 15499 1
+ 17 15716
= 15726 15727
spec 15185 15113 15186
spec 15728 15242 15729
subst 15501 15547 15505 15725 15730
subst 15501 15505 15117 15545 15731
+ 15114 13887
+ 15499 15099
= 15734 15726
= 15099 1
* 15234 1
* 15238 5
= 15738 1
* 15233 1
+ 55 15740
* 15237 5
+ 592 15742
= 15743 1
+ 1 15740
+ 5 15742
= 15746 8
= 15742 1
* 15107 1
+ 15749 15435
* 15126 5
* 307 5
+ 15751 15752
= 15753 1
+ 15108 15435
+ 15127 15752
= 15756 15148
* 307 1
= 15758 15448
spec 66 308 2092
spec 15759 1 15760
refl 15755
law 15762
subst 15757 15435 15109 15761 15763
+ 1 15752
= 15753 15765
= 15751 1
* 133 15109
* 308 15128
= 15769 1
* 1 133
* 15771 308
* 15111 1
* 5 15435
= 15773 15774
spec 86 1 2092
spec 85 133 15776
spec 15775 308 15777
* 133 1
* 15779 308
* 308 5
* 15781 307
= 15782 15448
= 15435 15109
spec 66 133 2092
spec 15784 1 15785
refl 15780
law 15787
subst 15783 15779 15771 15786 15788
= 1 15782
* 15781 1
* 308 59
= 15791 15792
* 15752 1
* 307 59
= 15794 15795
all 15796
spec 86 133 2092
spec 15797 1 15798
spec 15793 308 15799
subst 15790 15780 15768 15800 15788
subst 15770 15780 15772 15789 15801
subst 15770 15772 15108 15778 15802
* 133 15435
* 308 15752
= 15805 15435
refl 15804
law 15807
subst 15806 15435 15109 15761 15808
* 15126 1
* 308 15758
= 15810 15811
spec 15797 308 15798
spec 15812 1 15813
subst 15767 15804 15768 15809 15814
subst 15767 15768 15108 15803 15815
refl 15750
law 15817
subst 15766 15749 15108 15816 15818
subst 15754 15755 15241 15764 15819
* 15237 1
+ 15810 15758
= 15821 15822
* 15390 1
* 15167 1
+ 15825 59
= 15824 15826
all 15827
spec 80 15107 2092
spec 15828 308 15829
spec 15823 1 15830
subst 15748 15750 15241 15820 15831
refl 15745
law 15833
subst 15747 15740 15241 15832 15834
+ 1 15742
= 15743 15836
spec 56 1 2092
refl 15741
law 15839
subst 15837 55 1 15838 15840
subst 15744 15745 15242 15835 15841
* 15238 1
+ 55 15821
= 15843 15844
spec 15442 15233 15443
spec 15845 1 15846
subst 15739 15741 15242 15842 15847
= 15099 64
subst 15849 11950 15234 15480 15102
subst 15736 15737 15242 15848 15850
refl 15733
law 15852
subst 15735 13887 15242 15851 15853
+ 1 15099
= 15105 15855
= 15096 1
= 15096 6919
= 15095 1
= 15095 70
refl 15092
law 15861
subst 15860 11950 15234 15480 15862
subst 15859 15268 15121 15309 15863
refl 15093
law 15865
subst 15858 15092 15121 15864 15866
subst 15857 15151 15114 15189 15867
+ 15093 13887
refl 15869
law 15870
subst 15856 15093 15114 15868 15871
subst 15106 15733 15496 15854 15872
subst 15106 15496 15117 15732 15873
subst 15106 15117 15086 15495 15874
subst 15098 13887 17 15104 15875
subst 15091 15093 307 15094 15876
mp 15087 15088 15877
intro 15878
mp 15084 2092 15879
intro 15880
gen 15881
mp 15078 2092 15882
intro 15883
dne 15884
mp 15075 2092 15885
intro 15886
gen 15887
mp 1036 15070 15888
intro 15889
dne 15890
mp 1050 15064 15891
intro 15892
intro 15893
intro 15894
gen 15895
gen 15896
gen 15897
gen 15898
gen 15899
mp 1060 15057 15900
intro 15901
* 133 118
+ 15903 17
* 1220 15904
+ 118 15905
= 15906 1
* 5 118
* 1 15908
* 17 118
* 1 15910
* 118 118
* 17 15912
* 1 15913
+ 17 15910
+ 5 15915
+ 15914 15916
+ 15911 15917
+ 15909 15918
+ 64 15919
* 5 15904
+ 15921 118
* 15922 736
+ 15923 17
= 1 15924
= 15924 1
+ 15914 15915
+ 15911 15927
+ 15909 15928
+ 64 15929
+ 15930 5
* 5 17
* 17 133
* 5 15933
* 118 133
* 5 15935
* 133 133
* 118 15937
* 5 15938
+ 118 15935
+ 15939 15940
+ 15936 15941
+ 15934 15942
+ 15932 15943
+ 15944 17
= 15945 1
+ 15929 5
+ 64 15947
+ 15943 17
+ 15932 15949
+ 15932 1
= 15950 15951
= 15949 1
+ 15928 5
+ 15909 15954
+ 15942 17
+ 15934 15956
+ 15934 1
= 15957 15958
= 15956 1
+ 15927 5
+ 15911 15961
+ 15941 17
+ 15936 15963
+ 15936 1
= 15964 15965
= 15963 1
+ 15915 5
+ 15914 15968
+ 15940 17
+ 15939 15970
+ 15939 1
= 15971 15972
= 15970 1
+ 5 15910
+ 17 15975
+ 118 25
+ 17 119
= 15977 15978
all 15694
spec 34 17 2092
spec 15980 5 15981
spec 15979 15910 15982
+ 15910 5
+ 17 15984
+ 15935 17
+ 118 15986
= 15987 119
+ 15935 1
+ 1 15935
= 15989 15990
spec 15 15910 2092
spec 15991 5 15992
refl 15985
law 15994
subst 15988 15984 15975 15993 15995
+ 15940 1
+ 118 15989
= 15997 15998
+ 12770 1
= 16000 15692
all 16001
spec 23 17 2092
spec 16002 15910 16003
spec 15999 5 16004
subst 15974 15985 15976 15996 16005
subst 15974 15976 15916 15983 16006
refl 15969
law 16008
subst 15973 15968 15916 16007 16009
+ 15941 1
+ 15939 15997
= 16011 16012
* 308 308
* 133 16014
* 17 16015
+ 16016 5
+ 16017 1
+ 16016 8
= 16018 16019
all 16020
spec 23 15914 2092
spec 16021 15915 16022
spec 16013 5 16023
subst 15967 15969 15917 16010 16024
refl 15962
law 16026
subst 15966 15961 15917 16025 16027
+ 15942 1
+ 15936 16011
= 16029 16030
* 17 15107
+ 16032 5
+ 16033 1
+ 16032 8
= 16034 16035
all 16036
spec 23 15911 2092
spec 16037 15927 16038
spec 16031 5 16039
subst 15960 15962 15918 16028 16040
refl 15955
law 16042
subst 15959 15954 15918 16041 16043
+ 15943 1
+ 15934 16029
= 16045 16046
* 118 308
* 17 16048
+ 16049 5
+ 16050 1
+ 16049 8
= 16051 16052
all 16053
spec 23 15909 2092
spec 16054 15928 16055
spec 16047 5 16056
subst 15953 15955 15919 16044 16057
refl 15948
law 16059
subst 15952 15947 15919 16058 16060
+ 15944 1
+ 15932 16045
= 16062 16063
+ 15984 1
+ 15910 8
= 16065 16066
all 16067
spec 23 64 2092
spec 16068 15929 16069
spec 16064 5 16070
subst 15946 15948 15920 16061 16071
= 15924 42
= 15923 1
+ 15911 17
+ 64 16075
+ 51 118
* 16076 16077
+ 15936 118
+ 15932 16079
* 16080 15419
= 16081 1
+ 64 15909
+ 16083 15928
+ 15932 15934
+ 16085 1
+ 15932 15958
= 16086 16087
spec 16068 15909 16069
spec 16088 15928 16089
* 64 16077
* 16075 16077
+ 16091 16092
* 15932 15419
* 16079 15419
+ 16094 16095
= 16096 1
+ 16083 16092
+ 16085 16095
= 16099 16086
= 16095 1
+ 15911 15914
+ 16102 15915
+ 15936 15939
+ 16104 1
+ 15936 15972
= 16105 16106
spec 16037 15914 16038
spec 16107 15915 16108
* 15911 16077
* 17 16077
+ 16110 16111
* 15936 15419
* 118 15419
+ 16113 16114
= 16115 1
+ 16102 16111
+ 16104 16114
= 16118 16105
= 16114 1
+ 15281 15910
* 118 51
+ 16122 15935
= 16123 15990
spec 53 17 2092
refl 16121
law 16126
subst 16124 15281 17 16125 16127
* 118 364
+ 16122 814
= 16129 16130
* 133 8
* 133 5
+ 16133 15779
= 16132 16134
all 16135
spec 74 17 2092
spec 16136 51 16137
spec 16131 118 16138
subst 16120 16121 15915 16128 16139
refl 16117
law 16141
subst 16119 16111 15915 16140 16142
+ 1 16114
= 16115 16144
= 16113 1
* 15911 51
* 15911 118
+ 16147 16148
* 15936 51
* 15936 133
+ 16150 16151
= 16152 1
+ 15911 16148
+ 15936 16151
= 16155 15965
= 16151 1
* 15910 118
* 1 16158
* 15935 133
* 5 16160
= 16161 59
* 15935 1
* 118 15779
= 16163 16164
* 16133 1
* 133 59
= 16166 16167
all 16168
spec 86 17 2092
spec 16169 118 16170
spec 16165 118 16171
refl 16159
law 16173
subst 16162 16158 15913 16172 16174
* 15936 1
* 5 16163
= 16176 16177
spec 85 15910 15776
spec 16178 118 16179
subst 16157 16159 15914 16175 16180
refl 16154
law 16182
subst 16156 16148 15914 16181 16183
+ 1 16151
= 16152 16185
spec 53 15911 2092
refl 16149
law 16188
subst 16186 16147 15911 16187 16189
subst 16153 16154 16102 16184 16190
* 15936 364
+ 16150 16176
= 16192 16193
* 16032 8
* 16032 5
* 16032 1
+ 16196 16197
= 16195 16198
all 16199
spec 74 15911 2092
spec 16200 51 16201
spec 16194 118 16202
subst 16146 16149 16102 16191 16203
refl 16112
law 16205
subst 16145 16110 16102 16204 16206
subst 16116 16117 16103 16143 16207
* 16079 1
+ 16176 814
= 16209 16210
* 16033 1
+ 16197 59
= 16212 16213
all 16214
spec 80 15911 2092
spec 16215 17 16216
spec 16211 16077 16217
subst 16101 16112 16103 16208 16218
subst 16101 16103 15928 16109 16219
refl 16098
law 16221
subst 16100 16092 15928 16220 16222
+ 1 16095
= 16096 16224
= 16094 1
* 64 51
* 64 118
+ 16227 16228
* 15932 51
* 15932 133
+ 16230 16231
= 16232 1
+ 64 16228
+ 15932 16231
= 16235 15951
* 15932 1
* 5 70
= 16237 16238
spec 85 5 15776
spec 16239 118 16240
refl 16234
law 16242
subst 16236 16228 15909 16241 16243
+ 1 16231
= 16232 16245
spec 53 64 2092
refl 16229
law 16248
subst 16246 16227 64 16247 16249
subst 16233 16234 16083 16244 16250
* 15932 364
+ 16230 16237
= 16252 16253
* 15910 8
* 15910 5
* 15910 1
+ 16256 16257
= 16255 16258
all 16259
spec 74 64 2092
spec 16260 51 16261
spec 16254 118 16262
subst 16226 16229 16083 16251 16263
refl 16093
law 16265
subst 16225 16091 16083 16264 16266
subst 16097 16098 16084 16223 16267
* 16080 1
+ 16237 16209
= 16269 16270
* 15984 1
+ 16257 59
= 16272 16273
all 16274
spec 80 64 2092
spec 16275 16075 16276
spec 16271 16077 16277
subst 16082 16093 16084 16268 16278
subst 16082 16084 15930 16090 16279
* 16076 590
* 16080 736
= 16282 16269
= 736 1
+ 118 51
spec 6920 51 6921
= 1 15451
= 15451 1
+ 118 0
s 16289
= 15456 199
add0 118
law 16292
refl 16290
law 16294
subst 16291 16289 118 16293 16295
addS 118 0
law 16297
subst 16288 16290 590 16296 16298
refl 16285
law 16300
subst 16287 16285 590 16299 16301
subst 16284 16285 16077 16286 16302
refl 16281
law 16304
subst 16283 590 16077 16303 16305
* 1 736
= 15923 16307
= 15922 1
+ 64 15911
+ 16310 17
+ 15932 15936
+ 16312 1
+ 15932 15965
= 16313 16314
spec 16068 15911 16069
spec 16315 17 16316
= 15922 8057
= 15921 1
* 1 15975
* 5 25
+ 15932 59
= 16321 16322
spec 73 5 15327
spec 16323 15910 16324
= 15921 59
= 15904 1
= 15904 42
= 15779 15771
spec 66 118 2092
spec 16329 17 16330
refl 1017
law 16332
subst 16328 923 15910 16331 16333
subst 16327 15984 15975 15993 16334
refl 1020
law 16336
subst 16326 1017 15975 16335 16337
subst 16319 16320 16310 16325 16338
refl 1021
law 16340
subst 16318 1020 16310 16339 16341
subst 16309 16311 16076 16317 16342
refl 1022
law 16344
subst 16308 1021 16076 16343 16345
subst 16074 16281 16078 16306 16346
subst 16074 16078 15930 16280 16347
refl 1023
law 16349
subst 16073 1022 15930 16348 16350
subst 15926 15931 15920 16072 16351
subst 15925 1023 15920 16352 16350
+ 15914 15975
+ 15911 16354
+ 15909 16355
+ 64 16356
+ 17 16357
+ 17 15935
+ 15939 16359
+ 15936 16360
+ 15934 16361
+ 15932 16362
+ 118 16363
= 16364 1
+ 17 16356
+ 64 16366
+ 118 16362
+ 15932 16368
= 16369 15951
= 16368 1
+ 17 16355
+ 15909 16372
+ 118 16361
+ 15934 16374
= 16375 15958
= 16374 1
+ 17 16354
+ 15911 16378
+ 118 16360
+ 15936 16380
= 16381 15965
= 16380 1
+ 15914 15976
+ 118 16359
+ 15939 16385
= 16386 15972
refl 16384
law 16388
subst 16387 15976 15916 15983 16389
+ 118 15972
+ 15939 119
= 16391 16392
spec 15980 15914 15981
spec 16393 15975 16394
subst 16383 16384 15917 16390 16395
refl 16379
law 16397
subst 16382 16378 15917 16396 16398
+ 118 15965
+ 15936 119
= 16400 16401
spec 15980 15911 15981
spec 16402 16354 16403
subst 16377 16379 15918 16399 16404
refl 16373
law 16406
subst 16376 16372 15918 16405 16407
+ 118 15958
+ 15934 119
= 16409 16410
spec 15980 15909 15981
spec 16411 16355 16412
subst 16371 16373 15919 16408 16413
refl 16367
law 16415
subst 16370 16366 15919 16414 16416
+ 118 15951
+ 15932 119
= 16418 16419
spec 15980 64 15981
spec 16420 16356 16421
subst 16365 16367 15920 16417 16422
= 15906 119
= 15905 1
* 1 118
+ 1 16426
+ 51 16427
* 16428 15975
* 5 133
+ 5 16430
+ 51 16431
* 16432 16359
= 16433 1
+ 15909 16102
+ 64 16435
+ 15975 16436
+ 15934 16104
+ 15932 16438
+ 16359 16439
= 16440 1
+ 15914 15910
+ 15911 16442
+ 15909 16443
+ 64 16444
+ 5 16445
+ 15939 15935
+ 15936 16447
+ 15934 16448
+ 15932 16449
+ 17 16450
= 16451 1
+ 5 16444
+ 64 16453
+ 17 16449
+ 15932 16455
= 16456 15951
= 16455 1
+ 5 16443
+ 15909 16459
+ 17 16448
+ 15934 16461
= 16462 15958
= 16461 1
+ 5 16442
+ 15911 16465
+ 17 16447
+ 15936 16467
= 16468 15965
+ 17 15972
+ 15939 25
= 16470 16471
spec 15527 15914 15528
spec 16472 15910 16473
refl 16466
law 16475
subst 16469 16465 16354 16474 16476
+ 17 15965
+ 15936 25
= 16478 16479
spec 15527 15911 15528
spec 16480 16442 16481
subst 16464 16466 16355 16477 16482
refl 16460
law 16484
subst 16463 16459 16355 16483 16485
+ 17 15958
+ 15934 25
= 16487 16488
spec 15527 15909 15528
spec 16489 16443 16490
subst 16458 16460 16356 16486 16491
refl 16454
law 16493
subst 16457 16453 16356 16492 16494
+ 17 15951
+ 15932 25
= 16496 16497
spec 15527 64 15528
spec 16498 16444 16499
subst 16452 16454 16357 16495 16500
+ 15910 16436
+ 5 16502
+ 15935 16439
+ 17 16504
= 16505 25
= 16504 1
+ 15910 16435
+ 64 16508
+ 15935 16438
+ 15932 16510
= 16511 15951
= 16510 1
+ 15910 16102
+ 15909 16514
+ 15935 16104
+ 15934 16516
= 16517 15958
= 16516 1
+ 15910 15914
+ 15911 16520
+ 15935 15939
+ 15936 16522
= 16523 15965
spec 15991 15914 15992
refl 16521
law 16526
subst 16524 16520 16442 16525 16527
+ 15935 15965
+ 15936 15989
= 16529 16530
+ 15107 8
+ 15107 1
+ 5 16533
= 16532 16534
all 16535
spec 34 15910 2092
spec 16536 15911 16537
spec 16531 15914 16538
subst 16519 16521 16443 16528 16539
refl 16515
law 16541
subst 16518 16514 16443 16540 16542
+ 15935 15958
+ 15934 15989
= 16544 16545
spec 16536 15909 16537
spec 16546 16102 16547
subst 16513 16515 16444 16543 16548
refl 16509
law 16550
subst 16512 16508 16444 16549 16551
+ 15935 15951
+ 15932 15989
= 16553 16554
spec 16536 64 16537
spec 16555 16435 16556
subst 16507 16509 16445 16552 16557
refl 16503
law 16559
subst 16506 16502 16445 16558 16560
+ 16359 1
+ 17 15989
= 16562 16563
spec 15185 15910 15186
spec 16564 16436 16565
subst 16441 16503 16446 16561 16566
subst 16441 16446 16357 16501 16567
* 51 15975
* 16427 15975
+ 16569 16570
* 51 16359
* 16431 16359
+ 16572 16573
= 16574 1
+ 15975 16570
+ 16359 16573
= 16577 16562
= 16573 1
+ 15909 15914
+ 16310 16580
+ 15934 15939
+ 16312 16582
= 16583 1
+ 15911 16580
+ 64 16585
+ 15936 16582
+ 15932 16587
= 16588 15951
+ 15936 15958
+ 15934 15965
= 16590 16591
+ 16032 1
+ 5 16593
= 16035 16594
all 16595
spec 34 15911 2092
spec 16596 15909 16597
spec 16592 15914 16598
refl 16586
law 16600
subst 16589 16585 16435 16599 16601
spec 16315 16580 16316
subst 16584 16586 16436 16602 16603
* 16426 15975
+ 16320 16605
* 5 16359
* 16430 16359
+ 16607 16608
= 16609 1
+ 16310 16605
+ 16312 16608
= 16612 16313
= 16608 1
* 16426 5
* 16426 15910
+ 16615 16616
* 16430 17
* 16430 15935
+ 16618 16619
= 16620 1
+ 15909 16616
+ 15934 16619
= 16623 15958
= 16619 1
* 118 15910
* 1 16626
* 133 15935
* 5 16628
= 16629 59
= 16628 1
* 923 118
* 15903 133
= 16633 15771
refl 16632
law 16635
subst 16634 923 15910 16331 16636
= 1 16633
* 15903 1
* 133 814
= 16639 16640
all 15793
spec 86 118 2092
spec 16642 17 16643
spec 16641 118 16644
subst 16638 16632 16626 16645 16636
subst 16631 16632 16158 16637 16646
subst 16631 16158 15913 16172 16647
refl 16627
law 16649
subst 16630 16626 15913 16648 16650
* 16430 1
* 5 15779
= 16652 16653
spec 85 118 15776
spec 16654 15910 16655
subst 16625 16627 15914 16651 16656
refl 16622
law 16658
subst 16624 16616 15914 16657 16659
+ 1 16619
= 16620 16661
= 16618 1
* 1 154
* 5 152
= 16665 59
spec 16329 5 16330
refl 16664
law 16668
subst 16666 154 15908 16667 16669
spec 16654 5 16655
subst 16663 16664 15909 16670 16671
refl 16617
law 16673
subst 16662 16615 15909 16672 16674
subst 16621 16622 16580 16660 16675
* 16430 25
+ 16618 16652
= 16677 16678
* 17 308
* 16680 8
* 16680 5
* 16680 1
+ 16682 16683
= 16681 16684
all 16685
spec 74 16426 2092
spec 16686 5 16687
spec 16679 15910 16688
subst 16614 16617 16580 16676 16689
refl 16611
law 16691
subst 16613 16605 16580 16690 16692
+ 1 16608
= 16609 16694
refl 16606
law 16696
subst 16695 16320 16310 16325 16697
subst 16610 16611 16581 16693 16698
* 16431 1
+ 59 16652
= 16700 16701
spec 79 16426 15353
spec 16702 15975 16703
subst 16579 16606 16581 16699 16704
subst 16579 16581 16436 16604 16705
refl 16576
law 16707
subst 16578 16570 16436 16706 16708
+ 1 16573
= 16574 16710
= 16572 1
* 51 15910
+ 592 16713
* 51 15935
+ 8668 16715
= 16716 1
+ 5 16713
+ 17 16715
= 16719 25
spec 56 15910 2092
refl 16718
law 16722
subst 16720 16713 15910 16721 16723
+ 1 16715
= 16716 16725
spec 56 5 2092
refl 16714
law 16728
subst 16726 592 5 16727 16729
subst 16717 16718 15975 16724 16730
* 51 25
+ 8668 55
= 16732 16733
* 51 8
+ 592 55
= 16735 16736
all 16737
spec 74 51 2092
spec 16738 5 16739
spec 16734 15910 16740
subst 16712 16714 15975 16731 16741
refl 16571
law 16743
subst 16711 16569 15975 16742 16744
subst 16575 16576 16437 16709 16745
* 16432 1
+ 55 16700
= 16747 16748
spec 15442 16427 15443
spec 16749 15975 16750
subst 16434 16571 16437 16746 16751
subst 16434 16437 16357 16568 16752
* 16428 1017
* 16432 15904
= 16755 16747
refl 16754
law 16757
subst 16756 1017 15975 16335 16758
* 1 15904
= 15905 16760
= 1220 1
+ 16427 51
+ 16431 51
= 16764 1
+ 51 16426
+ 1 16766
+ 5 364
+ 51 8
= 16768 16769
spec 34 1 2092
spec 33 51 16771
spec 16770 16426 16772
+ 16426 51
+ 1 16774
+ 16430 51
+ 5 16776
= 16777 8
+ 16430 1
+ 1 16430
= 16779 16780
spec 15 16426 2092
spec 16781 51 16782
refl 16775
law 16784
subst 16778 16774 16766 16783 16785
+ 16431 1
+ 5 16779
= 16787 16788
spec 22 16426 7563
spec 16789 51 16790
subst 16765 16775 16767 16786 16791
subst 16765 16767 16428 16773 16792
s 16427
= 1 16764
+ 16427 0
s 16796
+ 16431 0
s 16798
= 16799 199
add0 16427
law 16801
refl 16797
law 16803
subst 16800 16796 16427 16802 16804
addS 16427 0
law 16806
subst 16765 16797 16794 16805 16807
refl 16763
law 16809
subst 16795 16763 16794 16808 16810
= 1220 199
= 1135 1
* 16077 1
* 15419 5
= 16815 1
+ 55 814
+ 592 16133
= 16818 1
+ 1 814
+ 5 16133
= 16821 8
spec 16329 1 16330
refl 16820
law 16824
subst 16822 814 16426 16823 16825
+ 1 16133
= 16818 16827
refl 16817
law 16829
subst 16828 55 1 15838 16830
subst 16819 16820 16427 16826 16831
* 15419 1
+ 55 15779
= 16833 16834
spec 15442 118 15443
spec 16835 1 16836
subst 16816 16817 16427 16832 16837
= 1135 64
refl 863
law 16840
subst 16839 590 16077 16303 16841
subst 16813 16814 16427 16838 16842
refl 1016
law 16844
subst 16812 863 16427 16843 16845
subst 16762 16794 16763 16811 16846
subst 16762 16763 16428 16793 16847
refl 1018
law 16849
subst 16761 1016 16428 16848 16850
subst 16425 16754 16429 16759 16851
subst 16425 16429 16357 16753 16852
refl 1019
law 16854
subst 16424 1018 16357 16853 16855
subst 15907 16358 15920 16423 16856
subst 15907 15920 1023 16353 16857
gen 16858
gen 16859
gen 16860
gen 16861
mp 1028 15902 16862
intro 16863
imp 997 14633
all 16865
imp 16866 89
all 16867
imp 16868 89
imp 210 16869
all 16870
spec 16870 1 2092
spec 92 1 2092
mp 92 16872 16873
intro 16874
imp 862 14633
all 16876
imp 16877 89
all 16878
imp 16879 89
imp 953 16880
imp 16870 16881
all 16882
= 7 0
imp 16884 89
all 16885
imp 16886 89
imp 16887 1006
all 16888
imp 16889 89
all 16890
imp 16891 89
imp 97 16892
ind 16870
* 6 118
s 16895
* 16896 1
* 878 0
s 16898
= 16897 16899
imp 16900 89
all 16901
imp 16902 89
imp 16887 16903
all 16904
spec 16890 0 2092
spec 187 1 2092
imp 97 192
imp 13196 16908
= 591 17
imp 16910 89
all 16911
imp 16912 89
imp 114 13225
imp 16913 16914
all 16915
spec 131 199 2092
spec 16916 0 16917
spec 16909 1 16918
mp 16887 16919 2092
spec 97 1 2092
mp 97 16920 16921
mp 186 16907 16922
intro 16923
dne 16924
intro 16925
gen 16926
mp 16905 16906 16927
intro 16928
intro 16929
mp 16893 16894 16930
spec 13846 5 13847
mp 108 16932 13849
mp 953 16933 2092
mp 210 2092 16934
= 7 736
imp 16936 89
all 16937
imp 16938 89
* 11977 17
s 16940
= 14643 16941
imp 16942 89
all 16943
imp 16944 89
imp 16939 16945
all 16946
imp 16947 89
all 16948
imp 16949 89
* 958 5
= 16951 14851
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
= 175 118
imp 16958 89
all 16959
imp 16960 89
= 119 118
imp 16962 89
all 16963
imp 16964 89
* 1084 5
= 16966 14862
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 14626 16973
imp 14794 16974
imp 13320 16975
imp 13313 16976
imp 12853 13362
imp 805 16978
all 16979
* 1239 5
s 14887
= 16981 16982
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 953 16989
imp 13443 16990
imp 16980 16991
imp 13358 16992
all 16993
= 364 306
imp 16995 89
all 16996
imp 16997 89
= 59 302
imp 16999 89
all 17000
imp 17001 89
imp 938 17002
imp 805 17003
all 17004
* 11708 5
* 8797 1
s 17007
= 17006 17008
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 953 17015
imp 949 17016
imp 17005 17017
imp 16998 17018
all 17019
all 17020
spec 974 118 2092
spec 17021 17 17022
spec 16994 17 17023
spec 16977 5 17024
mp 934 17025 2092
mp 945 17026 2092
spec 92 17 2092
mp 16965 17027 17028
mp 16961 17029 2092
= 7 1130
imp 17031 89
all 17032
imp 17033 89
* 12006 17
s 17035
= 15025 17036
imp 17037 89
all 17038
imp 17039 89
imp 17034 17040
all 17041
imp 17042 89
all 17043
imp 17044 89
= 7 1340
imp 17046 89
all 17047
imp 17048 89
* 13596 1
* 13630 17
s 17051
= 17050 17052
imp 17053 89
all 17054
imp 17055 89
imp 17049 17056
all 17057
imp 17058 89
all 17059
imp 17060 89
* 133 17036
+ 17062 17
* 12006 17063
s 17064
= 15025 17065
imp 17066 89
all 17067
imp 17068 89
imp 17034 17069
all 17070
* 17 14851
+ 17072 1
spec 17059 17073 2092
* 11708 1
= 17075 5
imp 17076 89
all 17077
imp 17078 89
s 15099
* 14692 17080
* 118 17080
+ 17082 5
* 11977 17083
s 17084
= 1 17065
* 12006 1
s 17087
* 133 17088
+ 17089 1
* 12006 17090
s 17091
* 14995 17088
= 17092 17093
* 13630 1
s 17095
* 5 17096
+ 17097 1
* 13630 17098
s 17099
* 13630 5
s 17101
* 17102 17096
= 17100 17103
all 17104
spec 985 11977 2092
spec 17105 118 17106
spec 17094 5 17107
refl 17085
law 17109
subst 17086 17085 17081 17108 17110
imp 5177 89
* 14995 17036
= 15025 17113
imp 17114 89
all 17115
imp 17116 89
* 13630 308
s 17118
= 17075 17119
imp 17120 89
all 17121
imp 17122 89
* 17119 5
= 17075 17124
imp 17125 89
all 17126
imp 17127 89
imp 17123 17128
= 14947 17
imp 17130 89
all 17131
imp 17132 89
= 14947 69
imp 17134 89
all 17135
imp 17136 89
imp 17133 17137
all 17138
* 199 307
s 17140
spec 825 17141 2092
spec 17139 14692 17142
spec 17129 17080 17143
= 7 308
imp 17145 89
all 17146
imp 17147 89
= 17050 17119
imp 17149 89
all 17150
imp 17151 89
imp 15022 17152
spec 17153 1 2092
spec 215 133 14578
spec 828 1 2092
spec 827 133 17156
mp 17034 17157 2092
mp 12695 17155 17158
mp 17112 17159 2092
mp 17148 17154 17160
mp 15029 17144 17161
mp 17117 2092 17162
intro 17163
* 13630 118
s 17165
* 17119 17166
= 17050 17167
imp 17168 89
all 17169
imp 17170 89
subst 14060 1 133 2092 14178
* 1340 302
s 17173
* 17174 1
= 17175 5
imp 17176 89
all 17177
imp 17178 89
* 17080 14692
= 1 17113
* 14995 1
* 1 14995
= 17182 17183
spec 66 14692 2092
spec 17184 17080 17185
refl 17081
law 17187
subst 17181 17081 17180 17186 17188
* 8758 1
= 17190 17036
imp 17191 89
all 17192
imp 17193 89
= 17175 17166
imp 17195 89
all 17196
imp 17197 89
* 17166 5
= 17175 17199
imp 17200 89
all 17201
imp 17202 89
imp 17198 17203
* 2775 289
s 17205
* 17206 1
= 17207 17
imp 17208 89
all 17209
imp 17210 89
= 17207 69
imp 17212 89
all 17213
imp 17214 89
imp 17211 17215
all 17216
spec 825 8720 2092
spec 17217 17080 17218
spec 17204 14692 17219
* 8720 17
= 17221 17080
spec 17192 17 2092
mp 17222 17223 2092
intro 17224
mp 17194 17220 17225
subst 17179 17180 17081 17189 17226
subst 17171 133 1 17172 17227
mp 17117 2092 17228
intro 17229
mp 17112 17164 17230
intro 17231
dne 17232
subst 17079 17081 17085 17111 17233
intro 17234
gen 17235
mp 17071 17074 17236
intro 17237
mp 17061 2092 17238
intro 17239
gen 17240
mp 16954 2092 17241
intro 17242
dne 17243
mp 17045 2092 17244
intro 17245
gen 17246
mp 16957 17030 17247
intro 17248
dne 17249
mp 16950 2092 17250
intro 17251
gen 17252
mp 16868 16935 17253
intro 17254
dne 17255
intro 17256
intro 17257
gen 17258
mp 16883 16931 17259
mp 16871 16875 17260
intro 17261
intro 17262
gen 17263
gen 17264
mp 1015 16864 17265
intro 17266
s 154
* 17 17268
+ 17269 5
* 118 17270
s 17271
= 17272 1
* 17 17
* 5 17274
* 1 17275
* 1 17
+ 17277 15932
+ 17276 17278
+ 51 17279
s 923
* 17281 17268
= 1 17282
= 17282 1
+ 51 15932
+ 51 17277
* 17285 17286
+ 51 15910
+ 51 15908
* 17288 17289
= 17290 1
+ 17276 15932
+ 17286 17292
* 5 15913
+ 17294 15910
+ 17289 17295
= 17296 1
+ 17277 17292
+ 51 17298
+ 15908 17295
+ 51 17300
= 17301 364
+ 17294 1
+ 15908 17303
+ 15908 1
+ 17294 17305
= 17304 17306
+ 15933 8
+ 15933 1
+ 5 17309
= 17308 17310
all 17311
spec 34 17277 2092
spec 17312 17276 17313
spec 17307 15932 17314
refl 17299
law 17316
subst 17302 17298 17279 17315 17317
+ 17289 1
+ 51 17305
= 17319 17320
+ 15438 1
= 17322 16769
all 17323
spec 23 51 2092
spec 17324 17277 17325
spec 17321 17292 17326
subst 17297 17299 17280 17318 17327
* 51 17286
* 15932 17286
+ 17329 17330
* 51 17289
* 15910 17289
+ 17332 17333
= 17334 1
+ 17286 17330
+ 17289 17333
= 17337 17319
= 17333 1
+ 15932 17276
+ 15910 1
+ 1 15910
= 17341 17342
spec 15 15932 2092
spec 17343 17276 17344
* 15932 17277
+ 16230 17346
* 15910 51
* 15910 15908
+ 17348 17349
= 17350 1
+ 15932 17346
+ 15910 17349
= 17353 17341
= 17349 1
* 1 17274
* 5 17356
* 5 15912
* 17 17358
= 17359 1
* 64 17274
spec 16239 17274 16240
* 59 17274
* 69 15912
* 1 15912
= 17364 17365
= 70 17277
spec 66 5 2092
spec 17367 1 17368
refl 17363
law 17370
subst 17366 59 64 17369 17371
= 1 17364
spec 6875 1 6876
spec 84 17274 17374
subst 17373 17363 17357 17375 17371
subst 17360 17363 17361 17372 17376
subst 17360 17361 17276 17362 17377
* 17 17277
* 5 17379
* 118 15908
* 17 17381
= 17382 70
= 17381 1
* 17277 17
* 15908 1
* 5 814
= 17386 17387
spec 85 17 15776
spec 17388 17 17389
* 70 17
* 154 118
= 17392 16426
= 814 16426
spec 66 17 2092
spec 17394 1 17395
refl 17391
law 17397
subst 17393 70 17277 17396 17398
= 1 17392
spec 16169 1 16170
spec 6874 17 17401
subst 17400 17391 17379 17402 17398
subst 17384 17391 17385 17399 17403
subst 17384 17385 17356 17390 17404
refl 17380
law 17406
subst 17383 17379 17356 17405 17407
* 17 814
= 16257 17409
spec 6875 17 6876
spec 17410 17277 17411
subst 17355 17380 17357 17408 17412
subst 17355 17357 17276 17378 17413
refl 17352
law 17415
subst 17354 17346 17276 17414 17416
+ 1 17349
= 17350 17418
spec 53 15932 2092
refl 17347
law 17421
subst 17419 16230 15932 17420 17422
subst 17351 17352 17340 17417 17423
* 15910 364
+ 17348 16257
= 17425 17426
* 15935 8
* 15935 5
+ 17429 16163
= 17428 17430
all 17431
spec 74 15932 2092
spec 17432 51 17433
spec 17427 17277 17434
subst 17339 17347 17340 17424 17435
subst 17339 17340 17292 17345 17436
refl 17336
law 17438
subst 17338 17330 17292 17437 17439
+ 1 17333
= 17334 17441
= 17332 1
* 51 51
* 51 17277
+ 17444 17445
* 51 15908
+ 17444 17447
= 17448 1
+ 51 17445
+ 51 17447
= 17451 364
spec 56 17277 2092
refl 17450
law 17454
subst 17452 17445 17277 17453 17455
+ 1 17447
= 17448 17457
spec 56 51 2092
refl 17446
law 17460
subst 17458 17444 51 17459 17461
subst 17449 17450 17286 17456 17462
* 51 364
+ 17444 55
= 17464 17465
spec 16738 51 16739
spec 17466 17277 17467
subst 17443 17446 17286 17463 17468
refl 17331
law 17470
subst 17442 17329 17286 17469 17471
subst 17335 17336 17293 17440 17472
* 17288 1
+ 55 16257
= 17474 17475
spec 15442 15932 15443
spec 17476 17286 17477
subst 17291 17331 17293 17473 17478
subst 17291 17293 17280 17328 17479
* 17285 976
* 17288 17268
= 17482 17474
= 17268 1
+ 17277 51
+ 1 15908
= 17305 17486
spec 15 17277 2092
spec 17487 51 17488
s 17277
+ 15908 51
= 1 17491
= 17491 1
+ 17277 0
s 17494
+ 15908 0
s 17496
= 17497 199
add0 17277
law 17499
refl 17495
law 17501
subst 17498 17494 17277 17500 17502
addS 17277 0
law 17504
subst 17493 17495 17490 17503 17505
refl 17485
law 17507
subst 17492 17485 17490 17506 17508
= 17268 199
refl 976
law 17511
subst 17510 70 17277 17396 17512
subst 17484 17490 17485 17509 17513
subst 17484 17485 17286 17489 17514
refl 17481
law 17516
subst 17483 976 17286 17515 17517
* 1 17268
= 17282 17519
= 17281 1
+ 15932 51
spec 17343 51 17344
s 15932
+ 15910 51
= 1 17525
= 17525 1
+ 15932 0
s 17528
+ 15910 0
s 17530
= 17531 199
add0 15932
law 17533
refl 17529
law 17535
subst 17532 17528 15932 17534 17536
addS 15932 0
law 17538
subst 17527 17529 17524 17537 17539
refl 17522
law 17541
subst 17526 17522 17524 17540 17542
= 17281 199
spec 17394 5 17395
refl 981
law 17546
subst 17544 69 15932 17545 17547
subst 17521 17524 17522 17543 17548
subst 17521 17522 17285 17523 17549
refl 982
law 17551
subst 17520 981 17285 17550 17552
subst 17284 17481 17287 17518 17553
subst 17284 17287 17280 17480 17554
subst 17283 982 17280 17555 17552
+ 17279 51
+ 15908 15910
+ 17294 17558
+ 17559 51
= 17560 1
+ 51 17278
+ 17276 17562
+ 17294 364
+ 51 17303
= 17564 17565
* 17 15938
+ 17567 8
+ 17567 1
+ 5 17569
= 17568 17570
all 17571
spec 34 17276 2092
spec 17572 51 17573
spec 17566 17278 17574
+ 17278 51
+ 17276 17576
+ 17558 51
+ 17294 17578
= 17579 17303
= 17578 1
+ 17277 17285
+ 15908 364
= 17583 17320
spec 17312 51 17313
spec 17584 15932 17585
+ 17277 17522
+ 15908 17525
= 17588 17305
refl 17587
law 17590
subst 17589 17522 17285 17523 17591
+ 17558 1
+ 15908 17341
= 17593 17594
+ 15933 5
+ 17596 1
= 17597 17308
all 17598
spec 23 17277 2092
spec 17599 15932 17600
spec 17595 51 17601
subst 17581 17587 17582 17592 17602
subst 17581 17582 17562 17586 17603
refl 17577
law 17605
subst 17580 17576 17562 17604 17606
+ 17559 1
+ 17294 17593
= 17608 17609
+ 17567 5
+ 17611 1
= 17612 17568
all 17613
spec 23 17276 2092
spec 17614 17278 17615
spec 17610 51 17616
subst 17561 17577 17563 17607 17617
subst 17561 17563 17280 17575 17618
s 17279
= 1 17560
+ 17279 0
s 17622
+ 17559 0
s 17624
= 17625 199
add0 17279
law 17627
refl 17623
law 17629
subst 17626 17622 17279 17628 17630
addS 17279 0
law 17632
subst 17561 17623 17620 17631 17633
refl 17557
law 17635
subst 17621 17557 17620 17634 17636
= 17272 199
= 17271 1
* 1 15932
+ 17640 5
+ 1 17641
* 17 17642
* 5 15910
+ 17644 17
+ 5 17645
* 118 17646
= 17647 1
* 17 17641
+ 70 17649
* 118 17645
+ 154 17651
= 17652 1
+ 17277 17649
+ 15908 17651
= 17655 17305
= 17651 1
* 17 17640
+ 17658 69
* 118 17644
+ 17660 923
= 17661 1
+ 17276 69
+ 17294 923
= 17664 17303
refl 17663
law 17666
subst 17665 69 15932 17545 17667
+ 1 923
= 17661 17669
= 17660 1
* 17 15932
* 1 17672
* 5 16626
= 17674 59
= 16626 1
* 15932 17
spec 17410 17 17411
* 69 17
= 16632 16426
refl 17679
law 17681
subst 17680 69 15932 17545 17682
= 1 16632
* 923 1
* 118 70
= 17685 17686
spec 16169 5 16170
spec 17687 17 17688
subst 17684 17679 17672 17689 17682
subst 17676 17679 17677 17683 17690
subst 17676 17677 17275 17678 17691
refl 17673
law 17693
subst 17675 17672 17275 17692 17694
* 17277 15932
spec 17388 15932 17389
* 70 15932
* 154 15910
= 17699 15911
refl 17698
law 17701
subst 17700 70 17277 17396 17702
= 1 17699
spec 6874 15932 17401
subst 17704 17698 17658 17705 17702
subst 17671 17698 17696 17703 17706
subst 17671 17696 17673 17697 17707
subst 17671 17673 17276 17695 17708
refl 17659
law 17710
subst 17670 17658 17276 17709 17711
subst 17662 17663 17292 17668 17712
+ 17644 1
* 118 17714
+ 17660 814
= 17715 17716
spec 16136 17640 16137
spec 17717 5 17718
subst 17657 17659 17292 17713 17719
refl 17654
law 17721
subst 17656 17649 17292 17720 17722
+ 1 17651
= 17652 17724
refl 17650
law 17726
subst 17725 70 17277 17396 17727
subst 17653 17654 17298 17723 17728
spec 16136 1 16137
spec 7106 17641 17730
subst 17648 17650 17298 17729 17731
subst 17648 17298 17279 17315 17732
= 17271 814
= 17270 1
+ 17641 1
+ 17645 5
= 17737 1
+ 17640 13
+ 17644 8
+ 5 17714
= 17740 17741
* 17 15935
+ 17743 8
+ 17743 1
+ 5 17745
= 17744 17746
all 17747
spec 34 17640 2092
spec 17748 1 17749
spec 17742 5 17750
+ 17640 8
+ 17644 18
= 17753 17714
refl 17752
law 17755
subst 17754 8 13 15485 17756
+ 17645 1
+ 17644 25
= 17758 17759
+ 17743 5
+ 17761 1
= 17762 17744
all 17763
spec 23 17640 2092
spec 17764 5 17765
spec 17760 1 17766
subst 17738 17752 17739 17757 17767
subst 17738 17739 17642 17751 17768
= 17270 13
= 17269 1
* 5 17286
* 17 17289
= 17773 1
+ 5 17640
spec 14604 17640 14605
* 5 17277
+ 15278 17777
* 17 15908
+ 15281 17779
= 17780 1
+ 5 17777
+ 17 17779
= 17783 25
= 17779 1
* 64 17
spec 16239 17 16240
* 59 17
* 69 118
= 17789 16426
refl 17788
law 17791
subst 17790 59 64 17369 17792
= 1 17789
spec 84 17 17374
subst 17794 17788 17777 17795 17792
subst 17785 17788 17786 17793 17796
subst 17785 17786 17640 17787 17797
refl 17782
law 17799
subst 17784 17777 17640 17798 17800
+ 1 17779
= 17780 17802
refl 17778
law 17804
subst 17803 15278 5 15299 17805
subst 17781 17782 17775 17801 17806
spec 15306 17277 15307
subst 17774 17778 17775 17807 17808
subst 17774 17775 17641 17776 17809
= 17269 70
refl 977
law 17812
subst 17811 976 17286 17515 17813
subst 17771 17772 17641 17810 17814
refl 978
law 17816
subst 17770 977 17641 17815 17817
subst 17735 17736 17642 17769 17818
refl 979
law 17820
subst 17734 978 17642 17819 17821
subst 17639 17643 17279 17733 17822
refl 980
law 17824
subst 17638 979 17279 17823 17825
subst 17273 17620 17557 17637 17826
subst 17273 17557 17280 17619 17827
subst 17273 17280 982 17556 17828
gen 17829
gen 17830
gen 17831
mp 986 17267 17832
intro 17833
* 11550 5
* 8720 1
s 17836
= 17835 17837
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
= 58 308
imp 17845 89
all 17846
spec 13319 199 2092
spec 796 1 2092
mp 796 17848 17849
= 119 133
imp 17851 89
all 17852
imp 17853 89
imp 1190 192
imp 13158 17855
spec 16916 17 16917
spec 17856 118 17857
+ 199 5
= 17859 17
spec 995 5 2092
+ 6 17
= 17862 1
+ 51 13
+ 174 5
= 1 17865
= 17865 1
+ 51 17
+ 17868 5
= 17869 1
+ 51 18
= 17871 364
refl 16769
law 17873
subst 17872 8 13 15485 17874
+ 17868 1
+ 51 25
= 17876 17877
spec 17324 5 17325
spec 17878 1 17879
subst 17870 16769 17864 17875 17880
= 17865 13
= 174 1
+ 5 51
spec 14604 51 14605
+ 17 51
= 1 17886
= 17886 1
+ 5 0
s 17889
+ 17 0
s 17891
= 17892 199
add0 5
law 17894
refl 17890
law 17896
subst 17893 17889 5 17895 17897
addS 5 0
law 17899
subst 17888 17890 6 17898 17900
refl 17884
law 17902
subst 17887 17884 6 17901 17903
subst 17883 17884 15438 17885 17904
refl 7
law 17906
subst 17882 6 15438 17905 17907
subst 17867 17322 17864 17881 17908
subst 17866 7 17864 17909 17907
+ 364 5
spec 17324 1 17325
spec 17323 5 17912
= 17862 42
= 6 1
+ 1 51
spec 15 1 2092
spec 14 51 17917
= 1 17884
= 17884 1
+ 1 0
s 17921
= 17890 199
add0 1
law 17924
refl 17922
law 17926
subst 17923 17921 1 17925 17927
addS 1 0
law 17929
subst 17920 17922 199 17928 17930
refl 17916
law 17932
subst 17919 17916 199 17931 17933
subst 17915 17916 364 17918 17934
refl 17859
law 17936
subst 17914 199 364 17935 17937
subst 17863 17911 17864 17913 17938
subst 17863 17864 7 17910 17939
subst 17863 7 17 2092 17940
mp 17860 17861 17941
intro 17942
mp 997 17858 17943
mp 17854 17944 2092
mp 14626 17850 17945
* 11599 5
s 17190
= 17947 17948
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
* 11550 1
* 11549 11549
* 11549 17957
s 17958
= 17956 17959
imp 17960 89
all 17961
= 364 11549
imp 17963 89
all 17964
imp 17965 89
spec 921 954 2092
= 364 1135
imp 17968 89
all 17969
imp 17970 89
imp 805 17971
imp 14802 17972
spec 812 174 2092
spec 17973 308 17974
mp 14798 17975 14829
mp 13358 17976 2092
mp 17966 17967 17977
* 11636 5
s 17175
= 17979 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
* 736 11598
* 8331 17988
+ 17989 5
* 11599 17990
= 17991 17948
imp 17992 89
all 17993
imp 17994 89
* 590 11549
* 750 17996
+ 17997 1
spec 17985 17998 2092
* 11550 17998
* 8720 17997
s 18001
= 18000 18002
spec 17993 17997 2092
= 17991 1
* 11550 17997
+ 18006 17956
* 11599 17989
+ 18008 17947
= 18009 1
+ 18006 17959
* 11598 11598
* 11598 18012
s 18013
+ 18008 18014
= 18015 1
* 1083 17997
s 18017
+ 18006 18018
* 12244 17989
s 18020
+ 18008 18021
= 18022 1
+ 11550 1083
* 18024 17997
s 18025
+ 11599 12244
* 18027 17989
s 18028
* 1 17989
s 18030
= 18029 18031
= 1 8758
= 8758 1
+ 590 174
* 18035 307
s 18036
+ 736 590
* 18038 306
s 18039
= 18040 1
+ 11549 1083
s 18042
= 1 18027
+ 11599 1
+ 11598 1
s 18046
= 18045 18047
spec 11 11549 2092
spec 18048 1083 18049
refl 18024
law 18051
subst 18044 18024 18043 18050 18052
= 18040 199
* 18038 1
+ 1138 863
= 18055 18056
+ 1130 5
* 18058 1
+ 14056 59
= 18059 18060
all 18061
spec 80 590 2092
spec 18062 174 18063
spec 18057 307 18064
refl 18037
law 18066
subst 18054 18036 18042 18065 18067
subst 18041 18043 18024 18053 18068
* 1 306
s 18070
= 8758 18071
+ 590 17
s 18073
= 1 18038
addS 590 17
law 18076
refl 18035
law 18078
subst 18075 18035 18074 18077 18079
= 1130 199
+ 736 118
= 1 18082
refl 18073
law 18084
subst 18083 18073 133 2092 18085
refl 736
law 18087
subst 18081 133 18073 18086 18088
subst 15450 18074 18035 18080 18089
refl 8720
law 18091
subst 18072 736 18035 18090 18092
subst 18034 18037 18024 18069 18093
subst 18033 8720 18024 18094 18092
refl 18026
law 18096
subst 18032 18024 8720 18095 18097
+ 18006 18017
s 18099
+ 18008 18020
s 18101
= 18102 199
= 1 18028
* 18027 1
* 11599 1
* 12244 1
+ 18106 18107
= 18105 18108
+ 11636 5
* 18110 1
* 11636 1
+ 18112 59
= 18111 18113
all 18114
spec 80 11550 2092
spec 18115 1083 18116
spec 18109 17997 18117
refl 18025
law 18119
subst 18104 18025 18099 18118 18120
refl 18100
law 18122
subst 18103 18099 18025 18121 18123
addS 18006 18017
law 18125
subst 18023 18100 18026 18124 18126
subst 18023 18026 18002 18098 18127
+ 18008 199
= 18015 18129
= 1 18020
= 18020 1
* 174 750
* 307 17996
* 18133 18134
* 306 17988
* 1 18136
= 18137 18013
* 590 8331
= 1 18139
= 18139 1
* 174 5
* 590 18142
* 590 17
* 736 18144
= 18145 1138
refl 18143
law 18147
subst 18146 18142 307 2092 18148
+ 17644 15908
+ 15932 18150
+ 5 18151
= 1 18145
= 18145 1
+ 5 15932
* 16077 18155
* 15419 15915
= 18157 1
+ 18155 18150
+ 15915 1
+ 17 17341
= 18160 18161
spec 15185 15932 15186
spec 18162 18150 18163
* 51 18155
* 118 18155
+ 18165 18166
* 51 15915
* 133 15915
+ 18168 18169
= 18170 1
+ 18155 18166
+ 15915 18169
= 18173 18160
= 18169 1
+ 15908 17644
+ 1 15933
= 17309 18177
spec 15 15908 2092
spec 18178 17644 18179
* 118 15932
+ 154 18181
* 133 15910
+ 152 18183
= 18184 1
+ 15908 18181
+ 15933 18183
= 18187 17309
= 18183 1
* 5 923
* 17 15903
= 18191 70
refl 18190
law 18193
subst 18192 923 15910 16331 18194
* 15908 17
* 15933 1
* 17 15779
= 18197 18198
spec 6875 118 6876
spec 18199 17 18200
* 154 17
* 152 118
= 18203 16426
refl 18202
law 18205
subst 18204 154 15908 16667 18206
= 1 18203
* 152 1
* 133 70
= 18209 18210
spec 16642 5 16643
spec 18211 17 18212
subst 18208 18202 18181 18213 18206
subst 18189 18202 18196 18207 18214
subst 18189 18196 18190 18201 18215
subst 18189 18190 17644 18195 18216
refl 18186
law 18218
subst 18188 18181 17644 18217 18219
+ 1 18183
= 18184 18221
refl 18182
law 18223
subst 18222 154 15908 16667 18224
subst 18185 18186 18176 18220 18225
* 133 25
+ 152 15779
= 18227 18228
* 308 8
+ 15781 15435
= 18230 18231
all 18232
spec 74 118 2092
spec 18233 5 18234
spec 18229 15932 18235
subst 18175 18182 18176 18226 18236
subst 18175 18176 18150 18180 18237
refl 18172
law 18239
subst 18174 18166 18150 18238 18240
+ 1 18169
= 18170 18242
= 18168 1
* 51 15932
+ 592 18245
+ 8668 16713
= 18247 1
+ 5 18245
+ 17 16713
= 18250 25
spec 56 15932 2092
refl 18249
law 18253
subst 18251 18245 15932 18252 18254
+ 1 16713
= 18247 18256
refl 18246
law 18258
subst 18257 592 5 16727 18259
subst 18248 18249 18155 18255 18260
spec 16734 15932 16740
subst 18244 18246 18155 18261 18262
refl 18167
law 18264
subst 18243 18165 18155 18263 18265
subst 18171 18172 18159 18241 18266
spec 16835 18155 16836
subst 18158 18167 18159 18267 18268
subst 18158 18159 18152 18164 18269
* 16077 18142
* 15419 18144
= 18272 16833
= 18144 1
* 17868 5
* 16077 17
= 18276 1
+ 592 69
+ 8668 923
= 18279 1
+ 5 69
+ 17 923
= 18282 25
refl 18281
law 18284
subst 18283 69 15932 17545 18285
= 18279 17669
refl 18278
law 18288
subst 18287 592 5 16727 18289
subst 18280 18281 18155 18286 18290
= 16814 16817
spec 15442 17 15443
spec 18292 5 18293
subst 18277 18278 18155 18291 18294
= 18144 17277
= 590 1
spec 8058 51 8059
= 1 16285
= 16285 1
= 16290 199
add0 17
law 18302
refl 17892
law 18304
subst 18301 17891 17 18303 18305
addS 17 0
law 18307
subst 18300 17892 174 18306 18308
refl 17886
law 18310
subst 18299 17886 174 18309 18311
subst 18297 17886 17868 18298 18312
refl 18142
law 18314
subst 18296 174 17868 18313 18315
subst 18274 18275 18155 18295 18316
refl 18271
law 18318
subst 18273 18142 18155 18317 18319
* 1 18144
= 18145 18321
subst 18322 590 16077 16303 18148
subst 18154 18271 18156 18320 18323
subst 18154 18156 18152 18270 18324
subst 18153 18143 18152 18325 18148
+ 5 15908
* 17868 18327
+ 17 15933
* 16077 18329
= 18330 1
+ 15932 17644
+ 18327 18332
+ 15910 17743
+ 18329 18334
= 18335 1
+ 15908 18332
+ 5 18337
+ 15933 18334
+ 17 18339
= 18340 25
= 18339 1
+ 15932 18176
+ 15933 17743
+ 15910 18344
= 18345 17341
refl 18343
law 18347
subst 18346 18176 18150 18180 18348
+ 15933 17341
+ 15910 17309
= 18350 18351
+ 16048 8
+ 16048 1
+ 5 18354
= 18353 18355
all 18356
spec 34 15908 2092
spec 18357 15932 18358
spec 18352 17644 18359
subst 18342 18343 18151 18349 18360
refl 18338
law 18362
subst 18341 18337 18151 18361 18363
+ 18329 1
+ 17 17309
= 18365 18366
spec 15185 15908 15186
spec 18367 18332 18368
subst 18336 18338 18152 18364 18369
* 51 18327
* 17 18327
+ 18371 18372
* 51 18329
* 118 18329
+ 18374 18375
= 18376 1
+ 18327 18372
+ 18329 18375
= 18379 18365
= 18375 1
+ 69 17779
* 118 15933
+ 923 18383
= 18384 1
+ 15932 17779
+ 15910 18383
= 18387 17341
= 18383 1
* 15932 118
spec 17410 118 17411
* 923 133
= 18392 15771
refl 17789
law 18394
subst 18393 69 15932 17545 18395
= 1 18392
spec 17687 118 17688
subst 18397 17789 17779 18398 18395
subst 18389 17789 18390 18396 18399
subst 18389 18390 17644 18391 18400
refl 18386
law 18402
subst 18388 17779 17644 18401 18403
+ 1 18383
= 18384 18405
refl 18382
law 18407
subst 18406 69 15932 17545 18408
subst 18385 18386 18332 18404 18409
* 118 25
+ 923 814
= 18411 18412
spec 16136 5 16137
spec 18413 15908 18414
subst 18381 18382 18332 18410 18415
refl 18378
law 18417
subst 18380 18372 18332 18416 18418
+ 1 18375
= 18376 18420
= 18374 1
+ 592 17447
* 51 15933
+ 8668 18424
= 18425 1
+ 5 17447
+ 17 18424
= 18428 25
spec 56 15908 2092
refl 18427
law 18431
subst 18429 17447 15908 18430 18432
+ 1 18424
= 18425 18434
refl 18423
law 18436
subst 18435 592 5 16727 18437
subst 18426 18427 18327 18433 18438
spec 16734 15908 16740
subst 18422 18423 18327 18439 18440
refl 18373
law 18442
subst 18421 18371 18327 18441 18443
subst 18377 18378 18333 18419 18444
spec 18292 18327 18293
subst 18331 18373 18333 18445 18446
subst 18331 18333 18152 18370 18447
* 17868 750
* 16077 8331
= 18450 16814
= 8331 1
* 16077 5
* 15419 17
= 18454 1
+ 592 154
+ 8668 152
= 18457 1
+ 5 154
+ 17 152
= 18460 25
refl 18459
law 18462
subst 18461 154 15908 16667 18463
+ 1 152
= 18457 18465
refl 18456
law 18467
subst 18466 592 5 16727 18468
subst 18458 18459 18327 18464 18469
spec 16835 5 16836
subst 18455 18456 18327 18470 18471
= 8331 17277
refl 750
law 18474
subst 18473 590 16077 16303 18475
subst 18452 18453 18327 18472 18476
refl 18449
law 18478
subst 18451 750 18327 18477 18479
* 1 8331
= 18139 18481
refl 18133
law 18483
subst 18482 174 17868 18313 18484
subst 18141 18449 18328 18480 18485
subst 18141 18328 18152 18448 18486
subst 18141 18152 18143 18326 18487
subst 18141 18143 11549 18149 18488
subst 18140 18133 11549 18489 18484
* 11598 1
= 18491 18013
= 1 18136
= 18136 1
* 307 590
* 18495 11549
* 306 736
* 18497 11598
* 1 11598
= 18498 18499
* 306 1
= 18501 18070
spec 66 307 2092
spec 18502 590 18503
refl 18496
law 18505
subst 18500 18495 11549 18504 18506
= 1 18498
* 18497 1
* 306 1138
= 18509 18510
* 302 5
* 18512 1
* 302 59
= 18513 18514
all 18515
spec 86 307 2092
spec 18516 590 18517
spec 18511 11549 18518
subst 18508 18496 18134 18519 18506
subst 18494 18496 17957 18507 18520
refl 18134
law 18522
subst 18493 18134 17957 18521 18523
refl 17958
law 18525
subst 18492 17957 18134 18524 18526
subst 18138 11549 18133 18490 18527
* 8331 1
* 12244 18529
* 18139 18501
= 18530 18531
* 14904 59
* 302 1
* 1135 18534
= 18533 18535
all 18536
* 14052 59
* 1943 70
= 18538 18539
all 18540
all 18541
spec 929 174 2092
spec 18542 307 18543
spec 18537 750 18544
spec 18532 17996 18545
subst 18132 18135 17958 18528 18546
refl 18017
law 18548
subst 18131 18017 17958 18547 18549
refl 18011
law 18551
subst 18130 17958 18017 18550 18552
subst 18016 18019 18002 18128 18553
+ 18008 1
= 18009 18555
refl 18007
law 18557
subst 18556 17956 17959 2092 18558
subst 18010 18011 18002 18554 18559
+ 17989 1
* 11599 18561
+ 18008 18106
= 18562 18563
* 11636 8
+ 17979 18112
= 18565 18566
all 18567
spec 74 11550 2092
spec 18568 17997 18569
spec 18564 1 18570
subst 18005 18007 18002 18560 18571
mp 18003 18004 18572
intro 18573
mp 17995 17999 18574
intro 18575
mp 17987 2092 18576
intro 18577
gen 18578
mp 17962 17978 18579
intro 18580
dne 18581
mp 17955 2092 18582
intro 18583
gen 18584
mp 17847 17946 18585
intro 18586
dne 18587
mp 17844 2092 18588
intro 18589
gen 18590
mp 952 2092 18591
intro 18592
dne 18593
intro 18594
intro 18595
intro 18596
intro 18597
gen 18598
gen 18599
gen 18600
gen 18601
mp 975 17834 18602
intro 18603
* 15903 69
= 18605 1
* 118 83
* 118 69
* 133 18608
= 18609 1
* 118 16238
* 152 154
= 1 18612
spec 18211 70 18212
refl 925
law 18615
subst 18613 925 18611 18614 18616
= 18609 15779
= 18608 1
* 17 154
= 1 18620
= 18620 1
= 18620 70
refl 16238
law 18624
subst 18623 70 17277 17396 18625
subst 18622 17777 17640 17798 18626
subst 18621 16238 17640 18627 18625
* 17 64
= 18181 1
* 1 69
= 18190 59
refl 18631
law 18633
subst 18632 69 15932 17545 18634
* 17277 5
spec 17388 5 17389
* 70 5
= 18202 17277
refl 18638
law 18640
subst 18639 70 17277 17396 18641
= 1 18202
spec 6874 5 17401
subst 18643 18638 18629 18644 18641
subst 18630 18638 18636 18642 18645
subst 18630 18636 18631 18637 18646
subst 18630 18631 17640 18635 18647
= 18608 814
refl 83
law 18650
subst 18649 59 64 17369 18651
subst 18619 18629 17640 18648 18652
subst 18619 17640 16238 18628 18653
refl 18607
law 18655
subst 18618 83 16238 18654 18656
subst 18610 18611 925 18617 18657
spec 16641 59 16644
subst 18606 18607 925 18658 18659
gen 18660
gen 18661
gen 18662
gen 18663
mp 930 18604 18664
intro 18665
spec 912 1 2092
mp 805 18667 2092
* 174 1
* 17 17274
s 18670
= 18669 18671
imp 18672 89
all 18673
imp 18674 89
s 59
* 6 18676
= 18677 916
spec 18673 18676 2092
s 64
* 199 18680
* 1 1
* 1 18682
s 18683
= 18681 18684
subst 13610 5 199 2092 13612
* 6 5
s 18687
* 12300 18688
= 18689 1
+ 18682 18683
+ 18682 18691
+ 18682 18692
+ 1 18693
+ 1 18694
+ 1 18695
+ 51 18696
+ 51 18697
* 199 199
* 199 18699
s 18700
* 6 6
* 6 18702
s 18703
= 1 18704
= 18704 1
+ 18697 51
+ 914 915
+ 914 18708
+ 914 18709
+ 5 18710
+ 5 18711
+ 5 18712
+ 51 18713
+ 18714 51
= 18715 1
+ 18696 51
+ 51 18717
+ 18713 51
+ 51 18719
= 18720 364
= 18719 1
+ 51 18695
+ 1 18723
spec 16770 18695 16772
+ 18695 51
+ 1 18726
+ 18712 51
+ 5 18728
= 18729 8
= 18728 1
+ 51 18694
+ 1 18732
spec 16770 18694 16772
+ 18694 51
+ 1 18735
+ 18711 51
+ 5 18737
= 18738 8
= 18737 1
+ 51 18693
+ 1 18741
spec 16770 18693 16772
+ 18693 51
+ 1 18744
+ 18710 51
+ 5 18746
= 18747 8
= 18746 1
+ 51 18692
+ 18682 18750
+ 914 364
+ 914 1
+ 51 18753
= 18752 18754
+ 17274 8
+ 17274 1
+ 5 18757
= 18756 18758
all 18759
spec 34 18682 2092
spec 18760 51 18761
spec 18755 18692 18762
+ 18692 51
+ 18682 18764
+ 18709 51
+ 914 18766
= 18767 18753
= 18766 1
+ 51 18691
+ 18682 18770
spec 18755 18691 18762
+ 18691 51
+ 18682 18773
+ 18708 51
+ 914 18775
= 18776 18753
= 18775 1
+ 51 18683
+ 18682 18779
spec 18755 18683 18762
+ 18683 51
+ 18682 18782
+ 915 51
+ 914 18784
= 18785 18753
+ 915 1
+ 1 915
= 18787 18788
spec 15 18683 2092
spec 18789 51 18790
refl 18783
law 18792
subst 18786 18782 18779 18791 18793
+ 18708 1
+ 914 18787
= 18795 18796
+ 17274 5
+ 18798 1
= 18799 18756
all 18800
spec 23 18682 2092
spec 18801 18683 18802
spec 18797 51 18803
subst 18778 18783 18780 18794 18804
subst 18778 18780 18770 18781 18805
refl 18774
law 18807
subst 18777 18773 18770 18806 18808
+ 18709 1
+ 914 18795
= 18810 18811
spec 18801 18691 18802
spec 18812 51 18813
subst 18769 18774 18771 18809 18814
subst 18769 18771 18750 18772 18815
refl 18765
law 18817
subst 18768 18764 18750 18816 18818
+ 18710 1
+ 914 18810
= 18820 18821
spec 18801 18692 18802
spec 18822 51 18823
subst 18749 18765 18751 18819 18824
subst 18749 18751 18741 18763 18825
refl 18745
law 18827
subst 18748 18744 18741 18826 18828
+ 18711 1
+ 5 18820
= 18830 18831
spec 22 18693 7563
spec 18832 51 18833
subst 18740 18745 18742 18829 18834
subst 18740 18742 18732 18743 18835
refl 18736
law 18837
subst 18739 18735 18732 18836 18838
+ 18712 1
+ 5 18830
= 18840 18841
spec 22 18694 7563
spec 18842 51 18843
subst 18731 18736 18733 18839 18844
subst 18731 18733 18723 18734 18845
refl 18727
law 18847
subst 18730 18726 18723 18846 18848
+ 18713 1
+ 5 18840
= 18850 18851
spec 22 18695 7563
spec 18852 51 18853
subst 18722 18727 18724 18849 18854
subst 18722 18724 18697 18725 18855
refl 18718
law 18857
subst 18721 18717 18697 18856 18858
+ 18714 1
+ 51 18850
= 18860 18861
spec 17324 18696 17325
spec 18862 51 18863
subst 18716 18718 18698 18859 18864
s 18697
= 1 18715
+ 18697 0
s 18868
+ 18714 0
s 18870
= 18871 199
add0 18697
law 18873
refl 18869
law 18875
subst 18872 18868 18697 18874 18876
addS 18697 0
law 18878
subst 18716 18869 18866 18877 18879
refl 18707
law 18881
subst 18867 18707 18866 18880 18882
= 18704 199
= 18703 1
+ 1 18682
+ 1 18886
+ 51 18887
* 364 18888
+ 5 914
+ 5 18890
+ 51 18891
* 15438 18892
= 18893 1
+ 1 18692
+ 18888 18895
+ 5 18709
+ 18892 18897
= 18898 1
+ 18887 18895
+ 51 18900
+ 18891 18897
+ 51 18902
= 18903 364
= 18902 1
+ 18886 18895
+ 1 18906
+ 18890 18897
+ 5 18908
= 18909 8
= 18908 1
+ 18682 18895
+ 1 18912
+ 914 18897
+ 5 18914
= 18915 8
+ 914 8
+ 5 18753
= 18917 18918
spec 18760 1 18761
spec 18919 18692 18920
refl 18913
law 18922
subst 18916 18912 18694 18921 18923
+ 18890 1
= 18925 18918
spec 22 18682 7563
spec 18926 18895 18927
subst 18911 18913 18695 18924 18928
refl 18907
law 18930
subst 18910 18906 18695 18929 18931
+ 18891 1
+ 5 18925
= 18933 18934
spec 22 18886 7563
spec 18935 18895 18936
subst 18905 18907 18696 18932 18937
refl 18901
law 18939
subst 18904 18900 18696 18938 18940
+ 18892 1
+ 51 18933
= 18942 18943
spec 17324 18887 17325
spec 18944 18895 18945
subst 18899 18901 18697 18941 18946
* 51 18888
* 1 18888
+ 18948 18949
* 51 18892
* 5 18892
+ 18951 18952
= 18953 1
+ 18888 18949
+ 18892 18952
= 18956 18942
= 18952 1
* 1 18887
+ 52 18959
* 5 18891
+ 15278 18961
= 18962 1
+ 1 18959
+ 5 18961
= 18965 8
= 18961 1
* 1 18886
+ 18682 18968
* 5 18890
+ 914 18970
= 18971 18753
* 5 8
+ 914 59
= 18973 18974
spec 73 1 15327
spec 18975 18682 18976
refl 18969
law 18978
subst 18972 18968 18691 18977 18979
spec 18975 18886 18976
subst 18967 18969 18692 18980 18981
refl 18964
law 18983
subst 18966 18959 18692 18982 18984
+ 1 18961
= 18962 18986
refl 18960
law 18988
subst 18987 52 1 15335 18989
subst 18963 18964 18895 18985 18990
spec 15342 18887 15343
subst 18958 18960 18895 18991 18992
refl 18955
law 18994
subst 18957 18949 18895 18993 18995
+ 1 18952
= 18953 18997
= 18951 1
* 51 18887
+ 17444 19000
* 51 18891
+ 17444 19002
= 19003 1
+ 51 19000
+ 51 19002
= 19006 364
= 19002 1
* 51 18886
+ 55 19009
* 51 18890
+ 592 19011
= 19012 1
+ 1 19009
+ 5 19011
= 19015 8
= 19011 1
* 51 18682
+ 55 19018
* 51 914
+ 592 19020
= 19021 1
+ 1 19018
+ 5 19020
= 19024 8
spec 56 18682 2092
refl 19023
law 19027
subst 19025 19018 18682 19026 19028
+ 1 19020
= 19021 19030
refl 19019
law 19032
subst 19031 55 1 15838 19033
subst 19022 19023 18886 19029 19034
spec 16738 1 16739
spec 16737 18682 19036
subst 19017 19019 18886 19035 19037
refl 19014
law 19039
subst 19016 19009 18886 19038 19040
+ 1 19011
= 19012 19042
refl 19010
law 19044
subst 19043 55 1 15838 19045
subst 19013 19014 18887 19041 19046
spec 16737 18886 19036
subst 19008 19010 18887 19047 19048
refl 19005
law 19050
subst 19007 19000 18887 19049 19051
+ 1 19002
= 19003 19053
refl 19001
law 19055
subst 19054 17444 51 17459 19056
subst 19004 19005 18888 19052 19057
spec 17466 18887 17467
subst 18999 19001 18888 19058 19059
refl 18950
law 19061
subst 18998 18948 18888 19060 19062
subst 18954 18955 18896 18996 19063
spec 15442 1 15443
spec 15441 18888 19065
subst 18894 18950 18896 19064 19066
subst 18894 18896 18697 18947 19067
* 364 18699
* 15438 18702
= 19070 15439
= 18702 1
* 364 364
* 15438 15438
= 19074 1
+ 364 18886
spec 17323 18886 17912
* 1 364
+ 17464 19078
* 51 15438
* 5 15438
+ 19080 19081
= 19082 1
+ 364 19078
+ 15438 19081
= 19085 17322
= 19081 1
+ 52 18682
+ 15278 914
+ 1 914
= 19089 19090
refl 19088
law 19092
subst 19091 52 1 15335 19093
spec 15342 1 15343
subst 19087 19088 18886 19094 19095
refl 19084
law 19097
subst 19086 19078 18886 19096 19098
+ 1 19081
= 19082 19100
= 19080 1
+ 17444 592
= 19103 1
+ 51 55
+ 51 592
= 19106 364
refl 19105
law 19108
subst 19107 55 1 15838 19109
+ 1 592
= 19103 19111
refl 17465
law 19113
subst 19112 17444 51 17459 19114
subst 19104 19105 364 19110 19115
spec 17466 1 17467
subst 19102 17465 364 19116 19117
refl 19079
law 19119
subst 19101 17464 364 19118 19120
subst 19083 19084 19076 19099 19121
spec 15441 364 19065
subst 19075 19079 19076 19122 19123
subst 19075 19076 18888 19077 19124
* 364 199
* 15438 6
= 19127 15439
refl 19126
law 19129
subst 19128 199 364 17935 19130
* 1 6
= 18702 19132
refl 18699
law 19134
subst 19133 199 364 17935 19135
subst 19072 19126 19073 19131 19136
subst 19072 19073 18888 19125 19137
refl 19069
law 19139
subst 19071 18699 18888 19138 19140
* 1 18702
= 18703 19142
refl 18700
law 19144
subst 19143 199 364 17935 19145
subst 18885 19069 18889 19141 19146
subst 18885 18889 18697 19068 19147
refl 18701
law 19149
subst 18884 18700 18697 19148 19150
subst 18706 18866 18707 18883 19151
subst 18706 18707 18698 18865 19152
subst 18705 18701 18698 19153 19150
+ 51 364
+ 51 18886
* 19155 19156
+ 51 15438
+ 51 18890
* 19158 19159
= 19160 1
+ 1 18895
+ 51 19162
+ 19156 19163
+ 5 18897
+ 51 19165
+ 19159 19166
= 19167 1
+ 18886 19163
+ 51 19169
+ 18890 19166
+ 51 19171
= 19172 364
= 19171 1
+ 18682 19163
+ 1 19175
+ 914 19166
+ 5 19177
= 19178 8
= 19177 1
+ 18682 19162
+ 51 19181
+ 914 19165
+ 51 19183
= 19184 364
= 19183 1
spec 18919 18895 18920
subst 19186 18913 18695 18924 19187
refl 19182
law 19189
subst 19185 19181 18695 19188 19190
spec 18755 19162 18762
subst 19180 19182 18723 19191 19192
refl 19176
law 19194
subst 19179 19175 18723 19193 19195
spec 18926 19163 18927
subst 19174 19176 18724 19196 19197
subst 19174 18724 18697 18725 19198
refl 19170
law 19200
subst 19173 19169 18697 19199 19201
+ 19159 1
+ 51 18925
= 19203 19204
spec 17324 18886 17325
spec 19205 19163 19206
subst 19168 19170 18698 19202 19207
* 51 19156
* 364 19156
+ 19209 19210
* 51 19159
* 15438 19159
+ 19212 19213
= 19214 1
+ 19156 19210
+ 19159 19213
= 19217 19203
= 19213 1
+ 1 18691
+ 19156 19220
+ 5 18708
+ 19159 19222
= 19223 1
+ 18886 19220
+ 51 19225
+ 18890 19222
+ 51 19227
= 19228 364
= 19227 1
+ 18682 19220
+ 1 19231
+ 914 19222
+ 5 19233
= 19234 8
spec 18919 18691 18920
refl 19232
law 19237
subst 19235 19231 18895 19236 19238
spec 18926 19220 18927
subst 19230 19232 19162 19239 19240
refl 19226
law 19242
subst 19229 19225 19162 19241 19243
spec 19205 19220 19206
subst 19224 19226 19163 19244 19245
* 1 19156
+ 19209 19247
* 5 19159
+ 19212 19249
= 19250 1
+ 19156 19247
+ 19159 19249
= 19253 19203
= 19249 1
+ 52 18968
+ 15278 18970
= 19257 1
+ 1 18968
+ 5 18970
= 19260 8
refl 19259
law 19262
subst 19261 18968 18691 18977 19263
+ 1 18970
= 19257 19265
refl 19256
law 19267
subst 19266 52 1 15335 19268
subst 19258 19259 19220 19264 19269
spec 15342 18886 15343
subst 19255 19256 19220 19270 19271
refl 19252
law 19273
subst 19254 19247 19220 19272 19274
+ 1 19249
= 19250 19276
= 19212 1
+ 17444 19009
+ 17444 19011
= 19280 1
+ 51 19009
+ 51 19011
= 19283 364
refl 19282
law 19285
subst 19284 19009 18886 19038 19286
= 19280 19042
refl 19279
law 19289
subst 19288 17444 51 17459 19290
subst 19281 19282 19156 19287 19291
spec 17466 18886 17467
subst 19278 19279 19156 19292 19293
refl 19248
law 19295
subst 19277 19209 19156 19294 19296
subst 19251 19252 19221 19275 19297
spec 15441 19156 19065
subst 19219 19248 19221 19298 19299
subst 19219 19221 19163 19246 19300
refl 19216
law 19302
subst 19218 19210 19163 19301 19303
+ 1 19213
= 19214 19305
refl 19211
law 19307
subst 19306 19209 19156 19294 19308
subst 19215 19216 19164 19304 19309
* 19158 1
+ 55 15439
= 19311 19312
spec 15442 364 15443
spec 19313 19156 19314
subst 19161 19211 19164 19310 19315
subst 19161 19164 18698 19208 19316
* 199 1
s 19318
* 19155 19319
* 19158 18688
= 19321 19311
= 18688 1
+ 18886 51
+ 18890 51
= 19325 1
+ 51 18682
+ 1 19327
spec 16770 18682 16772
+ 18682 51
+ 1 19330
+ 914 51
+ 5 19332
= 19333 8
= 18753 19090
spec 15 18682 2092
spec 19335 51 19336
refl 19331
law 19338
subst 19334 19330 19327 19337 19339
spec 18926 51 18927
subst 19326 19331 19328 19340 19341
subst 19326 19328 19156 19329 19342
s 18886
= 1 19325
+ 18886 0
s 19346
+ 18890 0
s 19348
= 19349 199
add0 18886
law 19351
refl 19347
law 19353
subst 19350 19346 18886 19352 19354
addS 18886 0
law 19356
subst 19326 19347 19344 19355 19357
refl 19324
law 19359
subst 19345 19324 19344 19358 19360
= 18688 199
= 18687 1
* 364 1
* 15438 5
= 19365 1
+ 55 18682
+ 592 914
= 19368 19090
refl 19367
law 19370
subst 19369 55 1 15838 19371
spec 15441 1 19065
subst 19366 19367 18886 19372 19373
= 18687 64
refl 19318
law 19376
subst 19375 199 364 17935 19377
subst 19363 19364 18886 19374 19378
refl 19319
law 19380
subst 19362 19318 18886 19379 19381
subst 19323 19344 19324 19361 19382
subst 19323 19324 19156 19343 19383
refl 19320
law 19385
subst 19322 19319 19156 19384 19386
* 1 18688
= 18689 19388
s 199
= 12300 1
+ 364 51
+ 15438 51
= 19393 1
+ 51 17916
+ 51 17884
= 19396 364
refl 19395
law 19398
subst 19397 17916 364 17918 19399
spec 17323 51 17912
subst 19394 19395 19155 19400 19401
s 364
= 1 19393
+ 364 0
s 19405
+ 15438 0
s 19407
= 19408 199
add0 364
law 19410
refl 19406
law 19412
subst 19409 19405 364 19411 19413
addS 364 0
law 19415
subst 19394 19406 19403 19414 19416
refl 19392
law 19418
subst 19404 19392 19403 19417 19419
= 12300 199
refl 19390
law 19422
subst 19421 199 364 17935 19423
subst 19391 19403 19392 19420 19424
subst 19391 19392 19155 19402 19425
* 19390 19319
refl 19427
law 19428
subst 19389 19390 19155 19426 19429
subst 18690 19320 19157 19387 19430
subst 18690 19157 18698 19317 19431
subst 18690 18698 18701 19154 19432
subst 18685 199 5 18686 19433
mp 18678 18679 19434
intro 19435
mp 18675 2092 19436
intro 19437
gen 19438
mp 202 18668 19439
intro 19440
dne 19441
intro 19442
gen 19443
mp 922 18666 19444
intro 19445
spec 204 1 2092
imp 805 11527
spec 195 0 2092
spec 19448 1 19449
mp 805 19450 2092
subst 14060 1 0 2092 14178
mp 11526 19451 19452
intro 19453
mp 198 19447 19454
intro 19455
gen 19456
mp 913 19446 19457
intro 19458
imp 891 89
all 19460
= 13867 17
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
imp 632 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
* 199 5
spec 875 19472 2092
spec 19471 17 19473
imp 641 89
all 19475
imp 19476 89
spec 19475 1 2092
imp 13874 641
* 955 1
+ 19480 5
= 19481 307
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
imp 11288 19486
imp 19487 89
imp 19488 11297
all 19489
= 884 306
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 882 19495
imp 19496 89
= 306 893
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
imp 882 19502
imp 19503 89
imp 19497 19504
all 19505
all 19506
spec 904 118 2092
spec 19507 17 19508
spec 19490 5 19509
spec 19479 1 19510
mp 891 19511 2092
mp 900 19478 19512
intro 19513
mp 19477 2092 19514
intro 19515
gen 19516
mp 19461 19474 19517
intro 19518
dne 19519
gen 19520
gen 19521
gen 19522
mp 911 19459 19523
intro 19524
mp 890 2092 13997
intro 19526
dne 19527
mp 882 2092 19528
mp 888 2092 2092
intro 19530
intro 19531
mp 890 2092 19532
intro 19533
dne 19534
spec 1035 1 2092
= 308 1
= 1 14010
subst 19538 884 133 2092 14018
subst 19537 884 893 14019 19539
mp 894 19536 19540
intro 19541
mp 1037 2092 19542
intro 19543
gen 19544
mp 887 19535 19545
intro 19546
dne 19547
mp 897 19529 19548
intro 19549
intro 19550
gen 19551
gen 19552
gen 19553
gen 19554
mp 905 19525 19555
intro 19556
= 864 174
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 862 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 874 19567
all 19568
= 7 174
imp 19570 89
all 19571
imp 19572 89
+ 18669 5
= 19574 0
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
imp 19573 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
ind 874
+ 58 0
= 19586 0
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 796 19591
imp 19592 89
spec 19582 0 2092
mp 796 2092 17849
* 199 0
+ 19596 0
= 19597 0
spec 19588 0 2092
* 6 0
+ 19600 0
= 19601 1
mul0 199
law 19603
add0 19596
law 19605
subst 19602 19596 0 19604 19606
mp 19598 19599 19607
intro 19608
mp 19590 19595 19609
intro 19610
mp 19593 19594 19611
intro 19612
mp 19584 19585 19613
+ 1138 5
= 19615 590
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 16939 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
mp 868 2092 2092
intro 19626
intro 19627
mp 870 2092 19628
intro 19629
dne 19630
+ 14056 5
= 19632 736
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 17034 19637
imp 19638 89
imp 19639 89
all 19640
imp 19641 89
= 6 590
imp 19643 89
s 174
+ 19645 1
= 19646 736
imp 19647 89
all 19648
imp 19649 89
+ 1138 174
= 19651 590
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
imp 19650 19656
imp 19657 89
spec 19640 6 2092
imp 17883 89
+ 611 1
= 19661 5
imp 19662 89
all 19663
imp 19664 89
imp 19660 19665
imp 13225 19666
spec 216 6 2092
spec 19667 590 19668
mp 13179 19669 2092
mp 19644 19670 2092
mp 19650 2092 19671
+ 863 6
= 19673 174
spec 19653 1 2092
+ 1135 174
= 19676 1
s 864
s 14040
= 19679 199
refl 19678
law 19681
subst 19680 864 17 2092 19682
addS 863 5
law 19684
subst 19677 19678 174 19683 19685
mp 19674 19675 19686
intro 19687
mp 19655 19672 19688
intro 19689
mp 19658 19659 19690
intro 19691
mp 19642 2092 19692
intro 19693
+ 1138 0
= 19695 590
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 14802 19700
imp 19701 89
spec 19640 0 2092
spec 796 118 2092
mp 14802 2092 19704
* 590 199
+ 19706 0
= 19707 174
spec 19697 199 2092
+ 14480 0
= 19710 1
+ 863 590
= 14324 1
+ 64 1
+ 64 174
= 19714 19715
= 1 736
= 1 174
refl 6
law 19719
subst 19718 6 590 2092 19720
refl 590
law 19722
subst 19717 590 6 19721 19723
+ 58 6
refl 19725
law 19726
subst 19716 6 590 19724 19727
subst 19713 19673 174 19686 19728
mulS 590 1
law 19730
add0 19706
law 19732
subst 19711 19706 19712 19731 19733
subst 19711 19712 174 19729 19734
mp 19708 19709 19735
intro 19736
mp 19699 19705 19737
intro 19738
mp 19702 19703 19739
intro 19740
mp 19642 2092 19741
intro 19742
mp 19644 19694 19743
intro 19744
dne 19745
mp 19642 2092 19746
intro 19747
gen 19748
mp 867 19631 19749
intro 19750
dne 19751
intro 19752
mp 870 2092 14213
intro 19754
dne 19755
mp 862 19753 19756
mp 19625 2092 19757
intro 19758
gen 19759
mp 873 2092 19760
intro 19761
dne 19762
intro 19763
gen 19764
mp 19569 19614 19765
gen 19766
mp 876 19557 19767
intro 19768
= 8 590
imp 19770 89
all 19771
imp 19772 89
imp 19773 844
imp 805 19774
all 19775
imp 19776 848
imp 19777 89
imp 19778 89
imp 805 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 856 19784
all 19785
= 8 0
imp 19787 89
all 19788
imp 19789 89
imp 19790 844
imp 805 19791
all 19792
imp 19793 206
imp 19794 89
imp 19795 89
imp 805 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
ind 856
= 59 174
imp 19803 89
all 19804
imp 19805 89
imp 19790 19806
imp 805 19807
all 19808
imp 108 89
imp 19809 19810
imp 19811 89
imp 19812 89
imp 796 19813
imp 19814 89
spec 19799 199 2092
= 364 0
imp 19817 89
all 19818
imp 19819 89
spec 187 0 2092
imp 114 805
imp 801 19822
all 19823
spec 131 51 2092
spec 19824 1 19825
spec 19823 0 19826
mp 805 19827 2092
mp 19790 19828 2092
mp 19820 19821 19829
intro 19830
dne 19831
intro 19832
intro 19833
gen 19834
mp 19809 2092 19835
mp 108 19836 13849
intro 19837
mp 19812 19595 19838
intro 19839
mp 19815 19816 19840
intro 19841
mp 19801 19802 19842
= 8 736
imp 19844 89
all 19845
imp 19846 89
imp 19847 844
imp 805 19848
all 19849
imp 1190 89
imp 19850 19851
imp 19852 89
imp 19853 89
imp 805 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
* 5 174
= 364 19860
imp 19861 89
all 19862
imp 19863 89
* 17 590
= 59 19865
imp 19866 89
all 19867
imp 19868 89
imp 19773 19869
imp 805 19870
all 19871
= 119 19860
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
imp 19872 19877
imp 19878 89
imp 19879 89
imp 19864 19880
imp 19881 89
spec 19857 19132 2092
= 364 174
imp 19884 89
all 19885
imp 19886 89
spec 812 1 2092
spec 811 6 19888
mp 805 19889 2092
spec 796 5 2092
mp 19887 19890 19891
mp 19864 2092 19892
imp 19718 89
= 70 118
imp 19895 89
all 19896
imp 19897 89
= 70 154
imp 19899 89
all 19900
imp 19901 89
imp 19898 19902
spec 825 1 2092
spec 824 5 19904
spec 19903 174 19905
imp 938 990
imp 805 19907
spec 19908 1 2092
mp 805 19909 2092
spec 827 17 17156
spec 215 174 14578
mp 19773 19912 2092
mp 19894 19913 2092
mp 862 19911 19914
mp 840 19910 19915
mp 844 19906 19916
mp 19869 2092 19917
intro 19918
= 64 19860
spec 19867 5 2092
= 17277 19865
subst 14060 1 174 2092 14178
* 1 590
= 863 19924
spec 66 174 2092
spec 19925 5 19926
subst 19922 174 1 19923 19927
mp 19920 19921 19928
intro 19929
mp 19869 2092 19930
intro 19931
mp 19894 19919 19932
intro 19933
dne 19934
intro 19935
intro 19936
gen 19937
mp 19872 2092 19938
= 8 19860
imp 19940 89
all 19941
imp 19942 89
spec 12964 1 12965
spec 14743 19132 19944
mp 127 19945 2092
spec 835 1 2092
spec 834 6 19947
mp 19887 19948 19891
mp 19943 19946 19949
mp 19876 19939 19950
intro 19951
mp 19879 19893 19952
intro 19953
mp 19882 19883 19954
intro 19955
intro 19956
mp 127 2092 2092
intro 19958
intro 19959
mp 849 2092 19960
intro 19961
dne 19962
mp 127 19957 19963
intro 19964
mp 847 2092 2092
intro 19966
intro 19967
mp 849 2092 19968
intro 19969
dne 19970
mp 847 19965 19971
intro 19972
mp 850 2092 2092
intro 19974
intro 19975
mp 852 2092 19976
intro 19977
dne 19978
mp 850 19973 19979
intro 19980
mp 852 2092 13136
intro 19982
dne 19983
mp 805 19981 19984
intro 19985
mp 853 19986 2092
mp 19859 2092 19987
intro 19988
gen 19989
mp 855 2092 19990
intro 19991
dne 19992
intro 19993
gen 19994
mp 19786 19843 19995
gen 19996
mp 858 19769 19997
intro 19998
+ 15281 1
= 20000 69
imp 20001 89
all 20002
imp 20003 89
= 25 15281
imp 20005 89
all 20006
imp 20007 89
= 119 16122
imp 20009 89
all 20010
imp 20011 89
+ 16122 1
= 20013 5
imp 20014 89
all 20015
imp 20016 89
imp 20017 127
imp 20012 20018
spec 14744 15278 14745
spec 20019 59 20020
= 5 15278
spec 14585 15278 14586
= 1 15281
refl 15278
law 20025
subst 20024 15278 5 15299 20026
mp 20022 20023 20027
mp 20008 20021 20028
= 20013 154
imp 20030 89
all 20031
imp 20032 89
imp 805 20033
imp 16965 20034
= 153 16133
imp 20036 89
all 20037
imp 20038 89
imp 114 20039
imp 14794 20040
all 20041
= 8124 118
imp 20043 89
all 20044
imp 20045 89
* 308 17
+ 20047 1
= 20048 154
imp 20049 89
all 20050
imp 20051 89
imp 114 20052
imp 20046 20053
all 20054
all 20055
spec 163 5 2092
spec 20056 5 20057
spec 20042 51 20058
spec 20035 1 20059
mp 13171 20060 13173
mp 805 20061 2092
mp 20004 20029 20062
intro 20063
gen 20064
gen 20065
mp 836 19999 20066
intro 20067
+ 17886 1
= 20069 17884
imp 20070 89
all 20071
imp 20072 89
= 16000 18
imp 20074 89
all 20075
imp 20076 89
imp 20077 14741
all 20078
spec 172 5 2092
spec 20079 1 20080
spec 170 51 20081
= 175 17884
imp 20083 89
all 20084
imp 20085 89
= 20069 174
imp 20087 89
all 20088
imp 20089 89
+ 16285 1
= 20091 590
imp 20092 89
all 20093
imp 20094 89
= 20091 5
imp 20096 89
all 20097
imp 20098 89
imp 13225 20099
imp 20095 20100
+ 15451 1
= 20102 17
imp 20103 89
all 20104
imp 20105 89
= 20102 5
imp 20107 89
all 20108
imp 20109 89
imp 114 20110
imp 20106 20111
all 20112
spec 131 17884 2092
spec 20113 6 20114
spec 20101 17916 20115
= 17884 6
imp 17888 20099
spec 116 17884 2092
spec 20118 6 20119
subst 19718 6 15438 17905 19720
subst 17888 15438 6 20121 17885
mp 20117 20120 20122
mp 20090 20116 20123
= 7 17884
imp 20125 89
all 20126
imp 20127 89
= 591 174
imp 20129 89
all 20130
imp 20131 89
imp 192 13225
imp 20132 20133
spec 13234 199 13235
spec 20134 17916 20135
mp 179 20136 2092
= 199 17916
imp 17915 192
spec 116 199 2092
spec 20139 17916 20140
subst 17919 17916 364 17918 17933
subst 17915 364 17916 20142 17935
mp 20138 20141 20143
mp 20128 20137 20144
mp 20086 20124 20145
mp 20073 20082 20146
intro 20147
gen 20148
gen 20149
mp 829 20068 20150
intro 20151
= 15779 923
imp 20153 89
all 20154
imp 20155 89
* 118 64
= 20157 69
spec 20154 64 2092
* 133 15932
= 20160 1
* 814 5
* 16133 17
= 20163 17277
refl 20162
law 20165
subst 20164 814 17 2092 20166
= 1 20163
spec 16642 1 16643
spec 16168 5 20169
subst 20168 20162 20157 20170 20166
subst 20161 20162 69 20167 20171
mp 20158 20159 20172
intro 20173
mp 20156 2092 20174
intro 20175
gen 20176
mp 817 2092 20177
intro 20178
dne 20179
intro 20180
gen 20181
gen 20182
gen 20183
mp 826 20152 20184
intro 20185
+ 17444 1
= 20187 69
imp 20188 89
all 20189
imp 20190 89
= 364 17444
imp 20192 89
all 20193
imp 20194 89
= 20187 5
imp 20196 89
all 20197
imp 20198 89
imp 20199 805
imp 20195 20200
spec 19824 17444 19825
spec 20201 59 20202
= 51 17444
= 51 1
imp 20205 805
spec 116 51 2092
spec 20206 17444 20207
= 1 17444
refl 17444
law 20210
subst 20209 17444 51 17459 20211
mp 20204 20208 20212
mp 20195 20203 20213
= 20187 154
imp 20215 89
all 20216
imp 20217 89
imp 805 20218
imp 1064 20219
= 14809 16133
imp 20221 89
all 20222
imp 20223 89
imp 114 20224
imp 934 20225
all 20226
spec 14824 5 14825
spec 20227 51 20228
spec 20220 1 20229
mp 801 20230 2092
mp 805 20231 2092
mp 20191 20214 20232
intro 20233
intro 20234
gen 20235
gen 20236
mp 813 20186 20237
intro 20238
imp 97 796
spec 181 0 2092
spec 20240 1 20241
mp 97 20242 16921
gen 20243
mp 797 20239 20244
intro 20245
spec 788 0 2092
spec 706 1 2092
mp 561 20248 2092
mp 705 20247 20249
intro 20250
intro 20251
gen 20252
mp 792 20246 20253
intro 20254
= 288 326
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
= 175 593
imp 20284 89
all 20285
imp 20286 89
+ 598 17
= 17 20288
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20287 20293
imp 20294 89
imp 20295 691
imp 20296 89
imp 20297 89
imp 20295 20298
imp 20299 89
imp 20300 89
imp 20283 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
spec 703 1 2092
= 7 593
imp 20308 89
all 20309
imp 20310 89
+ 598 5
= 5 20312
imp 20313 89
all 20314
imp 20315 89
imp 20316 89
imp 20311 20317
imp 20318 89
= 133 619
imp 20320 89
all 20321
imp 20322 89
imp 20323 89
imp 617 20324
imp 20325 89
= 133 634
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
imp 632 20331
imp 20332 89
imp 20333 684
imp 20326 20334
imp 610 20335
all 20336
all 20337
all 20338
imp 20339 89
imp 20319 20340
imp 20341 89
imp 20342 89
imp 20319 20343
imp 20344 89
imp 20345 89
imp 561 20346
imp 20347 89
spec 20304 1 2092
mp 561 2092 2092
s 55
= 1 593
= 593 1
= 593 199
refl 20351
law 20355
subst 20354 55 1 15838 20356
subst 20353 199 17916 17934 20357
subst 20353 17916 364 17918 20358
subst 20352 20351 364 20359 20356
subst 17915 364 20351 20360 17935
spec 92 199 2092
subst 192 199 20351 20361 20362
mp 20311 2092 20363
* 0 20351
+ 20365 1
= 1 20366
spec 20314 0 2092
* 0 593
+ 20369 5
= 1 20370
= 20370 1
spec 3 1 2092
= 20370 13
= 20369 1
* 0 364
spec 49 364 2092
= 20369 48
refl 20365
law 20379
subst 20378 20351 364 20359 20380
subst 20375 20376 0 20377 20381
refl 20366
law 20383
subst 20374 20365 0 20382 20384
subst 20372 2 1 20373 20385
subst 20371 20366 1 20386 20384
mp 20367 20368 20387
intro 20388
mp 20316 20364 20389
intro 20390
mp 20319 2092 20391
= 591 118
imp 20393 89
all 20394
imp 20395 89
spec 187 17 2092
= 2 118
imp 20398 89
all 20399
imp 20400 89
= 737 0
imp 20402 89
all 20403
imp 20404 89
imp 97 8834
imp 20405 20406
spec 8847 0 8848
spec 20407 17 20408
mp 610 20409 2092
spec 97 17 2092
mp 20401 20410 20411
mp 20396 20397 20412
intro 20413
dne 20414
intro 20415
intro 20416
intro 20417
gen 20418
gen 20419
gen 20420
mp 20339 20392 20421
intro 20422
mp 20342 20392 20423
intro 20424
mp 20345 20350 20425
intro 20426
mp 20348 20349 20427
intro 20428
mp 20306 20307 20429
intro 20430
intro 20431
gen 20432
mp 707 20255 20433
intro 20434
+ 9747 414
* 20436 20436
+ 20437 9747
+ 20438 423
* 20439 20439
+ 20440 20438
= 5413 20441
* 283 385
+ 270 20443
+ 287 20444
* 20445 20445
+ 20446 287
* 283 384
+ 271 20448
* 283 396
+ 272 20450
* 283 386
+ 282 20452
+ 20451 20453
* 20454 20454
+ 20455 20451
+ 20449 20456
* 20457 20457
+ 20458 20449
+ 20447 20459
* 20460 20460
+ 20461 20447
+ 20462 5401
* 20463 20463
+ 20464 20462
+ 470 20438
* 20466 20466
+ 20467 470
= 20465 20468
= 364 379
imp 20470 89
all 20471
imp 20472 89
imp 4960 89
imp 20473 20474
imp 20475 89
imp 20476 89
imp 20469 20477
imp 20478 89
imp 20479 89
imp 20442 20480
imp 20481 89
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
all 20486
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
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
spec 517 287 2092
+ 5376 414
* 20517 20517
+ 20518 5376
+ 20519 423
* 20520 20520
+ 20521 20519
= 5391 20522
* 287 386
+ 271 20524
+ 288 20525
* 20526 20526
+ 20527 288
* 287 385
+ 272 20529
* 287 266
+ 282 20531
* 287 396
+ 283 20533
+ 20532 20534
* 20535 20535
+ 20536 20532
+ 20530 20537
* 20538 20538
+ 20539 20530
+ 20528 20540
* 20541 20541
+ 20542 20528
+ 20543 5382
* 20544 20544
+ 20545 20543
+ 4918 464
* 20547 20547
+ 20548 4918
+ 455 20549
* 20550 20550
+ 20551 455
+ 20552 20519
* 20553 20553
+ 20554 20552
= 20546 20555
= 364 380
imp 20557 89
all 20558
imp 20559 89
imp 4916 89
imp 20560 20561
imp 20562 89
imp 20563 89
imp 20556 20564
imp 20565 89
imp 20566 89
imp 20523 20567
imp 20568 89
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
all 20573
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
imp 20584 89
all 20585
imp 20586 89
imp 20587 89
all 20588
imp 20589 89
imp 20590 89
all 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
spec 20513 288 2092
+ 396 411
* 20601 20601
+ 20602 396
+ 389 20603
* 20604 20604
+ 20605 389
+ 20606 423
* 20607 20607
+ 20608 20606
= 9399 20609
* 288 396
+ 272 20611
+ 289 20612
* 20613 20613
+ 20614 289
* 288 386
+ 282 20616
* 288 270
+ 283 20618
* 288 266
+ 287 20620
+ 20619 20621
* 20622 20622
+ 20623 20619
+ 20617 20624
* 20625 20625
+ 20626 20617
+ 20615 20627
* 20628 20628
+ 20629 20615
+ 20630 5574
* 20631 20631
+ 20632 20630
+ 1 4880
* 20634 20634
+ 20635 1
+ 4875 464
* 20637 20637
+ 20638 4875
+ 20636 20639
* 20640 20640
+ 20641 20636
+ 20642 20606
* 20643 20643
+ 20644 20642
= 20633 20645
= 364 384
imp 20647 89
all 20648
imp 20649 89
imp 4873 89
imp 20650 20651
imp 20652 89
imp 20653 89
imp 20646 20654
imp 20655 89
imp 20656 89
imp 20610 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
all 20669
imp 20670 89
imp 20671 89
all 20672
imp 20673 89
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
all 20681
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
spec 20597 289 2092
+ 270 306
* 20688 20688
+ 20689 270
+ 266 20690
* 20691 20691
+ 20692 266
+ 1484 20693
* 20694 20694
+ 20695 1484
+ 20696 423
* 20697 20697
+ 20698 20696
= 1505 20699
* 289 396
+ 283 20701
* 289 271
+ 287 20703
* 289 270
+ 288 20705
+ 20704 20706
* 20707 20707
+ 20708 20704
+ 20702 20709
* 20710 20710
+ 20711 20702
+ 4096 20712
* 20713 20713
+ 20714 4096
+ 20715 1493
* 20716 20716
+ 20717 20715
+ 1 4839
* 20719 20719
+ 20720 1
+ 459 4836
* 20722 20722
+ 20723 459
+ 4833 20724
* 20725 20725
+ 20726 4833
+ 20721 20727
* 20728 20728
+ 20729 20721
+ 20730 20696
* 20731 20731
+ 20732 20730
= 20718 20733
= 364 385
imp 20735 89
all 20736
imp 20737 89
imp 4831 89
imp 20738 20739
imp 20740 89
imp 20741 89
imp 20734 20742
imp 20743 89
imp 20744 89
imp 20700 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
spec 20684 302 2092
+ 402 423
* 20773 20773
+ 20774 402
= 10622 20775
* 302 272
+ 288 20777
* 302 271
+ 289 20779
+ 20778 20780
* 20781 20781
+ 20782 20778
+ 4145 20783
* 20784 20784
+ 20785 4145
+ 4143 20786
* 20787 20787
+ 20788 4143
+ 20789 402
* 20790 20790
+ 20791 20789
+ 1 4797
* 20793 20793
+ 20794 1
+ 4799 4794
* 20796 20796
+ 20797 4799
+ 4791 20798
* 20799 20799
+ 20800 4791
+ 20795 20801
* 20802 20802
+ 20803 20795
+ 20804 402
* 20805 20805
+ 20806 20804
= 20792 20807
= 364 386
imp 20809 89
all 20810
imp 20811 89
imp 4789 89
imp 20812 20813
imp 20814 89
imp 20815 89
imp 20808 20816
imp 20817 89
imp 20818 89
imp 20776 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
all 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
spec 20769 306 2092
+ 9601 420
* 20844 20844
+ 20845 9601
+ 5410 20846
* 20847 20847
+ 20848 5410
= 10662 20849
* 306 272
+ 302 20851
+ 4197 20852
* 20853 20853
+ 20854 4197
+ 4195 20855
* 20856 20856
+ 20857 4195
+ 4193 20858
* 20859 20859
+ 20860 4193
+ 20861 5410
* 20862 20862
+ 20863 20861
+ 1 4755
* 20865 20865
+ 20866 1
+ 4757 4752
* 20868 20868
+ 20869 4757
+ 4749 20870
* 20871 20871
+ 20872 4749
+ 20867 20873
* 20874 20874
+ 20875 20867
+ 20876 5410
* 20877 20877
+ 20878 20876
= 20864 20879
= 364 396
imp 20881 89
all 20882
imp 20883 89
imp 4747 89
imp 20884 20885
imp 20886 89
imp 20887 89
imp 20880 20888
imp 20889 89
imp 20890 89
imp 20850 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
all 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
spec 20840 307 2092
+ 408 420
* 20913 20913
+ 20914 408
+ 5388 20915
* 20916 20916
+ 20917 5388
= 10700 20918
+ 4261 5388
* 20920 20920
+ 20921 4261
+ 1 4714
* 20923 20923
+ 20924 1
+ 4716 4711
* 20926 20926
+ 20927 4716
+ 4708 20928
* 20929 20929
+ 20930 4708
+ 20925 20931
* 20932 20932
+ 20933 20925
+ 20934 5388
* 20935 20935
+ 20936 20934
= 20922 20937
= 364 266
imp 20939 89
all 20940
imp 20941 89
imp 4706 89
imp 20942 20943
imp 20944 89
imp 20945 89
imp 20938 20946
imp 20947 89
imp 20948 89
imp 20919 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
spec 20909 308 2092
+ 302 246
* 20968 20968
+ 20969 302
+ 292 20970
* 20971 20971
+ 20972 292
+ 5583 20973
* 20974 20974
+ 20975 5583
= 10734 20976
+ 4314 5583
* 20978 20978
+ 20979 4314
+ 1 4673
* 20981 20981
+ 20982 1
+ 4675 4670
* 20984 20984
+ 20985 4675
+ 4667 20986
* 20987 20987
+ 20988 4667
+ 20983 20989
* 20990 20990
+ 20991 20983
+ 20992 5583
* 20993 20993
+ 20994 20992
= 20980 20995
= 364 270
imp 20997 89
all 20998
imp 20999 89
imp 4665 89
imp 21000 21001
imp 21002 89
imp 21003 89
imp 20996 21004
imp 21005 89
imp 21006 89
imp 20977 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
spec 20964 133 2092
* 15071 15071
+ 21023 307
+ 306 21024
* 21025 21025
+ 21026 306
+ 1508 21027
* 21028 21028
+ 21029 1508
+ 1502 21030
* 21031 21031
+ 21032 1502
= 10764 21033
+ 4374 1502
* 21035 21035
+ 21036 4374
+ 1 4634
* 21038 21038
+ 21039 1
+ 4636 4631
* 21041 21041
+ 21042 4636
+ 4628 21043
* 21044 21044
+ 21045 4628
+ 21040 21046
* 21047 21047
+ 21048 21040
+ 21049 1502
* 21050 21050
+ 21051 21049
= 21037 21052
= 364 271
imp 21054 89
all 21055
imp 21056 89
imp 4626 89
imp 21057 21058
imp 21059 89
imp 21060 89
imp 21053 21061
imp 21062 89
imp 21063 89
imp 21034 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
spec 21019 118 2092
= 10795 10795
+ 4430 298
* 21078 21078
+ 21079 4430
+ 1 4601
* 21081 21081
+ 21082 1
+ 452 457
* 21084 21084
+ 21085 452
+ 4595 21086
* 21087 21087
+ 21088 4595
+ 21083 21089
* 21090 21090
+ 21091 21083
+ 21092 298
* 21093 21093
+ 21094 21092
= 21080 21095
= 364 272
imp 21097 89
all 21098
imp 21099 89
imp 4593 89
imp 21100 21101
imp 21102 89
imp 21103 89
imp 21096 21104
imp 21105 89
imp 21106 89
imp 21077 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
spec 21073 17 2092
= 10827 10827
+ 4487 5419
* 21118 21118
+ 21119 4487
+ 1 4469
* 21121 21121
+ 21122 1
+ 21123 4484
* 21124 21124
+ 21125 21123
+ 21126 5419
* 21127 21127
+ 21128 21126
= 21120 21129
= 364 282
imp 21131 89
all 21132
imp 21133 89
imp 4569 89
imp 21134 21135
imp 21136 89
imp 21137 89
imp 21130 21138
imp 21139 89
imp 21140 89
imp 21117 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
spec 21113 5 2092
= 426 426
= 473 473
imp 21149 478
imp 21150 89
imp 21151 89
imp 21148 21152
imp 21153 89
spec 21144 1 2092
refl 426
law 21156
mp 21148 2092 21157
refl 473
law 21159
mp 21149 2092 21160
mp 378 6487 2092
intro 21162
mp 477 21161 21163
intro 21164
mp 21151 21158 21165
intro 21166
mp 21154 21155 21167
intro 21168
mp 21146 21147 21169
intro 21170
mp 21115 21116 21171
intro 21172
mp 21075 21076 21173
intro 21174
mp 21021 21022 21175
intro 21176
mp 20966 20967 21177
intro 21178
mp 20911 20912 21179
intro 21180
mp 20842 20843 21181
intro 21182
mp 20771 20772 21183
intro 21184
mp 20686 20687 21185
intro 21186
mp 20599 20600 21187
intro 21188
mp 20515 20516 21189
intro 21190
intro 21191
intro 21192
gen 21193
gen 21194
gen 21195
gen 21196
gen 21197
gen 21198
gen 21199
gen 21200
gen 21201
gen 21202
gen 21203
gen 21204
mp 533 20435 21205
intro 21206
+ 0 270
* 21208 21208
+ 21209 0
+ 21210 5407
* 21211 21211
+ 21212 21210
+ 21213 5419
* 21214 21214
+ 21215 21213
+ 21210 314
* 21217 21217
+ 21218 21210
+ 21219 323
* 21220 21220
+ 21221 21219
= 21216 21222
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
spec 352 302 2092
+ 0 271
* 21249 21249
+ 21250 0
+ 21251 5385
* 21252 21252
+ 21253 21251
+ 21254 417
* 21255 21255
+ 21256 21254
+ 21251 9639
* 21258 21258
+ 21259 21251
+ 21260 323
* 21261 21261
+ 21262 21260
= 21257 21263
imp 21264 89
all 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
spec 21245 306 2092
+ 0 272
* 21287 21287
+ 21288 0
+ 21289 5580
* 21290 21290
+ 21291 21289
+ 21292 9405
* 21293 21293
+ 21294 21292
+ 21289 9604
* 21296 21296
+ 21297 21289
+ 21298 323
* 21299 21299
+ 21300 21298
= 21295 21301
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
spec 21283 307 2092
+ 0 282
* 21322 21322
+ 21323 0
+ 21324 1499
* 21325 21325
+ 21326 21324
+ 21327 1511
* 21328 21328
+ 21329 21327
+ 21327 323
* 21331 21331
+ 21332 21327
= 21330 21333
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
all 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
spec 21318 308 2092
+ 0 283
* 21351 21351
+ 21352 0
+ 21353 295
* 21354 21354
+ 21355 21353
+ 21356 10792
* 21357 21357
+ 21358 21356
+ 21356 9534
* 21360 21360
+ 21361 21356
= 21359 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
all 21373
imp 21374 89
spec 21347 133 2092
+ 0 287
* 21377 21377
+ 21378 0
+ 21379 5416
* 21380 21380
+ 21381 21379
+ 21382 10824
* 21383 21383
+ 21384 21382
+ 21382 9493
* 21386 21386
+ 21387 21382
= 21385 21388
imp 21389 89
all 21390
imp 21391 89
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
all 21396
imp 21397 89
spec 21373 118 2092
+ 0 288
* 21400 21400
+ 21401 0
+ 21402 414
* 21403 21403
+ 21404 21402
+ 21405 423
* 21406 21406
+ 21407 21405
+ 21405 9455
* 21409 21409
+ 21410 21405
= 21408 21411
imp 21412 89
all 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
spec 21396 17 2092
+ 0 289
* 21420 21420
+ 21421 0
+ 21422 9402
* 21423 21423
+ 21424 21422
+ 21425 10871
* 21426 21426
+ 21427 21425
+ 21425 9416
* 21429 21429
+ 21430 21425
= 21428 21431
imp 21432 89
all 21433
imp 21434 89
spec 21416 5 2092
= 326 326
spec 21433 1 2092
refl 326
law 21439
mp 21437 21438 21440
intro 21441
mp 21435 21436 21442
intro 21443
mp 21418 21419 21444
intro 21445
mp 21398 21399 21446
intro 21447
mp 21375 21376 21448
intro 21449
mp 21349 21350 21450
intro 21451
mp 21320 21321 21452
intro 21453
mp 21285 21286 21454
intro 21455
mp 21247 21248 21456
intro 21457
gen 21458
gen 21459
gen 21460
gen 21461
gen 21462
gen 21463
gen 21464
gen 21465
gen 21466
mp 363 21207 21467
intro 21468
mp 256 2092 2092
= 244 119
= 8057 13
imp 21472 256
= 6919 13
= 133 5
imp 21474 21475
all 21476
spec 46 17 2092
spec 21477 1 21478
spec 21473 118 21479
= 222 1
= 13 12770
subst 5177 118 5 2092 5183
subst 13610 5 118 21483 13612
refl 119
law 21485
subst 21482 118 5 21484 21486
subst 21481 8 119 21487 2092
mp 21471 21480 21488
mp 257 21470 21489
intro 21490
intro 21491
+ 245 5
= 246 21493
= 6919 42
= 133 17
imp 21495 21496
spec 14048 5 14049
spec 21497 245 21498
= 230 1
+ 18682 17
+ 229 17
= 21501 21502
= 1 18
= 1 222
refl 244
law 21506
subst 21505 244 8 2092 21507
refl 8
law 21509
subst 21504 8 244 21508 21510
refl 21493
law 21512
subst 21503 244 8 21511 21513
subst 21500 248 21493 21514 2092
mp 21494 21499 21515
mp 256 21492 21516
intro 21517
= 230 9410
= 222 25
imp 21519 21520
= 9408 248
= 9406 8
imp 21522 21523
all 21524
= 21024 248
= 15071 8
imp 21526 21527
all 21528
all 21529
spec 254 118 2092
spec 21530 17 21531
spec 21525 5 21532
spec 21521 1 21533
mp 249 21534 2092
mp 250 21518 21535
intro 21536
gen 21537
gen 21538
gen 21539
gen 21540
mp 265 21469 21541
intro 21542
+ 222 1
= 21544 18
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
= 248 246
s 234
+ 21551 1
= 21552 230
imp 21553 89
all 21554
imp 21555 89
s 246
+ 21557 1
= 21558 5
imp 21559 89
all 21560
imp 21561 89
= 234 1
imp 21563 89
imp 21562 21564
spec 195 248 2092
spec 21565 246 21566
s 18
+ 21568 1
= 21569 222
imp 21570 89
all 21571
imp 21572 89
s 244
+ 21574 1
= 21575 1046
imp 21576 89
all 21577
imp 21578 89
* 1046 1046
+ 21580 308
= 21558 21581
imp 21582 89
all 21583
imp 21584 89
imp 21579 21585
+ 308 118
s 21587
+ 21588 1
= 21589 18
imp 21590 89
all 21591
imp 21592 89
* 21587 21587
+ 21594 308
s 21595
+ 21596 1
= 21597 234
imp 21598 89
all 21599
imp 21600 89
imp 21593 21601
all 21602
all 21603
spec 242 5 2092
spec 21604 1 21605
spec 240 118 21606
spec 21586 17 21607
= 8 244
imp 21609 89
= 19 222
imp 21611 89
all 21612
imp 21613 89
+ 244 1
= 21615 5
imp 21616 89
all 21617
imp 21618 89
= 18 1
imp 21620 89
= 21575 5
imp 21622 89
all 21623
imp 21624 89
imp 21621 21625
imp 21619 21626
spec 216 8 2092
spec 21627 244 21628
+ 9406 1
= 21630 5
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
= 8 9406
imp 21636 89
all 21637
imp 21638 89
imp 21635 21639
spec 212 244 2092
spec 21640 8 21641
mp 21549 21642 2092
mp 21614 21629 21643
subst 21504 8 244 2092 21510
mp 250 2092 21645
intro 21646
mp 21610 21644 21647
mp 21573 21608 21648
mp 21556 21567 21649
= 1 230
refl 246
law 21652
subst 21651 246 248 2092 21653
mp 21550 21650 21654
mp 89 2092 21655
intro 21656
s 9408
+ 21658 1
= 21659 5
imp 21660 89
all 21661
imp 21662 89
imp 21500 89
imp 21663 21664
spec 195 246 2092
spec 21665 248 21666
s 9406
+ 21668 1
= 21669 141
imp 21670 89
all 21671
imp 21672 89
* 141 141
+ 21674 118
= 21659 21675
imp 21676 89
all 21677
imp 21678 89
imp 21673 21679
s 309
+ 21681 1
= 21682 18
imp 21683 89
all 21684
imp 21685 89
s 311
+ 21687 1
= 21688 234
imp 21689 89
all 21690
imp 21691 89
imp 21686 21692
all 21693
s 15079
+ 21695 1
= 21696 18
imp 21697 89
all 21698
imp 21699 89
* 15079 15079
+ 21701 306
s 21702
+ 21703 1
= 21704 234
imp 21705 89
all 21706
imp 21707 89
imp 21700 21708
all 21709
all 21710
spec 242 118 2092
spec 21711 17 21712
spec 21694 5 21713
spec 21680 1 21714
imp 250 89
imp 21481 89
= 21669 5
imp 21718 89
all 21719
imp 21720 89
imp 21717 21721
imp 21634 21722
spec 216 244 2092
spec 21723 8 21724
mp 21548 21725 2092
mp 21716 21726 2092
mp 228 21715 21727
mp 238 21667 21728
mp 249 21729 2092
mp 89 2092 21730
intro 21731
mp 21549 21657 21732
intro 21733
dne 21734
intro 21735
dne 21736
intro 21737
gen 21738
gen 21739
gen 21740
gen 21741
mp 255 21543 21742
intro 21743
+ 229 222
s 21745
+ 21746 1
= 21747 234
imp 21748 89
all 21749
imp 21750 89
= 232 21746
imp 21752 89
all 21753
imp 21754 89
+ 9407 9406
s 21756
= 21659 21757
imp 21758 89
all 21759
imp 21760 89
+ 21757 1
= 21762 5
imp 21763 89
all 21764
imp 21765 89
imp 21766 21663
imp 21761 21767
= 21688 17
imp 21769 89
all 21770
imp 21771 89
= 21688 5
imp 21773 89
all 21774
imp 21775 89
imp 114 21776
imp 21772 21777
all 21778
+ 245 244
s 21780
spec 131 21557 2092
spec 21779 21781 21782
spec 21768 248 21783
+ 230 1
= 21785 21745
imp 21786 89
all 21787
imp 21788 89
= 10451 5
imp 21790 89
all 21791
imp 21792 89
= 21659 6
imp 21794 89
all 21795
imp 21796 89
imp 21793 21797
spec 181 246 2092
spec 21798 21780 21799
= 134 222
imp 21801 89
all 21802
imp 21803 89
+ 229 1
= 21805 229
imp 21806 89
all 21807
imp 21808 89
+ 9407 1
= 21810 9407
imp 21811 89
all 21812
imp 21813 89
+ 9407 5
= 10451 21815
imp 21816 89
all 21817
imp 21818 89
imp 12691 21819
imp 21814 21820
+ 310 1
= 21822 310
imp 21823 89
all 21824
imp 21825 89
+ 310 17
+ 21827 1
+ 310 5
= 21828 21829
imp 21830 89
all 21831
imp 21832 89
imp 114 21833
imp 21826 21834
all 21835
+ 5421 1
= 21837 118
imp 21838 89
all 21839
imp 21840 89
+ 5421 17
+ 21842 1
= 21843 141
imp 21844 89
all 21845
imp 21846 89
imp 114 21847
imp 21841 21848
all 21849
all 21850
spec 150 245 2092
spec 21851 245 21852
spec 21836 118 21853
spec 21821 244 21854
spec 92 245 2092
mp 21809 21855 21856
= 8124 1046
imp 21858 89
all 21859
imp 21860 89
spec 103 118 2092
spec 21861 17 21862
mp 21804 21857 21863
mp 21789 21800 21864
mp 21755 21784 21865
* 223 223
+ 21867 1
= 21868 234
imp 21869 89
all 21870
imp 21871 89
= 21747 21867
imp 21873 89
all 21874
imp 21875 89
* 21668 21668
= 21762 21877
imp 21878 89
all 21879
imp 21880 89
+ 21877 1
= 21882 5
imp 21883 89
all 21884
imp 21885 89
imp 21886 21766
imp 21881 21887
+ 310 309
s 21889
+ 21890 1
= 21891 17
imp 21892 89
all 21893
imp 21894 89
= 21891 5
imp 21896 89
all 21897
imp 21898 89
imp 114 21899
imp 21895 21900
all 21901
* 21574 21574
spec 131 21781 2092
spec 21902 21903 21904
spec 21888 248 21905
+ 21781 244
= 21907 21903
spec 21874 244 2092
+ 21746 222
= 21910 1
+ 118 15912
+ 118 21912
+ 15910 21913
+ 15910 21914
+ 17274 21915
+ 17 21916
+ 17 21917
+ 51 21918
= 1 21867
= 21867 1
+ 17 118
+ 51 21922
* 21923 21923
+ 118 133
+ 51 21925
* 21926 21926
= 21927 1
+ 15910 21912
+ 15910 21929
+ 17274 21930
+ 17 21931
+ 21923 21932
+ 133 15937
+ 15935 21934
+ 15935 21935
+ 15912 21936
+ 118 21937
+ 21926 21938
= 21939 1
+ 21922 21932
+ 51 21941
+ 21925 21938
+ 51 21943
= 21944 364
= 21943 1
+ 118 21932
+ 17 21947
+ 133 21938
+ 118 21949
= 21950 119
= 21949 1
+ 118 21931
+ 17 21953
+ 133 21937
+ 118 21955
= 21956 119
= 21955 1
+ 118 21930
+ 17274 21959
+ 133 21936
+ 15912 21961
+ 15912 1
= 21962 21963
= 21961 1
+ 118 21929
+ 15910 21966
+ 133 21935
+ 15935 21968
= 21969 15989
+ 133 15989
+ 15935 134
= 21971 21972
spec 15684 15910 15685
spec 21973 21912 21974
refl 21967
law 21976
subst 21970 21966 21914 21975 21977
spec 21973 21929 21974
subst 21965 21967 21915 21978 21979
refl 21960
law 21981
subst 21964 21959 21915 21980 21982
+ 133 21963
+ 15912 134
= 21984 21985
spec 15684 17274 15685
spec 21986 21930 21987
subst 21958 21960 21916 21983 21988
refl 21954
law 21990
subst 21957 21953 21916 21989 21991
+ 133 119
+ 118 134
= 21993 21994
spec 15684 17 15685
spec 21995 21931 21996
subst 21952 21954 21917 21992 21997
refl 21948
law 21999
subst 21951 21947 21917 21998 22000
+ 21925 1
= 22002 21994
spec 16002 118 16003
spec 22003 21932 22004
subst 21946 21948 21918 22001 22005
refl 21942
law 22007
subst 21945 21941 21918 22006 22008
+ 21926 1
+ 51 22002
= 22010 22011
spec 17324 21922 17325
spec 22012 21932 22013
subst 21940 21942 21919 22009 22014
* 51 21923
* 21922 21923
+ 22016 22017
* 51 21926
* 21925 21926
+ 22019 22020
= 22021 1
+ 21923 22017
+ 21926 22020
= 22024 22010
= 22020 1
+ 17274 15910
+ 17 22027
+ 22028 21929
+ 15912 15935
+ 118 22030
+ 22031 21935
= 22032 1
+ 22027 21929
+ 17 22034
+ 22030 21935
+ 118 22036
= 22037 119
+ 22030 1
+ 15912 15989
= 22039 22040
+ 15937 5
+ 22042 1
+ 15937 8
= 22043 22044
all 22045
spec 23 17274 2092
spec 22046 15910 22047
spec 22041 21929 22048
refl 22035
law 22050
subst 22038 22034 21931 22049 22051
+ 22031 1
+ 118 22039
= 22053 22054
spec 16002 22027 16003
spec 22055 21929 22056
subst 22033 22035 21932 22052 22057
* 17 21923
* 118 21923
+ 22059 22060
* 118 21926
* 133 21926
+ 22062 22063
= 22064 1
+ 22028 22060
+ 22031 22063
= 22067 22053
= 22063 1
+ 15910 15912
+ 118 22070
spec 21973 15912 21974
* 118 21922
+ 16122 22073
* 133 51
* 133 21925
+ 22075 22076
= 22077 1
+ 118 22073
+ 133 22076
= 22080 134
= 22076 1
+ 923 15912
+ 15903 15937
+ 1 15937
= 22084 22085
refl 22083
law 22087
subst 22086 923 15910 16331 22088
* 133 119
+ 15903 15779
= 22090 22091
spec 18233 17 18234
spec 22092 118 22093
subst 22082 22083 22070 22089 22094
refl 22079
law 22096
subst 22081 22073 22070 22095 22097
+ 1 22076
= 22077 22099
spec 53 118 2092
refl 22074
law 22102
subst 22100 16122 118 22101 22103
subst 22078 22079 22071 22098 22104
* 133 364
+ 22075 15779
= 22106 22107
spec 18233 51 18234
spec 22108 21922 22109
subst 22069 22074 22071 22105 22110
subst 22069 22071 21929 22072 22111
refl 22066
law 22113
subst 22068 22060 21929 22112 22114
+ 1 22063
= 22064 22116
= 22062 1
* 17 21922
+ 15281 22119
* 118 21925
+ 16122 22121
= 22122 1
+ 17 22119
+ 118 22121
= 22125 119
* 118 119
+ 15912 814
= 22127 22128
spec 16136 17 16137
spec 22129 118 22130
refl 22124
law 22132
subst 22126 22119 22027 22131 22133
+ 1 22121
= 22122 22135
refl 22120
law 22137
subst 22136 15281 17 16125 22138
subst 22123 22124 22028 22134 22139
spec 16131 21922 16138
subst 22118 22120 22028 22140 22141
refl 22061
law 22143
subst 22117 22059 22028 22142 22144
subst 22065 22066 22029 22115 22145
* 21925 1
+ 814 15779
= 22147 22148
* 12770 1
+ 15779 59
= 22150 22151
all 22152
spec 80 17 2092
spec 22153 118 22154
spec 22149 21923 22155
subst 22026 22061 22029 22146 22156
subst 22026 22029 21932 22058 22157
refl 22023
law 22159
subst 22025 22017 21932 22158 22160
+ 1 22020
= 22021 22162
= 22019 1
* 51 21922
+ 17444 22165
* 51 21925
+ 17444 22167
= 22168 1
+ 51 22165
+ 51 22167
= 22171 364
= 22167 1
+ 8668 8967
+ 8967 11501
= 22175 1
+ 17 8967
+ 118 11501
= 22178 119
refl 22177
law 22180
subst 22179 8967 118 14785 22181
+ 1 11501
= 22175 22183
spec 56 17 2092
refl 22174
law 22186
subst 22184 8668 17 22185 22187
subst 22176 22177 21922 22182 22188
* 51 119
+ 8967 55
= 22190 22191
spec 16738 17 16739
spec 22192 118 22193
subst 22173 22174 21922 22189 22194
refl 22170
law 22196
subst 22172 22165 21922 22195 22197
+ 1 22167
= 22168 22199
refl 22166
law 22201
subst 22200 17444 51 17459 22202
subst 22169 22170 21923 22198 22203
spec 17466 21922 17467
subst 22164 22166 21923 22204 22205
refl 22018
law 22207
subst 22163 22016 21923 22206 22208
subst 22022 22023 21933 22161 22209
* 21926 1
+ 55 22147
= 22211 22212
spec 15442 21922 15443
spec 22213 21923 22214
subst 21928 22018 21933 22210 22215
subst 21928 21933 21919 22015 22216
* 21923 21574
* 21926 223
= 22219 22211
= 223 1
+ 21922 51
+ 21925 51
= 22223 1
+ 17 16077
+ 118 364
+ 51 119
= 22226 22227
spec 15980 51 15981
spec 22228 118 22229
+ 17 16285
+ 118 15451
= 22232 119
refl 22231
law 22234
subst 22233 16285 16077 16286 22235
spec 22003 51 22004
subst 22224 22231 22225 22236 22237
subst 22224 22225 21923 22230 22238
s 21922
= 1 22223
+ 21922 0
s 22242
+ 21925 0
s 22244
= 22245 199
add0 21922
law 22247
refl 22243
law 22249
subst 22246 22242 21922 22248 22250
addS 21922 0
law 22252
subst 22224 22243 22240 22251 22253
refl 22222
law 22255
subst 22241 22222 22240 22254 22256
= 223 199
spec 6920 17 6921
refl 21574
law 22260
subst 22258 244 21922 22259 22261
subst 22221 22240 22222 22257 22262
subst 22221 22222 21923 22239 22263
refl 22218
law 22265
subst 22220 21574 21923 22264 22266
* 1 223
= 21867 22268
refl 21903
law 22270
subst 22269 21574 21923 22264 22271
subst 21921 22218 21924 22267 22272
subst 21921 21924 21919 22217 22273
subst 21920 21903 21919 22274 22271
+ 51 21932
+ 22276 21922
+ 51 21938
+ 22278 21925
= 22279 1
+ 21932 21922
+ 51 22281
+ 21938 21925
+ 51 22283
= 22284 364
= 22283 1
+ 21931 21922
+ 17 22287
+ 21937 21925
+ 118 22289
= 22290 119
= 22289 1
+ 17 21915
+ 17274 22293
+ 15912 119
+ 118 21963
= 22295 22296
+ 15937 1
+ 5 22298
= 22044 22299
all 22300
spec 34 17274 2092
spec 22301 17 22302
spec 22297 21915 22303
+ 21930 21922
+ 17274 22305
+ 21936 21925
+ 15912 22307
= 22308 21963
= 22307 1
+ 17 21914
+ 15910 22311
+ 15935 119
= 22313 15998
spec 16536 17 16537
spec 22314 21914 22315
+ 21929 21922
+ 15910 22317
+ 21935 21925
+ 15935 22319
= 22320 15989
= 22319 1
+ 17 21913
+ 15910 22323
spec 22314 21913 22315
+ 21912 21922
+ 15910 22326
+ 21934 21925
+ 15935 22328
= 22329 15989
= 22328 1
+ 17 21912
+ 118 22332
spec 21995 21912 21996
+ 15912 21922
+ 118 22335
+ 15937 21925
+ 133 22337
= 22338 134
= 22337 1
+ 15912 118
+ 17 22341
+ 15937 133
+ 118 22343
= 22344 119
= 22298 22085
spec 15 15912 2092
spec 22346 118 22347
refl 22342
law 22349
subst 22345 22341 21912 22348 22350
+ 15937 119
+ 118 22298
= 22352 22353
+ 16014 8
+ 16014 1
+ 5 22356
= 22355 22357
all 22358
spec 34 15912 2092
spec 22359 17 22360
spec 22354 118 22361
subst 22340 22342 22332 22351 22362
refl 22336
law 22364
subst 22339 22335 22332 22363 22365
+ 21934 1
+ 133 22298
= 22367 22368
+ 1046 1
= 22370 15681
all 22371
spec 23 118 2092
spec 22372 15912 22373
spec 22369 21922 22374
subst 22331 22336 22333 22366 22375
subst 22331 22333 22323 22334 22376
refl 22327
law 22378
subst 22330 22326 22323 22377 22379
+ 21935 1
+ 15935 22367
= 22381 22382
+ 15107 5
+ 22384 1
= 22385 16532
all 22386
spec 23 15910 2092
spec 22387 21912 22388
spec 22383 21922 22389
subst 22322 22327 22324 22380 22390
subst 22322 22324 22311 22325 22391
refl 22318
law 22393
subst 22321 22317 22311 22392 22394
+ 21936 1
+ 15935 22381
= 22396 22397
spec 22387 21929 22388
spec 22398 21922 22399
subst 22310 22318 22312 22395 22400
subst 22310 22312 22293 22316 22401
refl 22306
law 22403
subst 22309 22305 22293 22402 22404
+ 21937 1
+ 15912 22396
= 22406 22407
spec 22046 21930 22047
spec 22408 21922 22409
subst 22292 22306 22294 22405 22410
subst 22292 22294 21917 22304 22411
refl 22288
law 22413
subst 22291 22287 21917 22412 22414
+ 21938 1
+ 118 22406
= 22416 22417
spec 16002 21931 16003
spec 22418 21922 22419
subst 22286 22288 21918 22415 22420
refl 22282
law 22422
subst 22285 22281 21918 22421 22423
+ 22278 1
+ 51 22416
= 22425 22426
spec 17324 21932 17325
spec 22427 21922 22428
subst 22280 22282 21919 22424 22429
+ 22276 244
+ 22278 222
= 22432 22425
refl 22431
law 22434
subst 22433 244 21922 22259 22435
+ 1 222
= 21910 22437
= 21746 1
+ 21932 51
+ 21938 51
= 22441 1
+ 51 21931
+ 17 22443
spec 22228 21931 22229
+ 21931 51
+ 17 22446
+ 21937 51
+ 118 22448
= 22449 119
= 22448 1
+ 51 21930
+ 17274 22452
+ 15912 364
+ 51 21963
= 22454 22455
spec 22301 51 22302
spec 22456 21930 22457
+ 21930 51
+ 17274 22459
+ 21936 51
+ 15912 22461
= 22462 21963
= 22461 1
+ 51 21929
+ 15910 22465
+ 15935 364
+ 51 15989
= 22467 22468
spec 16536 51 16537
spec 22469 21929 22470
+ 21929 51
+ 15910 22472
+ 21935 51
+ 15935 22474
= 22475 15989
= 22474 1
+ 51 21912
+ 15910 22478
spec 22469 21912 22470
+ 21912 51
+ 15910 22481
+ 21934 51
+ 15935 22483
= 22484 15989
= 22483 1
+ 51 15912
+ 118 22487
+ 133 364
+ 51 134
= 22489 22490
spec 15684 51 15685
spec 22491 15912 22492
+ 15912 51
+ 118 22494
+ 15937 51
+ 133 22496
= 22497 134
spec 22346 51 22347
refl 22495
law 22500
subst 22498 22494 22487 22499 22501
spec 22369 51 22374
subst 22486 22495 22488 22502 22503
subst 22486 22488 22478 22493 22504
refl 22482
law 22506
subst 22485 22481 22478 22505 22507
spec 22383 51 22389
subst 22477 22482 22479 22508 22509
subst 22477 22479 22465 22480 22510
refl 22473
law 22512
subst 22476 22472 22465 22511 22513
spec 22398 51 22399
subst 22464 22473 22466 22514 22515
subst 22464 22466 22452 22471 22516
refl 22460
law 22518
subst 22463 22459 22452 22517 22519
spec 22408 51 22409
subst 22451 22460 22453 22520 22521
subst 22451 22453 22443 22458 22522
refl 22447
law 22524
subst 22450 22446 22443 22523 22525
spec 22418 51 22419
subst 22442 22447 22444 22526 22527
subst 22442 22444 22276 22445 22528
s 21932
= 1 22441
+ 21932 0
s 22532
+ 21938 0
s 22534
= 22535 199
add0 21932
law 22537
refl 22533
law 22539
subst 22536 22532 21932 22538 22540
addS 21932 0
law 22542
subst 22442 22533 22530 22541 22543
refl 22440
law 22545
subst 22531 22440 22530 22544 22546
= 21746 199
= 21745 1
+ 15910 22070
+ 17274 22550
+ 22551 21922
+ 15935 15937
+ 15935 22553
+ 15912 22554
+ 22555 21925
= 22556 1
+ 17 21930
+ 17274 22558
spec 22297 21930 22303
+ 22550 21922
+ 17274 22561
+ 22554 21925
+ 15912 22563
= 22564 21963
= 22563 1
+ 17 21929
+ 15910 22567
spec 22314 21929 22315
+ 22070 21922
+ 15910 22570
+ 22553 21925
+ 15935 22572
= 22573 15989
= 22572 1
+ 15910 22332
spec 22314 21912 22315
+ 15910 22335
+ 15935 22337
= 22579 15989
refl 22578
law 22581
subst 22580 22335 22332 22363 22582
+ 22553 1
+ 15935 22298
= 22584 22585
spec 22387 15912 22388
spec 22586 21922 22587
subst 22575 22578 22576 22583 22588
subst 22575 22576 22567 22577 22589
refl 22571
law 22591
subst 22574 22570 22567 22590 22592
+ 22554 1
+ 15935 22584
= 22594 22595
spec 22387 22070 22388
spec 22596 21922 22597
subst 22566 22571 22568 22593 22598
subst 22566 22568 22558 22569 22599
refl 22562
law 22601
subst 22565 22561 22558 22600 22602
+ 22555 1
+ 15912 22594
= 22604 22605
spec 22046 22550 22047
spec 22606 21922 22607
subst 22557 22562 22559 22603 22608
subst 22557 22559 21932 22560 22609
+ 22551 244
+ 22555 222
= 22612 22604
refl 22611
law 22614
subst 22613 244 21922 22259 22615
= 21745 22437
= 229 1
* 21922 21922
* 21925 21925
= 22620 1
+ 22027 22070
spec 22041 22070 22048
+ 22119 22073
+ 22121 22076
= 22625 1
+ 22027 22073
+ 22030 22076
= 22628 22039
refl 22627
law 22630
subst 22629 22073 22070 22095 22631
= 22625 22099
refl 22624
law 22634
subst 22633 22119 22027 22131 22635
subst 22626 22627 22622 22632 22636
spec 22149 21922 22155
subst 22621 22624 22622 22637 22638
subst 22621 22622 22551 22623 22639
* 21922 244
* 21925 222
= 22642 22147
refl 22641
law 22644
subst 22643 244 21922 22259 22645
* 1 222
= 229 22647
refl 245
law 22649
subst 22648 244 21922 22259 22650
subst 22618 22641 22619 22646 22651
subst 22618 22619 22551 22640 22652
refl 21780
law 22654
subst 22617 245 22551 22653 22655
subst 22549 22611 22552 22616 22656
subst 22549 22552 21932 22610 22657
refl 21781
law 22659
subst 22548 21780 21932 22658 22660
subst 22439 22530 22440 22547 22661
subst 22439 22440 22276 22529 22662
refl 21907
law 22664
subst 22438 21781 22276 22663 22665
subst 21911 22431 22277 22436 22666
subst 21911 22277 21919 22430 22667
subst 21911 21919 21903 22275 22668
mp 21908 21909 22669
intro 22670
mp 21876 21906 22671
+ 233 1
= 22673 234
imp 22674 89
all 22675
imp 22676 89
= 21868 233
imp 22678 89
all 22679
imp 22680 89
= 21882 245
imp 22682 89
all 22683
imp 22684 89
+ 245 1
= 22686 5
imp 22687 89
all 22688
imp 22689 89
imp 22690 21886
imp 22685 22691
* 21681 21681
+ 22693 1
= 22694 17
imp 22695 89
all 22696
imp 22697 89
= 22694 5
imp 22699 89
all 22700
imp 22701 89
imp 114 22702
imp 22698 22703
all 22704
spec 131 21903 2092
spec 22705 247 22706
spec 22692 248 22707
= 21669 244
imp 22709 89
all 22710
imp 22711 89
* 244 5
= 21882 22713
imp 22714 89
all 22715
imp 22716 89
imp 21721 22717
imp 22712 22718
= 21682 222
imp 22720 89
all 22721
imp 22722 89
* 21681 17
+ 22724 1
* 222 5
= 22725 22726
imp 22727 89
all 22728
imp 22729 89
imp 114 22730
imp 22723 22731
all 22732
s 5420
+ 22734 1
= 22735 118
imp 22736 89
all 22737
imp 22738 89
* 22734 17
+ 22740 1
= 22741 154
imp 22742 89
all 22743
imp 22744 89
imp 114 22745
imp 22739 22746
all 22747
all 22748
spec 163 21574 2092
spec 22749 8 22750
spec 22733 21574 22751
spec 22719 8 22752
mp 228 22753 2092
mp 228 22754 2092
mp 22681 22708 22755
= 22686 21493
imp 22757 89
all 22758
imp 22759 89
spec 103 247 2092
spec 22760 5 22761
mp 22677 22756 22762
mp 21872 22672 22763
mp 21751 21866 22764
intro 22765
gen 22766
gen 22767
gen 22768
gen 22769
mp 243 21744 22770
intro 22771
spec 13234 1 13235
spec 16915 5 22773
spec 13579 1 13580
mp 114 22775 2092
mp 193 22776 2092
mp 192 22774 22777
mp 210 22778 2092
mp 13220 13221 22779
intro 22780
dne 22781
intro 22782
intro 22783
gen 22784
gen 22785
mp 221 22772 22786
intro 22787
mp 198 19447 2092
= 737 118
imp 22790 89
all 22791
imp 22792 89
spec 22791 1 2092
+ 736 5
= 22795 1
= 1 139
refl 141
law 22798
subst 22797 141 17 2092 22799
subst 5189 17 141 22800 5195
= 22795 134
+ 51 8057
+ 118 199
+ 133 6
= 1 22805
= 22805 1
+ 133 15438
= 22808 1
+ 51 12770
= 22810 364
spec 6920 1 6921
refl 22227
law 22813
subst 22811 119 8057 22812 22814
spec 22491 1 22492
subst 22809 22227 22803 22815 22816
= 22805 134
refl 22804
law 22819
subst 22818 199 364 17935 22820
subst 22807 22226 22803 22817 22821
subst 22806 22804 22803 22822 22820
+ 16077 1
+ 15419 5
= 22825 1
+ 15419 1
= 22827 22490
spec 17324 118 17325
spec 22828 1 22829
subst 22826 22227 22803 22815 22830
= 22795 13
refl 591
law 22833
subst 22832 590 16077 16303 22834
subst 22796 22824 22803 22831 22835
subst 22796 22803 22804 22823 22836
subst 22802 199 5 18686 22837
subst 22796 141 17 22801 22838
mp 16910 22794 22839
intro 22840
mp 22793 2092 22841
intro 22842
gen 22843
mp 202 22789 22844
intro 22845
dne 22846
mp 16913 2092 22847
intro 22848
= 118 119
= 1 16289
refl 17891
law 22852
subst 22851 17891 17 18303 22853
subst 22850 0 1 19452 22854
subst 12094 25 5 2092 22855
mp 37 2092 22856
intro 22857
dne 22858
mp 16913 2092 22859
intro 22860
mp 198 22849 22861
intro 22862
dne 22863
mp 16913 2092 22864
intro 22865
gen 22866
mp 113 2092 22867
intro 22868
dne 22869
intro 22870
intro 22871
gen 22872
gen 22873
mp 217 22788 22874
intro 22875
imp 192 89
= 8 174
imp 22878 89
all 22879
imp 22880 89
imp 22877 22881
all 22882
imp 212 22883
all 22884
imp 97 89
imp 22886 19790
all 22887
ind 212
mp 97 2092 16921
intro 22890
dne 22891
intro 22892
gen 22893
mp 22888 22889 22894
= 25 590
imp 22896 89
all 22897
imp 22898 89
spec 181 1 2092
spec 180 17 22900
imp 19851 938
spec 22902 1 2092
imp 1190 12103
spec 181 17 2092
spec 22904 1 22905
mp 127 22906 2092
subst 8834 199 5 18686 22907
mp 16913 2092 22908
intro 22909
mp 848 22903 22910
mp 840 22901 22911
subst 19847 199 5 18686 22912
mp 22899 2092 22913
intro 22914
gen 22915
mp 202 22789 22916
intro 22917
dne 22918
mp 22881 2092 22919
intro 22920
spec 97 6 2092
subst 19773 0 1 19452 22922
mp 22881 2092 22923
intro 22924
mp 198 22921 22925
intro 22926
dne 22927
intro 22928
gen 22929
intro 22930
gen 22931
mp 22885 22895 22932
mp 213 22876 22933
intro 22934
= 199 0
imp 22936 89
= 6 199
imp 22938 89
all 22939
imp 22940 89
imp 22937 22941
imp 204 22942
all 22943
= 0 0
imp 22945 89
= 0 199
imp 22947 89
all 22948
imp 22949 89
imp 22946 22950
ind 204
mp 22945 2092 11538
intro 22953
dne 22954
intro 22955
mp 22951 22952 22956
= 199 199
spec 22939 1 2092
refl 199
law 22960
mp 22958 22959 22961
intro 22962
intro 22963
intro 22964
gen 22965
mp 22944 22957 22966
mp 205 22935 22967
intro 22968
mp 192 22774 2092
spec 116 1 2092
spec 115 5 22971
subst 13610 5 1 2092 13612
mp 14060 22972 22973
mp 210 22970 22974
mp 13220 13221 22975
intro 22976
intro 22977
gen 22978
gen 22979
mp 196 22969 22980
intro 22981
nz 1
law 22983
+ 5 199
= 22985 17889
+ 1 6
= 22987 17921
= 6 0
imp 22988 22989
+ 1 174
= 22991 13
= 174 5
imp 22992 22993
all 22994
spec 46 199 2092
spec 22995 0 22996
spec 22990 5 22997
+ 17 6
= 22999 1
= 1 17891
refl 17889
law 23002
subst 23001 17889 5 17895 23003
subst 17867 5 17889 23004 2092
+ 17 15438
= 23006 1
+ 17 364
= 23008 17877
spec 15527 51 15528
spec 23009 1 23010
subst 23007 16769 17864 17875 23011
= 22999 25
refl 22985
law 23014
subst 23013 199 364 17935 23015
subst 23000 16768 17864 23012 23016
subst 23000 17864 7 17910 23017
subst 23000 7 17889 23005 23018
mp 22986 22998 23019
mp 22936 22984 23020
mp 89 2092 23021
intro 23022
gen 23023
mp 185 2092 23024
intro 23025
dne 23026
intro 23027
gen 23028
mp 188 22982 23029
intro 23030
spec 20130 1 2092
+ 590 5
= 23033 199
= 1 141
refl 25
law 23036
subst 23035 25 5 2092 23037
subst 13610 5 25 23038 13612
= 23033 1
+ 51 42
s 25
s 141
= 1 23043
= 23043 1
+ 42 51
+ 5 118
+ 23047 51
= 23048 1
+ 1 17868
spec 16770 17 16772
+ 1 17886
+ 5 16285
= 23053 8
refl 23052
law 23055
subst 23054 17886 17868 18298 23056
+ 23047 1
= 23058 15525
spec 22 17 7563
spec 23059 51 23060
subst 23049 23052 23050 23057 23061
subst 23049 23050 23041 23051 23062
s 42
= 1 23048
+ 42 0
s 23066
+ 23047 0
s 23068
= 23069 199
add0 42
law 23071
refl 23067
law 23073
subst 23070 23066 42 23072 23074
addS 42 0
law 23076
subst 23049 23067 23064 23075 23077
refl 23046
law 23079
subst 23065 23046 23064 23078 23080
= 23043 199
spec 8058 1 8059
refl 23042
law 23084
subst 23082 25 42 23083 23085
subst 23045 23064 23046 23081 23086
subst 23045 23046 23041 23063 23087
subst 23044 23042 23041 23088 23085
+ 16077 5
= 23090 1
+ 51 141
= 23092 364
refl 17877
law 23094
subst 23093 25 42 23083 23095
= 22824 22227
spec 17324 17 17325
spec 23097 1 23098
subst 23091 17877 23041 23096 23099
= 23033 13
refl 175
law 23102
subst 23101 174 17868 18313 23103
subst 23040 17876 23041 23100 23104
subst 23040 23041 23042 23089 23105
subst 23034 25 5 23039 23106
mp 176 23032 23107
intro 23108
mp 20132 2092 23109
intro 23110
gen 23111
mp 113 2092 23112
intro 23113
dne 23114
intro 23115
gen 23116
gen 23117
mp 182 23031 23118
intro 23119
spec 136 1 2092
+ 119 5
= 23122 18
= 16000 119
= 12770 118
imp 23124 23125
= 12635 8
= 12634 5
imp 23127 23128
all 23129
spec 40 119 2092
spec 23130 17 23131
spec 23126 5 23132
+ 12770 17
= 23134 1
+ 1 23047
+ 139 5
= 1 23137
= 23137 1
+ 17 133
+ 23140 5
= 23141 1
+ 5 8057
spec 32 118 15543
+ 17 12770
= 23145 25
refl 15525
law 23147
subst 23146 119 8057 22812 23148
+ 23140 1
+ 17 134
= 23150 23151
spec 15185 118 15186
spec 23152 1 23153
subst 23142 15525 23143 23149 23154
subst 23142 23143 23136 23144 23155
= 23137 13
spec 6920 5 6921
refl 165
law 23159
subst 23157 141 23047 23158 23160
subst 23139 23058 23136 23156 23161
subst 23138 165 23136 23162 23160
+ 8057 5
+ 5 133
+ 23165 17
= 23166 1
+ 1 141
+ 5 139
= 23169 8
refl 23168
law 23171
subst 23170 141 23047 23158 23172
+ 23165 1
= 23174 15693
spec 22 118 7563
spec 23175 5 23176
subst 23167 23168 23136 23173 23177
= 23134 42
refl 23122
law 23180
subst 23179 119 8057 22812 23181
subst 23135 23164 23136 23178 23182
subst 23135 23136 165 23163 23183
subst 23135 165 18 2092 23184
mp 23123 23133 23185
mp 120 23121 23186
intro 23187
mp 138 2092 23188
intro 23189
gen 23190
mp 168 2092 23191
intro 23192
dne 23193
intro 23194
gen 23195
gen 23196
gen 23197
mp 173 23120 23198
intro 23199
* 308 118
+ 23201 1
= 23202 152
imp 23203 89
all 23204
imp 23205 89
* 307 133
+ 23207 1
= 23208 23201
imp 23209 89
all 23210
imp 23211 89
+ 15908 15779
+ 23201 23213
= 23214 152
spec 23210 23213 2092
+ 15933 64
+ 23207 23217
= 23218 16426
= 1 15071
refl 1046
law 23221
subst 23220 1046 133 2092 23222
subst 5164 133 1046 23223 5170
* 15071 5
+ 15933 23225
+ 23207 23226
* 15071 1
= 23227 23228
= 1 12770
subst 23230 119 17 2092 21486
subst 5189 17 119 23231 5195
= 23227 1
+ 15908 16048
+ 15109 23234
+ 64 23235
* 1046 119
* 15071 12770
= 1 23238
= 23238 1
+ 5 308
* 23241 8057
+ 17 307
* 23243 23165
= 23244 1
+ 64 15908
+ 15109 16048
+ 23246 23247
+ 15932 15933
* 133 307
+ 15128 23250
+ 23249 23251
= 23252 1
+ 15908 23247
+ 64 23254
+ 15933 23251
+ 15932 23256
= 23257 15951
+ 15933 15155
+ 15128 17309
= 23259 23260
spec 18357 15109 18358
spec 23261 16048 23262
refl 23255
law 23264
subst 23258 23254 23235 23263 23265
+ 23249 1
+ 15932 17309
= 23267 23268
spec 16068 15908 16069
spec 23269 23247 23270
subst 23253 23255 23236 23266 23271
* 5 8057
* 308 8057
+ 23273 23274
* 17 23165
* 307 23165
+ 23276 23277
= 23278 1
+ 23246 23274
+ 23249 23277
= 23281 23267
= 23277 1
+ 15435 23201
+ 15752 23207
= 23285 1
+ 15109 23201
+ 15128 23207
= 23288 15155
spec 15759 118 15760
refl 23287
law 23291
subst 23289 23201 16048 23290 23292
+ 1 23207
= 23285 23294
refl 23284
law 23296
subst 23295 15435 15109 15761 23297
subst 23286 23287 23247 23293 23298
* 307 8
+ 15752 15758
= 23300 23301
* 306 8
* 306 5
+ 23304 18501
= 23303 23305
all 23306
spec 74 308 2092
spec 23307 1 23308
spec 23302 118 23309
subst 23283 23284 23247 23299 23310
refl 23280
law 23312
subst 23282 23274 23247 23311 23313
+ 1 23277
= 23278 23315
= 23276 1
+ 59 15908
+ 69 15933
= 23319 18177
refl 23318
law 23321
subst 23320 59 64 17369 23322
spec 7107 1 7108
spec 72 118 23324
subst 23317 23318 23246 23323 23325
refl 23275
law 23327
subst 23316 23273 23246 23326 23328
subst 23279 23280 23248 23314 23329
* 23243 1
+ 70 15758
= 23331 23332
* 141 1
+ 814 59
= 23334 23335
all 23336
spec 80 5 2092
spec 23337 308 23338
spec 23333 8057 23339
subst 23245 23275 23248 23330 23340
subst 23245 23248 23236 23272 23341
* 23241 119
* 23243 12770
= 23344 23331
refl 23343
law 23346
subst 23345 119 8057 22812 23347
* 1 12770
= 23238 23349
spec 7012 5 7013
refl 23237
law 23352
subst 23350 1046 23241 23351 23353
subst 23240 23343 23242 23348 23354
subst 23240 23242 23236 23342 23355
subst 23239 23237 23236 23356 23353
+ 15109 15908
+ 64 23358
+ 16048 23359
+ 15128 15933
+ 15932 23361
+ 23250 23362
= 23363 1
+ 16048 23358
+ 64 23365
+ 23250 23361
+ 15932 23367
= 23368 15951
= 23367 1
+ 16048 15908
+ 15109 23371
+ 23250 15933
+ 15128 23373
= 23374 15155
+ 23250 1
+ 1 23250
= 23376 23377
spec 15 16048 2092
spec 23378 15908 23379
refl 23372
law 23381
subst 23375 23371 23234 23380 23382
+ 23250 15155
+ 15128 23376
= 23384 23385
* 308 306
+ 23387 8
+ 23387 1
+ 5 23389
= 23388 23390
all 23391
spec 34 16048 2092
spec 23392 15109 23393
spec 23386 15908 23394
subst 23370 23372 23235 23383 23395
refl 23366
law 23397
subst 23369 23365 23235 23396 23398
+ 23250 15951
+ 15932 23376
= 23400 23401
spec 23392 64 23393
spec 23402 23358 23403
subst 23364 23366 23236 23399 23404
* 1046 1
+ 15908 23406
+ 16048 23407
+ 23250 23226
= 23409 23376
= 23226 1
+ 64 15109
+ 15908 23412
+ 15932 15128
+ 15933 23414
= 23415 1
+ 15908 15109
+ 64 23417
+ 15933 15128
+ 15932 23419
= 23420 15951
spec 18178 15109 18179
refl 23418
law 23423
subst 23421 23417 23358 23422 23424
+ 15933 15951
= 23426 23268
spec 18357 64 18358
spec 23427 15109 23428
subst 23416 23418 23359 23425 23429
= 23226 17309
= 23225 1
* 23241 1
* 23243 5
= 23434 1
+ 59 15435
+ 69 15752
= 23437 1
+ 64 15435
+ 15932 15752
= 23440 15951
refl 23439
law 23442
subst 23441 15435 15109 15761 23443
= 23437 15765
refl 23436
law 23446
subst 23445 59 64 17369 23447
subst 23438 23439 23412 23444 23448
spec 23333 1 23339
subst 23435 23436 23412 23449 23450
= 23225 64
refl 23406
law 23453
subst 23452 1046 23241 23351 23454
subst 23432 23433 23412 23451 23455
refl 23407
law 23457
subst 23431 23406 23412 23456 23458
subst 23411 23413 23359 23430 23459
refl 23408
law 23461
subst 23410 23407 23359 23460 23462
+ 1 23226
= 23227 23464
+ 23201 23407
refl 23466
law 23467
subst 23465 23201 16048 23290 23468
subst 23233 23408 23360 23463 23469
subst 23233 23360 23236 23405 23470
subst 23233 23236 23237 23357 23471
subst 23229 119 17 23232 23472
subst 23219 1046 133 23224 23473
mp 23215 23216 23474
intro 23475
mp 23212 2092 23476
intro 23477
gen 23478
mp 122 2092 23479
intro 23480
dne 23481
mp 23206 2092 23482
intro 23483
gen 23484
mp 137 2092 23485
intro 23486
dne 23487
intro 23488
intro 23489
gen 23490
gen 23491
gen 23492
gen 23493
mp 164 23200 23494
intro 23495
+ 21587 1
= 23497 139
imp 23498 89
all 23499
imp 23500 89
+ 307 133
+ 23502 1
= 23503 21587
imp 23504 89
all 23505
imp 23506 89
+ 21587 8
= 23508 139
spec 23505 8 2092
+ 23502 18
= 23511 8057
+ 15071 1
= 23511 23513
= 23511 1
+ 118 308
+ 5 23516
+ 1 23517
+ 1046 119
+ 15071 12770
= 1 23520
= 23520 1
+ 23241 8057
+ 23243 23165
= 23524 1
+ 1 23516
+ 5 23526
spec 32 23516 15543
+ 308 8057
+ 5 23529
+ 307 23165
+ 17 23531
= 23532 25
= 23531 1
+ 1 21587
+ 5 23502
= 23536 8
spec 7012 118 7013
refl 23535
law 23539
subst 23537 21587 23516 23538 23540
+ 307 8
+ 5 7010
= 23542 23543
+ 306 8
+ 5 7262
= 23545 23546
all 23547
spec 34 308 2092
spec 23548 1 23549
spec 23544 118 23550
subst 23534 23535 23526 23541 23551
refl 23530
law 23553
subst 23533 23529 23526 23552 23554
+ 23243 1
+ 17 7010
= 23556 23557
spec 15185 308 15186
spec 23558 8057 23559
subst 23525 23530 23527 23555 23560
subst 23525 23527 23518 23528 23561
+ 23241 119
+ 23243 12770
= 23564 23556
refl 23563
law 23566
subst 23565 119 8057 22812 23567
+ 1 12770
= 23520 23569
refl 23519
law 23571
subst 23570 1046 23241 23351 23572
subst 23522 23563 23523 23568 23573
subst 23522 23523 23518 23562 23574
subst 23521 23519 23518 23575 23572
+ 23516 13
+ 133 307
+ 23578 15236
= 23579 1
+ 1 23241
+ 118 23581
+ 5 23243
+ 133 23583
= 23584 1
+ 118 23241
+ 1 23586
+ 133 23243
+ 5 23588
= 23589 8
+ 133 25
= 23591 23151
spec 15684 5 15685
spec 23592 308 23593
refl 23587
law 23595
subst 23590 23586 23517 23594 23596
spec 15694 23241 15695
subst 23585 23587 23518 23597 23598
+ 308 13
+ 118 23600
+ 307 15236
+ 133 23602
= 23603 134
= 23602 1
+ 1 1046
+ 5 15071
= 23607 8
refl 23606
law 23609
subst 23608 1046 23241 23351 23610
spec 23544 5 23550
subst 23605 23606 23581 23611 23612
refl 23601
law 23614
subst 23604 23600 23581 23613 23615
+ 23578 1
+ 133 7010
= 23617 23618
spec 22372 308 22373
spec 23619 13 23620
subst 23580 23601 23582 23616 23621
subst 23580 23582 23518 23599 23622
+ 23516 8
+ 23578 18
= 23625 23617
refl 23624
law 23627
subst 23626 8 13 15485 23628
+ 1 18
= 23511 23630
refl 23508
law 23632
subst 23631 21587 23516 23538 23633
subst 23515 23624 23577 23629 23634
subst 23515 23577 23518 23623 23635
subst 23515 23518 23519 23576 23636
subst 23514 119 17 23232 23637
subst 23512 1046 133 23224 23638
mp 23509 23510 23639
intro 23640
mp 23507 2092 23641
intro 23642
gen 23643
mp 122 2092 23644
intro 23645
dne 23646
mp 23501 2092 23647
intro 23648
gen 23649
mp 137 2092 23650
intro 23651
dne 23652
intro 23653
intro 23654
gen 23655
gen 23656
gen 23657
gen 23658
mp 151 23496 23659
intro 23660
= 15692 17
spec 20044 8 2092
+ 308 18
= 23664 1
= 23664 13
= 1 12634
subst 23667 12770 118 2092 12777
subst 5177 118 12770 23668 5183
+ 1 23165
+ 12634 5
= 1 23671
= 23671 1
+ 12968 5
= 23674 1
+ 5 6919
spec 32 133 15543
+ 17 1046
= 23678 25
spec 8126 1 8127
refl 15693
law 23681
subst 23679 134 6919 23680 23682
+ 12968 1
+ 17 8124
= 23684 23685
spec 15185 133 15186
spec 23686 1 23687
subst 23675 15693 23676 23683 23688
subst 23675 23676 23670 23677 23689
= 23671 13
spec 8126 5 8127
refl 16000
law 23693
subst 23691 12770 23165 23692 23694
subst 23673 23174 23670 23690 23695
subst 23672 16000 23670 23696 23694
+ 133 13
+ 308 15236
= 23699 1
+ 5 12634
= 23701 8
refl 23569
law 23703
subst 23702 12770 23165 23692 23704
all 23544
spec 34 133 2092
spec 23706 1 23707
spec 15683 5 23708
subst 23700 23569 23670 23705 23709
= 23664 8124
refl 15692
law 23712
subst 23711 8 13 15485 23713
subst 23665 23698 23670 23710 23714
subst 23665 23670 16000 23697 23715
subst 23666 12770 118 23669 23716
subst 23665 119 17 23232 23717
mp 23662 23663 23718
intro 23719
mp 20046 2092 23720
intro 23721
gen 23722
mp 122 2092 23723
intro 23724
dne 23725
mp 14741 2092 23726
intro 23727
gen 23728
mp 122 2092 23729
intro 23730
dne 23731
intro 23732
intro 23733
gen 23734
gen 23735
gen 23736
mp 132 23661 23737
intro 23738
= 17889 1
spec 112 0 2092
= 17891 1
subst 23742 5 1 2092 17895
mp 23740 23741 23743
intro 23744
intro 23745
gen 23746
gen 23747
mp 117 23739 23748
intro 23749
= 17916 199
spec 106 51 2092
= 1 6
subst 23753 199 364 17935 22961
subst 17920 364 199 23754 17918
mp 23751 23752 23755
intro 23756
gen 23757
mp 109 23750 23758
intro 23759
= 8 8
spec 100 1 2092
mp 23761 23762 21510
intro 23763
gen 23764
gen 23765
mp 104 23760 23766
intro 23767
spec 95 1 2092
mp 3 23769 20373
intro 23770
gen 23771
mp 98 23768 23772
intro 23773
= 17921 1
spec 90 0 2092
mp 23775 23776 17925
intro 23777
gen 23778
mp 93 23774 23779
intro 23780
* 69 199
* 5 199
* 17 23783
= 23782 23784
imp 84 23785
all 23786
* 59 0
* 1 0
* 5 23789
= 23788 23790
ind 84
* 69 0
= 23793 1
* 5 0
* 17 0
= 23796 70
= 1 23795
mul0 1
law 23799
refl 23789
law 23801
subst 23798 23789 0 23800 23802
refl 23795
law 23804
subst 23797 0 23789 23803 23805
= 1 23796
mul0 5
law 23808
subst 23807 23795 0 23809 23805
subst 11526 23795 23790 23806 23810
mul0 59
law 23812
subst 23794 0 23790 23811 23813
mp 23791 23792 23814
* 923 6
= 23816 1
+ 82 69
* 923 5
+ 23819 923
= 23820 1
+ 83 69
+ 18608 923
= 23823 1
+ 59 5
* 17 23825
+ 69 17
* 118 23827
= 23828 814
* 17 6
= 1 23830
mulS 5 1
law 23832
refl 23783
law 23834
subst 23831 23783 23825 23833 23835
refl 23826
law 23837
subst 23829 23825 23783 23836 23838
= 1 23828
+ 69 1
* 118 23841
+ 18608 814
= 23842 23843
spec 16136 59 16137
spec 23844 5 23845
subst 23840 23826 23822 23846 23838
subst 23824 23826 23784 23839 23847
= 23820 17669
refl 23818
law 23850
subst 23849 82 83 2092 23851
subst 23821 23822 23784 23848 23852
mulS 69 1
law 23854
subst 23817 23818 23784 23853 23855
intro 23856
gen 23857
mp 23787 23815 23858
gen 23859
gen 23860
mp 87 23781 23861
intro 23862
= 22713 1
* 1 18
* 5 244
= 23866 1
+ 17277 64
+ 15908 15932
= 23869 1
+ 70 64
+ 154 15932
+ 154 1
= 23872 23873
spec 66 1 2092
spec 65 5 23875
refl 23871
law 23877
subst 23874 64 59 23876 23878
+ 1 15932
= 23869 23880
spec 65 17 23875
refl 23868
law 23883
subst 23881 17277 70 23882 23884
subst 23870 23871 77 23879 23885
* 5 119
+ 15908 59
= 23887 23888
spec 73 17 15327
spec 23889 5 23890
subst 23867 23868 77 23886 23891
* 244 1
* 1 244
= 23893 23894
spec 66 18 2092
spec 23895 1 23896
subst 23864 23865 77 23892 23897
gen 23898
gen 23899
gen 23900
mp 81 23863 23901
intro 23902
* 17 22985
* 17 199
+ 69 23905
= 23904 23906
imp 72 23907
all 23908
* 5 17921
+ 59 23795
= 23910 23911
ind 72
* 17 17889
= 23914 1
= 69 1
+ 59 0
+ 69 0
= 23918 23841
refl 23917
law 23920
subst 23919 0 23795 23810 23921
= 1 23918
add0 59
law 23924
subst 23923 23917 59 23925 23921
subst 23916 23917 23911 23922 23926
= 23914 70
refl 23910
law 23929
subst 23928 17921 1 17925 23930
subst 23915 59 23911 23927 23931
mp 23912 23913 23932
* 118 22999
= 23934 1
* 17 9
* 118 21568
= 23937 1
+ 68 17
* 118 18
+ 23940 118
= 23941 1
+ 71 17
+ 923 154
+ 23944 118
= 23945 1
+ 70 17
+ 69 23947
+ 154 118
+ 923 23949
+ 923 1
= 23950 23951
* 118 6
= 1 23953
mulS 17 1
law 23955
refl 23905
law 23957
subst 23954 23905 23947 23956 23958
refl 23948
law 23960
subst 23952 23947 23905 23959 23961
+ 23944 1
+ 923 23873
= 23963 23964
+ 15903 5
+ 23966 1
+ 15903 8
= 23967 23968
all 23969
spec 23 69 2092
spec 23970 70 23971
spec 23965 17 23972
subst 23946 23948 23906 23962 23973
= 23941 8057
refl 23939
law 23976
subst 23975 68 71 2092 23977
subst 23942 23943 23906 23974 23978
mulS 17 8
law 23980
subst 23938 23939 23906 23979 23981
= 23934 814
addS 5 1
law 23984
refl 23904
law 23986
subst 23983 22985 9 23985 23987
subst 23935 23936 23906 23982 23988
intro 23989
gen 23990
mp 23909 23933 23991
gen 23992
gen 23993
mp 75 23903 23994
intro 23995
= 23783 19472
imp 65 23997
all 23998
= 23789 48
ind 65
= 23795 1
* 0 5
= 1 24003
spec 49 1 2092
refl 48
law 24006
subst 24004 48 0 24005 24007
subst 24002 0 48 24008 23800
mp 24000 24001 24009
= 23830 1
= 23827 1
+ 64 5
* 6 17
= 1 24014
spec 62 1 2092
spec 61 5 24016
refl 19472
law 24018
subst 24015 19472 24013 24017 24019
= 23827 42
refl 23825
law 24022
subst 24021 59 64 2092 24023
subst 24012 24013 19472 24020 24024
subst 24011 23825 19472 24025 23833
intro 24026
gen 24027
mp 23999 24010 24028
gen 24029
mp 67 23996 24030
intro 24031
* 6 199
+ 23783 199
= 24033 24034
imp 61 24035
all 24036
+ 23789 0
= 19596 24038
ind 61
= 19600 1
+ 23795 0
= 1 24042
add0 23789
law 24044
refl 24038
law 24046
subst 24043 24038 23789 24045 24047
subst 11526 23789 24038 24048 23803
subst 24041 0 24038 24049 19604
mp 24039 24040 24050
* 174 6
= 24052 1
+ 18142 174
= 24054 1
+ 60 6
+ 69 5
+ 24057 174
= 24058 1
+ 60 5
s 24060
+ 24057 17
s 24062
= 24063 1
+ 23825 1
s 24065
+ 23827 5
s 24067
= 24068 1
+ 23825 199
+ 23827 6
= 24071 22987
refl 24070
law 24073
subst 24072 23825 23783 23836 24074
= 1 24071
addS 23825 1
law 24077
subst 24076 24070 24066 24078 24074
subst 24069 24070 24034 24075 24079
= 24063 199
+ 24057 1
+ 23841 5
= 24082 24083
+ 1017 1
+ 23951 5
= 24085 24086
all 24087
spec 29 59 2092
spec 24088 1 24089
spec 24084 5 24090
refl 24061
law 24092
subst 24081 24060 24065 24091 24093
subst 24064 24066 24034 24080 24094
addS 60 5
law 24096
subst 24059 24061 24034 24095 24097
= 24054 22991
subst 24099 58 60 2092 19727
subst 24055 24056 24034 24098 24100
mulS 6 1
law 24102
subst 24053 19725 24034 24101 24103
intro 24104
gen 24105
mp 24037 24051 24106
gen 24107
mp 63 24032 24108
intro 24109
* 51 199
= 24111 199
imp 56 24112
all 24113
* 51 0
= 24115 0
ind 56
mul0 51
law 24118
mp 24116 24117 24119
* 51 6
= 24121 1
+ 55 51
+ 592 51
= 24124 1
+ 55 0
s 24126
+ 592 0
s 24128
= 24129 1
subst 20354 55 1 2092 20356
= 24129 199
add0 55
law 24133
refl 24127
law 24135
subst 24132 24126 55 24134 24136
subst 24130 20351 199 24131 24137
addS 55 0
law 24139
subst 24125 24127 199 24138 24140
mulS 51 1
law 24142
subst 24122 24123 199 24141 24143
intro 24144
gen 24145
mp 24114 24120 24146
mp 57 24110 24147
intro 24148
= 15278 1
+ 23789 1
+ 23795 5
= 24152 1
= 24152 13
refl 24151
law 24155
subst 24154 23789 0 23800 24156
subst 24153 2 1 20373 24157
mulS 1 0
law 24159
subst 24150 24151 1 24158 24160
gen 24161
mp 54 24149 24162
intro 24163
* 0 199
= 24165 0
imp 49 24166
all 24167
* 0 0
= 24169 0
ind 49
mul0 0
law 24172
mp 24170 24171 24173
* 0 6
= 24175 1
+ 48 0
+ 24003 0
= 24178 1
add0 48
law 24180
subst 24179 48 0 2092 24181
mulS 0 1
law 24183
subst 24176 24177 0 24182 24184
intro 24185
gen 24186
mp 24168 24174 24187
mp 50 24164 24188
intro 24189
= 119 25
imp 24191 8951
= 134 8
imp 24193 21475
all 24194
spec 40 17 2092
spec 24195 5 24196
spec 24192 1 24197
= 141 1
= 23047 1
spec 14 5 17917
subst 24200 13 8 24201 2092
subst 24199 42 8 24202 23083
mp 36 24198 24203
intro 24204
gen 24205
gen 24206
gen 24207
mp 47 24190 24208
intro 24209
+ 17 199
= 24211 22985
imp 24212 37
imp 38 24213
all 24214
= 17889 17921
imp 24216 110
ind 38
subst 23742 17921 1 17925 2092
subst 257 17889 1 24219 23004
intro 24220
mp 24217 24218 24221
= 23042 9
inj 25 8
law 24224
+ 118 6
= 24226 1
subst 24227 22985 9 23985 2092
= 1 24226
addS 17 1
law 24230
refl 24211
law 24232
subst 24229 24211 23042 24231 24233
subst 23045 24211 9 24228 24234
mp 24223 24225 24235
mp 36 2092 24236
intro 24237
intro 24238
gen 24239
mp 24215 24222 24240
gen 24241
gen 24242
mp 41 24210 24243
intro 24244
+ 118 18
= 24246 1
+ 244 5
= 24248 1
+ 15236 1
+ 21922 1
= 24251 15978
spec 15185 17 15186
spec 24252 1 24253
= 24248 13
spec 8058 5 8059
refl 19
law 24257
subst 24255 18 15236 24256 24258
subst 24249 24250 31 24254 24259
= 1 24248
= 21615 15977
spec 16002 5 16003
spec 24262 1 24263
subst 24261 19 20 24264 24258
subst 24247 19 31 24260 24265
gen 24266
gen 24267
gen 24268
mp 35 24245 24269
intro 24270
+ 17 13
+ 141 17
= 1 24273
spec 16002 1 16003
spec 15184 5 24275
refl 26
law 24277
subst 24274 26 24272 24276 24278
= 24246 119
refl 20
law 24281
subst 24280 8 13 15485 24282
subst 24247 24272 26 24279 24283
subst 24249 20 26 24284 24264
gen 24285
gen 24286
gen 24287
mp 30 24271 24288
intro 24289
+ 18 199
+ 17 22985
= 24291 24292
imp 21 24293
all 24294
+ 8 0
+ 5 17921
= 24296 24297
ind 21
+ 18 0
= 24300 1
= 18 25
= 1 17889
refl 17921
law 24304
subst 24303 17921 1 17925 24305
subst 24302 1 17921 24306 21510
add0 8
law 24308
subst 24301 8 24297 24307 24309
mp 24298 24299 24310
+ 244 6
= 24312 1
s 19
s 24248
= 24315 1
s 20
s 24246
= 24318 1
+ 17 9
+ 118 21568
= 24321 119
= 1 22999
subst 24323 22985 9 23985 23015
refl 24320
law 24325
subst 24322 9 22985 24324 24326
= 1 24321
addS 17 8
law 24329
subst 24328 24320 24317 24330 24326
subst 24319 24320 24292 24327 24331
= 24315 199
refl 24314
law 24334
subst 24333 19 20 2092 24335
subst 24316 24317 24292 24332 24336
addS 18 1
law 24338
subst 24313 24314 24292 24337 24339
intro 24340
gen 24341
mp 24295 24311 24342
gen 24343
gen 24344
mp 24 24290 24345
intro 24346
= 22985 17859
imp 14 24348
all 24349
= 17921 2
ind 14
+ 0 5
= 1 24353
refl 2
law 24355
subst 24354 2 1 20373 24356
subst 23740 1 2 24357 17925
mp 24351 24352 24358
= 21568 1
s 13
= 1 17862
spec 11 1 2092
spec 10 5 24363
subst 24362 17859 24361 24364 17937
= 21568 199
refl 9
law 24367
subst 24366 8 13 2092 24368
subst 24360 24361 17859 24365 24369
subst 23000 9 17859 24370 23985
intro 24371
gen 24372
mp 24350 24359 24373
gen 24374
mp 16 24347 24375
intro 24376
+ 6 199
s 22985
= 24378 24379
imp 10 24380
all 24381
+ 199 0
= 24383 17922
ind 10
+ 6 0
= 24386 1
subst 22938 1 17921 24306 22961
add0 199
law 24389
subst 24387 199 17922 24388 24390
mp 24384 24385 24391
+ 174 6
= 24393 1
s 7
s 17865
= 24396 1
s 9
s 21568
= 24399 199
refl 24398
law 24401
subst 24400 9 22985 24324 24402
= 24396 199
refl 24395
law 24405
subst 24404 7 9 2092 24406
subst 24397 24398 24379 24403 24407
addS 6 1
law 24409
subst 24394 24395 24379 24408 24410
intro 24411
gen 24412
mp 24382 24392 24413
gen 24414
mp 12 24377 24415
intro 24416
+ 0 199
= 24418 199
imp 3 24419
all 24420
+ 0 0
= 24422 0
ind 3
add0 0
law 24425
mp 24423 24424 24426
+ 0 6
= 24428 1
s 2
s 24353
= 24431 199
refl 24430
law 24433
subst 24432 2 1 2092 24434
addS 0 1
law 24436
subst 24429 24430 199 24435 24437
intro 24438
gen 24439
mp 24421 24427 24440
mp 4 24417 24441"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 3 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
