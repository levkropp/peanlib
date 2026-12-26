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


namespace Replay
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
v n19
v n18
+ 82 83
* 84 84
+ 85 82
v n17
v n16
v n15
+ 88 89
* 90 90
+ 91 88
+ 87 92
* 93 93
+ 94 87
+ 86 95
* 96 96
+ 97 86
v n14
v n13
+ 99 100
* 101 101
+ 102 99
v n12
v n11
v n10
+ 105 106
* 107 107
+ 108 105
+ 104 109
* 110 110
+ 111 104
+ 103 112
* 113 113
+ 114 103
+ 98 115
* 116 116
+ 117 98
v n9
+ 119 40
* 120 120
+ 121 119
v n5
+ 26 123
* 124 124
+ 125 26
+ 33 126
* 127 127
+ 128 33
+ 122 129
* 130 130
+ 131 122
+ 4 0
* 133 133
+ 134 4
+ 6 2
* 136 136
+ 137 6
+ 14 138
* 139 139
+ 140 14
+ 135 141
* 142 142
+ 143 135
+ 132 144
* 145 145
+ 146 132
= 118 147
= 82 119
= 83 40
= 87 33
= 88 26
= 89 123
= 99 4
= 100 0
= 104 14
= 105 6
= 106 2
imp 158 10
imp 157 159
imp 160 10
imp 161 10
imp 156 162
imp 163 10
imp 164 10
imp 155 165
imp 166 10
imp 167 10
imp 154 168
imp 169 10
imp 170 10
imp 153 171
imp 172 10
imp 173 10
imp 152 174
imp 175 10
imp 176 10
imp 151 177
imp 178 10
imp 179 10
imp 150 180
imp 181 10
imp 182 10
imp 149 183
imp 184 10
imp 148 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
all 203
all 204
all 205
z
+ 207 87
* 208 208
+ 209 207
+ 89 99
* 211 211
+ 212 89
+ 88 213
* 214 214
+ 215 88
+ 210 216
* 217 217
+ 218 210
+ 100 104
* 220 220
+ 221 100
+ 106 119
* 223 223
+ 224 106
+ 105 225
* 226 226
+ 227 105
+ 222 228
* 229 229
+ 230 222
+ 219 231
* 232 232
+ 233 219
+ 207 40
* 235 235
+ 236 207
+ 237 129
* 238 238
+ 239 237
+ 240 144
* 241 241
+ 242 240
= 234 243
imp 244 10
all 245
imp 246 10
imp 247 10
all 248
imp 249 10
imp 250 10
all 251
imp 252 10
imp 253 10
all 254
imp 255 10
imp 256 10
all 257
imp 258 10
imp 259 10
all 260
imp 261 10
imp 262 10
all 263
imp 264 10
imp 265 10
all 266
imp 267 10
imp 268 10
all 269
imp 270 10
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
all 279
s 207
+ 281 2
= 282 104
imp 283 10
all 284
imp 285 10
= 32 104
imp 287 10
all 288
imp 289 10
* 105 6
+ 291 2
= 292 26
imp 293 10
imp 290 294
imp 295 10
v n23
v n22
+ 297 298
* 299 299
+ 300 297
v n21
v n20
+ 303 82
* 304 304
+ 305 303
+ 302 306
* 307 307
+ 308 302
+ 301 309
* 310 310
+ 311 301
+ 83 87
* 313 313
+ 314 83
+ 315 216
* 316 316
+ 317 315
+ 312 318
* 319 319
+ 320 312
+ 40 33
* 322 322
+ 323 40
+ 119 324
* 325 325
+ 326 119
+ 109 327
* 328 328
+ 329 109
+ 0 14
* 331 331
+ 332 0
+ 4 333
* 334 334
+ 335 4
+ 126 336
* 337 337
+ 338 126
+ 330 339
* 340 340
+ 341 330
= 321 342
* 100 302
+ 87 344
+ 104 345
* 346 346
+ 347 104
* 100 298
+ 88 349
* 100 82
+ 89 351
* 100 303
+ 99 353
+ 352 354
* 355 355
+ 356 352
+ 350 357
* 358 358
+ 359 350
+ 348 360
* 361 361
+ 362 348
+ 363 312
* 364 364
+ 365 363
* 6 119
+ 123 367
+ 2 368
* 369 369
+ 370 2
* 6 106
+ 4 372
* 6 33
+ 0 374
* 6 40
+ 14 376
+ 375 377
* 378 378
+ 379 375
+ 373 380
* 381 381
+ 382 373
+ 371 383
* 384 384
+ 385 371
+ 386 330
* 387 387
+ 388 386
= 366 389
imp 296 10
imp 286 391
imp 392 10
imp 393 10
imp 390 394
imp 395 10
imp 396 10
imp 343 397
imp 398 10
imp 399 10
all 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
imp 408 10
all 409
imp 410 10
imp 411 10
all 412
imp 413 10
imp 414 10
all 415
imp 416 10
imp 417 10
all 418
imp 419 10
imp 420 10
all 421
imp 422 10
imp 423 10
all 424
imp 425 10
imp 426 10
all 427
imp 428 10
imp 429 10
all 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 296 435
imp 286 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
all 445
all 446
all 447
all 448
= 119 243
imp 450 10
all 451
imp 452 10
imp 453 10
all 454
imp 455 10
imp 456 10
all 457
imp 458 10
imp 459 10
all 460
imp 461 10
imp 462 10
all 463
imp 464 10
imp 465 10
all 466
imp 467 10
imp 468 10
all 469
imp 470 10
imp 471 10
all 472
imp 473 10
imp 474 10
all 475
imp 476 10
= 104 243
imp 478 10
all 479
imp 480 10
imp 481 10
all 482
imp 483 10
imp 484 10
all 485
imp 486 10
imp 487 10
all 488
imp 489 10
imp 490 10
all 491
imp 492 10
imp 493 10
all 494
imp 495 10
imp 496 10
all 497
imp 498 10
imp 499 10
all 500
imp 501 10
imp 502 10
all 503
imp 504 10
+ 5 2
* 281 6
s 507
= 506 508
imp 509 10
all 510
imp 511 10
* 2 508
+ 513 4
= 14 514
imp 515 10
all 516
imp 517 10
imp 518 10
imp 512 519
imp 520 10
* 1 6
s 522
= 506 523
imp 524 10
all 525
imp 526 10
* 2 523
+ 528 4
= 14 529
imp 530 10
all 531
imp 532 10
imp 533 10
imp 527 534
imp 535 10
= 3 26
imp 537 10
all 538
imp 539 10
s 1
* 541 4
s 542
= 25 543
imp 544 10
all 545
imp 546 10
* 2 543
+ 548 14
= 123 549
imp 550 10
all 551
imp 552 10
imp 553 10
imp 547 554
imp 555 10
* 1 4
s 557
= 32 558
imp 559 10
all 560
imp 561 10
* 2 558
+ 563 6
= 123 564
imp 565 10
all 566
imp 567 10
imp 568 10
imp 562 569
imp 570 10
= 100 342
= 104 389
imp 573 394
imp 574 10
imp 575 10
imp 572 576
imp 577 10
imp 578 10
all 579
imp 580 10
imp 581 10
all 582
imp 583 10
imp 584 10
all 585
imp 586 10
imp 587 10
all 588
imp 589 10
imp 590 10
all 591
imp 592 10
imp 593 10
all 594
imp 595 10
imp 596 10
all 597
imp 598 10
imp 599 10
all 600
imp 601 10
imp 602 10
all 603
imp 604 10
imp 605 10
all 606
imp 607 10
imp 608 10
all 609
imp 610 10
imp 611 10
all 612
imp 613 10
imp 571 614
imp 556 615
imp 540 616
all 617
all 618
all 619
imp 620 10
imp 536 621
imp 622 10
imp 623 10
imp 521 624
imp 625 10
imp 626 10
imp 505 627
imp 628 10
imp 629 10
all 630
imp 631 10
imp 632 10
all 633
imp 634 10
imp 635 10
all 636
imp 637 10
imp 477 638
all 639
= 106 243
imp 641 10
all 642
imp 643 10
imp 644 10
all 645
imp 646 10
imp 647 10
all 648
imp 649 10
imp 650 10
all 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 10
all 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
s 123
+ 669 2
= 670 523
imp 671 10
all 672
imp 673 10
+ 528 123
= 14 675
imp 676 10
all 677
imp 678 10
imp 679 10
imp 674 680
imp 681 10
imp 682 621
imp 683 10
imp 684 10
imp 521 685
imp 686 10
imp 687 10
imp 505 688
imp 689 10
imp 690 10
all 691
imp 692 10
imp 693 10
all 694
imp 695 10
imp 696 10
all 697
imp 698 10
= 6 2
imp 699 700
imp 668 701
all 702
all 703
= 99 342
= 100 389
imp 706 394
imp 707 10
imp 708 10
imp 705 709
imp 710 10
imp 711 10
all 712
imp 713 10
imp 714 10
all 715
imp 716 10
imp 717 10
all 718
imp 719 10
imp 720 10
all 721
imp 722 10
imp 723 10
all 724
imp 725 10
imp 726 10
all 727
imp 728 10
imp 729 10
all 730
imp 731 10
imp 732 10
all 733
imp 734 10
imp 735 10
all 736
imp 737 10
imp 738 10
all 739
imp 740 10
imp 741 10
all 742
imp 743 10
imp 744 10
all 745
imp 746 10
s 26
+ 748 2
= 749 523
imp 750 10
all 751
imp 752 10
+ 528 26
= 14 754
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 760 10
imp 761 621
imp 762 10
imp 763 10
imp 521 764
imp 765 10
imp 766 10
imp 505 767
imp 768 10
imp 769 10
all 770
imp 771 10
imp 772 10
all 773
imp 774 10
imp 775 10
all 776
imp 777 10
imp 699 778
imp 747 779
all 780
all 781
all 782
imp 778 699
imp 747 784
all 785
all 786
all 787
= 100 243
imp 789 10
all 790
imp 791 10
imp 792 10
all 793
imp 794 10
imp 795 10
all 796
imp 797 10
imp 798 10
all 799
imp 800 10
imp 801 10
all 802
imp 803 10
imp 804 10
all 805
imp 806 10
imp 807 10
all 808
imp 809 10
imp 810 10
all 811
imp 812 10
imp 813 10
all 814
imp 815 10
= 670 508
imp 817 10
all 818
imp 819 10
+ 513 123
= 14 821
imp 822 10
all 823
imp 824 10
imp 825 10
imp 820 826
imp 827 10
imp 828 764
imp 829 10
imp 830 10
imp 816 831
imp 832 10
imp 833 10
all 834
imp 835 10
imp 836 10
all 837
imp 838 10
imp 839 10
all 840
imp 841 10
imp 778 700
imp 842 843
all 844
all 845
all 846
imp 847 10
imp 788 848
imp 849 10
imp 850 10
imp 783 851
imp 852 10
imp 853 10
imp 704 854
imp 855 10
imp 856 10
imp 640 857
imp 858 10
imp 859 10
imp 449 860
imp 861 10
imp 862 10
imp 280 863
imp 864 10
imp 865 10
imp 206 866
imp 867 10
imp 868 10
imp 81 869
imp 870 10
v n41
v n40
+ 872 873
* 874 874
+ 875 872
v n39
v n38
v n37
+ 878 879
* 880 880
+ 881 878
+ 877 882
* 883 883
+ 884 877
+ 876 885
* 886 886
+ 887 876
v n36
v n35
+ 889 890
* 891 891
+ 892 889
v n34
v n33
v n32
+ 895 896
* 897 897
+ 898 895
+ 894 899
* 900 900
+ 901 894
+ 893 902
* 903 903
+ 904 893
+ 888 905
* 906 906
+ 907 888
= 908 243
imp 909 10
all 910
imp 911 10
imp 912 10
all 913
imp 914 10
imp 915 10
all 916
imp 917 10
imp 918 10
all 919
imp 920 10
imp 921 10
all 922
imp 923 10
imp 924 10
all 925
imp 926 10
imp 927 10
all 928
imp 929 10
imp 930 10
all 931
imp 932 10
imp 933 10
all 934
imp 935 10
v n31
v n30
v n29
+ 938 939
* 940 940
+ 941 938
+ 937 942
* 943 943
+ 944 937
+ 899 945
* 946 946
+ 947 899
v n28
v n27
+ 949 950
* 951 951
+ 952 949
v n26
v n25
v n24
+ 955 956
* 957 957
+ 958 955
+ 954 959
* 960 960
+ 961 954
+ 953 962
* 963 963
+ 964 953
+ 948 965
* 966 966
+ 967 948
s 968
+ 969 2
= 970 508
imp 971 10
all 972
imp 973 10
+ 513 968
= 14 975
imp 976 10
all 977
imp 978 10
imp 979 10
imp 974 980
imp 981 10
s 894
+ 983 2
= 984 523
imp 985 10
all 986
imp 987 10
+ 528 894
= 14 989
imp 990 10
all 991
imp 992 10
imp 993 10
imp 988 994
imp 995 10
imp 996 621
imp 997 10
imp 998 10
imp 982 999
imp 1000 10
imp 1001 10
imp 936 1002
imp 1003 10
imp 1004 10
all 1005
imp 1006 10
imp 1007 10
all 1008
imp 1009 10
imp 1010 10
all 1011
imp 1012 10
+ 937 938
* 1014 1014
+ 1015 937
+ 939 953
* 1017 1017
+ 1018 939
+ 1016 1019
* 1020 1020
+ 1021 1016
+ 954 955
* 1023 1023
+ 1024 954
+ 956 301
* 1026 1026
+ 1027 956
+ 1025 1028
* 1029 1029
+ 1030 1025
+ 1022 1031
* 1032 1032
+ 1033 1022
= 1034 243
imp 1035 10
all 1036
imp 1037 10
imp 1038 10
all 1039
imp 1040 10
imp 1041 10
all 1042
imp 1043 10
imp 1044 10
all 1045
imp 1046 10
imp 1047 10
all 1048
imp 1049 10
imp 1050 10
all 1051
imp 1052 10
imp 1053 10
all 1054
imp 1055 10
imp 1056 10
all 1057
imp 1058 10
imp 1059 10
all 1060
imp 1061 10
s 321
+ 1063 2
= 1064 508
imp 1065 10
all 1066
imp 1067 10
+ 513 321
= 14 1069
imp 1070 10
all 1071
imp 1072 10
imp 1073 10
imp 1068 1074
imp 1075 10
imp 1076 999
imp 1077 10
imp 1078 10
imp 1062 1079
imp 1080 10
imp 1081 10
all 1082
imp 1083 10
imp 1084 10
all 1085
imp 1086 10
imp 1087 10
all 1088
imp 1089 10
+ 302 303
* 1091 1091
+ 1092 302
+ 82 315
* 1094 1094
+ 1095 82
+ 1093 1096
* 1097 1097
+ 1098 1093
+ 99 222
* 1100 1100
+ 1101 99
+ 92 1102
* 1103 1103
+ 1104 92
+ 1099 1105
* 1106 1106
+ 1107 1099
= 1108 243
imp 1109 10
all 1110
imp 1111 10
imp 1112 10
all 1113
imp 1114 10
imp 1115 10
all 1116
imp 1117 10
imp 1118 10
all 1119
imp 1120 10
imp 1121 10
all 1122
imp 1123 10
imp 1124 10
all 1125
imp 1126 10
imp 1127 10
all 1128
imp 1129 10
imp 1130 10
all 1131
imp 1132 10
imp 1133 10
all 1134
imp 1135 10
+ 123 4
* 1137 1137
+ 1138 123
+ 26 1139
* 1140 1140
+ 1141 26
+ 324 1142
* 1143 1143
+ 1144 324
+ 231 1145
* 1146 1146
+ 1147 231
s 1148
+ 1149 2
= 1150 508
imp 1151 10
all 1152
imp 1153 10
+ 513 1148
= 14 1155
imp 1156 10
all 1157
imp 1158 10
imp 1159 10
imp 1154 1160
imp 1161 10
imp 1162 999
imp 1163 10
imp 1164 10
imp 1136 1165
imp 1166 10
imp 1167 10
all 1168
imp 1169 10
imp 1170 10
all 1171
imp 1172 10
imp 1173 10
all 1174
imp 1175 10
= 297 100
= 298 104
= 302 6
= 303 2
imp 1180 10
imp 1179 1181
imp 1182 10
imp 1183 10
imp 1178 1184
imp 1185 10
imp 1186 10
imp 1177 1187
imp 1188 10
imp 1176 1189
imp 1090 1190
imp 1013 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
imp 871 1223"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n19
v n18
+ 0 1
* 2 2
+ 3 0
v n17
v n16
v n15
+ 6 7
* 8 8
+ 9 6
+ 5 10
* 11 11
+ 12 5
+ 4 13
* 14 14
+ 15 4
v n14
v n13
+ 17 18
* 19 19
+ 20 17
v n12
v n11
v n10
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
v n9
v n8
+ 37 38
* 39 39
+ 40 37
v n7
v n6
v n5
+ 43 44
* 45 45
+ 46 43
+ 42 47
* 48 48
+ 49 42
+ 41 50
* 51 51
+ 52 41
v n4
v n3
+ 54 55
* 56 56
+ 57 54
v n2
v n1
v n0
+ 60 61
* 62 62
+ 63 60
+ 59 64
* 65 65
+ 66 59
+ 58 67
* 68 68
+ 69 58
+ 53 70
* 71 71
+ 72 53
= 36 73
= 0 37
= 1 38
= 5 42
= 6 43
= 7 44
= 17 54
= 18 55
= 22 59
= 23 60
= 24 61
bot
imp 84 85
imp 83 86
imp 87 85
imp 88 85
imp 82 89
imp 90 85
imp 91 85
imp 81 92
imp 93 85
imp 94 85
imp 80 95
imp 96 85
imp 97 85
imp 79 98
imp 99 85
imp 100 85
imp 78 101
imp 102 85
imp 103 85
imp 77 104
imp 105 85
imp 106 85
imp 76 107
imp 108 85
imp 109 85
imp 75 110
imp 111 85
imp 74 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128
all 129
all 130
all 131
all 132
z
+ 134 38
* 135 135
+ 136 134
+ 137 50
* 138 138
+ 139 137
+ 140 70
* 141 141
+ 142 140
= 18 143
imp 144 85
all 145
imp 146 85
imp 147 85
all 148
imp 149 85
imp 150 85
all 151
imp 152 85
imp 153 85
all 154
imp 155 85
imp 156 85
all 157
imp 158 85
imp 159 85
all 160
imp 161 85
imp 162 85
all 163
imp 164 85
imp 165 85
all 166
imp 167 85
imp 168 85
all 169
imp 170 85
s 44
+ 172 61
s 134
* 174 60
s 175
= 173 176
imp 177 85
all 178
imp 179 85
* 61 176
+ 181 44
= 59 182
imp 183 85
all 184
imp 185 85
imp 186 85
imp 180 187
imp 188 85
s 43
+ 190 61
s 55
* 192 60
s 193
= 191 194
imp 195 85
all 196
imp 197 85
* 61 194
+ 199 43
= 59 200
imp 201 85
all 202
imp 203 85
imp 204 85
imp 198 205
imp 206 85
+ 192 61
= 208 43
imp 209 85
all 210
imp 211 85
s 59
+ 213 61
s 192
* 215 54
s 216
= 214 217
imp 218 85
all 219
imp 220 85
* 61 217
+ 222 59
= 44 223
imp 224 85
all 225
imp 226 85
imp 227 85
imp 221 228
imp 229 85
s 60
+ 231 61
* 192 54
s 233
= 232 234
imp 235 85
all 236
imp 237 85
* 61 234
+ 239 60
= 44 240
imp 241 85
all 242
imp 243 85
imp 244 85
imp 238 245
imp 246 85
+ 38 42
* 248 248
+ 249 38
+ 37 250
* 251 251
+ 252 37
+ 27 253
* 254 254
+ 255 27
+ 55 59
* 257 257
+ 258 55
+ 54 259
* 260 260
+ 261 54
+ 47 262
* 263 263
+ 264 47
+ 256 265
* 266 266
+ 267 256
= 18 268
* 60 37
+ 44 270
+ 61 271
* 272 272
+ 273 61
* 60 24
+ 54 275
* 60 42
+ 55 277
* 60 38
+ 59 279
+ 278 280
* 281 281
+ 282 278
+ 276 283
* 284 284
+ 285 276
+ 274 286
* 287 287
+ 288 274
+ 289 256
* 290 290
+ 291 289
= 22 292
+ 174 61
= 294 22
imp 295 85
all 296
imp 297 85
= 232 22
imp 299 85
all 300
imp 301 85
* 23 60
+ 303 61
= 304 43
imp 305 85
imp 302 306
imp 307 85
imp 308 85
imp 298 309
imp 310 85
imp 311 85
imp 293 312
imp 313 85
imp 314 85
imp 269 315
imp 316 85
imp 317 85
all 318
imp 319 85
imp 320 85
all 321
imp 322 85
imp 323 85
all 324
imp 325 85
imp 326 85
all 327
imp 328 85
imp 329 85
all 330
imp 331 85
imp 332 85
all 333
imp 334 85
imp 335 85
all 336
imp 337 85
imp 338 85
all 339
imp 340 85
imp 341 85
all 342
imp 343 85
imp 344 85
all 345
imp 346 85
imp 347 85
all 348
imp 349 85
imp 350 85
all 351
imp 352 85
imp 247 353
imp 230 354
imp 212 355
all 356
all 357
all 358
imp 359 85
imp 207 360
imp 361 85
imp 362 85
imp 189 363
imp 364 85
imp 365 85
imp 171 366
imp 367 85
imp 368 85
all 369
imp 370 85
imp 371 85
all 372
imp 373 85
imp 374 85
all 375
imp 376 85
= 22 143
imp 378 85
all 379
imp 380 85
imp 381 85
all 382
imp 383 85
imp 384 85
all 385
imp 386 85
imp 387 85
all 388
imp 389 85
imp 390 85
all 391
imp 392 85
imp 393 85
all 394
imp 395 85
imp 396 85
all 397
imp 398 85
imp 399 85
all 400
imp 401 85
imp 402 85
all 403
imp 404 85
s 54
+ 406 61
= 407 176
imp 408 85
all 409
imp 410 85
+ 181 54
= 59 412
imp 413 85
all 414
imp 415 85
imp 416 85
imp 411 417
imp 418 85
imp 419 363
imp 420 85
imp 421 85
imp 405 422
imp 423 85
imp 424 85
all 425
imp 426 85
imp 427 85
all 428
imp 429 85
imp 430 85
all 431
imp 432 85
= 60 61
imp 433 434
imp 377 435
all 436
all 437
all 438
v n29
= 440 0
v n28
= 442 1
v n27
= 444 5
v n26
= 446 6
v n25
= 448 7
v n24
= 450 17
v n23
= 452 18
v n22
= 454 22
v n21
= 456 23
v n20
= 458 24
imp 459 85
imp 457 460
imp 461 85
imp 462 85
imp 455 463
imp 464 85
imp 465 85
imp 453 466
imp 467 85
imp 468 85
imp 451 469
imp 470 85
imp 471 85
imp 449 472
imp 473 85
imp 474 85
imp 447 475
imp 476 85
imp 477 85
imp 445 478
imp 479 85
imp 480 85
imp 443 481
imp 482 85
imp 483 85
imp 441 484
imp 485 85
= 440 37
= 442 38
= 444 42
= 446 43
= 448 44
= 450 54
= 452 55
= 454 59
= 456 60
= 458 61
imp 496 85
imp 495 497
imp 498 85
imp 499 85
imp 494 500
imp 501 85
imp 502 85
imp 493 503
imp 504 85
imp 505 85
imp 492 506
imp 507 85
imp 508 85
imp 491 509
imp 510 85
imp 511 85
imp 490 512
imp 513 85
imp 514 85
imp 489 515
imp 516 85
imp 517 85
imp 488 518
imp 519 85
imp 520 85
imp 487 521
imp 522 85
imp 455 500
imp 524 85
hyp
mp 483 526 526
intro 527
intro 528
mp 485 526 529
intro 530
dne 531
mp 480 526 526
intro 533
intro 534
mp 482 532 535
intro 536
dne 537
mp 477 526 526
intro 539
intro 540
mp 479 538 541
intro 542
dne 543
mp 474 526 526
intro 545
intro 546
mp 476 544 547
intro 548
dne 549
mp 471 526 526
intro 551
intro 552
mp 473 550 553
intro 554
dne 555
mp 468 526 526
intro 557
intro 558
mp 470 556 559
intro 560
dne 561
mp 453 526 526
intro 563
intro 564
mp 467 562 565
intro 566
dne 567
mp 453 526 568
mp 465 526 526
intro 570
intro 571
mp 467 562 572
intro 573
dne 574
mp 455 526 526
intro 576
intro 577
mp 464 575 578
intro 579
dne 580
mp 455 526 581
mp 520 526 526
intro 583
intro 584
mp 522 526 585
intro 586
dne 587
mp 517 526 526
intro 589
intro 590
mp 519 588 591
intro 592
dne 593
mp 514 526 526
intro 595
intro 596
mp 516 594 597
intro 598
dne 599
mp 511 526 526
intro 601
intro 602
mp 513 600 603
intro 604
dne 605
mp 508 526 526
intro 607
intro 608
mp 510 606 609
intro 610
dne 611
mp 505 526 526
intro 613
intro 614
mp 507 612 615
intro 616
dne 617
mp 502 526 526
intro 619
intro 620
mp 504 618 621
intro 622
dne 623
mp 499 526 526
intro 625
intro 626
mp 501 624 627
intro 628
dne 629
mp 495 526 526
intro 631
intro 632
mp 498 630 633
intro 634
dne 635
mp 495 526 636
mp 496 526 526
intro 638
intro 639
mp 498 630 640
intro 641
dne 642
mp 496 637 643
intro 644
mp 499 582 645
intro 646
mp 525 569 647
intro 648
intro 649
+ 440 442
* 651 651
+ 652 440
+ 446 448
* 654 654
+ 655 446
+ 444 656
* 657 657
+ 658 444
+ 653 659
* 660 660
+ 661 653
+ 450 452
* 663 663
+ 664 450
+ 456 458
* 666 666
+ 667 456
+ 454 668
* 669 669
+ 670 454
+ 665 671
* 672 672
+ 673 665
+ 662 674
* 675 675
+ 676 662
= 677 73
v n30
+ 679 440
* 680 680
+ 681 679
+ 444 446
* 683 683
+ 684 444
+ 442 685
* 686 686
+ 687 442
+ 682 688
* 689 689
+ 690 682
+ 448 450
* 692 692
+ 693 448
+ 454 456
* 695 695
+ 696 454
+ 452 697
* 698 698
+ 699 452
+ 694 700
* 701 701
+ 702 694
+ 691 703
* 704 704
+ 705 691
+ 24 37
* 707 707
+ 708 24
+ 42 43
* 710 710
+ 711 42
+ 38 712
* 713 713
+ 714 38
+ 709 715
* 716 716
+ 717 709
+ 44 54
* 719 719
+ 720 44
+ 59 61
* 722 722
+ 723 59
+ 55 724
* 725 725
+ 726 55
+ 721 727
* 728 728
+ 729 721
+ 718 730
* 731 731
+ 732 718
= 706 733
= 679 24
= 456 61
imp 736 85
imp 494 737
imp 738 85
imp 739 85
imp 493 740
imp 741 85
imp 742 85
imp 492 743
imp 744 85
imp 745 85
imp 491 746
imp 747 85
imp 748 85
imp 490 749
imp 750 85
imp 751 85
imp 489 752
imp 753 85
imp 754 85
imp 488 755
imp 756 85
imp 757 85
imp 487 758
imp 759 85
imp 760 85
imp 735 761
imp 762 85
imp 734 763
v n31
+ 765 679
* 766 766
+ 767 765
+ 442 444
* 769 769
+ 770 442
+ 440 771
* 772 772
+ 773 440
+ 768 774
* 775 775
+ 776 768
+ 452 454
* 778 778
+ 779 452
+ 450 780
* 781 781
+ 782 450
+ 656 783
* 784 784
+ 785 656
+ 777 786
* 787 787
+ 788 777
+ 54 64
* 790 790
+ 791 54
+ 47 792
* 793 793
+ 794 47
+ 256 795
* 796 796
+ 797 256
= 789 798
= 765 23
= 452 60
= 454 61
imp 802 85
imp 801 803
imp 804 85
imp 805 85
imp 492 806
imp 807 85
imp 808 85
imp 491 809
imp 810 85
imp 811 85
imp 490 812
imp 813 85
imp 814 85
imp 489 815
imp 816 85
imp 817 85
imp 488 818
imp 819 85
imp 820 85
imp 487 821
imp 822 85
imp 823 85
imp 735 824
imp 825 85
imp 826 85
imp 800 827
imp 828 85
imp 799 829
all 830
v n32
+ 832 765
* 833 833
+ 834 832
+ 679 653
* 836 836
+ 837 679
+ 835 838
* 839 839
+ 840 835
+ 448 665
* 842 842
+ 843 448
+ 685 844
* 845 845
+ 846 685
+ 841 847
* 848 848
+ 849 841
+ 22 23
* 851 851
+ 852 22
+ 24 41
* 854 854
+ 855 24
+ 853 856
* 857 857
+ 858 853
+ 712 67
* 860 860
+ 861 712
+ 859 862
* 863 863
+ 864 859
= 850 865
= 832 22
= 448 59
= 450 60
= 452 61
imp 870 85
imp 869 871
imp 872 85
imp 873 85
imp 868 874
imp 875 85
imp 876 85
imp 490 877
imp 878 85
imp 879 85
imp 489 880
imp 881 85
imp 882 85
imp 488 883
imp 884 85
imp 885 85
imp 487 886
imp 887 85
imp 888 85
imp 735 889
imp 890 85
imp 891 85
imp 800 892
imp 893 85
imp 894 85
imp 867 895
imp 896 85
imp 866 897
all 898
all 899
v n33
+ 901 832
* 902 902
+ 903 901
+ 765 682
* 905 905
+ 906 765
+ 904 907
* 908 908
+ 909 904
+ 446 694
* 911 911
+ 912 446
+ 771 913
* 914 914
+ 915 771
+ 910 916
* 917 917
+ 918 910
+ 18 22
* 920 920
+ 921 18
+ 23 709
* 923 923
+ 924 23
+ 922 925
* 926 926
+ 927 922
+ 38 55
* 929 929
+ 930 38
+ 931 67
* 932 932
+ 933 931
+ 928 934
* 935 935
+ 936 928
= 919 937
= 901 18
= 444 55
= 446 59
= 448 60
= 450 61
imp 943 85
imp 942 944
imp 945 85
imp 946 85
imp 941 947
imp 948 85
imp 949 85
imp 940 950
imp 951 85
imp 952 85
imp 488 953
imp 954 85
imp 955 85
imp 487 956
imp 957 85
imp 958 85
imp 735 959
imp 960 85
imp 961 85
imp 800 962
imp 963 85
imp 964 85
imp 867 965
imp 966 85
imp 967 85
imp 939 968
imp 969 85
imp 938 970
all 971
all 972
all 973
v n34
+ 975 901
* 976 976
+ 977 975
+ 832 768
* 979 979
+ 980 832
+ 978 981
* 982 982
+ 983 978
+ 984 662
* 985 985
+ 986 984
+ 33 70
* 988 988
+ 989 33
= 987 990
= 975 17
= 440 54
= 442 55
= 444 59
= 446 60
= 448 61
imp 997 85
imp 996 998
imp 999 85
imp 1000 85
imp 995 1001
imp 1002 85
imp 1003 85
imp 994 1004
imp 1005 85
imp 1006 85
imp 993 1007
imp 1008 85
imp 1009 85
imp 735 1010
imp 1011 85
imp 1012 85
imp 800 1013
imp 1014 85
imp 1015 85
imp 867 1016
imp 1017 85
imp 1018 85
imp 939 1019
imp 1020 85
imp 1021 85
imp 992 1022
imp 1023 85
imp 991 1024
all 1025
all 1026
all 1027
all 1028
v n35
+ 1030 975
* 1031 1031
+ 1032 1030
+ 901 835
* 1034 1034
+ 1035 901
+ 1033 1036
* 1037 1037
+ 1038 1033
+ 1039 691
* 1040 1040
+ 1041 1039
+ 7 17
* 1043 1043
+ 1044 7
+ 22 44
* 1046 1046
+ 1047 22
+ 18 1048
* 1049 1049
+ 1050 18
+ 1045 1051
* 1052 1052
+ 1053 1045
+ 1054 70
* 1055 1055
+ 1056 1054
= 1042 1057
= 1030 7
= 765 44
= 679 54
= 440 55
= 442 59
= 444 60
= 446 61
imp 1065 85
imp 1064 1066
imp 1067 85
imp 1068 85
imp 1063 1069
imp 1070 85
imp 1071 85
imp 1062 1072
imp 1073 85
imp 1074 85
imp 1061 1075
imp 1076 85
imp 1077 85
imp 1060 1078
imp 1079 85
imp 1080 85
imp 867 1081
imp 1082 85
imp 1083 85
imp 939 1084
imp 1085 85
imp 1086 85
imp 992 1087
imp 1088 85
imp 1089 85
imp 1059 1090
imp 1091 85
imp 1058 1092
all 1093
all 1094
all 1095
all 1096
all 1097
v n36
+ 1099 1030
* 1100 1100
+ 1101 1099
+ 975 904
* 1103 1103
+ 1104 975
+ 1102 1105
* 1106 1106
+ 1107 1102
+ 1108 777
* 1109 1109
+ 1110 1108
+ 17 47
* 1112 1112
+ 1113 17
+ 10 1114
* 1115 1115
+ 1116 10
+ 1117 70
* 1118 1118
+ 1119 1117
= 1111 1120
= 1099 6
= 901 43
= 832 44
= 765 54
= 679 55
= 440 59
= 442 60
= 444 61
imp 1129 85
imp 1128 1130
imp 1131 85
imp 1132 85
imp 1127 1133
imp 1134 85
imp 1135 85
imp 1126 1136
imp 1137 85
imp 1138 85
imp 1125 1139
imp 1140 85
imp 1141 85
imp 1124 1142
imp 1143 85
imp 1144 85
imp 1123 1145
imp 1146 85
imp 1147 85
imp 992 1148
imp 1149 85
imp 1150 85
imp 1059 1151
imp 1152 85
imp 1153 85
imp 1122 1154
imp 1155 85
imp 1121 1156
all 1157
all 1158
all 1159
all 1160
all 1161
all 1162
v n37
+ 1164 1099
* 1165 1165
+ 1166 1164
+ 1030 978
* 1168 1168
+ 1169 1030
+ 1167 1170
* 1171 1171
+ 1172 1167
+ 1173 841
* 1174 1174
+ 1175 1173
+ 5 6
* 1177 1177
+ 1178 5
+ 1179 50
* 1180 1180
+ 1181 1179
+ 1182 70
* 1183 1183
+ 1184 1182
= 1176 1185
= 1164 5
= 1030 42
= 975 43
= 901 44
= 832 54
= 765 55
= 679 59
= 440 60
= 442 61
imp 1195 85
imp 1194 1196
imp 1197 85
imp 1198 85
imp 1193 1199
imp 1200 85
imp 1201 85
imp 1192 1202
imp 1203 85
imp 1204 85
imp 1191 1205
imp 1206 85
imp 1207 85
imp 1190 1208
imp 1209 85
imp 1210 85
imp 1189 1211
imp 1212 85
imp 1213 85
imp 1188 1214
imp 1215 85
imp 1216 85
imp 1122 1217
imp 1218 85
imp 1219 85
imp 1187 1220
imp 1221 85
imp 1186 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
v n38
+ 1231 1164
* 1232 1232
+ 1233 1231
+ 1099 1033
* 1235 1235
+ 1236 1099
+ 1234 1237
* 1238 1238
+ 1239 1234
+ 1240 910
* 1241 1241
+ 1242 1240
+ 1 38
* 1244 1244
+ 1245 1
+ 1246 50
* 1247 1247
+ 1248 1246
+ 1249 70
* 1250 1250
+ 1251 1249
= 1243 1252
= 1231 1
= 1164 38
= 1099 42
= 1030 43
= 975 44
= 901 54
= 832 55
= 765 59
= 679 60
= 440 61
imp 1263 85
imp 1262 1264
imp 1265 85
imp 1266 85
imp 1261 1267
imp 1268 85
imp 1269 85
imp 1260 1270
imp 1271 85
imp 1272 85
imp 1259 1273
imp 1274 85
imp 1275 85
imp 1258 1276
imp 1277 85
imp 1278 85
imp 1257 1279
imp 1280 85
imp 1281 85
imp 1256 1282
imp 1283 85
imp 1284 85
imp 1255 1285
imp 1286 85
imp 1287 85
imp 1254 1288
imp 1289 85
imp 1253 1290
all 1291
all 1292
all 1293
all 1294
all 1295
all 1296
all 1297
all 1298
v n39
+ 1300 1231
* 1301 1301
+ 1302 1300
+ 1164 1102
* 1304 1304
+ 1305 1164
+ 1303 1306
* 1307 1307
+ 1308 1303
+ 1309 984
* 1310 1310
+ 1311 1309
= 1312 73
= 1300 37
= 1231 38
= 1164 42
= 1099 43
= 1030 44
= 975 54
= 901 55
= 832 59
= 765 60
= 679 61
imp 1323 85
imp 1322 1324
imp 1325 85
imp 1326 85
imp 1321 1327
imp 1328 85
imp 1329 85
imp 1320 1330
imp 1331 85
imp 1332 85
imp 1319 1333
imp 1334 85
imp 1335 85
imp 1318 1336
imp 1337 85
imp 1338 85
imp 1317 1339
imp 1340 85
imp 1341 85
imp 1316 1342
imp 1343 85
imp 1344 85
imp 1315 1345
imp 1346 85
imp 1347 85
imp 1314 1348
imp 1349 85
imp 1313 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
v n40
+ 1361 1300
* 1362 1362
+ 1363 1361
+ 1231 1167
* 1365 1365
+ 1366 1231
+ 1364 1367
* 1368 1368
+ 1369 1364
+ 832 24
* 1371 1371
+ 1372 832
+ 901 1373
* 1374 1374
+ 1375 901
+ 1033 1376
* 1377 1377
+ 1378 1033
+ 1370 1379
* 1380 1380
+ 1381 1370
= 1382 73
= 1361 37
= 1300 38
= 1231 42
= 1164 43
= 1099 44
= 1030 54
= 975 55
= 901 59
= 832 60
imp 1392 86
imp 1393 85
imp 1394 85
imp 1391 1395
imp 1396 85
imp 1397 85
imp 1390 1398
imp 1399 85
imp 1400 85
imp 1389 1401
imp 1402 85
imp 1403 85
imp 1388 1404
imp 1405 85
imp 1406 85
imp 1387 1407
imp 1408 85
imp 1409 85
imp 1386 1410
imp 1411 85
imp 1412 85
imp 1385 1413
imp 1414 85
imp 1415 85
imp 1384 1416
imp 1417 85
imp 1383 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
v n41
+ 1430 1361
* 1431 1431
+ 1432 1430
+ 1300 1234
* 1434 1434
+ 1435 1300
+ 1433 1436
* 1437 1437
+ 1438 1433
+ 975 27
* 1440 1440
+ 1441 975
+ 1102 1442
* 1443 1443
+ 1444 1102
+ 1439 1445
* 1446 1446
+ 1447 1439
= 1448 73
= 1430 37
= 1361 38
= 1300 42
= 1231 43
= 1164 44
= 1099 54
= 1030 55
= 975 59
imp 1457 89
imp 1458 85
imp 1459 85
imp 1456 1460
imp 1461 85
imp 1462 85
imp 1455 1463
imp 1464 85
imp 1465 85
imp 1454 1466
imp 1467 85
imp 1468 85
imp 1453 1469
imp 1470 85
imp 1471 85
imp 1452 1472
imp 1473 85
imp 1474 85
imp 1451 1475
imp 1476 85
imp 1477 85
imp 1450 1478
imp 1479 85
imp 1449 1480
all 1481
all 1482
all 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1490
all 1491
v n42
+ 1493 1430
* 1494 1494
+ 1495 1493
+ 1361 1303
* 1497 1497
+ 1498 1361
+ 1496 1499
* 1500 1500
+ 1501 1496
+ 1167 30
* 1503 1503
+ 1504 1167
+ 1502 1505
* 1506 1506
+ 1507 1502
= 1508 73
= 1493 37
= 1430 38
= 1361 42
= 1300 43
= 1231 44
= 1164 54
= 1099 55
imp 1516 92
imp 1517 85
imp 1518 85
imp 1515 1519
imp 1520 85
imp 1521 85
imp 1514 1522
imp 1523 85
imp 1524 85
imp 1513 1525
imp 1526 85
imp 1527 85
imp 1512 1528
imp 1529 85
imp 1530 85
imp 1511 1531
imp 1532 85
imp 1533 85
imp 1510 1534
imp 1535 85
imp 1509 1536
all 1537
all 1538
all 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
all 1546
all 1547
all 1548
v n43
+ 1550 1493
* 1551 1551
+ 1552 1550
+ 1430 1364
* 1554 1554
+ 1555 1430
+ 1553 1556
* 1557 1557
+ 1558 1553
+ 1231 18
* 1560 1560
+ 1561 1231
+ 1562 30
* 1563 1563
+ 1564 1562
+ 1559 1565
* 1566 1566
+ 1567 1559
= 1568 73
= 1550 37
= 1493 38
= 1430 42
= 1361 43
= 1300 44
= 1231 54
imp 1575 95
imp 1576 85
imp 1577 85
imp 1574 1578
imp 1579 85
imp 1580 85
imp 1573 1581
imp 1582 85
imp 1583 85
imp 1572 1584
imp 1585 85
imp 1586 85
imp 1571 1587
imp 1588 85
imp 1589 85
imp 1570 1590
imp 1591 85
imp 1569 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
all 1605
v n44
+ 1607 1550
* 1608 1608
+ 1609 1607
+ 1493 1433
* 1611 1611
+ 1612 1493
+ 1610 1613
* 1614 1614
+ 1615 1610
+ 1616 33
* 1617 1617
+ 1618 1616
= 1619 73
= 1607 37
= 1550 38
= 1493 42
= 1430 43
= 1361 44
imp 1625 98
imp 1626 85
imp 1627 85
imp 1624 1628
imp 1629 85
imp 1630 85
imp 1623 1631
imp 1632 85
imp 1633 85
imp 1622 1634
imp 1635 85
imp 1636 85
imp 1621 1637
imp 1638 85
imp 1620 1639
all 1640
all 1641
all 1642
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
v n45
+ 1655 1607
* 1656 1656
+ 1657 1655
+ 1493 7
* 1659 1659
+ 1660 1493
+ 1550 1661
* 1662 1662
+ 1663 1550
+ 1658 1664
* 1665 1665
+ 1666 1658
+ 1667 33
* 1668 1668
+ 1669 1667
= 1670 73
= 1655 37
= 1607 38
= 1550 42
= 1493 43
imp 1675 101
imp 1676 85
imp 1677 85
imp 1674 1678
imp 1679 85
imp 1680 85
imp 1673 1681
imp 1682 85
imp 1683 85
imp 1672 1684
imp 1685 85
imp 1671 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
v n46
+ 1703 1655
* 1704 1704
+ 1705 1703
+ 1607 10
* 1707 1707
+ 1708 1607
+ 1706 1709
* 1710 1710
+ 1711 1706
+ 1712 33
* 1713 1713
+ 1714 1712
= 1715 73
= 1703 37
= 1655 38
= 1607 42
imp 1719 104
imp 1720 85
imp 1721 85
imp 1718 1722
imp 1723 85
imp 1724 85
imp 1717 1725
imp 1726 85
imp 1716 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
v n47
+ 1745 1703
* 1746 1746
+ 1747 1745
+ 1748 13
* 1749 1749
+ 1750 1748
+ 1751 33
* 1752 1752
+ 1753 1751
= 1754 73
= 1745 37
= 1703 38
imp 1757 107
imp 1758 85
imp 1759 85
imp 1756 1760
imp 1761 85
imp 1755 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
all 1779
v n48
+ 1781 1
* 1782 1782
+ 1783 1781
+ 1784 13
* 1785 1785
+ 1786 1784
+ 1787 33
* 1788 1788
+ 1789 1787
= 1790 73
= 1781 37
imp 1792 110
imp 1793 85
imp 1791 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
all 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
all 1812
spec 132 440 526
spec 1813 442 1814
spec 1780 444 1815
spec 1744 446 1816
spec 1702 448 1817
spec 1654 450 1818
spec 1606 452 1819
spec 1549 454 1820
spec 1492 456 1821
spec 1429 458 1822
spec 1360 37 1823
spec 1299 38 1824
spec 1230 42 1825
spec 1163 43 1826
spec 1098 44 1827
spec 1029 54 1828
spec 974 55 1829
spec 900 59 1830
spec 831 60 1831
spec 764 61 1832
+ 1 5
* 1834 1834
+ 1835 1
+ 0 1836
* 1837 1837
+ 1838 0
+ 668 1839
* 1840 1840
+ 1841 668
+ 17 922
* 1843 1843
+ 1844 17
+ 10 1845
* 1846 1846
+ 1847 10
+ 1842 1848
* 1849 1849
+ 1850 1842
= 1851 143
imp 1852 85
all 1853
imp 1854 85
imp 1855 85
all 1856
imp 1857 85
imp 1858 85
all 1859
imp 1860 85
imp 1861 85
all 1862
imp 1863 85
imp 1864 85
all 1865
imp 1866 85
imp 1867 85
all 1868
imp 1869 85
imp 1870 85
all 1871
imp 1872 85
imp 1873 85
all 1874
imp 1875 85
imp 1876 85
all 1877
imp 1878 85
+ 43 721
* 1880 1880
+ 1881 43
+ 250 1882
* 1883 1883
+ 1884 250
+ 928 1885
* 1886 1886
+ 1887 928
s 1888
+ 1889 61
= 1890 176
imp 1891 85
all 1892
imp 1893 85
+ 181 1888
= 59 1895
imp 1896 85
all 1897
imp 1898 85
imp 1899 85
imp 1894 1900
imp 1901 85
s 975
+ 1903 61
= 1904 194
imp 1905 85
all 1906
imp 1907 85
+ 199 975
= 59 1909
imp 1910 85
all 1911
imp 1912 85
imp 1913 85
imp 1908 1914
imp 1915 85
imp 1916 360
imp 1917 85
imp 1918 85
imp 1902 1919
imp 1920 85
imp 1921 85
imp 1879 1922
imp 1923 85
imp 1924 85
all 1925
imp 1926 85
imp 1927 85
all 1928
imp 1929 85
imp 1930 85
all 1931
imp 1932 85
+ 1439 1108
* 1934 1934
+ 1935 1439
= 1936 143
imp 1937 85
all 1938
imp 1939 85
imp 1940 85
all 1941
imp 1942 85
imp 1943 85
all 1944
imp 1945 85
imp 1946 85
all 1947
imp 1948 85
imp 1949 85
all 1950
imp 1951 85
imp 1952 85
all 1953
imp 1954 85
imp 1955 85
all 1956
imp 1957 85
imp 1958 85
all 1959
imp 1960 85
imp 1961 85
all 1962
imp 1963 85
s 919
+ 1965 61
= 1966 176
imp 1967 85
all 1968
imp 1969 85
+ 181 919
= 59 1971
imp 1972 85
all 1973
imp 1974 85
imp 1975 85
imp 1970 1976
imp 1977 85
imp 1978 1919
imp 1979 85
imp 1980 85
imp 1964 1981
imp 1982 85
imp 1983 85
all 1984
imp 1985 85
imp 1986 85
all 1987
imp 1988 85
imp 1989 85
all 1990
imp 1991 85
+ 1502 1173
* 1993 1993
+ 1994 1502
= 1995 143
imp 1996 85
all 1997
imp 1998 85
imp 1999 85
all 2000
imp 2001 85
imp 2002 85
all 2003
imp 2004 85
imp 2005 85
all 2006
imp 2007 85
imp 2008 85
all 2009
imp 2010 85
imp 2011 85
all 2012
imp 2013 85
imp 2014 85
all 2015
imp 2016 85
imp 2017 85
all 2018
imp 2019 85
imp 2020 85
all 2021
imp 2022 85
s 987
+ 2024 61
= 2025 176
imp 2026 85
all 2027
imp 2028 85
+ 181 987
= 59 2030
imp 2031 85
all 2032
imp 2033 85
imp 2034 85
imp 2029 2035
imp 2036 85
s 1030
+ 2038 61
= 2039 194
imp 2040 85
all 2041
imp 2042 85
+ 199 1030
= 59 2044
imp 2045 85
all 2046
imp 2047 85
imp 2048 85
imp 2043 2049
imp 2050 85
imp 2051 360
imp 2052 85
imp 2053 85
imp 2037 2054
imp 2055 85
imp 2056 85
imp 2023 2057
imp 2058 85
imp 2059 85
all 2060
imp 2061 85
imp 2062 85
all 2063
imp 2064 85
imp 2065 85
all 2066
imp 2067 85
imp 419 2054
imp 2069 85
imp 2070 85
imp 405 2071
imp 2072 85
imp 2073 85
all 2074
imp 2075 85
imp 2076 85
all 2077
imp 2078 85
imp 2079 85
all 2080
imp 2081 85
= 706 61
imp 2082 2083
imp 2068 2084
s 1099
+ 2086 61
= 2087 194
imp 2088 85
all 2089
imp 2090 85
+ 199 1099
= 59 2092
imp 2093 85
all 2094
imp 2095 85
imp 2096 85
imp 2091 2097
imp 2098 85
imp 2099 360
imp 2100 85
imp 2101 85
imp 189 2102
imp 2103 85
imp 2104 85
imp 171 2105
imp 2106 85
imp 2107 85
all 2108
imp 2109 85
imp 2110 85
all 2111
imp 2112 85
imp 2113 85
all 2114
imp 2115 85
imp 419 2102
imp 2117 85
imp 2118 85
imp 405 2119
imp 2120 85
imp 2121 85
all 2122
imp 2123 85
imp 2124 85
all 2125
imp 2126 85
imp 2127 85
all 2128
imp 2129 85
imp 2130 434
imp 2116 2131
all 2132
spec 438 679 526
spec 2133 677 2134
spec 2085 73 2135
mp 1992 2136 526
mp 1933 2137 526
mp 678 1833 2138
mp 523 650 2139
intro 2140
= 677 36
+ 458 0
* 2143 2143
+ 2144 458
+ 1 1179
* 2146 2146
+ 2147 1
+ 2145 2148
* 2149 2149
+ 2150 2145
+ 22 61
* 2152 2152
+ 2153 22
+ 18 2154
* 2155 2155
+ 2156 18
+ 1045 2157
* 2158 2158
+ 2159 1045
+ 2151 2160
* 2161 2161
+ 2162 2151
= 706 2163
= 679 458
imp 455 737
imp 2166 85
imp 2167 85
imp 453 2168
imp 2169 85
imp 2170 85
imp 451 2171
imp 2172 85
imp 2173 85
imp 449 2174
imp 2175 85
imp 2176 85
imp 447 2177
imp 2178 85
imp 2179 85
imp 445 2180
imp 2181 85
imp 2182 85
imp 443 2183
imp 2184 85
imp 2185 85
imp 441 2186
imp 2187 85
imp 2188 85
imp 2165 2189
imp 2190 85
imp 2164 2191
+ 17 64
* 2193 2193
+ 2194 17
+ 10 2195
* 2196 2196
+ 2197 10
+ 1842 2198
* 2199 2199
+ 2200 1842
= 789 2201
= 765 456
imp 451 806
imp 2204 85
imp 2205 85
imp 449 2206
imp 2207 85
imp 2208 85
imp 447 2209
imp 2210 85
imp 2211 85
imp 445 2212
imp 2213 85
imp 2214 85
imp 443 2215
imp 2216 85
imp 2217 85
imp 441 2218
imp 2219 85
imp 2220 85
imp 2165 2221
imp 2222 85
imp 2223 85
imp 2203 2224
imp 2225 85
imp 2202 2226
all 2227
+ 458 4
* 2229 2229
+ 2230 458
+ 697 2231
* 2232 2232
+ 2233 697
+ 1179 67
* 2235 2235
+ 2236 1179
+ 2234 2237
* 2238 2238
+ 2239 2234
= 850 2240
= 832 454
imp 447 877
imp 2243 85
imp 2244 85
imp 445 2245
imp 2246 85
imp 2247 85
imp 443 2248
imp 2249 85
imp 2250 85
imp 441 2251
imp 2252 85
imp 2253 85
imp 2165 2254
imp 2255 85
imp 2256 85
imp 2203 2257
imp 2258 85
imp 2259 85
imp 2242 2260
imp 2261 85
imp 2241 2262
all 2263
all 2264
+ 456 2145
* 2266 2266
+ 2267 456
+ 780 2268
* 2269 2269
+ 2270 780
+ 1 55
* 2272 2272
+ 2273 1
+ 2274 67
* 2275 2275
+ 2276 2274
+ 2271 2277
* 2278 2278
+ 2279 2271
= 919 2280
= 901 452
imp 443 953
imp 2283 85
imp 2284 85
imp 441 2285
imp 2286 85
imp 2287 85
imp 2165 2288
imp 2289 85
imp 2290 85
imp 2203 2291
imp 2292 85
imp 2293 85
imp 2242 2294
imp 2295 85
imp 2296 85
imp 2282 2297
imp 2298 85
imp 2281 2299
all 2300
all 2301
all 2302
+ 674 70
* 2304 2304
+ 2305 674
= 987 2306
= 975 450
imp 2165 1010
imp 2309 85
imp 2310 85
imp 2203 2311
imp 2312 85
imp 2313 85
imp 2242 2314
imp 2315 85
imp 2316 85
imp 2282 2317
imp 2318 85
imp 2319 85
imp 2308 2320
imp 2321 85
imp 2307 2322
all 2323
all 2324
all 2325
all 2326
+ 454 44
* 2328 2328
+ 2329 454
+ 452 2330
* 2331 2331
+ 2332 452
+ 694 2333
* 2334 2334
+ 2335 694
+ 2336 70
* 2337 2337
+ 2338 2336
= 1042 2339
= 1030 448
imp 2242 1081
imp 2342 85
imp 2343 85
imp 2282 2344
imp 2345 85
imp 2346 85
imp 2308 2347
imp 2348 85
imp 2349 85
imp 2341 2350
imp 2351 85
imp 2340 2352
all 2353
all 2354
all 2355
all 2356
all 2357
+ 450 47
* 2359 2359
+ 2360 450
+ 656 2361
* 2362 2362
+ 2363 656
+ 2364 70
* 2365 2365
+ 2366 2364
= 1111 2367
= 1099 446
imp 2308 1148
imp 2370 85
imp 2371 85
imp 2341 2372
imp 2373 85
imp 2374 85
imp 2369 2375
imp 2376 85
imp 2368 2377
all 2378
all 2379
all 2380
all 2381
all 2382
all 2383
+ 685 50
* 2385 2385
+ 2386 685
+ 2387 70
* 2388 2388
+ 2389 2387
= 1176 2390
= 1164 444
imp 2369 1217
imp 2393 85
imp 2394 85
imp 2392 2395
imp 2396 85
imp 2391 2397
all 2398
all 2399
all 2400
all 2401
all 2402
all 2403
all 2404
+ 442 38
* 2406 2406
+ 2407 442
+ 2408 50
* 2409 2409
+ 2410 2408
+ 2411 70
* 2412 2412
+ 2413 2411
= 1243 2414
= 1231 442
imp 2416 1288
imp 2417 85
imp 2415 2418
all 2419
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
all 2426
spec 1360 0 1823
spec 2427 1 2428
spec 2405 5 2429
spec 2384 6 2430
spec 2358 7 2431
spec 2327 17 2432
spec 2303 18 2433
spec 2265 22 2434
spec 2228 23 2435
spec 2192 24 2436
= 789 143
imp 2438 85
all 2439
imp 2440 85
imp 2441 85
all 2442
imp 2443 85
imp 2444 85
all 2445
imp 2446 85
imp 2447 85
all 2448
imp 2449 85
imp 2450 85
all 2451
imp 2452 85
imp 2453 85
all 2454
imp 2455 85
imp 2456 85
all 2457
imp 2458 85
imp 2459 85
all 2460
imp 2461 85
imp 2462 85
all 2463
imp 2464 85
+ 6 1045
* 2466 2466
+ 2467 6
+ 1836 2468
* 2469 2469
+ 2470 1836
+ 2271 2471
* 2472 2472
+ 2473 2271
s 2474
+ 2475 61
= 2476 176
imp 2477 85
all 2478
imp 2479 85
+ 181 2474
= 59 2481
imp 2482 85
all 2483
imp 2484 85
imp 2485 85
imp 2480 2486
imp 2487 85
imp 2488 1919
imp 2489 85
imp 2490 85
imp 2465 2491
imp 2492 85
imp 2493 85
all 2494
imp 2495 85
imp 2496 85
all 2497
imp 2498 85
imp 2499 85
all 2500
imp 2501 85
spec 2085 36 2135
mp 1992 2503 526
mp 2502 2504 526
mp 2142 2437 2505
mp 486 2141 2506
intro 2507
= 17 268
= 18 292
imp 2510 312
imp 2511 85
imp 2512 85
imp 2509 2513
imp 2514 85
imp 2515 85
all 2516
imp 2517 85
imp 2518 85
all 2519
imp 2520 85
imp 2521 85
all 2522
imp 2523 85
imp 2524 85
all 2525
imp 2526 85
imp 2527 85
all 2528
imp 2529 85
imp 2530 85
all 2531
imp 2532 85
imp 2533 85
all 2534
imp 2535 85
imp 2536 85
all 2537
imp 2538 85
imp 2539 85
all 2540
imp 2541 85
imp 2542 85
all 2543
imp 2544 85
imp 2545 85
all 2546
imp 2547 85
imp 2548 85
all 2549
imp 2550 85
= 173 194
imp 2552 85
all 2553
imp 2554 85
+ 199 44
= 59 2556
imp 2557 85
all 2558
imp 2559 85
imp 2560 85
imp 2555 2561
imp 2562 85
imp 2563 360
imp 2564 85
imp 2565 85
imp 419 2566
imp 2567 85
imp 2568 85
imp 405 2569
imp 2570 85
imp 2571 85
all 2572
imp 2573 85
imp 2574 85
all 2575
imp 2576 85
imp 2577 85
all 2578
imp 2579 85
imp 433 2580
imp 2551 2581
all 2582
all 2583
all 2584
imp 439 85
imp 2585 2586
imp 2580 433
imp 2551 2588
all 2589
all 2590
all 2591
imp 2587 85
imp 2593 85
imp 2592 2594
= 24 143
imp 2596 85
all 2597
imp 2598 85
imp 2599 85
all 2600
imp 2601 85
imp 2602 85
all 2603
imp 2604 85
imp 2605 85
all 2606
imp 2607 85
imp 2608 85
all 2609
imp 2610 85
imp 2611 85
all 2612
imp 2613 85
imp 2614 85
all 2615
imp 2616 85
imp 2617 85
all 2618
imp 2619 85
imp 2620 85
all 2621
imp 2622 85
imp 2580 434
imp 2623 2624
all 2625
all 2626
imp 2595 85
imp 2628 85
imp 2627 2629
= 37 143
imp 2631 85
all 2632
imp 2633 85
imp 2634 85
all 2635
imp 2636 85
imp 2637 85
all 2638
imp 2639 85
imp 2640 85
all 2641
imp 2642 85
imp 2643 85
all 2644
imp 2645 85
imp 2646 85
all 2647
imp 2648 85
imp 2649 85
all 2650
imp 2651 85
imp 2652 85
all 2653
imp 2654 85
imp 2655 85
all 2656
imp 2657 85
= 407 194
imp 2659 85
all 2660
imp 2661 85
+ 199 54
= 59 2663
imp 2664 85
all 2665
imp 2666 85
imp 2667 85
imp 2662 2668
imp 2669 85
imp 2670 360
imp 2671 85
imp 2672 85
imp 419 2673
imp 2674 85
imp 2675 85
imp 405 2676
imp 2677 85
imp 2678 85
all 2679
imp 2680 85
imp 2681 85
all 2682
imp 2683 85
imp 2684 85
all 2685
imp 2686 85
imp 2658 2687
all 2688
imp 2630 85
imp 2690 85
imp 2689 2691
= 2474 268
* 18 456
+ 5 2694
+ 22 2695
* 2696 2696
+ 2697 22
* 18 454
+ 6 2699
* 18 0
+ 7 2701
* 18 458
+ 17 2703
+ 2702 2704
* 2705 2705
+ 2706 2702
+ 2700 2707
* 2708 2708
+ 2709 2700
+ 2698 2710
* 2711 2711
+ 2712 2698
+ 2713 2271
* 2714 2714
+ 2715 2713
= 2716 292
imp 2717 312
imp 2718 85
imp 2719 85
imp 2693 2720
imp 2721 85
imp 2722 85
all 2723
imp 2724 85
imp 2725 85
all 2726
imp 2727 85
imp 2728 85
all 2729
imp 2730 85
imp 2731 85
all 2732
imp 2733 85
imp 2734 85
all 2735
imp 2736 85
imp 2737 85
all 2738
imp 2739 85
imp 2740 85
all 2741
imp 2742 85
imp 2743 85
all 2744
imp 2745 85
imp 2746 85
all 2747
imp 2748 85
imp 2749 85
all 2750
imp 2751 85
imp 2752 85
all 2753
imp 2754 85
imp 2755 85
all 2756
imp 2757 85
imp 308 2758
imp 298 2759
all 2760
all 2761
all 2762
all 2763
all 2764
all 2765
all 2766
all 2767
all 2768
all 2769
all 2770
all 2771
imp 2692 85
imp 2773 85
imp 2772 2774
+ 134 5
* 2776 2776
+ 2777 134
+ 2778 2468
* 2779 2779
+ 2780 2778
+ 2781 928
* 2782 2782
+ 2783 2781
= 2784 143
imp 2785 85
all 2786
imp 2787 85
imp 2788 85
all 2789
imp 2790 85
imp 2791 85
all 2792
imp 2793 85
imp 2794 85
all 2795
imp 2796 85
imp 2797 85
all 2798
imp 2799 85
imp 2800 85
all 2801
imp 2802 85
imp 2803 85
all 2804
imp 2805 85
imp 2806 85
all 2807
imp 2808 85
imp 2809 85
all 2810
imp 2811 85
all 2812
all 2813
all 2814
all 2815
all 2816
all 2817
all 2818
all 2819
all 2820
imp 2775 85
imp 2822 85
imp 2821 2823
imp 2824 85
imp 2825 85
imp 133 2826
* 406 60
s 2828
= 208 2829
imp 2830 85
all 2831
imp 2832 85
* 61 2829
+ 2834 55
= 59 2835
imp 2836 85
all 2837
imp 2838 85
imp 2839 85
imp 2833 2840
imp 2841 85
= 214 43
imp 2843 85
all 2844
imp 2845 85
* 213 42
s 2847
= 232 2848
imp 2849 85
all 2850
imp 2851 85
* 61 2848
+ 2853 60
= 38 2854
imp 2855 85
all 2856
imp 2857 85
imp 2858 85
imp 2852 2859
imp 2860 85
* 213 55
s 2862
= 232 2863
imp 2864 85
all 2865
imp 2866 85
* 61 2863
+ 2868 60
= 54 2869
imp 2870 85
all 2871
imp 2872 85
imp 2873 85
imp 2867 2874
imp 2875 85
imp 2861 2876
imp 2846 2877
all 2878
all 2879
imp 2880 85
imp 2842 2881
imp 2882 85
imp 2883 85
all 2884
imp 2885 85
imp 2886 85
all 2887
imp 2888 85
all 2889
all 2890
all 2891
all 2892
imp 2827 85
imp 2894 85
imp 2893 2895
mp 2894 526 526
intro 2897
intro 2898
mp 2896 526 2899
intro 2900
dne 2901
mp 2825 526 526
intro 2903
intro 2904
mp 2827 2902 2905
intro 2906
dne 2907
mp 2822 526 526
intro 2909
intro 2910
mp 2824 2908 2911
intro 2912
dne 2913
mp 2773 526 526
intro 2915
intro 2916
mp 2775 2914 2917
intro 2918
dne 2919
mp 2690 526 526
intro 2921
intro 2922
mp 2692 2920 2923
intro 2924
dne 2925
mp 2628 526 526
intro 2927
intro 2928
mp 2630 2926 2929
intro 2930
dne 2931
mp 2593 526 526
intro 2933
intro 2934
mp 2595 2932 2935
intro 2936
dne 2937
mp 439 526 526
intro 2939
intro 2940
mp 2587 2938 2941
intro 2942
dne 2943
mp 439 2508 2944
intro 2945
mp 133 526 526
intro 2947
intro 2948
mp 2827 2902 2949
intro 2950
dne 2951
mp 133 2946 2952
intro 2953
intro 2954
intro 2955
gen 2956
gen 2957
gen 2958
gen 2959
gen 2960
gen 2961
gen 2962
gen 2963
gen 2964
gen 2965
gen 2966
gen 2967
gen 2968
gen 2969
gen 2970
gen 2971
gen 2972
gen 2973
gen 2974
gen 2975
gen 2976
gen 2977
gen 2978
gen 2979
gen 2980
gen 2981
gen 2982
gen 2983
gen 2984
gen 2985
gen 2986
intro 2987"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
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
