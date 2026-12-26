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
imp 870 10"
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
+ 51 1
= 266 6
imp 267 89
all 268
imp 269 89
all 270
= 266 17
imp 272 89
all 273
imp 274 89
= 266 5
imp 276 89
all 277
imp 278 89
= 266 69
imp 280 89
all 281
imp 282 89
imp 279 283
imp 275 284
all 285
all 286
* 118 1
= 288 17
imp 289 89
all 290
imp 291 89
= 288 69
imp 293 89
all 294
imp 295 89
imp 292 296
all 297
all 298
all 299
imp 179 114
all 301
all 302
= 25 69
imp 304 89
all 305
imp 306 89
imp 279 307
all 308
all 309
= 8 118
imp 311 89
all 312
imp 313 89
= 59 17
imp 315 89
all 316
imp 317 89
imp 314 318
imp 279 319
all 320
imp 127 89
imp 321 322
imp 323 89
imp 324 89
imp 279 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
all 331
s 118
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 17
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 346 89
all 347
imp 348 89
all 349
all 350
* 174 118
s 352
= 7 353
imp 354 89
all 355
imp 356 89
* 353 1
+ 358 5
= 359 133
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
* 1 353
+ 367 5
= 133 368
imp 369 89
all 370
imp 371 89
imp 372 89
imp 357 373
imp 374 89
imp 366 375
all 376
all 377
all 378
all 379
imp 375 89
all 381
imp 382 89
all 383
all 384
all 385
imp 279 203
all 387
* 5 5
* 5 389
s 390
= 58 391
imp 392 89
all 393
imp 394 89
imp 279 395
all 396
* 118 17
* 398 59
* 154 70
= 399 400
all 401
all 402
all 403
all 404
= 266 133
imp 406 89
all 407
imp 408 89
= 8 133
imp 410 89
all 411
imp 412 89
v n5
= 59 414
imp 415 89
all 416
imp 417 89
imp 413 418
imp 279 419
all 420
= 25 118
imp 422 89
all 423
imp 424 89
= 7 17
imp 426 89
all 427
imp 428 89
* 174 414
s 430
* 431 5
* 333 414
s 433
* 434 1
s 435
= 432 436
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 429 443
imp 425 444
imp 421 445
imp 409 446
all 447
all 448
all 449
all 450
s 70
* 5 452
+ 453 1
* 17 454
s 455
s 69
* 457 452
= 456 458
all 459
all 460
all 461
= 59 118
imp 463 89
all 464
imp 465 89
imp 210 466
imp 279 467
all 468
= 7 118
imp 470 89
all 471
imp 472 89
* 6 133
s 474
* 475 1
* 333 133
s 477
* 478 17
s 479
= 476 480
imp 481 89
all 482
imp 483 89
imp 473 484
all 485
imp 486 89
all 487
imp 488 89
imp 469 489
imp 275 490
all 491
all 492
s 338
+ 398 5
* 494 495
+ 17 496
* 1 495
+ 498 17
* 499 333
+ 500 5
= 497 501
all 502
all 503
all 504
all 505
= 175 478
imp 507 89
all 508
imp 509 89
* 1 478
+ 511 17
= 414 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
* 478 1
= 520 5
imp 521 89
all 522
imp 523 89
+ 414 5
= 525 512
imp 526 89
all 527
imp 528 89
imp 529 89
imp 510 530
imp 531 89
imp 524 532
imp 519 533
all 534
all 535
all 536
all 537
all 538
= 266 118
imp 540 89
all 541
imp 542 89
= 59 133
imp 544 89
all 545
imp 546 89
imp 314 547
imp 279 548
all 549
= 5 512
imp 551 89
all 552
imp 553 89
imp 554 89
imp 510 555
imp 556 89
= 175 414
imp 558 89
all 559
imp 560 89
v n6
* 174 562
s 563
= 7 564
imp 565 89
all 566
imp 567 89
v n7
* 1 564
+ 570 5
= 569 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 568 576
imp 577 89
= 118 571
imp 579 89
all 580
imp 581 89
imp 582 89
imp 568 583
imp 584 89
imp 578 585
imp 561 586
all 587
all 588
imp 589 89
imp 557 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 314 595
imp 550 596
imp 543 597
all 598
all 599
all 600
all 601
imp 375 413
all 603
all 604
all 605
all 606
imp 206 429
all 608
all 609
s 133
+ 611 1
s 414
= 612 613
imp 614 89
all 615
imp 616 89
* 611 5
+ 618 118
= 619 414
* 611 1
+ 621 17
= 622 414
imp 623 210
imp 620 624
imp 617 625
all 626
all 627
all 628
all 629
all 630
all 631
= 175 333
imp 633 89
all 634
imp 635 89
+ 338 17
= 637 133
imp 638 89
all 639
imp 640 89
imp 641 89
imp 636 642
imp 643 89
= 339 133
imp 645 89
all 646
imp 647 89
imp 648 89
imp 337 649
imp 650 89
imp 651 110
imp 644 652
all 653
all 654
all 655
all 656
imp 375 366
all 658
all 659
all 660
all 661
= 7 478
imp 663 89
all 664
imp 665 89
+ 511 5
= 414 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 666 672
imp 673 89
imp 674 110
imp 519 675
all 676
all 677
all 678
all 679
all 680
= 134 5
imp 682 89
all 683
imp 684 89
* 174 133
s 686
= 7 687
imp 688 89
all 689
imp 690 89
* 1 687
+ 692 5
= 118 693
imp 694 89
all 695
imp 696 89
imp 697 89
imp 691 698
imp 699 89
imp 578 700
imp 561 701
all 702
all 703
imp 704 89
all 705
imp 706 89
imp 685 707
imp 321 708
imp 279 709
all 710
all 711
all 712
all 713
+ 333 1
s 618
= 715 716
imp 717 89
all 718
imp 719 89
* 1 716
+ 721 118
= 17 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 720 727
imp 728 89
= 175 562
imp 730 89
all 731
imp 732 89
* 174 569
s 734
= 7 735
imp 736 89
all 737
imp 738 89
v n8
* 1 735
+ 741 5
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 739 747
imp 748 89
imp 749 375
imp 733 750
all 751
all 752
imp 753 89
imp 729 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
all 762
all 763
all 764
all 765
v n19
v n18
+ 767 768
* 769 769
+ 770 767
v n17
v n16
v n15
+ 773 774
* 775 775
+ 776 773
+ 772 777
* 778 778
+ 779 772
+ 771 780
* 781 781
+ 782 771
v n14
v n13
+ 784 785
* 786 786
+ 787 784
v n12
v n11
v n10
+ 790 791
* 792 792
+ 793 790
+ 789 794
* 795 795
+ 796 789
+ 788 797
* 798 798
+ 799 788
+ 783 800
* 801 801
+ 802 783
v n9
+ 804 740
* 805 805
+ 806 804
+ 562 414
* 808 808
+ 809 562
+ 569 810
* 811 811
+ 812 569
+ 807 813
* 814 814
+ 815 807
+ 17 248
* 817 817
+ 818 17
+ 230 819
* 820 820
+ 821 230
+ 816 822
* 823 823
+ 824 816
= 803 825
= 767 804
= 768 740
= 772 569
= 773 562
= 774 414
= 784 133
= 785 118
= 789 17
= 790 5
= 791 1
imp 836 89
imp 835 837
imp 838 89
imp 839 89
imp 834 840
imp 841 89
imp 842 89
imp 833 843
imp 844 89
imp 845 89
imp 832 846
imp 847 89
imp 848 89
imp 831 849
imp 850 89
imp 851 89
imp 830 852
imp 853 89
imp 854 89
imp 829 855
imp 856 89
imp 857 89
imp 828 858
imp 859 89
imp 860 89
imp 827 861
imp 862 89
imp 826 863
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
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
+ 0 772
* 885 885
+ 886 0
+ 774 784
* 888 888
+ 889 774
+ 773 890
* 891 891
+ 892 773
+ 887 893
* 894 894
+ 895 887
+ 785 789
* 897 897
+ 898 785
+ 791 804
* 900 900
+ 901 791
+ 790 902
* 903 903
+ 904 790
+ 899 905
* 906 906
+ 907 899
+ 896 908
* 909 909
+ 910 896
+ 0 740
* 912 912
+ 913 0
+ 914 813
* 915 915
+ 916 914
+ 917 822
* 918 918
+ 919 917
= 911 920
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
all 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
= 266 789
imp 958 89
all 959
imp 960 89
= 7 789
imp 962 89
all 963
imp 964 89
* 790 5
+ 966 1
= 967 562
imp 968 89
imp 965 969
imp 970 89
v n23
v n22
+ 972 973
* 974 974
+ 975 972
v n21
v n20
+ 978 767
* 979 979
+ 980 978
+ 977 981
* 982 982
+ 983 977
+ 976 984
* 985 985
+ 986 976
+ 768 772
* 988 988
+ 989 768
+ 990 893
* 991 991
+ 992 990
+ 987 993
* 994 994
+ 995 987
+ 740 569
* 997 997
+ 998 740
+ 804 999
* 1000 1000
+ 1001 804
+ 794 1002
* 1003 1003
+ 1004 794
+ 133 246
* 1006 1006
+ 1007 133
+ 810 1008
* 1009 1009
+ 1010 810
+ 1005 1011
* 1012 1012
+ 1013 1005
= 996 1014
* 785 977
+ 772 1016
+ 789 1017
* 1018 1018
+ 1019 789
* 785 973
+ 773 1021
* 785 767
+ 774 1023
* 785 978
+ 784 1025
+ 1024 1026
* 1027 1027
+ 1028 1024
+ 1022 1029
* 1030 1030
+ 1031 1022
+ 1020 1032
* 1033 1033
+ 1034 1020
+ 1035 987
* 1036 1036
+ 1037 1035
* 5 804
+ 414 1039
+ 1 1040
* 1041 1041
+ 1042 1
* 5 791
+ 133 1044
* 5 569
+ 118 1046
* 5 740
+ 17 1048
+ 1047 1049
* 1050 1050
+ 1051 1047
+ 1045 1052
* 1053 1053
+ 1054 1045
+ 1043 1055
* 1056 1056
+ 1057 1043
+ 1058 1005
* 1059 1059
+ 1060 1058
= 1038 1061
imp 971 89
imp 961 1063
imp 1064 89
imp 1065 89
imp 1062 1066
imp 1067 89
imp 1068 89
imp 1015 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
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
imp 1104 89
all 1105
imp 1106 89
imp 971 1107
imp 961 1108
all 1109
all 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
all 1117
all 1118
all 1119
all 1120
= 804 920
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
= 790 920
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 51 5
s 1178
= 715 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 118
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
= 715 0
imp 1193 89
all 1194
imp 1195 89
s 333
* 1197 133
s 1198
= 175 1199
imp 1200 89
all 1201
imp 1202 89
* 1 1199
+ 1204 17
= 414 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1203 1210
imp 1211 89
= 785 1014
= 789 1061
imp 1214 1066
imp 1215 89
imp 1216 89
imp 1213 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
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
imp 674 1255
imp 1212 1256
imp 1196 1257
all 1258
all 1259
all 1260
imp 1261 89
imp 1192 1262
imp 1263 89
imp 1264 89
imp 1192 1265
imp 1266 89
imp 1267 89
imp 1177 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1149 1276
all 1277
= 789 920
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
= 612 1179
imp 1307 89
all 1308
imp 1309 89
+ 1184 133
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
* 333 5
s 1319
= 612 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 133
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
= 715 562
imp 1334 89
all 1335
imp 1336 89
imp 1337 1257
all 1338
all 1339
all 1340
imp 1341 89
imp 1333 1342
imp 1343 89
imp 1344 89
imp 1318 1345
imp 1346 89
imp 1347 89
imp 1306 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1149 1359
all 1360
= 791 920
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1255 89
imp 1389 1390
all 1391
all 1392
+ 613 1
= 1394 1320
imp 1395 89
all 1396
imp 1397 89
+ 1325 414
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1398 1404
imp 1405 89
imp 1406 1342
imp 1407 89
imp 1408 89
imp 1318 1409
imp 1410 89
imp 1411 89
imp 1306 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 37
imp 1177 1421
all 1422
all 1423
all 1424
imp 1420 89
all 1426
imp 1427 89
imp 1428 110
imp 1389 1429
all 1430
all 1431
= 774 1014
= 784 1061
imp 1434 1066
imp 1435 89
imp 1436 89
imp 1433 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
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
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
s 562
+ 1476 1
* 1197 5
s 1478
= 1477 1479
imp 1480 89
all 1481
imp 1482 89
* 1 1479
+ 1484 562
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1483 1490
imp 1491 89
= 715 1476
imp 1493 89
all 1494
imp 1495 89
imp 1496 1257
all 1497
all 1498
all 1499
imp 1500 89
imp 1492 1501
imp 1502 89
imp 1503 89
imp 1318 1504
imp 1505 89
imp 1506 89
imp 1306 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1420 1515
imp 1475 1516
all 1517
all 1518
all 1519
all 1520
= 784 1014
= 785 1061
imp 1523 1066
imp 1524 89
imp 1525 89
imp 1522 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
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
= 1477 1320
imp 1565 89
all 1566
imp 1567 89
+ 1325 562
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1568 1574
imp 1575 89
imp 1576 1342
imp 1577 89
imp 1578 89
imp 1318 1579
imp 1580 89
imp 1581 89
imp 1306 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1428 1593
imp 1564 1594
all 1595
all 1596
all 1597
= 1394 1479
imp 1599 89
all 1600
imp 1601 89
+ 1484 414
= 17 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1602 1608
imp 1609 89
imp 1610 1501
imp 1611 89
imp 1612 89
imp 1318 1613
imp 1614 89
imp 1615 89
imp 1306 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1433 1217
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
= 785 920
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
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
= 1394 1179
imp 1691 89
all 1692
imp 1693 89
+ 1184 414
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
= 715 569
imp 1703 89
all 1704
imp 1705 89
imp 1706 1257
all 1707
all 1708
all 1709
imp 1710 89
imp 729 1711
imp 1712 89
imp 1713 89
imp 1702 1714
imp 1715 89
imp 1716 89
imp 1690 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1662 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1624 1731
all 1732
all 1733
all 1734
= 715 414
imp 1736 89
all 1737
imp 1738 89
* 133 118
+ 1740 17
= 1741 414
imp 1742 89
imp 1739 1743
imp 1744 89
= 7 414
imp 1746 89
all 1747
imp 1748 89
* 133 5
+ 1750 1
= 1751 414
imp 1752 89
imp 1749 1753
imp 1754 89
imp 1755 260
imp 1745 1756
all 1757
all 1758
all 1759
all 1760
all 1761
all 1762
imp 1522 1217
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 110
imp 1564 1802
all 1803
all 1804
all 1805
imp 1318 1262
imp 1807 89
imp 1808 89
imp 1192 1809
imp 1810 89
imp 1811 89
imp 1177 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1389
all 1821
all 1822
imp 1593 1428
imp 1564 1824
all 1825
all 1826
all 1827
imp 1820 110
all 1829
all 1830
* 1476 5
s 1832
= 1394 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 414
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
= 715 804
imp 1847 89
all 1848
imp 1849 89
imp 1850 1257
all 1851
all 1852
all 1853
imp 1854 89
imp 1846 1855
imp 1856 89
imp 1857 89
imp 1318 1858
imp 1859 89
imp 1860 89
imp 1306 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1593 110
imp 1869 1870
all 1871
all 1872
all 1873
all 1874
imp 1702 1579
imp 1876 89
imp 1877 89
imp 1690 1878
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
imp 1889 1870
all 1890
all 1891
all 1892
imp 1893 89
imp 1828 1894
imp 1895 89
imp 1896 89
imp 1598 1897
imp 1898 89
imp 1899 89
imp 1432 1900
imp 1901 89
imp 1902 89
imp 1361 1903
imp 1904 89
imp 1905 89
imp 1121 1906
imp 1907 89
imp 1908 89
imp 957 1909
imp 1910 89
imp 1911 89
imp 884 1912
imp 1913 89
hyp
mp 766 1915 1915
mp 884 1915 1915
mp 957 1915 1915
mp 1121 1915 1915
mp 1361 1915 1915
mp 1432 1915 1915
mp 1598 1915 1915
mp 1828 1915 1915
mp 1893 1923 1915
intro 1924
mp 1896 1922 1925
intro 1926
mp 1899 1921 1927
intro 1928
mp 1902 1920 1929
intro 1930
mp 1905 1919 1931
intro 1932
mp 1908 1918 1933
intro 1934
mp 1911 1917 1935
intro 1936
mp 1914 1916 1937
intro 1938
intro 1939
s 569
+ 1941 1
= 1942 1320
imp 1943 89
all 1944
imp 1945 89
+ 1325 569
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 1342
imp 1955 89
imp 1956 89
imp 1702 1957
imp 1958 89
imp 1959 89
imp 1690 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 784 920
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 1477 1179
imp 2000 89
all 2001
imp 2002 89
+ 1184 562
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
= 1942 716
imp 2012 89
all 2013
imp 2014 89
+ 721 569
= 17 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 2015 2021
imp 2022 89
imp 2023 1711
imp 2024 89
imp 2025 89
imp 2011 2026
imp 2027 89
imp 2028 89
imp 1999 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
s 740
+ 2038 1
= 2039 1320
imp 2040 89
all 2041
imp 2042 89
+ 1325 740
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2051 1342
imp 2052 89
imp 2053 89
imp 1318 2054
imp 2055 89
imp 2056 89
imp 1306 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
= 118 1
imp 2068 2069
imp 2037 2070
* 613 5
s 2072
= 2039 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 740
= 17 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
= 715 740
imp 2087 89
all 2088
imp 2089 89
imp 2090 1257
all 2091
all 2092
all 2093
imp 2094 89
imp 2086 2095
imp 2096 89
imp 2097 89
imp 1318 2098
imp 2099 89
imp 2100 89
imp 1306 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
s 804
+ 2110 1
= 2111 1320
imp 2112 89
all 2113
imp 2114 89
+ 1325 804
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2123 1342
imp 2124 89
imp 2125 89
imp 1318 2126
imp 2127 89
imp 2128 89
imp 1306 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 110
imp 2109 2141
all 2142
spec 1874 1 1915
spec 1873 118 2144
spec 2143 17 2145
spec 2071 5 2146
mp 1886 2147 1915
mp 1971 2148 1915
mp 37 1915 2149
intro 2150
gen 2151
mp 1888 1915 2152
intro 2153
dne 2154
intro 2155
intro 2156
gen 2157
gen 2158
gen 2159
mp 1893 1940 2160
intro 2161
s 1476
* 2163 5
s 2164
= 1394 2165
imp 2166 89
all 2167
imp 2168 89
* 1 2165
+ 2170 414
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2169 2176
imp 2177 89
= 715 2110
imp 2179 89
all 2180
imp 2181 89
imp 2182 1257
all 2183
all 2184
all 2185
imp 2186 89
imp 2178 2187
imp 2188 89
imp 2189 89
imp 1318 2190
imp 2191 89
imp 2192 89
imp 1306 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 1870
all 2202
all 2203
all 2204
imp 1874 2205
all 2206
imp 1702 1262
imp 2208 89
imp 2209 89
imp 1318 2210
imp 2211 89
imp 2212 89
imp 1306 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 1870
all 2222
all 2223
all 2224
ind 1874
imp 1318 1957
imp 2227 89
imp 2228 89
imp 1306 2229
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
imp 2240 2069
imp 1306 2241
spec 1431 17 1915
spec 2242 1 2243
imp 2011 1262
imp 2245 89
imp 2246 89
imp 1192 2247
imp 2248 89
imp 2249 89
imp 1177 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 1306
spec 1822 17 1915
spec 2259 5 2260
mp 2221 2261 1915
mp 1177 2244 2262
mp 1593 2263 1915
= 1 118
imp 2258 2069
spec 1830 17 1915
spec 2266 5 2267
mp 2221 2268 1915
refl 17
law 2270
subst 2265 17 5 2269 2271
subst 257 17 1 2264 2272
intro 2273
intro 2274
gen 2275
gen 2276
gen 2277
mp 2225 2226 2278
* 1941 5
s 2280
= 715 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 118
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
= 715 791
imp 2295 89
all 2296
imp 2297 89
imp 2298 1257
all 2299
all 2300
all 2301
imp 2302 89
imp 2294 2303
imp 2304 89
imp 2305 89
imp 1702 2306
imp 2307 89
imp 2308 89
imp 1690 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 1662 2318
imp 2319 89
imp 2320 89
all 2321
imp 1702 1504
imp 2323 89
imp 2324 89
imp 1690 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 773 1014
imp 2334 1217
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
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
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2011 1714
imp 2373 89
imp 2374 89
imp 1999 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2372 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2333 2389
= 1942 1479
imp 2391 89
all 2392
imp 2393 89
+ 1484 569
= 17 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 1501
imp 2403 89
imp 2404 89
imp 1318 2405
imp 2406 89
imp 2407 89
imp 1306 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
= 772 1014
imp 2417 1217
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
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 1726
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2416 2460
all 2461
spec 1734 17 1915
spec 2462 5 2463
spec 2390 118 2464
mp 2201 2465 1915
imp 1702 1345
imp 2467 89
imp 2468 89
imp 1690 2469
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
* 2038 5
s 2481
= 612 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 133
= 17 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
= 715 790
imp 2496 89
all 2497
imp 2498 89
imp 2499 1257
all 2500
all 2501
all 2502
imp 2503 89
imp 2495 2504
imp 2505 89
imp 2506 89
imp 2011 2507
imp 2508 89
imp 2509 89
imp 1999 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 1428 2069
imp 2518 2519
* 2110 5
s 2521
= 1394 2522
imp 2523 89
all 2524
imp 2525 89
* 1 2522
+ 2527 414
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
= 715 789
imp 2536 89
all 2537
imp 2538 89
imp 2539 1257
all 2540
all 2541
all 2542
imp 2543 89
imp 2535 2544
imp 2545 89
imp 2546 89
imp 1318 2547
imp 2548 89
imp 2549 89
imp 1306 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 1870
all 2559
s 791
* 2561 5
s 2562
= 1394 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 414
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
= 715 785
imp 2577 89
all 2578
imp 2579 89
imp 2580 1257
all 2581
all 2582
all 2583
imp 2584 89
imp 2576 2585
imp 2586 89
imp 2587 89
imp 1318 2588
imp 2589 89
imp 2590 89
imp 1306 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1870
all 2600
all 2601
spec 2602 1 1915
spec 2560 17 2603
spec 2520 5 2604
mp 2317 2605 1915
imp 2334 1526
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2068 1428
imp 2644 2645
imp 2417 1526
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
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
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2140 1428
imp 2684 2685
all 2686
spec 1827 118 1915
spec 2687 1 2688
spec 2646 5 2689
mp 1662 2690 1915
mp 1971 2691 1915
mp 2480 2606 2692
intro 2693
mp 2317 1915 1915
intro 2695
intro 2696
mp 2319 1915 2697
intro 2698
dne 2699
mp 2317 2694 2700
intro 2701
mp 1662 1915 1915
intro 2703
intro 2704
mp 2319 1915 2705
intro 2706
dne 2707
mp 1662 2702 2708
intro 2709
mp 2320 2710 1915
mp 37 1915 2711
intro 2712
gen 2713
mp 2322 2466 2714
intro 2715
dne 2716
intro 2717
intro 2718
gen 2719
gen 2720
gen 2721
intro 2722
gen 2723
mp 2207 2279 2724
mp 1875 2162 2725
intro 2726
= 118 17
* 51 17
s 2729
= 1394 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 414
= 118 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
= 7 2730
imp 2744 89
all 2745
imp 2746 89
+ 2735 5
= 118 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
= 133 1
imp 2755 2756
imp 2743 2757
* 51 118
s 2759
= 175 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 17
= 133 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
= 7 2760
imp 2774 89
all 2775
imp 2776 89
+ 2765 5
= 133 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2777 2783
imp 2784 89
imp 2785 110
imp 2773 2786
all 2787
= 562 512
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 510 2793
imp 2794 89
= 562 667
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 666 2800
imp 2801 89
imp 2802 110
imp 2795 2803
all 2804
all 2805
all 2806
spec 680 5 1915
spec 2807 1 2808
spec 678 0 2809
spec 2788 118 2810
spec 2758 17 2811
mp 1318 2812 1915
mp 1192 2813 1915
intro 2814
mp 1261 1915 1915
intro 2816
intro 2817
mp 1807 1915 2818
intro 2819
dne 2820
mp 1261 2815 2821
intro 2822
mp 1318 1915 1915
intro 2824
intro 2825
mp 1807 1915 2826
intro 2827
dne 2828
mp 1318 2823 2829
intro 2830
mp 1808 1915 1915
intro 2832
intro 2833
mp 1810 1915 2834
intro 2835
dne 2836
mp 1808 2831 2837
intro 2838
mp 1192 1915 1915
intro 2840
intro 2841
mp 1810 1915 2842
intro 2843
dne 2844
mp 1192 2839 2845
intro 2846
mp 1811 1915 1915
intro 2848
intro 2849
mp 1813 1915 2850
intro 2851
dne 2852
mp 1811 2847 2853
intro 2854
mp 1177 1915 1915
intro 2856
intro 2857
mp 1813 1915 2858
intro 2859
dne 2860
mp 1177 2855 2861
intro 2862
mp 1814 2863 1915
mp 2728 1915 2864
intro 2865
gen 2866
mp 1816 1915 2867
intro 2868
dne 2869
mp 37 1915 2870
intro 2871
gen 2872
mp 1819 1915 2873
intro 2874
dne 2875
intro 2876
gen 2877
gen 2878
mp 1831 2727 2879
intro 2880
spec 204 1 1915
mp 198 2882 1915
imp 2011 1957
imp 2884 89
imp 2885 89
imp 1999 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2455 2384
imp 2898 89
imp 2899 89
all 2900
imp 1702 2405
imp 2902 89
imp 2903 89
imp 1690 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
= 2039 1479
imp 2913 89
all 2914
imp 2915 89
+ 1484 740
= 17 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
imp 2924 1501
imp 2925 89
imp 2926 89
imp 2011 2927
imp 2928 89
imp 2929 89
imp 1999 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 768 1014
imp 2939 1217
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
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
= 774 920
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
= 1942 1179
imp 3006 89
all 3007
imp 3008 89
+ 1184 569
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 1714
imp 3018 89
imp 3019 89
imp 3005 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 2977 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 2938 3034
= 2111 1479
imp 3036 89
all 3037
imp 3038 89
+ 1484 804
= 17 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
imp 3039 3045
imp 3046 89
imp 3047 1501
imp 3048 89
imp 3049 89
imp 1318 3050
imp 3051 89
imp 3052 89
imp 1306 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
= 767 1014
imp 3062 1217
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
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 1726
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3061 3105
all 3106
spec 1734 133 1915
spec 3107 17 3108
spec 3035 1 3109
imp 2011 2054
imp 3111 89
imp 3112 89
imp 1999 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
subst 3121 5 199 1915 1915
mp 2912 3110 3122
imp 3017 2054
imp 3124 89
imp 3125 89
imp 3005 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
spec 3135 5 1915
= 715 2073
imp 3139 89
all 3140
imp 3141 89
+ 2078 118
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
imp 3150 2095
imp 3151 89
imp 3152 89
imp 3017 3153
imp 3154 89
imp 3155 89
imp 3005 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
= 773 1061
imp 3165 1066
imp 3166 89
imp 3167 89
imp 2417 3168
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
imp 3179 89
all 3180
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
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2939 1526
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
imp 3232 89
all 3233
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
imp 2977 110
imp 3244 3245
imp 3062 1526
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3100 110
imp 3284 3285
all 3286
spec 1805 414 1915
spec 3287 1 3288
spec 3246 133 3289
mp 2455 3290 1915
mp 3206 3291 1915
subst 3164 1 133 3292 1915
mp 2037 3138 3293
intro 3294
intro 3295
mp 2383 1915 1915
intro 3297
intro 3298
mp 2898 1915 3299
intro 3300
dne 3301
mp 2383 3296 3302
intro 3303
mp 2455 1915 1915
intro 3305
intro 3306
mp 2898 1915 3307
intro 3308
dne 3309
mp 2455 3304 3310
intro 3311
mp 2899 3312 1915
mp 3137 1915 3313
intro 3314
gen 3315
mp 2901 3123 3316
intro 3317
dne 3318
mp 2897 1915 3319
intro 3320
gen 3321
mp 202 2883 3322
intro 3323
dne 3324
mp 1889 1915 3325
intro 3326
imp 2372 89
imp 1690 3328
spec 1392 118 1915
spec 3329 17 3330
imp 1318 2247
imp 3332 89
imp 3333 89
imp 1306 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3017 1262
imp 3343 89
imp 3344 89
imp 1192 3345
imp 3346 89
imp 3347 89
imp 1177 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 1690
spec 1822 118 1915
spec 3357 5 3358
subst 1968 1 0 1915 1915
mp 3342 3359 3360
mp 1306 3331 3361
mp 1475 3362 1915
intro 3363
dne 3364
mp 1889 1915 3365
intro 3366
mp 198 3327 3367
intro 3368
dne 3369
mp 1889 1915 3370
intro 3371
gen 3372
mp 1592 1915 3373
intro 3374
dne 3375
intro 3376
intro 3377
gen 3378
gen 3379
gen 3380
mp 1828 2881 3381
intro 3382
= 1 133
refl 118
law 3385
subst 3384 118 17 2814 3386
subst 1149 17 118 3387 1915
intro 3388
mp 1261 3389 2821
intro 3390
mp 1318 3391 2829
intro 3392
mp 1808 3393 2837
intro 3394
mp 1192 3395 2845
intro 3396
mp 1811 3397 2853
intro 3398
mp 1177 3399 2861
intro 3400
mp 1814 3401 1915
mp 1306 1915 3402
intro 3403
gen 3404
mp 1816 1915 3405
intro 3406
dne 3407
mp 1177 1915 3408
intro 3409
gen 3410
mp 1819 1915 3411
intro 3412
dne 3413
intro 3414
gen 3415
gen 3416
mp 1823 3383 3417
intro 3418
= 133 118
= 414 133
= 562 414
= 569 562
= 740 569
= 804 740
= 791 804
= 790 791
= 789 790
= 785 789
v n26
= 3430 1014
v n24
= 3432 1061
imp 3433 1066
imp 3434 89
imp 3435 89
imp 3431 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
= 784 785
= 774 784
= 773 774
= 772 773
= 768 772
= 767 768
= 978 767
= 977 978
= 973 977
= 972 973
= 3432 972
v n25
= 3485 3432
= 972 790
= 973 791
= 977 804
= 978 740
= 767 569
= 768 562
= 772 414
= 773 133
= 774 118
= 784 17
imp 3496 89
imp 3495 3497
imp 3498 89
imp 3499 89
imp 3494 3500
imp 3501 89
imp 3502 89
imp 3493 3503
imp 3504 89
imp 3505 89
imp 3492 3506
imp 3507 89
imp 3508 89
imp 3491 3509
imp 3510 89
imp 3511 89
imp 3490 3512
imp 3513 89
imp 3514 89
imp 3489 3515
imp 3516 89
imp 3517 89
imp 3488 3518
imp 3519 89
imp 3520 89
imp 3487 3521
imp 3522 89
= 785 5
= 789 1
imp 3525 89
imp 3524 3526
imp 3527 89
= 3430 1
* 784 973
+ 768 3530
+ 785 3531
* 3532 3532
+ 3533 785
* 784 972
+ 772 3535
* 784 978
+ 773 3537
* 784 977
+ 774 3539
+ 3538 3540
* 3541 3541
+ 3542 3538
+ 3536 3543
* 3544 3544
+ 3545 3536
+ 3534 3546
* 3547 3547
+ 3548 3534
+ 3432 972
* 3550 3550
+ 3551 3432
+ 977 978
* 3553 3553
+ 3554 977
+ 973 3555
* 3556 3556
+ 3557 973
+ 3552 3558
* 3559 3559
+ 3560 3552
+ 3549 3561
* 3562 3562
+ 3563 3549
= 3564 1
= 1 3485
refl 3432
law 3567
subst 3566 3432 1061 1915 3568
+ 1 972
* 3570 3570
+ 3571 1
+ 3572 3558
* 3573 3573
+ 3574 3572
+ 3549 3575
* 3576 3576
+ 3577 3549
* 17 791
+ 562 3579
+ 5 3580
* 3581 3581
+ 3582 5
* 17 790
+ 414 3584
* 17 740
+ 133 3586
* 17 804
+ 118 3588
+ 3587 3589
* 3590 3590
+ 3591 3587
+ 3585 3592
* 3593 3593
+ 3594 3585
+ 3583 3595
* 3596 3596
+ 3597 3583
+ 789 790
* 3599 3599
+ 3600 789
+ 791 807
* 3602 3602
+ 3603 791
+ 3601 3604
* 3605 3605
+ 3606 3601
+ 3598 3607
* 3608 3608
+ 3609 3598
= 3578 3610
= 1 3432
refl 972
law 3613
subst 3612 972 790 1915 3614
* 784 1
+ 772 3616
+ 3617 3543
* 3618 3618
+ 3619 3617
+ 3534 3620
* 3621 3621
+ 3622 3534
+ 789 1
* 3624 3624
+ 3625 789
+ 3626 3558
* 3627 3627
+ 3628 3626
+ 3623 3629
* 3630 3630
+ 3631 3623
= 3632 3610
= 1 972
refl 973
law 3635
subst 3634 973 791 1915 3636
+ 768 3616
+ 785 3638
* 3639 3639
+ 3640 785
* 784 790
+ 772 3642
+ 3643 3543
* 3644 3644
+ 3645 3643
+ 3641 3646
* 3647 3647
+ 3648 3641
+ 1 3555
* 3650 3650
+ 3651 1
+ 3601 3652
* 3653 3653
+ 3654 3601
+ 3649 3655
* 3656 3656
+ 3657 3649
= 3658 3610
= 1 973
refl 977
law 3661
subst 3660 977 804 1915 3662
* 784 791
+ 768 3664
+ 785 3665
* 3666 3666
+ 3667 785
+ 774 3616
+ 3538 3669
* 3670 3670
+ 3671 3538
+ 3643 3672
* 3673 3673
+ 3674 3643
+ 3668 3675
* 3676 3676
+ 3677 3668
+ 1 978
* 3679 3679
+ 3680 1
+ 791 3681
* 3682 3682
+ 3683 791
+ 3601 3684
* 3685 3685
+ 3686 3601
+ 3678 3687
* 3688 3688
+ 3689 3678
= 3690 3610
= 1 977
refl 978
law 3693
subst 3692 978 740 1915 3694
+ 773 3616
* 784 804
+ 774 3697
+ 3696 3698
* 3699 3699
+ 3700 3696
+ 3643 3701
* 3702 3702
+ 3703 3643
+ 3668 3704
* 3705 3705
+ 3706 3668
+ 804 1
* 3708 3708
+ 3709 804
+ 791 3710
* 3711 3711
+ 3712 791
+ 3601 3713
* 3714 3714
+ 3715 3601
+ 3707 3716
* 3717 3717
+ 3718 3707
= 3719 3610
= 1 978
refl 767
law 3722
subst 3721 767 569 1915 3723
+ 1 3664
+ 785 3725
* 3726 3726
+ 3727 785
* 784 740
+ 773 3729
+ 3730 3698
* 3731 3731
+ 3732 3730
+ 3643 3733
* 3734 3734
+ 3735 3643
+ 3728 3736
* 3737 3737
+ 3738 3728
+ 3739 3607
* 3740 3740
+ 3741 3739
= 3742 3610
= 1 768
refl 772
law 3745
subst 3744 772 414 1915 3746
+ 562 3664
+ 785 3748
* 3749 3749
+ 3750 785
+ 1 3642
+ 3752 3733
* 3753 3753
+ 3754 3752
+ 3751 3755
* 3756 3756
+ 3757 3751
+ 3758 3607
* 3759 3759
+ 3760 3758
= 3761 3610
= 1 772
refl 773
law 3764
subst 3763 773 133 1915 3765
+ 414 3642
+ 1 3729
+ 3768 3698
* 3769 3769
+ 3770 3768
+ 3767 3771
* 3772 3772
+ 3773 3767
+ 3751 3774
* 3775 3775
+ 3776 3751
+ 3777 3607
* 3778 3778
+ 3779 3777
= 3780 3610
= 1 773
refl 774
law 3783
subst 3782 774 118 1915 3784
+ 133 3729
+ 1 3697
+ 3786 3787
* 3788 3788
+ 3789 3786
+ 3767 3790
* 3791 3791
+ 3792 3767
+ 3751 3793
* 3794 3794
+ 3795 3751
+ 3796 3607
* 3797 3797
+ 3798 3796
= 3799 3610
= 1 774
refl 784
law 3802
subst 3801 784 17 1915 3803
* 1 791
+ 562 3805
+ 785 3806
* 3807 3807
+ 3808 785
* 1 790
+ 414 3810
* 1 740
+ 133 3812
* 1 804
+ 118 3814
+ 3813 3815
* 3816 3816
+ 3817 3813
+ 3811 3818
* 3819 3819
+ 3820 3811
+ 3809 3821
* 3822 3822
+ 3823 3809
+ 3824 3607
* 3825 3825
+ 3826 3824
= 3827 3610
= 1 784
refl 785
law 3830
subst 3829 785 5 1915 3831
+ 1 3580
* 3833 3833
+ 3834 1
+ 3835 3595
* 3836 3836
+ 3837 3835
+ 3838 3607
* 3839 3839
+ 3840 3838
= 3841 3610
= 1 785
refl 789
law 3844
subst 3843 789 1 1915 3845
refl 1061
law 3847
subst 3842 1 789 3846 3848
subst 3828 5 785 3832 3849
subst 3800 17 784 3804 3850
subst 3781 118 774 3785 3851
subst 3762 133 773 3766 3852
subst 3743 414 772 3747 3853
subst 3720 569 767 3724 3854
subst 3691 740 978 3695 3855
subst 3659 804 977 3663 3856
subst 3633 791 973 3637 3857
subst 3611 790 972 3615 3858
subst 3565 1061 3432 3569 3859
subst 3529 1038 3432 3860 1915
intro 3861
mp 3525 1915 1915
intro 3863
intro 3864
mp 3527 1915 3865
intro 3866
dne 3867
mp 3525 3862 3868
intro 3869
mp 3524 1915 1915
intro 3871
intro 3872
mp 3527 1915 3873
intro 3874
dne 3875
mp 3524 3870 3876
intro 3877
= 7 3432
imp 3879 89
all 3880
imp 3881 89
* 972 5
+ 3883 1
= 3884 768
imp 3885 89
imp 3882 3886
imp 3887 89
s 785
+ 3889 1
= 3890 3432
imp 3891 89
all 3892
imp 3893 89
* 972 785
+ 3895 789
= 3896 768
imp 3897 89
imp 3894 3898
imp 3899 89
s 784
+ 3901 1
= 3902 3485
imp 3903 89
all 3904
imp 3905 89
* 3432 784
+ 3907 785
= 3908 767
imp 3909 89
imp 3906 3910
imp 3911 89
= 7 3485
imp 3913 89
all 3914
imp 3915 89
* 3432 17
+ 3917 1
= 3918 767
imp 3919 89
imp 3916 3920
imp 3921 89
= 785 1
imp 3923 89
imp 3496 3924
imp 3925 89
imp 3922 3926
imp 3912 3927
s 774
+ 3929 1
= 3930 3430
imp 3931 89
all 3932
imp 3933 89
* 3485 774
+ 3935 784
= 3936 978
imp 3937 89
imp 3934 3938
imp 3939 89
= 7 3430
imp 3941 89
all 3942
imp 3943 89
* 3485 5
+ 3945 1
= 3946 978
imp 3947 89
imp 3944 3948
imp 3949 89
= 774 5
= 784 1
imp 3952 89
imp 3951 3953
imp 3954 89
imp 3950 3955
imp 3940 3956
all 3957
v n27
= 715 3959
imp 3960 89
all 3961
imp 3962 89
* 3430 773
+ 3964 17
= 3965 977
imp 3966 89
imp 3963 3967
imp 3968 89
= 7 3959
imp 3970 89
all 3971
imp 3972 89
* 3430 5
+ 3974 1
= 3975 977
imp 3976 89
imp 3973 3977
imp 3978 89
= 773 5
imp 3980 258
imp 3981 89
imp 3979 3982
imp 3969 3983
all 3984
all 3985
v n28
= 715 3987
imp 3988 89
all 3989
imp 3990 89
* 3959 118
+ 3992 17
= 3993 973
imp 3994 89
imp 3991 3995
imp 3996 89
= 7 3987
imp 3998 89
all 3999
imp 4000 89
* 3959 5
+ 4002 1
= 4003 973
imp 4004 89
imp 4001 4005
imp 4006 89
imp 4007 260
imp 3997 4008
all 4009
all 4010
all 4011
= 1741 972
imp 4013 89
imp 1739 4014
imp 4015 89
= 1751 972
imp 4017 89
imp 1749 4018
imp 4019 89
imp 4020 260
imp 4016 4021
all 4022
all 4023
all 4024
all 4025
spec 1762 768 1915
spec 4026 972 4027
spec 4012 785 4028
spec 3986 789 4029
spec 3958 5 4030
spec 3928 1 4031
mp 3900 4032 1915
= 175 3485
imp 4034 89
all 4035
imp 4036 89
+ 3917 5
= 4038 1
imp 4039 89
imp 4037 4040
imp 4041 89
= 1 767
refl 768
law 4044
subst 4043 768 562 1915 4045
* 1 17
+ 4047 5
= 4048 569
imp 4049 89
imp 192 4050
imp 4051 89
subst 4052 790 972 3615 1915
subst 4042 562 768 4046 4053
mp 3888 4033 4054
mp 3528 3878 4055
intro 4056
mp 3496 1915 1915
intro 4058
intro 4059
mp 3498 1915 4060
intro 4061
dne 4062
mp 3496 4057 4063
intro 4064
mp 3495 1915 1915
intro 4066
intro 4067
mp 3498 1915 4068
intro 4069
dne 4070
mp 3495 4065 4071
intro 4072
mp 3499 1915 1915
intro 4074
intro 4075
mp 3501 1915 4076
intro 4077
dne 4078
mp 3499 4073 4079
intro 4080
mp 3494 1915 1915
intro 4082
intro 4083
mp 3501 1915 4084
intro 4085
dne 4086
mp 3494 4081 4087
intro 4088
mp 3502 1915 1915
intro 4090
intro 4091
mp 3504 1915 4092
intro 4093
dne 4094
mp 3502 4089 4095
intro 4096
mp 3493 1915 1915
intro 4098
intro 4099
mp 3504 1915 4100
intro 4101
dne 4102
mp 3493 4097 4103
intro 4104
mp 3505 1915 1915
intro 4106
intro 4107
mp 3507 1915 4108
intro 4109
dne 4110
mp 3505 4105 4111
intro 4112
mp 3492 1915 1915
intro 4114
intro 4115
mp 3507 1915 4116
intro 4117
dne 4118
mp 3492 4113 4119
intro 4120
mp 3508 1915 1915
intro 4122
intro 4123
mp 3510 1915 4124
intro 4125
dne 4126
mp 3508 4121 4127
intro 4128
mp 3491 1915 1915
intro 4130
intro 4131
mp 3510 1915 4132
intro 4133
dne 4134
mp 3491 4129 4135
intro 4136
mp 3511 1915 1915
intro 4138
intro 4139
mp 3513 1915 4140
intro 4141
dne 4142
mp 3511 4137 4143
intro 4144
mp 3490 1915 1915
intro 4146
intro 4147
mp 3513 1915 4148
intro 4149
dne 4150
mp 3490 4145 4151
intro 4152
mp 3514 1915 1915
intro 4154
intro 4155
mp 3516 1915 4156
intro 4157
dne 4158
mp 3514 4153 4159
intro 4160
mp 3489 1915 1915
intro 4162
intro 4163
mp 3516 1915 4164
intro 4165
dne 4166
mp 3489 4161 4167
intro 4168
mp 3517 1915 1915
intro 4170
intro 4171
mp 3519 1915 4172
intro 4173
dne 4174
mp 3517 4169 4175
intro 4176
mp 3488 1915 1915
intro 4178
intro 4179
mp 3519 1915 4180
intro 4181
dne 4182
mp 3488 4177 4183
intro 4184
mp 3520 1915 1915
intro 4186
intro 4187
mp 3522 1915 4188
intro 4189
dne 4190
mp 3520 4185 4191
intro 4192
mp 3487 1915 1915
intro 4194
intro 4195
mp 3522 1915 4196
intro 4197
dne 4198
mp 3487 4193 4199
intro 4200
+ 3561 783
* 4202 4202
+ 4203 3561
+ 569 562
* 4205 4205
+ 4206 569
* 134 134
+ 4208 133
+ 414 4209
* 4210 4210
+ 4211 414
+ 4207 4212
* 4213 4213
+ 4214 4207
+ 3607 4215
* 4216 4216
+ 4217 3607
= 4204 4218
= 3432 789
= 774 1
imp 4221 89
imp 3494 4222
imp 4223 89
imp 4224 89
imp 3493 4225
imp 4226 89
imp 4227 89
imp 3492 4228
imp 4229 89
imp 4230 89
imp 3491 4231
imp 4232 89
imp 4233 89
imp 3490 4234
imp 4235 89
imp 4236 89
imp 3489 4237
imp 4238 89
imp 4239 89
imp 3488 4240
imp 4241 89
imp 4242 89
imp 3487 4243
imp 4244 89
imp 4245 89
imp 4220 4246
imp 4247 89
imp 4219 4248
+ 3485 3432
* 4250 4250
+ 4251 3485
+ 973 977
* 4253 4253
+ 4254 973
+ 972 4255
* 4256 4256
+ 4257 972
+ 4252 4258
* 4259 4259
+ 4260 4252
+ 772 773
* 4262 4262
+ 4263 772
+ 768 4264
* 4265 4265
+ 4266 768
+ 981 4267
* 4268 4268
+ 4269 981
+ 4261 4270
* 4271 4271
+ 4272 4261
+ 562 248
* 4274 4274
+ 4275 562
+ 999 4276
* 4277 4277
+ 4278 999
+ 908 4279
* 4280 4280
+ 4281 908
= 4273 4282
= 3485 785
= 772 5
= 773 1
imp 4286 89
imp 4285 4287
imp 4288 89
imp 4289 89
imp 3492 4290
imp 4291 89
imp 4292 89
imp 3491 4293
imp 4294 89
imp 4295 89
imp 3490 4296
imp 4297 89
imp 4298 89
imp 3489 4299
imp 4300 89
imp 4301 89
imp 3488 4302
imp 4303 89
imp 4304 89
imp 3487 4305
imp 4306 89
imp 4307 89
imp 4220 4308
imp 4309 89
imp 4310 89
imp 4284 4311
imp 4312 89
imp 4283 4313
all 4314
+ 3430 3485
* 4316 4316
+ 4317 3430
+ 3432 976
* 4319 4319
+ 4320 3432
+ 4318 4321
* 4322 4322
+ 4323 4318
+ 767 990
* 4325 4325
+ 4326 767
+ 3555 4327
* 4328 4328
+ 4329 3555
+ 4324 4330
* 4331 4331
+ 4332 4324
+ 807 819
* 4334 4334
+ 4335 807
+ 800 4336
* 4337 4337
+ 4338 800
= 4333 4339
= 3430 784
= 767 17
= 768 5
= 772 1
imp 4344 89
imp 4343 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
imp 3490 4351
imp 4352 89
imp 4353 89
imp 3489 4354
imp 4355 89
imp 4356 89
imp 3488 4357
imp 4358 89
imp 4359 89
imp 3487 4360
imp 4361 89
imp 4362 89
imp 4220 4363
imp 4364 89
imp 4365 89
imp 4284 4366
imp 4367 89
imp 4368 89
imp 4341 4369
imp 4370 89
imp 4340 4371
all 4372
all 4373
+ 3959 3430
* 4375 4375
+ 4376 3959
+ 3485 3552
* 4378 4378
+ 4379 3485
+ 4377 4380
* 4381 4381
+ 4382 4377
+ 978 771
* 4384 4384
+ 4385 978
+ 4255 4386
* 4387 4387
+ 4388 4255
+ 4383 4389
* 4390 4390
+ 4391 4383
+ 785 3601
* 4393 4393
+ 4394 785
+ 890 4395
* 4396 4396
+ 4397 890
+ 791 118
* 4399 4399
+ 4400 791
+ 4401 819
* 4402 4402
+ 4403 4401
+ 4398 4404
* 4405 4405
+ 4406 4398
= 4392 4407
= 3959 774
= 977 118
= 978 17
= 767 5
= 768 1
imp 4413 89
imp 4412 4414
imp 4415 89
imp 4416 89
imp 4411 4417
imp 4418 89
imp 4419 89
imp 4410 4420
imp 4421 89
imp 4422 89
imp 3488 4423
imp 4424 89
imp 4425 89
imp 3487 4426
imp 4427 89
imp 4428 89
imp 4220 4429
imp 4430 89
imp 4431 89
imp 4284 4432
imp 4433 89
imp 4434 89
imp 4341 4435
imp 4436 89
imp 4437 89
imp 4409 4438
imp 4439 89
imp 4408 4440
all 4441
all 4442
all 4443
+ 3987 3959
* 4445 4445
+ 4446 3987
+ 3430 4252
* 4448 4448
+ 4449 3430
+ 4447 4450
* 4451 4451
+ 4452 4447
+ 4453 987
* 4454 4454
+ 4455 4453
+ 784 899
* 4457 4457
+ 4458 784
+ 777 4459
* 4460 4460
+ 4461 777
+ 4462 822
* 4463 4463
+ 4464 4462
= 4456 4465
= 3987 773
= 972 133
= 973 118
= 977 17
= 978 5
= 767 1
imp 4472 89
imp 4471 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
imp 4478 89
imp 4469 4479
imp 4480 89
imp 4481 89
imp 4468 4482
imp 4483 89
imp 4484 89
imp 4220 4485
imp 4486 89
imp 4487 89
imp 4284 4488
imp 4489 89
imp 4490 89
imp 4341 4491
imp 4492 89
imp 4493 89
imp 4409 4494
imp 4495 89
imp 4496 89
imp 4467 4497
imp 4498 89
imp 4466 4499
all 4500
all 4501
all 4502
all 4503
v n29
+ 4505 3987
* 4506 4506
+ 4507 4505
+ 3959 4318
* 4509 4509
+ 4510 3959
+ 4508 4511
* 4512 4512
+ 4513 4508
+ 4514 3561
* 4515 4515
+ 4516 4514
+ 784 414
* 4518 4518
+ 4519 784
+ 774 4520
* 4521 4521
+ 4522 774
+ 4264 4523
* 4524 4524
+ 4525 4264
+ 4526 822
* 4527 4527
+ 4528 4526
= 4517 4529
= 4505 772
= 3485 414
= 3432 133
= 972 118
= 973 17
= 977 5
= 978 1
imp 4537 89
imp 4536 4538
imp 4539 89
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
imp 4534 4544
imp 4545 89
imp 4546 89
imp 4533 4547
imp 4548 89
imp 4549 89
imp 4532 4550
imp 4551 89
imp 4552 89
imp 4341 4553
imp 4554 89
imp 4555 89
imp 4409 4556
imp 4557 89
imp 4558 89
imp 4467 4559
imp 4560 89
imp 4561 89
imp 4531 4562
imp 4563 89
imp 4530 4564
all 4565
all 4566
all 4567
all 4568
all 4569
v n30
+ 4571 4505
* 4572 4572
+ 4573 4571
+ 3987 4377
* 4575 4575
+ 4576 3987
+ 4574 4577
* 4578 4578
+ 4579 4574
+ 4580 4261
* 4581 4581
+ 4582 4580
+ 773 810
* 4584 4584
+ 4585 773
+ 990 4586
* 4587 4587
+ 4588 990
+ 4589 822
* 4590 4590
+ 4591 4589
= 4583 4592
= 4571 768
= 3959 562
= 3430 414
= 3485 133
= 3432 118
= 972 17
= 973 5
= 977 1
imp 4601 89
imp 4600 4602
imp 4603 89
imp 4604 89
imp 4599 4605
imp 4606 89
imp 4607 89
imp 4598 4608
imp 4609 89
imp 4610 89
imp 4597 4611
imp 4612 89
imp 4613 89
imp 4596 4614
imp 4615 89
imp 4616 89
imp 4595 4617
imp 4618 89
imp 4619 89
imp 4467 4620
imp 4621 89
imp 4622 89
imp 4531 4623
imp 4624 89
imp 4625 89
imp 4594 4626
imp 4627 89
imp 4593 4628
all 4629
all 4630
all 4631
all 4632
all 4633
all 4634
v n31
+ 4636 4571
* 4637 4637
+ 4638 4636
+ 4505 4447
* 4640 4640
+ 4641 4505
+ 4639 4642
* 4643 4643
+ 4644 4639
+ 4645 4324
* 4646 4646
+ 4647 4645
+ 771 813
* 4649 4649
+ 4650 771
+ 4651 822
* 4652 4652
+ 4653 4651
= 4648 4654
= 4636 767
= 4505 569
= 3987 562
= 3959 414
= 3430 133
= 3485 118
= 3432 17
= 972 5
= 973 1
imp 4664 89
imp 4663 4665
imp 4666 89
imp 4667 89
imp 4662 4668
imp 4669 89
imp 4670 89
imp 4661 4671
imp 4672 89
imp 4673 89
imp 4660 4674
imp 4675 89
imp 4676 89
imp 4659 4677
imp 4678 89
imp 4679 89
imp 4658 4680
imp 4681 89
imp 4682 89
imp 4657 4683
imp 4684 89
imp 4685 89
imp 4594 4686
imp 4687 89
imp 4688 89
imp 4656 4689
imp 4690 89
imp 4655 4691
all 4692
all 4693
all 4694
all 4695
all 4696
all 4697
all 4698
v n32
+ 4700 4636
* 4701 4701
+ 4702 4700
+ 4571 4508
* 4704 4704
+ 4705 4571
+ 4703 4706
* 4707 4707
+ 4708 4703
+ 4709 4383
* 4710 4710
+ 4711 4709
+ 978 740
* 4713 4713
+ 4714 978
+ 4715 813
* 4716 4716
+ 4717 4715
+ 4718 822
* 4719 4719
+ 4720 4718
= 4712 4721
= 4700 978
= 4636 740
= 4571 569
= 4505 562
= 3987 414
= 3959 133
= 3430 118
= 3485 17
= 3432 5
= 972 1
imp 4732 89
imp 4731 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 89
imp 4729 4739
imp 4740 89
imp 4741 89
imp 4728 4742
imp 4743 89
imp 4744 89
imp 4727 4745
imp 4746 89
imp 4747 89
imp 4726 4748
imp 4749 89
imp 4750 89
imp 4725 4751
imp 4752 89
imp 4753 89
imp 4724 4754
imp 4755 89
imp 4756 89
imp 4723 4757
imp 4758 89
imp 4722 4759
all 4760
all 4761
all 4762
all 4763
all 4764
all 4765
all 4766
all 4767
v n33
+ 4769 4700
* 4770 4770
+ 4771 4769
+ 4636 4574
* 4773 4773
+ 4774 4636
+ 4772 4775
* 4776 4776
+ 4777 4772
+ 4778 4453
* 4779 4779
+ 4780 4778
= 4781 825
= 4769 804
= 4700 740
= 4636 569
= 4571 562
= 4505 414
= 3987 133
= 3959 118
= 3430 17
= 3485 5
= 3432 1
imp 4792 89
imp 4791 4793
imp 4794 89
imp 4795 89
imp 4790 4796
imp 4797 89
imp 4798 89
imp 4789 4799
imp 4800 89
imp 4801 89
imp 4788 4802
imp 4803 89
imp 4804 89
imp 4787 4805
imp 4806 89
imp 4807 89
imp 4786 4808
imp 4809 89
imp 4810 89
imp 4785 4811
imp 4812 89
imp 4813 89
imp 4784 4814
imp 4815 89
imp 4816 89
imp 4783 4817
imp 4818 89
imp 4782 4819
all 4820
all 4821
all 4822
all 4823
all 4824
all 4825
all 4826
all 4827
all 4828
v n34
+ 4830 4769
* 4831 4831
+ 4832 4830
+ 4700 4639
* 4834 4834
+ 4835 4700
+ 4833 4836
* 4837 4837
+ 4838 4833
+ 3430 791
* 4840 4840
+ 4841 3430
+ 3959 4842
* 4843 4843
+ 4844 3959
+ 4508 4845
* 4846 4846
+ 4847 4508
+ 4839 4848
* 4849 4849
+ 4850 4839
= 4851 825
= 4830 804
= 4769 740
= 4700 569
= 4636 562
= 4571 414
= 4505 133
= 3987 118
= 3959 17
= 3430 5
imp 4861 837
imp 4862 89
imp 4863 89
imp 4860 4864
imp 4865 89
imp 4866 89
imp 4859 4867
imp 4868 89
imp 4869 89
imp 4858 4870
imp 4871 89
imp 4872 89
imp 4857 4873
imp 4874 89
imp 4875 89
imp 4856 4876
imp 4877 89
imp 4878 89
imp 4855 4879
imp 4880 89
imp 4881 89
imp 4854 4882
imp 4883 89
imp 4884 89
imp 4853 4885
imp 4886 89
imp 4852 4887
all 4888
all 4889
all 4890
all 4891
all 4892
all 4893
all 4894
all 4895
all 4896
all 4897
v n35
+ 4899 4830
* 4900 4900
+ 4901 4899
+ 4769 4703
* 4903 4903
+ 4904 4769
+ 4902 4905
* 4906 4906
+ 4907 4902
+ 3987 794
* 4909 4909
+ 4910 3987
+ 4574 4911
* 4912 4912
+ 4913 4574
+ 4908 4914
* 4915 4915
+ 4916 4908
= 4917 825
= 4899 804
= 4830 740
= 4769 569
= 4700 562
= 4636 414
= 4571 133
= 4505 118
= 3987 17
imp 4926 840
imp 4927 89
imp 4928 89
imp 4925 4929
imp 4930 89
imp 4931 89
imp 4924 4932
imp 4933 89
imp 4934 89
imp 4923 4935
imp 4936 89
imp 4937 89
imp 4922 4938
imp 4939 89
imp 4940 89
imp 4921 4941
imp 4942 89
imp 4943 89
imp 4920 4944
imp 4945 89
imp 4946 89
imp 4919 4947
imp 4948 89
imp 4918 4949
all 4950
all 4951
all 4952
all 4953
all 4954
all 4955
all 4956
all 4957
all 4958
all 4959
all 4960
v n36
+ 4962 4899
* 4963 4963
+ 4964 4962
+ 4830 4772
* 4966 4966
+ 4967 4830
+ 4965 4968
* 4969 4969
+ 4970 4965
+ 4639 797
* 4972 4972
+ 4973 4639
+ 4971 4974
* 4975 4975
+ 4976 4971
= 4977 825
= 4962 804
= 4899 740
= 4830 569
= 4769 562
= 4700 414
= 4636 133
= 4571 118
imp 4985 843
imp 4986 89
imp 4987 89
imp 4984 4988
imp 4989 89
imp 4990 89
imp 4983 4991
imp 4992 89
imp 4993 89
imp 4982 4994
imp 4995 89
imp 4996 89
imp 4981 4997
imp 4998 89
imp 4999 89
imp 4980 5000
imp 5001 89
imp 5002 89
imp 4979 5003
imp 5004 89
imp 4978 5005
all 5006
all 5007
all 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
all 5015
all 5016
all 5017
v n37
+ 5019 4962
* 5020 5020
+ 5021 5019
+ 4899 4833
* 5023 5023
+ 5024 4899
+ 5022 5025
* 5026 5026
+ 5027 5022
+ 4700 785
* 5029 5029
+ 5030 4700
+ 5031 797
* 5032 5032
+ 5033 5031
+ 5028 5034
* 5035 5035
+ 5036 5028
= 5037 825
= 5019 804
= 4962 740
= 4899 569
= 4830 562
= 4769 414
= 4700 133
imp 5044 846
imp 5045 89
imp 5046 89
imp 5043 5047
imp 5048 89
imp 5049 89
imp 5042 5050
imp 5051 89
imp 5052 89
imp 5041 5053
imp 5054 89
imp 5055 89
imp 5040 5056
imp 5057 89
imp 5058 89
imp 5039 5059
imp 5060 89
imp 5038 5061
all 5062
all 5063
all 5064
all 5065
all 5066
all 5067
all 5068
all 5069
all 5070
all 5071
all 5072
all 5073
all 5074
v n38
+ 5076 5019
* 5077 5077
+ 5078 5076
+ 4962 4902
* 5080 5080
+ 5081 4962
+ 5079 5082
* 5083 5083
+ 5084 5079
+ 5085 800
* 5086 5086
+ 5087 5085
= 5088 825
= 5076 804
= 5019 740
= 4962 569
= 4899 562
= 4830 414
imp 5094 849
imp 5095 89
imp 5096 89
imp 5093 5097
imp 5098 89
imp 5099 89
imp 5092 5100
imp 5101 89
imp 5102 89
imp 5091 5103
imp 5104 89
imp 5105 89
imp 5090 5106
imp 5107 89
imp 5089 5108
all 5109
all 5110
all 5111
all 5112
all 5113
all 5114
all 5115
all 5116
all 5117
all 5118
all 5119
all 5120
all 5121
all 5122
v n39
+ 5124 5076
* 5125 5125
+ 5126 5124
+ 4962 774
* 5128 5128
+ 5129 4962
+ 5019 5130
* 5131 5131
+ 5132 5019
+ 5127 5133
* 5134 5134
+ 5135 5127
+ 5136 800
* 5137 5137
+ 5138 5136
= 5139 825
= 5124 804
= 5076 740
= 5019 569
= 4962 562
imp 5144 852
imp 5145 89
imp 5146 89
imp 5143 5147
imp 5148 89
imp 5149 89
imp 5142 5150
imp 5151 89
imp 5152 89
imp 5141 5153
imp 5154 89
imp 5140 5155
all 5156
all 5157
all 5158
all 5159
all 5160
all 5161
all 5162
all 5163
all 5164
all 5165
all 5166
all 5167
all 5168
all 5169
all 5170
v n40
+ 5172 5124
* 5173 5173
+ 5174 5172
+ 5076 777
* 5176 5176
+ 5177 5076
+ 5175 5178
* 5179 5179
+ 5180 5175
+ 5181 800
* 5182 5182
+ 5183 5181
= 5184 825
= 5172 804
= 5124 740
= 5076 569
imp 5188 855
imp 5189 89
imp 5190 89
imp 5187 5191
imp 5192 89
imp 5193 89
imp 5186 5194
imp 5195 89
imp 5185 5196
all 5197
all 5198
all 5199
all 5200
all 5201
all 5202
all 5203
all 5204
all 5205
all 5206
all 5207
all 5208
all 5209
all 5210
all 5211
all 5212
v n41
+ 5214 5172
* 5215 5215
+ 5216 5214
+ 5217 780
* 5218 5218
+ 5219 5217
+ 5220 800
* 5221 5221
+ 5222 5220
= 5223 825
= 5214 804
= 5172 740
imp 5226 858
imp 5227 89
imp 5228 89
imp 5225 5229
imp 5230 89
imp 5224 5231
all 5232
all 5233
all 5234
all 5235
all 5236
all 5237
all 5238
all 5239
all 5240
all 5241
all 5242
all 5243
all 5244
all 5245
all 5246
all 5247
all 5248
v n42
+ 5250 768
* 5251 5251
+ 5252 5250
+ 5253 780
* 5254 5254
+ 5255 5253
+ 5256 800
* 5257 5257
+ 5258 5256
= 5259 825
= 5250 804
imp 5261 861
imp 5262 89
imp 5260 5263
all 5264
all 5265
all 5266
all 5267
all 5268
all 5269
all 5270
all 5271
all 5272
all 5273
all 5274
all 5275
all 5276
all 5277
all 5278
all 5279
all 5280
all 5281
spec 883 972 1915
spec 5282 973 5283
spec 5249 977 5284
spec 5213 978 5285
spec 5171 767 5286
spec 5123 768 5287
spec 5075 772 5288
spec 5018 773 5289
spec 4961 774 5290
spec 4898 784 5291
spec 4829 790 5292
spec 4768 791 5293
spec 4699 804 5294
spec 4635 740 5295
spec 4570 569 5296
spec 4504 562 5297
spec 4444 414 5298
spec 4374 133 5299
spec 4315 118 5300
spec 4249 17 5301
= 4204 1
= 1 3959
refl 3430
law 5305
subst 5304 3430 996 1915 5306
subst 5303 3430 1014 1915 5307
mp 1015 5302 5308
mp 3523 4201 5309
intro 5310
mp 971 1915 1915
intro 5312
intro 5313
mp 1064 1915 5314
intro 5315
dne 5316
mp 971 5311 5317
intro 5318
mp 961 1915 1915
intro 5320
intro 5321
mp 1064 1915 5322
intro 5323
dne 5324
mp 961 5319 5325
intro 5326
mp 1065 1915 1915
intro 5328
intro 5329
mp 3434 1915 5330
intro 5331
dne 5332
mp 1065 5327 5333
intro 5334
mp 3433 1915 1915
intro 5336
intro 5337
mp 3434 1915 5338
intro 5339
dne 5340
mp 3433 5335 5341
intro 5342
mp 3435 1915 1915
intro 5344
intro 5345
mp 3437 1915 5346
intro 5347
dne 5348
mp 3435 5343 5349
intro 5350
mp 3431 1915 1915
intro 5352
intro 5353
mp 3437 1915 5354
intro 5355
dne 5356
mp 3431 5351 5357
intro 5358
mp 3438 5359 1915
mp 3486 1915 5360
intro 5361
gen 5362
mp 3440 1915 5363
intro 5364
dne 5365
mp 3484 1915 5366
intro 5367
gen 5368
mp 3443 1915 5369
intro 5370
dne 5371
mp 3483 1915 5372
intro 5373
gen 5374
mp 3446 1915 5375
intro 5376
dne 5377
mp 3482 1915 5378
intro 5379
gen 5380
mp 3449 1915 5381
intro 5382
dne 5383
mp 3481 1915 5384
intro 5385
gen 5386
mp 3452 1915 5387
intro 5388
dne 5389
mp 3480 1915 5390
intro 5391
gen 5392
mp 3455 1915 5393
intro 5394
dne 5395
mp 3479 1915 5396
intro 5397
gen 5398
mp 3458 1915 5399
intro 5400
dne 5401
mp 3478 1915 5402
intro 5403
gen 5404
mp 3461 1915 5405
intro 5406
dne 5407
mp 3477 1915 5408
intro 5409
gen 5410
mp 3464 1915 5411
intro 5412
dne 5413
mp 3476 1915 5414
intro 5415
gen 5416
mp 3467 1915 5417
intro 5418
dne 5419
mp 3475 1915 5420
intro 5421
gen 5422
mp 3470 1915 5423
intro 5424
dne 5425
mp 3474 1915 5426
intro 5427
gen 5428
mp 3473 1915 5429
intro 5430
dne 5431
intro 5432
mp 971 5433 5317
intro 5434
mp 961 5435 5325
intro 5436
mp 1524 1915 5330
intro 5438
dne 5439
mp 1065 5437 5440
intro 5441
mp 1523 1915 1915
intro 5443
intro 5444
mp 1524 1915 5445
intro 5446
dne 5447
mp 1523 5442 5448
intro 5449
mp 1525 1915 1915
intro 5451
intro 5452
mp 1527 1915 5453
intro 5454
dne 5455
mp 1525 5450 5456
intro 5457
mp 1522 1915 1915
intro 5459
intro 5460
mp 1527 1915 5461
intro 5462
dne 5463
mp 1522 5458 5464
intro 5465
mp 1528 5466 1915
mp 3429 1915 5467
intro 5468
gen 5469
mp 1530 1915 5470
intro 5471
dne 5472
mp 3428 1915 5473
intro 5474
gen 5475
mp 1533 1915 5476
intro 5477
dne 5478
mp 3427 1915 5479
intro 5480
gen 5481
mp 1536 1915 5482
intro 5483
dne 5484
mp 3426 1915 5485
intro 5486
gen 5487
mp 1539 1915 5488
intro 5489
dne 5490
mp 3425 1915 5491
intro 5492
gen 5493
mp 1542 1915 5494
intro 5495
dne 5496
mp 3424 1915 5497
intro 5498
gen 5499
mp 1545 1915 5500
intro 5501
dne 5502
mp 3423 1915 5503
intro 5504
gen 5505
mp 1548 1915 5506
intro 5507
dne 5508
mp 3422 1915 5509
intro 5510
gen 5511
mp 1551 1915 5512
intro 5513
dne 5514
mp 3421 1915 5515
intro 5516
gen 5517
mp 1554 1915 5518
intro 5519
dne 5520
mp 3420 1915 5521
intro 5522
gen 5523
mp 1557 1915 5524
intro 5525
dne 5526
mp 2728 1915 5527
intro 5528
gen 5529
mp 1560 1915 5530
intro 5531
dne 5532
mp 37 1915 5533
intro 5534
gen 5535
mp 1563 1915 5536
intro 5537
dne 5538
intro 5539
intro 5540
gen 5541
gen 5542
gen 5543
mp 1806 3419 5544
intro 5545
= 414 199
imp 5547 89
all 5548
= 266 414
imp 5550 89
all 5551
imp 5552 89
spec 387 133 1915
= 266 333
imp 5555 89
all 5556
imp 5557 89
= 266 611
imp 5559 89
all 5560
imp 5561 89
= 612 5
imp 5563 89
all 5564
imp 5565 89
imp 5566 279
imp 5562 5567
imp 114 279
imp 275 5569
all 5570
spec 131 51 1915
spec 5571 174 5572
spec 5568 133 5573
= 2 118
imp 5575 89
all 5576
imp 5577 89
imp 97 270
spec 181 0 1915
spec 5579 17 5580
spec 97 17 1915
mp 5578 5581 5582
mp 5558 5574 5583
mp 1739 1915 1915
intro 5585
intro 5586
mp 1744 1915 5587
intro 5588
dne 5589
mp 1739 5584 5590
mp 5553 5554 5591
= 133 17
imp 256 89
imp 5593 5594
imp 5595 89
= 612 6
imp 5597 89
all 5598
imp 5599 89
* 199 133
+ 5601 118
= 5602 562
imp 5603 89
imp 5600 5604
imp 5605 89
* 199 17
+ 5607 5
= 5608 562
imp 5609 89
imp 179 5610
imp 5611 89
= 119 414
imp 5613 89
all 5614
imp 5615 89
+ 414 1
= 5617 118
imp 5618 89
all 5619
imp 5620 89
+ 562 1
= 5622 5
imp 5623 89
all 5624
imp 5625 89
= 8 562
imp 5627 89
all 5628
imp 5629 89
= 414 1
imp 5630 5631
imp 5626 5632
spec 220 133 1915
spec 5633 17 5634
= 715 174
imp 5636 89
all 5637
imp 5638 89
* 6 118
+ 5640 17
= 5641 569
+ 58 133
= 5643 569
imp 5644 413
imp 5642 5645
imp 5639 5646
= 612 333
imp 5648 89
all 5649
imp 5650 89
* 174 5
+ 5652 118
= 5653 740
* 174 1
+ 5655 414
= 5656 740
imp 5657 210
imp 5654 5658
imp 5651 5659
all 5660
= 1394 611
imp 5662 89
all 5663
imp 5664 89
+ 1319 133
= 5666 804
= 637 804
imp 5668 210
imp 5667 5669
imp 5665 5670
all 5671
all 5672
= 619 791
= 622 791
imp 5675 210
imp 5674 5676
imp 617 5677
all 5678
all 5679
all 5680
= 619 790
= 622 790
imp 5683 210
imp 5682 5684
imp 617 5685
all 5686
all 5687
all 5688
all 5689
spec 631 562 1915
spec 5690 1 5691
spec 5681 5 5692
spec 5673 118 5693
spec 5661 17 5694
spec 5647 133 5695
mp 179 5696 1915
mp 5609 5697 1915
mp 5603 5698 1915
mp 5621 5635 5699
= 1394 174
imp 5701 89
all 5702
imp 5703 89
* 6 414
+ 5705 133
= 5706 569
+ 58 17
= 5708 569
imp 5709 5630
imp 5707 5710
imp 5704 5711
= 1477 333
imp 5713 89
all 5714
imp 5715 89
+ 5652 414
= 5717 740
+ 5655 118
= 5719 740
imp 5720 210
imp 5718 5721
imp 5716 5722
all 5723
= 1942 611
imp 5725 89
all 5726
imp 5727 89
+ 1319 562
= 5729 804
imp 5730 5669
imp 5728 5731
all 5732
all 5733
spec 5681 118 5692
spec 5734 5 5735
spec 5724 133 5736
spec 5712 17 5737
mp 5600 5738 1915
mp 5603 5739 1915
mp 5609 5740 1915
mp 5616 5700 5741
mp 5593 1915 5742
+ 5601 5
= 5602 5744
+ 1 133
= 5746 42
imp 5747 5593
+ 1 414
= 5749 13
= 414 5
imp 5750 5751
all 5752
spec 46 118 1915
spec 5753 5 5754
spec 5748 5601 5755
= 5706 1
= 569 1
= 5641 5708
= 1 414
refl 133
law 5761
subst 5760 133 17 5742 5762
refl 5608
law 5764
subst 5759 17 133 5763 5765
= 1 5641
subst 5767 5608 562 1915 5765
subst 5758 5608 5744 5766 5768
subst 5757 562 5744 5769 1915
mp 5745 5756 5770
mp 256 5743 5771
intro 5772
intro 5773
mp 5609 1915 1915
intro 5775
intro 5776
mp 5611 1915 5777
intro 5778
dne 5779
mp 5609 5774 5780
intro 5781
mp 179 1915 1915
intro 5783
intro 5784
mp 5611 1915 5785
intro 5786
dne 5787
mp 179 5782 5788
intro 5789
= 715 5
imp 5791 89
all 5792
imp 5793 89
* 1 118
+ 5795 17
= 5796 569
imp 5797 89
imp 5794 5798
imp 5799 89
subst 5800 414 199 1915 1915
mp 5612 5790 5801
intro 5802
mp 5603 1915 1915
intro 5804
intro 5805
mp 5605 1915 5806
intro 5807
dne 5808
mp 5603 5803 5809
intro 5810
mp 5600 1915 1915
intro 5812
intro 5813
mp 5605 1915 5814
intro 5815
dne 5816
mp 5600 5811 5817
intro 5818
= 1394 5
imp 5820 89
all 5821
imp 5822 89
* 1 414
+ 5824 133
= 5825 569
imp 5826 89
imp 5823 5827
imp 5828 89
subst 5829 414 199 1915 1915
mp 5606 5819 5830
mp 5596 1915 5831
intro 5832
gen 5833
mp 5549 5592 5834
intro 5835
dne 5836
intro 5837
intro 5838
gen 5839
gen 5840
gen 5841
gen 5842
gen 5843
gen 5844
mp 1763 5546 5845
intro 5846
imp 2011 3153
imp 5848 89
imp 5849 89
imp 1999 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 2372 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
= 715 1833
imp 5865 89
all 5866
imp 5867 89
+ 1838 118
= 17 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5876 1855
imp 5877 89
imp 5878 89
imp 3017 5879
imp 5880 89
imp 5881 89
imp 3005 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 2455 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
* 611 17
s 5897
= 7 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 5
= 118 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
imp 5911 89
all 5912
= 414 368
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 357 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
all 5923
spec 385 5 1915
spec 5924 1 5925
spec 383 17 5926
= 773 920
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
= 2039 1179
imp 5956 89
all 5957
imp 5958 89
+ 1184 740
= 17 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5959 5965
imp 5966 89
imp 5967 2306
imp 5968 89
imp 5969 89
imp 5955 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 2977 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
spec 5982 1 1915
s 611
* 5986 17
s 5987
= 1477 5988
imp 5989 89
all 5990
imp 5991 89
* 1 5988
+ 5993 562
= 118 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5992 5999
imp 6000 89
= 612 611
imp 6002 89
all 6003
imp 6004 89
= 1394 613
imp 6006 89
all 6007
imp 6008 89
s 613
* 6010 118
s 6011
= 1942 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 569
= 133 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
* 613 118
s 6026
= 7 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 5
= 133 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 2977
imp 6025 6041
imp 6009 6042
= 1477 1476
imp 6044 89
all 6045
imp 6046 89
* 2163 133
s 6048
= 175 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 17
= 414 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
* 1476 133
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 414 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
imp 6077 1255
imp 6062 6078
imp 6047 6079
all 6080
= 715 1941
imp 6082 89
all 6083
imp 6084 89
* 1197 414
s 6086
= 175 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 17
= 562 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
= 7 434
imp 6101 89
all 6102
imp 6103 89
* 1 434
+ 6105 5
= 562 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
imp 6113 1255
imp 6100 6114
imp 6085 6115
all 6116
all 6117
spec 6118 118 1915
spec 6081 414 6119
spec 6043 1 6120
spec 92 333 1915
mp 6005 6121 6122
mp 6001 6123 1915
mp 5911 6124 1915
mp 2455 1915 6125
= 133 2004
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 2003 6131
imp 6132 89
= 175 2073
imp 6134 89
all 6135
imp 6136 89
+ 2078 17
= 133 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6137 6143
imp 6144 89
= 569 1205
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 1203 6150
imp 6151 89
= 569 667
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 666 6157
imp 6158 89
imp 6159 1255
imp 6152 6160
imp 2090 6161
all 6162
all 6163
all 6164
imp 6165 89
imp 6145 6166
imp 6167 89
imp 6168 89
imp 6133 6169
imp 6170 89
imp 6171 89
imp 1999 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
spec 5888 17 1915
imp 1706 6115
all 6179
all 6180
all 6181
imp 6182 89
imp 5911 6183
imp 6184 89
imp 6185 89
imp 2743 6186
imp 6187 89
imp 6188 89
imp 1690 6189
imp 6190 89
spec 6175 5 1915
mp 1690 1915 1915
mp 2743 1915 1915
mp 5911 1915 1915
= 612 2038
imp 6196 89
all 6197
imp 6198 89
* 5986 562
s 6200
= 715 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 118
= 569 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
* 611 562
s 6215
= 7 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 5
= 569 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
imp 6229 1801
imp 6214 6230
imp 6199 6231
= 1394 2110
imp 6233 89
all 6234
imp 6235 89
* 6010 569
s 6237
= 175 6238
imp 6239 89
all 6240
imp 6241 89
* 1 6238
+ 6243 17
= 740 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6242 6249
imp 6250 89
* 613 569
s 6252
= 7 6253
imp 6254 89
all 6255
imp 6256 89
* 1 6253
+ 6258 5
= 740 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6257 6264
imp 6265 89
imp 6266 1255
imp 6251 6267
imp 6236 6268
all 6269
= 715 2561
imp 6271 89
all 6272
imp 6273 89
* 1197 740
s 6275
= 175 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 17
= 804 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
* 333 740
s 6290
= 7 6291
imp 6292 89
all 6293
imp 6294 89
* 1 6291
+ 6296 5
= 804 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
imp 6304 1255
imp 6289 6305
imp 6274 6306
all 6307
all 6308
spec 6309 17 1915
spec 6270 5 6310
spec 6232 1 6311
+ 569 1
= 6313 1941
imp 6314 89
all 6315
imp 6316 89
= 612 740
imp 6318 89
all 6319
imp 6320 89
+ 740 1
= 6322 5
imp 6323 89
all 6324
imp 6325 89
imp 6326 5566
imp 6321 6327
= 1394 17
imp 6329 89
all 6330
imp 6331 89
imp 114 5823
imp 6332 6333
all 6334
spec 131 174 1915
spec 6335 562 6336
spec 6328 1476 6337
mp 1706 6338 1915
spec 108 562 1915
mp 6317 6339 6340
mp 6085 6312 6341
mp 6100 6342 1915
mp 6113 6343 1915
intro 6344
intro 6345
intro 6346
gen 6347
gen 6348
gen 6349
mp 6182 6195 6350
intro 6351
mp 6185 6194 6352
intro 6353
mp 6188 6193 6354
intro 6355
mp 6191 6192 6356
intro 6357
mp 6177 6178 6358
intro 6359
mp 5890 6126 6360
intro 6361
mp 5893 5985 6362
intro 6363
mp 5984 1915 6364
intro 6365
gen 6366
mp 5913 5927 6367
intro 6368
dne 6369
intro 6370
mp 1500 1915 1915
intro 6372
intro 6373
mp 1611 1915 6374
intro 6375
dne 6376
mp 1500 6371 6377
intro 6378
mp 1610 1915 1915
intro 6380
intro 6381
mp 1611 1915 6382
intro 6383
dne 6384
mp 1610 6379 6385
intro 6386
mp 1612 1915 1915
intro 6388
intro 6389
mp 1614 1915 6390
intro 6391
dne 6392
mp 1612 6387 6393
intro 6394
mp 1614 1915 2826
intro 6396
dne 6397
mp 1318 6395 6398
intro 6399
mp 1615 1915 1915
intro 6401
intro 6402
mp 1617 1915 6403
intro 6404
dne 6405
mp 1615 6400 6406
intro 6407
mp 1306 1915 1915
intro 6409
intro 6410
mp 1617 1915 6411
intro 6412
dne 6413
mp 1306 6408 6414
intro 6415
mp 1618 6416 1915
mp 5896 1915 6417
intro 6418
gen 6419
mp 1620 1915 6420
intro 6421
dne 6422
mp 5864 1915 6423
intro 6424
gen 6425
mp 1623 1915 6426
intro 6427
dne 6428
intro 6429
gen 6430
gen 6431
gen 6432
mp 1735 5847 6433
intro 6434
spec 1969 199 1915
= 774 1061
imp 6437 1066
imp 6438 89
imp 6439 89
imp 2334 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 1886 2912
imp 6478 6479
imp 1318 2927
imp 6481 89
imp 6482 89
imp 1306 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 2237 6491
imp 3206 6492
all 6493
imp 2939 1437
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 1420 3061
imp 6532 6533
all 6534
all 6535
spec 1520 118 1915
spec 6536 17 6537
spec 6494 5 6538
spec 6480 1 6539
mp 1475 6540 1915
mp 1420 6541 1915
mp 1515 6436 6542
intro 6543
mp 1971 1915 6544
intro 6545
gen 6546
mp 1427 1915 6547
intro 6548
dne 6549
intro 6550
intro 6551
gen 6552
gen 6553
gen 6554
mp 1598 6435 6555
intro 6556
* 5986 5
s 6558
= 1942 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 569
= 17 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
imp 6085 1257
all 6573
all 6574
all 6575
imp 6576 89
imp 6572 6577
imp 6578 89
imp 6579 89
imp 1702 6580
imp 6581 89
imp 6582 89
imp 1690 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
* 6010 5
s 6592
= 2039 6593
imp 6594 89
all 6595
imp 6596 89
* 1 6593
+ 6598 740
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6597 6604
imp 6605 89
= 715 2038
imp 6607 89
all 6608
imp 6609 89
imp 6610 1257
all 6611
all 6612
all 6613
imp 6614 89
imp 6606 6615
imp 6616 89
imp 6617 89
imp 2011 6618
imp 6619 89
imp 6620 89
imp 1999 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
= 175 1941
imp 6630 89
all 6631
imp 6632 89
= 7 431
imp 6634 89
all 6635
imp 6636 89
* 1 431
+ 6638 5
= 562 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6646 375
imp 6633 6647
all 6648
all 6649
imp 6650 89
imp 6606 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
= 715 2165
imp 6659 89
all 6660
imp 6661 89
+ 2170 118
= 17 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
= 175 2038
imp 6671 89
all 6672
imp 6673 89
imp 578 375
imp 6674 6675
all 6676
all 6677
imp 6678 89
imp 6670 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
= 804 742
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 739 6692
imp 6693 89
imp 6694 375
imp 733 6695
all 6696
all 6697
imp 6698 89
imp 729 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
all 6707
all 6708
spec 765 5 1915
spec 6709 1 6710
spec 763 174 6711
spec 6687 414 6712
= 2111 2165
imp 6714 89
all 6715
imp 6716 89
+ 2170 804
= 17 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 2187
imp 6726 89
imp 6727 89
imp 3017 6728
imp 6729 89
imp 6730 89
imp 3005 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
+ 2561 1
s 1941
* 6741 5
s 6742
= 6740 6743
imp 6744 89
all 6745
imp 6746 89
* 1 6743
+ 6748 791
= 17 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
imp 6274 1257
all 6757
all 6758
all 6759
imp 6760 89
imp 6756 6761
imp 6762 89
imp 6763 89
imp 5967 6764
imp 6765 89
imp 6766 89
imp 5955 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 118 3010
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 3009 6780
imp 6781 89
= 118 6718
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6717 6787
imp 6788 89
= 562 1205
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 1203 6794
imp 6795 89
imp 2802 1255
imp 6796 6797
imp 2182 6798
all 6799
all 6800
all 6801
imp 6802 89
imp 6789 6803
imp 6804 89
imp 6805 89
imp 6782 6806
imp 6807 89
imp 6808 89
imp 3005 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
spec 6773 5 1915
spec 6812 1 1915
mp 1999 1915 1915
= 1477 2760
imp 6818 89
all 6819
imp 6820 89
+ 2765 562
= 133 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
= 266 613
imp 6830 89
all 6831
imp 6832 89
= 266 1476
imp 6834 89
all 6835
imp 6836 89
* 51 133
s 6838
= 7 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 5
= 414 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 2755
imp 6837 6853
spec 6649 0 1915
spec 6854 414 6855
= 0 611
imp 6857 89
= 2 613
imp 6859 89
all 6860
imp 6861 89
= 0 1
imp 6863 89
imp 6864 279
imp 97 6865
spec 216 0 1915
spec 6866 611 6867
spec 97 611 1915
mp 6862 6868 6869
= 611 0
nz 133
law 6872
refl 0
law 6874
subst 197 0 611 1915 6875
mp 6871 6873 6876
intro 6877
mp 6858 6870 6878
mp 6833 6856 6879
mp 6829 6880 1915
mp 2011 1915 6881
mp 6606 1915 1915
= 17 569
imp 6884 89
* 333 562
s 6886
= 7 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 5
= 569 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
* 1197 562
s 6901
= 175 6902
imp 6903 89
all 6904
imp 6905 89
* 1 6902
+ 6907 17
= 569 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6906 6913
imp 6914 89
= 612 804
imp 6916 89
all 6917
imp 6918 89
* 5986 569
s 6920
= 715 6921
imp 6922 89
all 6923
imp 6924 89
* 1 6921
+ 6926 118
= 740 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6925 6932
imp 6933 89
* 611 569
s 6935
= 7 6936
imp 6937 89
all 6938
imp 6939 89
* 1 6936
+ 6941 5
= 740 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
imp 6949 1801
imp 6934 6950
imp 6919 6951
= 1394 791
imp 6953 89
all 6954
imp 6955 89
* 6010 740
s 6957
= 175 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 17
= 804 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
* 613 740
s 6972
= 7 6973
imp 6974 89
all 6975
imp 6976 89
* 1 6973
+ 6978 5
= 804 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
imp 6977 6984
imp 6985 89
imp 6986 1255
imp 6971 6987
imp 6956 6988
all 6989
* 1197 804
s 6991
= 175 6992
imp 6993 89
all 6994
imp 6995 89
* 1 6992
+ 6997 17
= 791 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6996 7003
imp 7004 89
* 333 804
s 7006
= 7 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 5
= 791 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
imp 7020 1255
imp 7005 7021
imp 2499 7022
all 7023
all 7024
spec 7025 17 1915
spec 6990 5 7026
spec 6952 1 7027
mp 2090 7028 1915
= 7 6921
imp 7030 89
all 7031
imp 7032 89
+ 6926 5
= 740 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 7041 89
all 7042
* 174 740
s 7044
= 7 7045
imp 7046 89
all 7047
imp 7048 89
* 1 7045
+ 7050 5
= 804 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7049 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
= 791 368
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 357 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
all 7071
spec 385 562 1915
spec 7072 414 7073
spec 7061 174 7074
= 7 6958
imp 7076 89
all 7077
imp 7078 89
+ 6963 5
= 804 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7079 7085
imp 7086 89
* 5986 414
s 7088
= 715 7089
imp 7090 89
all 7091
imp 7092 89
* 1 7089
+ 7094 118
= 562 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7093 7100
imp 7101 89
= 7 7089
imp 7103 89
all 7104
imp 7105 89
+ 7094 5
= 562 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7106 7112
imp 7113 89
* 6010 562
s 7115
= 175 7116
imp 7117 89
all 7118
imp 7119 89
* 1 7116
+ 7121 17
= 569 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7120 7127
imp 7128 89
= 7 7116
imp 7130 89
all 7131
imp 7132 89
+ 7121 5
= 569 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7133 7139
imp 7140 89
imp 7141 110
imp 7129 7142
* 2163 569
s 7144
= 175 7145
imp 7146 89
all 7147
imp 7148 89
* 1 7145
+ 7150 17
= 740 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7149 7156
imp 7157 89
= 7 7145
imp 7159 89
all 7160
imp 7161 89
+ 7150 5
= 740 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7162 7168
imp 7169 89
imp 7170 110
imp 7158 7171
all 7172
= 175 6291
imp 7174 89
all 7175
imp 7176 89
+ 6296 17
= 804 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 6304 110
imp 7185 7186
all 7187
all 7188
= 791 512
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 510 7194
imp 7195 89
= 791 667
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 666 7201
imp 7202 89
imp 7203 110
imp 7196 7204
all 7205
all 7206
all 7207
spec 680 414 1915
spec 7208 133 7209
spec 7189 333 7210
spec 7173 1 7211
spec 7143 17 7212
+ 5986 1
= 7214 2110
imp 7215 89
all 7216
imp 7217 89
+ 6010 1
= 7219 2561
imp 7220 89
all 7221
imp 7222 89
imp 7087 7141
imp 7223 7224
s 790
= 175 7226
imp 7227 89
all 7228
imp 7229 89
* 174 804
s 7231
= 7 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 5
= 791 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
imp 7245 749
imp 7230 7246
all 7247
spec 7248 333 1915
spec 7225 1 7249
= 7219 6
imp 7251 89
all 7252
imp 7253 89
imp 5823 7254
spec 181 333 1915
spec 7255 740 7256
mp 6919 7257 1915
mp 7218 7250 7258
mp 7041 7259 1915
mp 7114 7213 7260
mp 7102 7261 1915
subst 7087 1 17 7262 1915
mp 6934 1915 7263
intro 7264
gen 7265
mp 7043 7075 7266
intro 7267
dne 7268
mp 6915 7029 7269
imp 6949 89
all 7271
spec 7061 17 7074
= 175 6936
imp 7274 89
all 7275
imp 7276 89
+ 6941 17
= 740 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
* 611 414
s 7286
= 175 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 17
= 562 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
= 7 7287
imp 7301 89
all 7302
imp 7303 89
+ 7292 5
= 562 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7304 7310
imp 7311 89
* 613 562
s 7313
= 175 7314
imp 7315 89
all 7316
imp 7317 89
* 1 7314
+ 7319 17
= 569 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
= 7 7314
imp 7328 89
all 7329
imp 7330 89
+ 7319 5
= 569 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
imp 7339 110
imp 7327 7340
* 1476 569
s 7342
= 175 7343
imp 7344 89
all 7345
imp 7346 89
* 1 7343
+ 7348 17
= 740 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7347 7354
imp 7355 89
= 7 7343
imp 7357 89
all 7358
imp 7359 89
+ 7348 5
= 740 7361
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 7360 7366
imp 7367 89
imp 7368 110
imp 7356 7369
all 7370
spec 7189 118 7210
spec 7371 1 7372
spec 7341 5 7373
= 612 2110
imp 7375 89
all 7376
imp 7377 89
= 1394 2561
imp 7379 89
all 7380
imp 7381 89
imp 6986 7339
imp 7382 7383
spec 7248 118 1915
spec 7384 1 7385
= 3708 2110
imp 7387 89
all 7388
imp 7389 89
+ 791 1
= 7391 5
imp 7392 89
all 7393
imp 7394 89
imp 7395 5823
imp 6956 7396
= 1477 17
imp 7398 89
all 7399
imp 7400 89
= 1477 5
imp 7402 89
all 7403
imp 7404 89
imp 114 7405
imp 7401 7406
all 7407
spec 131 333 1915
spec 7408 740 7409
spec 7397 2038 7410
mp 6919 7411 1915
spec 108 740 1915
mp 7390 7412 7413
mp 7378 7386 7414
mp 6949 7415 1915
mp 7312 7374 7416
mp 7300 7417 1915
subst 6986 1 5 7418 1915
mp 7285 1915 7419
intro 7420
gen 7421
mp 7272 7273 7422
intro 7423
dne 7424
mp 6900 7270 7425
intro 7426
= 119 740
imp 7428 89
all 7429
imp 7430 89
imp 2069 89
imp 7432 5566
imp 685 7433
spec 216 17 1915
spec 7434 569 7435
imp 5600 685
spec 302 17 1915
spec 7437 569 7438
mp 6610 7439 1915
mp 7431 7436 7440
mp 6885 7441 1915
mp 2090 7427 7442
mp 1255 1915 7443
intro 7444
= 789 1014
imp 7446 1526
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
s 2038
* 7485 133
s 7486
= 175 7487
imp 7488 89
all 7489
imp 7490 89
* 1 7487
+ 7492 17
= 414 7493
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 7491 7498
imp 7499 89
+ 7226 1
= 7501 7487
imp 7502 89
all 7503
imp 7504 89
+ 7492 790
= 414 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7505 7511
imp 7512 89
s 789
+ 7514 1
s 2110
* 7516 414
s 7517
= 7515 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 789
= 562 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
= 7 7518
imp 7532 89
all 7533
imp 7534 89
+ 7523 5
= 562 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7535 7541
imp 7542 89
= 790 1
imp 7543 7544
imp 7531 7545
s 2561
* 7547 562
s 7548
= 175 7549
imp 7550 89
all 7551
imp 7552 89
* 1 7549
+ 7554 17
= 569 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 7553 7560
imp 7561 89
= 7 7549
imp 7563 89
all 7564
imp 7565 89
+ 7554 5
= 569 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7566 7572
imp 7573 89
imp 7574 110
imp 7562 7575
all 7576
* 333 569
s 7578
= 175 7579
imp 7580 89
all 7581
imp 7582 89
* 1 7579
+ 7584 17
= 740 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7583 7590
imp 7591 89
= 7 7579
imp 7593 89
all 7594
imp 7595 89
+ 7584 5
= 740 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7596 7602
imp 7603 89
imp 7604 110
imp 7592 7605
all 7606
all 7607
= 804 512
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 510 7613
imp 7614 89
= 804 667
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 666 7620
imp 7621 89
imp 7622 110
imp 7615 7623
all 7624
all 7625
all 7626
spec 680 133 1915
spec 7627 118 7628
spec 7608 1941 7629
spec 7577 791 7630
spec 7546 5 7631
mp 7513 7632 1915
s 6
* 7634 414
s 7635
= 715 7636
imp 7637 89
all 7638
imp 7639 89
* 1 7636
+ 7641 118
= 562 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7640 7647
imp 7648 89
subst 7649 17 569 1915 1915
mp 7500 7633 7650
= 972 1014
imp 7652 1217
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
* 2038 133
s 7691
= 7 7692
imp 7693 89
all 7694
imp 7695 89
* 1 7692
+ 7697 5
= 414 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7696 7703
imp 7704 89
= 6740 7692
imp 7706 89
all 7707
imp 7708 89
+ 7697 791
= 414 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7709 7715
imp 7716 89
* 2110 414
s 7718
= 7501 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 790
= 562 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
= 7 7719
imp 7733 89
all 7734
imp 7735 89
+ 7724 5
= 562 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7736 7742
imp 7743 89
imp 7744 836
imp 7732 7745
* 2561 562
s 7747
= 175 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 17
= 569 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
= 7 7748
imp 7762 89
all 7763
imp 7764 89
+ 7753 5
= 569 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7773 110
imp 7761 7774
all 7775
spec 7608 569 7629
spec 7776 804 7777
spec 7746 1 7778
* 2038 562
s 7780
= 6740 7781
imp 7782 89
all 7783
imp 7784 89
* 1 7781
+ 7786 791
= 569 7787
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7785 7792
imp 7793 89
= 2039 2038
imp 7795 89
all 7796
imp 7797 89
= 2111 2110
imp 7799 89
all 7800
imp 7801 89
* 2110 569
s 7803
= 7 7804
imp 7805 89
all 7806
imp 7807 89
* 1 7804
+ 7809 5
= 740 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7808 7815
imp 7816 89
imp 7817 7744
imp 7802 7818
= 175 2561
imp 7820 89
all 7821
imp 7822 89
imp 7058 578
imp 7823 7824
all 7825
spec 7826 569 1915
spec 7819 804 7827
spec 92 1941 1915
mp 7798 7828 7829
mp 7794 7830 1915
mp 7717 7779 7831
s 5705
= 175 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 17
= 562 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
subst 7846 17 569 1915 1915
mp 7705 7832 7847
subst 7690 804 1 7848 1915
subst 7484 791 5 7651 7849
mp 1255 1915 7850
intro 7851
mp 6885 7445 7852
intro 7853
dne 7854
intro 7855
intro 7856
intro 7857
gen 7858
gen 7859
gen 7860
mp 6614 6883 7861
intro 7862
mp 6617 6882 7863
intro 7864
mp 6620 6817 7865
intro 7866
mp 6623 6816 7867
intro 7868
mp 6814 6815 7869
intro 7870
intro 7871
mp 6650 1915 1915
intro 7873
intro 7874
mp 6652 1915 7875
intro 7876
dne 7877
mp 6650 7872 7878
intro 7879
intro 6883
intro 7881
mp 6652 1915 7882
intro 7883
dne 7884
mp 6606 7880 7885
intro 7886
mp 6653 7887 1915
mp 6775 1915 7888
intro 7889
gen 7890
mp 6655 1915 7891
intro 7892
dne 7893
mp 6739 1915 7894
intro 7895
gen 7896
mp 6658 6713 7897
intro 7898
dne 7899
intro 7900
mp 1341 1915 1915
intro 7902
intro 7903
mp 1407 1915 7904
intro 7905
dne 7906
mp 1341 7901 7907
intro 7908
mp 1406 1915 1915
intro 7910
intro 7911
mp 1407 1915 7912
intro 7913
dne 7914
mp 1406 7909 7915
intro 7916
mp 1408 1915 1915
intro 7918
intro 7919
mp 1410 1915 7920
intro 7921
dne 7922
mp 1408 7917 7923
intro 7924
mp 1410 1915 2826
intro 7926
dne 7927
mp 1318 7925 7928
intro 7929
mp 1411 1915 1915
intro 7931
intro 7932
mp 1413 1915 7933
intro 7934
dne 7935
mp 1411 7930 7936
intro 7937
mp 1413 1915 6411
intro 7939
dne 7940
mp 1306 7938 7941
intro 7942
mp 1414 7943 1915
mp 6629 1915 7944
intro 7945
gen 7946
mp 1416 1915 7947
intro 7948
dne 7949
mp 6591 1915 7950
intro 7951
gen 7952
mp 1419 1915 7953
intro 7954
dne 7955
intro 7956
intro 7957
gen 7958
gen 7959
gen 7960
gen 7961
mp 1521 6557 7962
intro 7963
imp 1886 2728
imp 1306 7965
= 133 5
imp 2237 7967
imp 1690 7968
all 7969
spec 1424 17 1915
spec 7970 5 7971
spec 7966 1 7972
mp 1177 7973 1915
mp 1420 7974 1915
mp 37 1915 7975
intro 7976
gen 7977
mp 1427 1915 7978
intro 7979
dne 7980
intro 7981
intro 7982
gen 7983
gen 7984
mp 1432 7964 7985
intro 7986
= 17 0
imp 7988 89
= 118 199
imp 7990 89
all 7991
spec 204 17 1915
mp 7989 7993 1915
= 414 693
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 691 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
= 562 368
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 357 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
all 8014
spec 385 17 1915
spec 8015 5 8016
spec 8004 1 8017
imp 3100 89
imp 5955 8019
spec 1392 562 1915
spec 8020 1 8021
mp 3005 8022 1915
s 174
* 8024 118
s 8025
= 1942 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 569
= 133 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
= 2039 1199
imp 8040 89
all 8041
imp 8042 89
+ 1204 740
= 414 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8043 8049
imp 8050 89
imp 674 3100
imp 8051 8052
imp 1337 8053
= 612 569
imp 8055 89
all 8056
imp 8057 89
= 175 7089
imp 8059 89
all 8060
imp 8061 89
+ 7094 17
= 562 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8062 8068
imp 8069 89
imp 7312 1255
imp 8070 8071
imp 8058 8072
all 8073
imp 6900 1255
imp 6915 8075
imp 2090 8076
all 8077
all 8078
spec 8079 5 1915
spec 8074 562 8080
spec 8054 1 8081
subst 5760 133 6 1915 5762
spec 92 6 1915
subst 5794 6 133 8083 8084
mp 561 8082 8085
= 2039 475
imp 8087 89
all 8088
imp 8089 89
* 1 475
+ 8091 740
= 414 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8090 8097
imp 8098 89
subst 8099 133 6 1915 1915
mp 8039 8086 8100
mp 375 8101 1915
mp 2977 8023 8102
intro 8103
dne 8104
mp 3422 1915 8105
intro 8106
gen 8107
mp 382 8018 8108
intro 8109
dne 8110
mp 3421 1915 8111
intro 8112
gen 8113
mp 7992 7994 8114
intro 8115
dne 8116
mp 3420 1915 8117
intro 8118
= 1477 2730
imp 8120 89
all 8121
imp 8122 89
+ 2735 562
= 118 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8123 8129
imp 8130 89
imp 2755 5631
imp 8131 8132
spec 2788 133 2810
spec 8133 118 8134
* 6 17
s 8136
= 1477 8137
imp 8138 89
all 8139
imp 8140 89
* 1 8137
+ 8142 562
= 118 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
subst 8150 17 0 1915 1915
mp 1702 8135 8151
mp 1318 8152 1915
mp 3420 1915 8153
intro 8154
mp 7989 8119 8155
intro 8156
dne 8157
intro 8158
mp 1341 8159 7907
intro 8160
mp 1406 8161 7915
intro 8162
mp 1408 8163 7923
intro 8164
mp 1318 8165 7928
intro 8166
mp 1411 8167 7936
intro 8168
mp 1306 8169 7941
intro 8170
mp 1414 8171 1915
mp 3420 1915 8172
intro 8173
gen 8174
mp 1416 1915 8175
intro 8176
dne 8177
mp 2728 1915 8178
intro 8179
gen 8180
mp 1419 1915 8181
intro 8182
dne 8183
intro 8184
intro 8185
gen 8186
gen 8187
gen 8188
mp 1425 7987 8189
intro 8190
= 973 1014
= 977 1061
imp 8193 1066
imp 8194 89
imp 8195 89
imp 8192 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
= 790 0
= 791 978
= 804 767
= 740 768
= 569 772
= 562 773
= 414 774
= 133 784
= 118 785
= 17 789
imp 8243 89
imp 8242 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 89
imp 8240 8250
imp 8251 89
imp 8252 89
imp 8239 8253
imp 8254 89
imp 8255 89
imp 8238 8256
imp 8257 89
imp 8258 89
imp 8237 8259
imp 8260 89
imp 8261 89
imp 8236 8262
imp 8263 89
imp 8264 89
imp 8235 8265
imp 8266 89
imp 8267 89
imp 8234 8268
imp 8269 89
= 266 0
imp 8271 89
all 8272
imp 8273 89
spec 187 0 1915
subst 279 790 0 1915 1915
mp 8274 8275 8276
intro 8277
mp 8243 1915 1915
intro 8279
intro 8280
mp 8245 1915 8281
intro 8282
dne 8283
mp 8243 8278 8284
intro 8285
mp 8242 1915 1915
intro 8287
intro 8288
mp 8245 1915 8289
intro 8290
dne 8291
mp 8242 8286 8292
intro 8293
mp 8246 1915 1915
intro 8295
intro 8296
mp 8248 1915 8297
intro 8298
dne 8299
mp 8246 8294 8300
intro 8301
mp 8241 1915 1915
intro 8303
intro 8304
mp 8248 1915 8305
intro 8306
dne 8307
mp 8241 8302 8308
intro 8309
mp 8249 1915 1915
intro 8311
intro 8312
mp 8251 1915 8313
intro 8314
dne 8315
mp 8249 8310 8316
intro 8317
mp 8240 1915 1915
intro 8319
intro 8320
mp 8251 1915 8321
intro 8322
dne 8323
mp 8240 8318 8324
intro 8325
mp 8252 1915 1915
intro 8327
intro 8328
mp 8254 1915 8329
intro 8330
dne 8331
mp 8252 8326 8332
intro 8333
mp 8239 1915 1915
intro 8335
intro 8336
mp 8254 1915 8337
intro 8338
dne 8339
mp 8239 8334 8340
intro 8341
mp 8255 1915 1915
intro 8343
intro 8344
mp 8257 1915 8345
intro 8346
dne 8347
mp 8255 8342 8348
intro 8349
mp 8238 1915 1915
intro 8351
intro 8352
mp 8257 1915 8353
intro 8354
dne 8355
mp 8238 8350 8356
intro 8357
mp 8258 1915 1915
intro 8359
intro 8360
mp 8260 1915 8361
intro 8362
dne 8363
mp 8258 8358 8364
intro 8365
mp 8237 1915 1915
intro 8367
intro 8368
mp 8260 1915 8369
intro 8370
dne 8371
mp 8237 8366 8372
intro 8373
mp 8261 1915 1915
intro 8375
intro 8376
mp 8263 1915 8377
intro 8378
dne 8379
mp 8261 8374 8380
intro 8381
mp 8236 1915 1915
intro 8383
intro 8384
mp 8263 1915 8385
intro 8386
dne 8387
mp 8236 8382 8388
intro 8389
mp 8264 1915 1915
intro 8391
intro 8392
mp 8266 1915 8393
intro 8394
dne 8395
mp 8264 8390 8396
intro 8397
mp 8235 1915 1915
intro 8399
intro 8400
mp 8266 1915 8401
intro 8402
dne 8403
mp 8235 8398 8404
intro 8405
mp 8267 1915 1915
intro 8407
intro 8408
mp 8269 1915 8409
intro 8410
dne 8411
mp 8267 8406 8412
intro 8413
mp 8234 1915 1915
intro 8415
intro 8416
mp 8269 1915 8417
intro 8418
dne 8419
mp 8234 8414 8420
intro 8421
+ 0 978
* 8423 8423
+ 8424 0
+ 8425 4327
* 8426 8426
+ 8427 8425
+ 8428 4462
* 8429 8429
+ 8430 8428
= 1014 8431
+ 414 230
* 8433 8433
+ 8434 414
+ 4207 8435
* 8436 8436
+ 8437 4207
+ 3607 8438
* 8439 8439
+ 8440 3607
+ 0 977
* 8442 8442
+ 8443 0
+ 8444 4386
* 8445 8445
+ 8446 8444
+ 784 1
* 8448 8448
+ 8449 784
+ 774 8450
* 8451 8451
+ 8452 774
+ 4264 8453
* 8454 8454
+ 8455 4264
+ 8447 8456
* 8457 8457
+ 8458 8447
= 8441 8459
= 789 0
= 790 977
imp 8241 7432
imp 8463 89
imp 8464 89
imp 8240 8465
imp 8466 89
imp 8467 89
imp 8239 8468
imp 8469 89
imp 8470 89
imp 8238 8471
imp 8472 89
imp 8473 89
imp 8237 8474
imp 8475 89
imp 8476 89
imp 8236 8477
imp 8478 89
imp 8479 89
imp 8235 8480
imp 8481 89
imp 8482 89
imp 8462 8483
imp 8484 89
imp 8485 89
imp 8461 8486
imp 8487 89
imp 8460 8488
+ 414 133
* 8490 8490
+ 8491 414
+ 562 8492
* 8493 8493
+ 8494 562
+ 999 8495
* 8496 8496
+ 8497 999
+ 908 8498
* 8499 8499
+ 8500 908
+ 0 973
* 8502 8502
+ 8503 0
+ 8504 984
* 8505 8505
+ 8506 8504
+ 773 248
* 8508 8508
+ 8509 773
+ 990 8510
* 8511 8511
+ 8512 990
+ 8507 8513
* 8514 8514
+ 8515 8507
= 8501 8516
= 785 0
= 789 973
imp 2756 89
imp 5751 8520
imp 8521 89
imp 8522 89
imp 8239 8523
imp 8524 89
imp 8525 89
imp 8238 8526
imp 8527 89
imp 8528 89
imp 8237 8529
imp 8530 89
imp 8531 89
imp 8236 8532
imp 8533 89
imp 8534 89
imp 8235 8535
imp 8536 89
imp 8537 89
imp 8462 8538
imp 8539 89
imp 8540 89
imp 8519 8541
imp 8542 89
imp 8543 89
imp 8518 8544
imp 8545 89
imp 8517 8546
all 8547
+ 800 816
* 8549 8549
+ 8550 800
+ 0 972
* 8552 8552
+ 8553 0
+ 8554 3558
* 8555 8555
+ 8556 8554
+ 771 819
* 8558 8558
+ 8559 771
+ 8557 8560
* 8561 8561
+ 8562 8557
= 8551 8563
= 784 0
= 785 972
= 569 17
= 562 5
imp 5631 89
imp 8568 8569
imp 8570 89
imp 8571 89
imp 8567 8572
imp 8573 89
imp 8574 89
imp 8237 8575
imp 8576 89
imp 8577 89
imp 8236 8578
imp 8579 89
imp 8580 89
imp 8235 8581
imp 8582 89
imp 8583 89
imp 8462 8584
imp 8585 89
imp 8586 89
imp 8519 8587
imp 8588 89
imp 8589 89
imp 8566 8590
imp 8591 89
imp 8592 89
imp 8565 8593
imp 8594 89
imp 8564 8595
all 8596
all 8597
+ 740 4207
* 8599 8599
+ 8600 740
+ 902 8601
* 8602 8602
+ 8603 902
+ 4398 8604
* 8605 8605
+ 8606 4398
+ 0 3432
* 8608 8608
+ 8609 0
+ 8610 4258
* 8611 8611
+ 8612 8610
+ 978 118
* 8614 8614
+ 8615 978
+ 8616 819
* 8617 8617
+ 8618 8616
+ 8613 8619
* 8620 8620
+ 8621 8613
= 8607 8622
= 774 0
= 784 3432
= 804 118
= 740 17
= 569 5
= 562 1
imp 8629 89
imp 8628 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8635 89
imp 8626 8636
imp 8637 89
imp 8638 89
imp 8235 8639
imp 8640 89
imp 8641 89
imp 8462 8642
imp 8643 89
imp 8644 89
imp 8519 8645
imp 8646 89
imp 8647 89
imp 8566 8648
imp 8649 89
imp 8650 89
imp 8625 8651
imp 8652 89
imp 8653 89
imp 8624 8654
imp 8655 89
imp 8623 8656
all 8657
all 8658
all 8659
+ 4462 1005
* 8661 8661
+ 8662 4462
+ 0 3485
* 8664 8664
+ 8665 0
+ 8666 4321
* 8667 8667
+ 8668 8666
+ 8669 822
* 8670 8670
+ 8671 8669
= 8663 8672
= 773 0
= 774 3485
= 790 133
= 791 118
= 804 17
= 740 5
imp 5758 89
imp 8679 8680
imp 8681 89
imp 8682 89
imp 8678 8683
imp 8684 89
imp 8685 89
imp 8677 8686
imp 8687 89
imp 8688 89
imp 8676 8689
imp 8690 89
imp 8691 89
imp 8519 8692
imp 8693 89
imp 8694 89
imp 8566 8695
imp 8696 89
imp 8697 89
imp 8625 8698
imp 8699 89
imp 8700 89
imp 8675 8701
imp 8702 89
imp 8703 89
imp 8674 8704
imp 8705 89
imp 8673 8706
all 8707
all 8708
all 8709
all 8710
+ 774 788
* 8712 8712
+ 8713 774
+ 4264 8714
* 8715 8715
+ 8716 4264
+ 8717 3607
* 8718 8718
+ 8719 8717
+ 0 3430
* 8721 8721
+ 8722 0
+ 3432 414
* 8724 8724
+ 8725 3432
+ 3485 8726
* 8727 8727
+ 8728 3485
+ 8723 8729
* 8730 8730
+ 8731 8723
+ 8732 822
* 8733 8733
+ 8734 8732
= 8720 8735
= 772 0
= 773 3430
= 785 414
= 789 133
= 790 118
= 791 17
= 804 5
= 740 1
imp 8744 89
imp 8743 8745
imp 8746 89
imp 8747 89
imp 8742 8748
imp 8749 89
imp 8750 89
imp 8741 8751
imp 8752 89
imp 8753 89
imp 8740 8754
imp 8755 89
imp 8756 89
imp 8739 8757
imp 8758 89
imp 8759 89
imp 8625 8760
imp 8761 89
imp 8762 89
imp 8675 8763
imp 8764 89
imp 8765 89
imp 8738 8766
imp 8767 89
imp 8768 89
imp 8737 8769
imp 8770 89
imp 8736 8771
all 8772
all 8773
all 8774
all 8775
all 8776
+ 993 908
* 8778 8778
+ 8779 993
+ 0 3959
* 8781 8781
+ 8782 0
+ 3430 810
* 8784 8784
+ 8785 3430
+ 8783 8786
* 8787 8787
+ 8788 8783
+ 8789 822
* 8790 8790
+ 8791 8789
= 8780 8792
= 768 0
= 772 3959
= 774 562
= 784 414
= 785 133
= 789 118
= 790 17
= 791 5
= 804 1
imp 8802 89
imp 8801 8803
imp 8804 89
imp 8805 89
imp 8800 8806
imp 8807 89
imp 8808 89
imp 8799 8809
imp 8810 89
imp 8811 89
imp 8798 8812
imp 8813 89
imp 8814 89
imp 8797 8815
imp 8816 89
imp 8817 89
imp 8796 8818
imp 8819 89
imp 8820 89
imp 8738 8821
imp 8822 89
imp 8823 89
imp 8795 8824
imp 8825 89
imp 8826 89
imp 8794 8827
imp 8828 89
imp 8793 8829
all 8830
all 8831
all 8832
all 8833
all 8834
all 8835
+ 0 3987
* 8837 8837
+ 8838 0
+ 8839 813
* 8840 8840
+ 8841 8839
+ 8842 822
* 8843 8843
+ 8844 8842
= 803 8845
= 767 0
= 768 3987
imp 8848 858
imp 8849 89
imp 8850 89
imp 8847 8851
imp 8852 89
imp 8846 8853
all 8854
all 8855
all 8856
all 8857
all 8858
all 8859
all 8860
+ 4270 4398
* 8862 8862
+ 8863 4270
= 8864 920
= 978 0
= 767 740
= 768 569
= 772 562
= 773 414
= 774 133
= 784 118
= 785 17
= 789 5
imp 7544 89
imp 8874 8875
imp 8876 89
imp 8877 89
imp 8873 8878
imp 8879 89
imp 8880 89
imp 8872 8881
imp 8882 89
imp 8883 89
imp 8871 8884
imp 8885 89
imp 8886 89
imp 8870 8887
imp 8888 89
imp 8889 89
imp 8869 8890
imp 8891 89
imp 8892 89
imp 8868 8893
imp 8894 89
imp 8895 89
imp 8867 8896
imp 8897 89
imp 8898 89
imp 8866 8899
imp 8900 89
imp 8865 8901
all 8902
all 8903
all 8904
all 8905
all 8906
all 8907
all 8908
all 8909
+ 4330 4462
* 8911 8911
+ 8912 4330
= 8913 825
imp 3528 89
imp 3496 8915
imp 8916 89
imp 8917 89
imp 3495 8918
imp 8919 89
imp 8920 89
imp 3494 8921
imp 8922 89
imp 8923 89
imp 3493 8924
imp 8925 89
imp 8926 89
imp 3492 8927
imp 8928 89
imp 8929 89
imp 3491 8930
imp 8931 89
imp 8932 89
imp 3490 8933
imp 8934 89
imp 8935 89
imp 3489 8936
imp 8937 89
imp 8914 8938
all 8939
all 8940
all 8941
all 8942
all 8943
all 8944
all 8945
all 8946
all 8947
+ 784 791
* 8949 8949
+ 8950 784
+ 774 8951
* 8952 8952
+ 8953 774
+ 4264 8954
* 8955 8955
+ 8956 4264
+ 4389 8957
* 8958 8958
+ 8959 4389
= 8960 825
= 973 804
= 977 740
= 978 569
= 767 562
= 768 414
= 772 133
= 773 118
= 774 17
= 784 5
imp 8970 837
imp 8971 89
imp 8972 89
imp 8969 8973
imp 8974 89
imp 8975 89
imp 8968 8976
imp 8977 89
imp 8978 89
imp 8967 8979
imp 8980 89
imp 8981 89
imp 8966 8982
imp 8983 89
imp 8984 89
imp 8965 8985
imp 8986 89
imp 8987 89
imp 8964 8988
imp 8989 89
imp 8990 89
imp 8963 8991
imp 8992 89
imp 8993 89
imp 8962 8994
imp 8995 89
imp 8961 8996
all 8997
all 8998
all 8999
all 9000
all 9001
all 9002
all 9003
all 9004
all 9005
all 9006
+ 773 794
* 9008 9008
+ 9009 773
+ 990 9010
* 9011 9011
+ 9012 990
+ 987 9013
* 9014 9014
+ 9015 987
= 9016 825
= 972 804
= 973 740
= 977 569
= 978 562
= 767 414
= 768 133
= 772 118
= 773 17
imp 9025 840
imp 9026 89
imp 9027 89
imp 9024 9028
imp 9029 89
imp 9030 89
imp 9023 9031
imp 9032 89
imp 9033 89
imp 9022 9034
imp 9035 89
imp 9036 89
imp 9021 9037
imp 9038 89
imp 9039 89
imp 9020 9040
imp 9041 89
imp 9042 89
imp 9019 9043
imp 9044 89
imp 9045 89
imp 9018 9046
imp 9047 89
imp 9017 9048
all 9049
all 9050
all 9051
all 9052
all 9053
all 9054
all 9055
all 9056
all 9057
all 9058
all 9059
+ 771 797
* 9061 9061
+ 9062 771
+ 3561 9063
* 9064 9064
+ 9065 3561
= 9066 825
= 3432 804
= 972 740
= 973 569
= 977 562
= 978 414
= 767 133
= 768 118
imp 9074 843
imp 9075 89
imp 9076 89
imp 9073 9077
imp 9078 89
imp 9079 89
imp 9072 9080
imp 9081 89
imp 9082 89
imp 9071 9083
imp 9084 89
imp 9085 89
imp 9070 9086
imp 9087 89
imp 9088 89
imp 9069 9089
imp 9090 89
imp 9091 89
imp 9068 9092
imp 9093 89
imp 9067 9094
all 9095
all 9096
all 9097
all 9098
all 9099
all 9100
all 9101
all 9102
all 9103
all 9104
all 9105
all 9106
+ 978 785
* 9108 9108
+ 9109 978
+ 9110 797
* 9111 9111
+ 9112 9110
+ 4261 9113
* 9114 9114
+ 9115 4261
= 9116 825
= 3485 804
= 3432 740
= 972 569
= 973 562
= 977 414
= 978 133
imp 9123 846
imp 9124 89
imp 9125 89
imp 9122 9126
imp 9127 89
imp 9128 89
imp 9121 9129
imp 9130 89
imp 9131 89
imp 9120 9132
imp 9133 89
imp 9134 89
imp 9119 9135
imp 9136 89
imp 9137 89
imp 9118 9138
imp 9139 89
imp 9117 9140
all 9141
all 9142
all 9143
all 9144
all 9145
all 9146
all 9147
all 9148
all 9149
all 9150
all 9151
all 9152
all 9153
+ 4324 800
* 9155 9155
+ 9156 4324
= 9157 825
= 3430 804
= 3485 740
= 3432 569
= 972 562
= 973 414
imp 9163 849
imp 9164 89
imp 9165 89
imp 9162 9166
imp 9167 89
imp 9168 89
imp 9161 9169
imp 9170 89
imp 9171 89
imp 9160 9172
imp 9173 89
imp 9174 89
imp 9159 9175
imp 9176 89
imp 9158 9177
all 9178
all 9179
all 9180
all 9181
all 9182
all 9183
all 9184
all 9185
all 9186
all 9187
all 9188
all 9189
all 9190
all 9191
+ 3432 774
* 9193 9193
+ 9194 3432
+ 3485 9195
* 9196 9196
+ 9197 3485
+ 4377 9198
* 9199 9199
+ 9200 4377
+ 9201 800
* 9202 9202
+ 9203 9201
= 9204 825
= 3959 804
= 3430 740
= 3485 569
= 3432 562
imp 9209 852
imp 9210 89
imp 9211 89
imp 9208 9212
imp 9213 89
imp 9214 89
imp 9207 9215
imp 9216 89
imp 9217 89
imp 9206 9218
imp 9219 89
imp 9205 9220
all 9221
all 9222
all 9223
all 9224
all 9225
all 9226
all 9227
all 9228
all 9229
all 9230
all 9231
all 9232
all 9233
all 9234
all 9235
+ 3430 777
* 9237 9237
+ 9238 3430
+ 4447 9239
* 9240 9240
+ 9241 4447
+ 9242 800
* 9243 9243
+ 9244 9242
= 9245 825
= 3987 804
= 3959 740
= 3430 569
imp 9249 855
imp 9250 89
imp 9251 89
imp 9248 9252
imp 9253 89
imp 9254 89
imp 9247 9255
imp 9256 89
imp 9246 9257
all 9258
all 9259
all 9260
all 9261
all 9262
all 9263
all 9264
all 9265
all 9266
all 9267
all 9268
all 9269
all 9270
all 9271
all 9272
all 9273
+ 4508 780
* 9275 9275
+ 9276 4508
+ 9277 800
* 9278 9278
+ 9279 9277
= 9280 825
= 4505 804
= 3987 740
imp 9283 858
imp 9284 89
imp 9285 89
imp 9282 9286
imp 9287 89
imp 9281 9288
all 9289
all 9290
all 9291
all 9292
all 9293
all 9294
all 9295
all 9296
all 9297
all 9298
all 9299
all 9300
all 9301
all 9302
all 9303
all 9304
all 9305
+ 4571 768
* 9307 9307
+ 9308 4571
+ 9309 780
* 9310 9310
+ 9311 9309
+ 9312 800
* 9313 9313
+ 9314 9312
= 9315 825
= 4571 804
imp 9317 861
imp 9318 89
imp 9316 9319
all 9320
all 9321
all 9322
all 9323
all 9324
all 9325
all 9326
all 9327
all 9328
all 9329
all 9330
all 9331
all 9332
all 9333
all 9334
all 9335
all 9336
all 9337
spec 883 790 1915
spec 9338 791 9339
spec 9306 804 9340
spec 9274 740 9341
spec 9236 569 9342
spec 9192 562 9343
spec 9154 414 9344
spec 9107 133 9345
spec 9060 118 9346
spec 9007 17 9347
spec 8948 0 9348
spec 8910 978 9349
spec 8861 767 9350
spec 8836 768 9351
spec 8777 772 9352
spec 8711 773 9353
spec 8660 774 9354
spec 8598 784 9355
spec 8548 785 9356
spec 8489 789 9357
= 8441 1
subst 3634 973 1014 1915 3636
subst 9359 973 8431 1915 9360
mp 8432 9358 9361
mp 8270 8422 9362
intro 9363
mp 971 9364 5317
intro 9365
mp 961 9366 5325
intro 9367
mp 8194 1915 5330
intro 9369
dne 9370
mp 1065 9368 9371
intro 9372
mp 8193 1915 1915
intro 9374
intro 9375
mp 8194 1915 9376
intro 9377
dne 9378
mp 8193 9373 9379
intro 9380
mp 8195 1915 1915
intro 9382
intro 9383
mp 8197 1915 9384
intro 9385
dne 9386
mp 8195 9381 9387
intro 9388
mp 8192 1915 1915
intro 9390
intro 9391
mp 8197 1915 9392
intro 9393
dne 9394
mp 8192 9389 9395
intro 9396
mp 8198 9397 1915
mp 89 1915 9398
intro 9399
gen 9400
mp 8200 1915 9401
intro 9402
dne 9403
mp 89 1915 9404
intro 9405
gen 9406
mp 8203 1915 9407
intro 9408
dne 9409
mp 89 1915 9410
intro 9411
gen 9412
mp 8206 1915 9413
intro 9414
dne 9415
mp 89 1915 9416
intro 9417
gen 9418
mp 8209 1915 9419
intro 9420
dne 9421
mp 89 1915 9422
intro 9423
gen 9424
mp 8212 1915 9425
intro 9426
dne 9427
mp 89 1915 9428
intro 9429
gen 9430
mp 8215 1915 9431
intro 9432
dne 9433
mp 89 1915 9434
intro 9435
gen 9436
mp 8218 1915 9437
intro 9438
dne 9439
mp 89 1915 9440
intro 9441
gen 9442
mp 8221 1915 9443
intro 9444
dne 9445
mp 89 1915 9446
intro 9447
gen 9448
mp 8224 1915 9449
intro 9450
dne 9451
mp 89 1915 9452
intro 9453
gen 9454
mp 8227 1915 9455
intro 9456
dne 9457
mp 89 1915 9458
intro 9459
gen 9460
mp 8230 1915 9461
intro 9462
dne 9463
mp 89 1915 9464
intro 9465
gen 9466
mp 8233 1915 9467
intro 9468
dne 9469
mp 89 1915 9470
intro 9471
gen 9472
mp 1364 1915 9473
intro 9474
dne 9475
mp 89 1915 9476
intro 9477
gen 9478
mp 1367 1915 9479
intro 9480
dne 9481
mp 89 1915 9482
intro 9483
gen 9484
mp 1370 1915 9485
intro 9486
dne 9487
mp 89 1915 9488
intro 9489
gen 9490
mp 1373 1915 9491
intro 9492
dne 9493
mp 89 1915 9494
intro 9495
gen 9496
mp 1376 1915 9497
intro 9498
dne 9499
mp 89 1915 9500
intro 9501
gen 9502
mp 1379 1915 9503
intro 9504
dne 9505
mp 89 1915 9506
intro 9507
gen 9508
mp 1382 1915 9509
intro 9510
dne 9511
mp 89 1915 9512
intro 9513
gen 9514
mp 1385 1915 9515
intro 9516
dne 9517
mp 89 1915 9518
intro 9519
gen 9520
mp 1388 1915 9521
intro 9522
dne 9523
intro 9524
intro 9525
gen 9526
gen 9527
mp 1393 8191 9528
intro 9529
spec 1357 0 1915
spec 1277 1 1915
mp 1149 9532 1915
mp 1276 9531 9533
intro 9534
intro 9535
gen 9536
mp 1361 9530 9537
intro 9538
= 175 1179
imp 9540 89
all 9541
imp 9542 89
+ 1184 17
= 17 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9543 9549
imp 9550 89
imp 9551 1262
imp 9552 89
imp 9553 89
imp 9551 9554
imp 9555 89
imp 9556 89
imp 1389 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
spec 1274 1 1915
= 7 1179
imp 9564 89
all 9565
imp 9566 89
+ 1184 5
= 5 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
= 133 1205
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 1203 9580
imp 9581 89
= 133 667
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 666 9587
imp 9588 89
imp 9589 1255
imp 9582 9590
imp 1196 9591
all 9592
all 9593
all 9594
imp 9595 89
imp 9575 9596
imp 9597 89
imp 9598 89
imp 9575 9599
imp 9600 89
imp 9601 89
imp 1149 9602
imp 9603 89
spec 9560 1 1915
mp 1149 1915 1915
s 55
= 6 1
= 1 1179
= 1179 1
+ 1 51
spec 15 1 1915
spec 14 51 9612
+ 5 51
= 1 9614
= 9614 1
+ 1 0
s 9617
+ 5 0
s 9619
= 9620 199
add0 1
law 9622
refl 9618
law 9624
subst 9621 9617 1 9623 9625
addS 1 0
law 9627
subst 9616 9618 199 9626 9628
refl 9611
law 9630
subst 9615 9611 199 9629 9631
= 1179 199
spec 56 1 1915
refl 9607
law 9635
subst 9633 55 1 9634 9636
subst 9610 199 9611 9632 9637
subst 9610 9611 266 9613 9638
subst 9609 9607 266 9639 9636
subst 9608 9611 266 9613 9632
subst 9608 266 9607 9640 9641
spec 92 199 1915
subst 192 199 9607 9642 9643
mp 9567 1915 9644
* 0 9607
+ 9646 1
= 1 9647
spec 9570 0 1915
* 0 1179
+ 9650 5
= 1 9651
= 9651 1
spec 3 1 1915
= 9651 13
= 9650 1
* 0 266
spec 49 266 1915
= 9650 48
refl 9646
law 9660
subst 9659 9607 266 9639 9661
subst 9656 9657 0 9658 9662
refl 9647
law 9664
subst 9655 9646 0 9663 9665
subst 9653 2 1 9654 9666
subst 9652 9647 1 9667 9665
mp 9648 9649 9668
intro 9669
mp 9572 9645 9670
intro 9671
mp 9575 1915 9672
= 715 118
imp 9674 89
all 9675
imp 9676 89
spec 187 17 1915
= 612 0
imp 9679 89
all 9680
imp 9681 89
imp 97 5566
imp 9682 9683
spec 6335 0 6336
spec 9684 17 9685
mp 1196 9686 1915
mp 5578 9687 5582
mp 9677 9678 9688
intro 9689
dne 9690
intro 9691
intro 9692
intro 9693
gen 9694
gen 9695
gen 9696
mp 9595 9673 9697
intro 9698
mp 9598 9673 9699
intro 9700
mp 9601 9606 9701
intro 9702
mp 9604 9605 9703
intro 9704
mp 9562 9563 9705
intro 9706
intro 9707
gen 9708
mp 1278 9539 9709
intro 9710
+ 4389 8717
* 9712 9712
+ 9713 4389
+ 973 791
* 9715 9715
+ 9716 973
+ 9717 1002
* 9718 9718
+ 9719 9717
+ 9720 1011
* 9721 9721
+ 9722 9720
= 9714 9723
* 789 978
+ 773 9725
+ 790 9726
* 9727 9727
+ 9728 790
* 789 977
+ 774 9730
* 789 768
+ 784 9732
* 789 767
+ 785 9734
+ 9733 9735
* 9736 9736
+ 9737 9733
+ 9731 9738
* 9739 9739
+ 9740 9731
+ 9729 9741
* 9742 9742
+ 9743 9729
+ 9744 4389
* 9745 9745
+ 9746 9744
+ 1058 9720
* 9748 9748
+ 9749 1058
= 9747 9750
= 266 972
imp 9752 89
all 9753
imp 9754 89
= 7 972
imp 9756 89
all 9757
imp 9758 89
* 973 5
+ 9760 1
= 9761 562
imp 9762 89
imp 9759 9763
imp 9764 89
imp 9765 89
imp 9755 9766
imp 9767 89
imp 9768 89
imp 9751 9769
imp 9770 89
imp 9771 89
imp 9724 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
spec 1105 790 1915
+ 3555 1002
* 9809 9809
+ 9810 3555
+ 9811 1011
* 9812 9812
+ 9813 9811
= 8913 9814
* 790 767
+ 774 9816
+ 791 9817
* 9818 9818
+ 9819 791
* 790 978
+ 784 9821
* 790 772
+ 785 9823
* 790 768
+ 789 9825
+ 9824 9826
* 9827 9827
+ 9828 9824
+ 9822 9829
* 9830 9830
+ 9831 9822
+ 9820 9832
* 9833 9833
+ 9834 9820
+ 9835 4330
* 9836 9836
+ 9837 9835
* 5 978
+ 133 9839
+ 9840 1052
* 9841 9841
+ 9842 9840
+ 1043 9843
* 9844 9844
+ 9845 1043
+ 9846 9811
* 9847 9847
+ 9848 9846
= 9838 9849
= 266 973
imp 9851 89
all 9852
imp 9853 89
= 7 973
imp 9855 89
all 9856
imp 9857 89
* 977 5
+ 9859 1
= 9860 562
imp 9861 89
imp 9858 9862
imp 9863 89
imp 9864 89
imp 9854 9865
imp 9866 89
imp 9867 89
imp 9850 9868
imp 9869 89
imp 9870 89
imp 9815 9871
imp 9872 89
imp 9873 89
all 9874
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
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
spec 9805 791 1915
+ 768 999
* 9905 9905
+ 9906 768
+ 981 9907
* 9908 9908
+ 9909 981
+ 9910 1011
* 9911 9911
+ 9912 9910
= 8864 9913
* 791 768
+ 784 9915
+ 804 9916
* 9917 9917
+ 9918 804
* 791 767
+ 785 9920
* 791 773
+ 789 9922
* 791 772
+ 790 9924
+ 9923 9925
* 9926 9926
+ 9927 9923
+ 9921 9928
* 9929 9929
+ 9930 9921
+ 9919 9931
* 9932 9932
+ 9933 9919
+ 9934 4270
* 9935 9935
+ 9936 9934
* 5 768
+ 414 9938
+ 1 9939
* 9940 9940
+ 9941 1
* 5 767
+ 133 9943
+ 9944 1052
* 9945 9945
+ 9946 9944
+ 9942 9947
* 9948 9948
+ 9949 9942
+ 9950 9910
* 9951 9951
+ 9952 9950
= 9937 9953
= 266 977
imp 9955 89
all 9956
imp 9957 89
= 7 977
imp 9959 89
all 9960
imp 9961 89
* 978 5
+ 9963 1
= 9964 562
imp 9965 89
imp 9962 9966
imp 9967 89
imp 9968 89
imp 9958 9969
imp 9970 89
imp 9971 89
imp 9954 9972
imp 9973 89
imp 9974 89
imp 9914 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
spec 9901 804 1915
+ 773 569
* 10006 10006
+ 10007 773
+ 772 10008
* 10009 10009
+ 10010 772
+ 771 10011
* 10012 10012
+ 10013 771
+ 10014 1011
* 10015 10015
+ 10016 10014
= 803 10017
* 804 772
+ 785 10019
+ 740 10020
* 10021 10021
+ 10022 740
* 804 768
+ 789 10024
* 804 774
+ 790 10026
* 804 773
+ 791 10028
+ 10027 10029
* 10030 10030
+ 10031 10027
+ 10025 10032
* 10033 10033
+ 10034 10025
+ 10023 10035
* 10036 10036
+ 10037 10023
+ 10038 783
* 10039 10039
+ 10040 10038
* 5 772
+ 414 10042
+ 1 10043
* 10044 10044
+ 10045 1
+ 133 9938
* 5 773
+ 17 10048
+ 1047 10049
* 10050 10050
+ 10051 1047
+ 10047 10052
* 10053 10053
+ 10054 10047
+ 10046 10055
* 10056 10056
+ 10057 10046
+ 10058 10014
* 10059 10059
+ 10060 10058
= 10041 10061
= 266 978
imp 10063 89
all 10064
imp 10065 89
= 7 978
imp 10067 89
all 10068
imp 10069 89
* 767 5
+ 10071 1
= 10072 562
imp 10073 89
imp 10070 10074
imp 10075 89
imp 10076 89
imp 10066 10077
imp 10078 89
imp 10079 89
imp 10062 10080
imp 10081 89
imp 10082 89
imp 10018 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
spec 10002 740 1915
+ 993 1011
* 10111 10111
+ 10112 993
= 8780 10113
* 740 773
+ 789 10115
+ 569 10116
* 10117 10117
+ 10118 569
* 740 772
+ 790 10120
* 740 784
+ 791 10122
* 740 774
+ 804 10124
+ 10123 10125
* 10126 10126
+ 10127 10123
+ 10121 10128
* 10129 10129
+ 10130 10121
+ 10119 10131
* 10132 10132
+ 10133 10119
+ 10134 993
* 10135 10135
+ 10136 10134
+ 414 10048
+ 1 10138
* 10139 10139
+ 10140 1
+ 133 10042
* 5 784
+ 118 10143
* 5 774
+ 17 10145
+ 10144 10146
* 10147 10147
+ 10148 10144
+ 10142 10149
* 10150 10150
+ 10151 10142
+ 10141 10152
* 10153 10153
+ 10154 10141
+ 10155 993
* 10156 10156
+ 10157 10155
= 10137 10158
= 266 767
imp 10160 89
all 10161
imp 10162 89
= 7 767
imp 10164 89
all 10165
imp 10166 89
* 768 5
+ 10168 1
= 10169 562
imp 10170 89
imp 10167 10171
imp 10172 89
imp 10173 89
imp 10163 10174
imp 10175 89
imp 10176 89
imp 10159 10177
imp 10178 89
imp 10179 89
imp 10114 10180
imp 10181 89
imp 10182 89
all 10183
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
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
spec 10107 569 1915
+ 789 414
* 10205 10205
+ 10206 789
+ 10207 1008
* 10208 10208
+ 10209 10207
+ 8717 10210
* 10211 10211
+ 10212 8717
= 8720 10213
* 569 774
+ 790 10215
+ 562 10216
* 10217 10217
+ 10218 562
* 569 773
+ 791 10220
* 569 785
+ 804 10222
* 569 784
+ 740 10224
+ 10223 10225
* 10226 10226
+ 10227 10223
+ 10221 10228
* 10229 10229
+ 10230 10221
+ 10219 10231
* 10232 10232
+ 10233 10219
+ 10234 8717
* 10235 10235
+ 10236 10234
+ 414 10145
+ 1 10238
* 10239 10239
+ 10240 1
+ 133 10048
* 5 785
+ 118 10243
+ 17 10143
+ 10244 10245
* 10246 10246
+ 10247 10244
+ 10242 10248
* 10249 10249
+ 10250 10242
+ 10241 10251
* 10252 10252
+ 10253 10241
+ 10254 8717
* 10255 10255
+ 10256 10254
= 10237 10257
= 266 768
imp 10259 89
all 10260
imp 10261 89
= 7 768
imp 10263 89
all 10264
imp 10265 89
* 772 5
+ 10267 1
= 10268 789
imp 10269 89
imp 10266 10270
imp 10271 89
imp 10272 89
imp 10262 10273
imp 10274 89
imp 10275 89
imp 10258 10276
imp 10277 89
imp 10278 89
imp 10214 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
spec 10201 562 1915
+ 794 1008
* 10301 10301
+ 10302 794
+ 4462 10303
* 10304 10304
+ 10305 4462
= 8663 10306
* 562 784
+ 791 10308
+ 414 10309
* 10310 10310
+ 10311 414
* 562 774
+ 804 10313
* 562 789
+ 740 10315
* 562 785
+ 569 10317
+ 10316 10318
* 10319 10319
+ 10320 10316
+ 10314 10321
* 10322 10322
+ 10323 10314
+ 10312 10324
* 10325 10325
+ 10326 10312
+ 10327 4462
* 10328 10328
+ 10329 10327
+ 791 10143
+ 1 10331
* 10332 10332
+ 10333 1
+ 133 10145
* 5 789
+ 118 10336
+ 17 10243
+ 10337 10338
* 10339 10339
+ 10340 10337
+ 10335 10341
* 10342 10342
+ 10343 10335
+ 10334 10344
* 10345 10345
+ 10346 10334
+ 10347 4462
* 10348 10348
+ 10349 10347
= 10330 10350
= 266 772
imp 10352 89
all 10353
imp 10354 89
= 7 772
imp 10356 89
all 10357
imp 10358 89
* 773 5
+ 10360 1
= 10361 790
imp 10362 89
imp 10359 10363
imp 10364 89
imp 10365 89
imp 10355 10366
imp 10367 89
imp 10368 89
imp 10351 10369
imp 10370 89
imp 10371 89
imp 10307 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
spec 10297 414 1915
+ 740 246
* 10391 10391
+ 10392 740
+ 902 10393
* 10394 10394
+ 10395 902
+ 4398 10396
* 10397 10397
+ 10398 4398
= 8607 10399
* 414 785
+ 804 10401
+ 133 10402
* 10403 10403
+ 10404 133
* 414 784
+ 740 10406
* 414 790
+ 569 10408
* 414 789
+ 562 10410
+ 10409 10411
* 10412 10412
+ 10413 10409
+ 10407 10414
* 10415 10415
+ 10416 10407
+ 10405 10417
* 10418 10418
+ 10419 10405
+ 10420 4398
* 10421 10421
+ 10422 10420
+ 804 10243
+ 1 10424
* 10425 10425
+ 10426 1
+ 740 10143
* 5 790
+ 118 10429
+ 17 10336
+ 10430 10431
* 10432 10432
+ 10433 10430
+ 10428 10434
* 10435 10435
+ 10436 10428
+ 10427 10437
* 10438 10438
+ 10439 10427
+ 10440 4398
* 10441 10441
+ 10442 10440
= 10423 10443
= 266 773
imp 10445 89
all 10446
imp 10447 89
= 7 773
imp 10449 89
all 10450
imp 10451 89
* 774 5
+ 10453 1
= 10454 791
imp 10455 89
imp 10452 10456
imp 10457 89
imp 10458 89
imp 10448 10459
imp 10460 89
imp 10461 89
imp 10444 10462
imp 10463 89
imp 10464 89
imp 10400 10465
imp 10466 89
imp 10467 89
all 10468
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
spec 10387 133 1915
+ 562 17
* 10481 10481
+ 10482 562
+ 569 10483
* 10484 10484
+ 10485 569
+ 807 10486
* 10487 10487
+ 10488 807
+ 800 10489
* 10490 10490
+ 10491 800
= 8551 10492
* 133 789
+ 740 10494
+ 118 10495
* 10496 10496
+ 10497 118
* 133 785
+ 569 10499
* 133 791
+ 562 10501
* 133 790
+ 414 10503
+ 10502 10504
* 10505 10505
+ 10506 10502
+ 10500 10507
* 10508 10508
+ 10509 10500
+ 10498 10510
* 10511 10511
+ 10512 10498
+ 10513 800
* 10514 10514
+ 10515 10513
+ 740 10336
+ 1 10517
* 10518 10518
+ 10519 1
+ 569 10243
+ 562 1044
+ 17 10429
+ 10522 10523
* 10524 10524
+ 10525 10522
+ 10521 10526
* 10527 10527
+ 10528 10521
+ 10520 10529
* 10530 10530
+ 10531 10520
+ 10532 800
* 10533 10533
+ 10534 10532
= 10516 10535
= 266 774
imp 10537 89
all 10538
imp 10539 89
= 7 774
imp 10541 89
all 10542
imp 10543 89
* 784 5
+ 10545 1
= 10546 804
imp 10547 89
imp 10544 10548
imp 10549 89
imp 10550 89
imp 10540 10551
imp 10552 89
imp 10553 89
imp 10536 10554
imp 10555 89
imp 10556 89
imp 10493 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
spec 10477 118 1915
= 8501 8501
* 118 790
+ 569 10571
+ 17 10572
* 10573 10573
+ 10574 17
* 118 789
+ 562 10576
* 118 804
+ 414 10578
* 118 791
+ 133 10580
+ 10579 10581
* 10582 10582
+ 10583 10579
+ 10577 10584
* 10585 10585
+ 10586 10577
+ 10575 10587
* 10588 10588
+ 10589 10575
+ 10590 908
* 10591 10591
+ 10592 10590
+ 569 10429
+ 1 10594
* 10595 10595
+ 10596 1
+ 562 10336
+ 1040 1045
* 10599 10599
+ 10600 1040
+ 10598 10601
* 10602 10602
+ 10603 10598
+ 10597 10604
* 10605 10605
+ 10606 10597
+ 10607 908
* 10608 10608
+ 10609 10607
= 10593 10610
= 266 784
imp 10612 89
all 10613
imp 10614 89
= 7 784
imp 10616 89
all 10617
imp 10618 89
* 785 5
+ 10620 1
= 10621 740
imp 10622 89
imp 10619 10623
imp 10624 89
imp 10625 89
imp 10615 10626
imp 10627 89
imp 10628 89
imp 10611 10629
imp 10630 89
imp 10631 89
imp 10570 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
spec 10566 17 1915
= 8441 8441
= 3610 3841
= 266 785
imp 10644 89
all 10645
imp 10646 89
= 7 785
imp 10648 89
all 10649
imp 10650 89
* 789 17
+ 10652 1
= 10653 569
imp 10654 89
imp 10651 10655
imp 10656 89
imp 10657 89
imp 10647 10658
imp 10659 89
imp 10660 89
imp 10643 10661
imp 10662 89
imp 10663 89
imp 10642 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
spec 10638 5 1915
= 1014 1014
= 1061 1061
imp 10672 1066
imp 10673 89
imp 10674 89
imp 10671 10675
imp 10676 89
spec 10667 1 1915
refl 1014
law 10679
mp 10671 1915 10680
mp 10672 1915 3848
mp 971 5320 1915
intro 10683
mp 1065 10682 10684
intro 10685
mp 10674 10681 10686
intro 10687
mp 10677 10678 10688
intro 10689
mp 10669 10670 10690
intro 10691
mp 10640 10641 10692
intro 10693
mp 10568 10569 10694
intro 10695
mp 10479 10480 10696
intro 10697
mp 10389 10390 10698
intro 10699
mp 10299 10300 10700
intro 10701
mp 10203 10204 10702
intro 10703
mp 10109 10110 10704
intro 10705
mp 10004 10005 10706
intro 10707
mp 9903 9904 10708
intro 10709
mp 9807 9808 10710
intro 10711
intro 10712
intro 10713
gen 10714
gen 10715
gen 10716
gen 10717
gen 10718
gen 10719
gen 10720
gen 10721
gen 10722
gen 10723
gen 10724
gen 10725
mp 1121 9711 10726
intro 10727
+ 0 773
* 10729 10729
+ 10730 0
+ 10731 8714
* 10732 10732
+ 10733 10731
+ 10734 3607
* 10735 10735
+ 10736 10734
+ 10731 813
* 10738 10738
+ 10739 10731
+ 10740 822
* 10741 10741
+ 10742 10740
= 10737 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
spec 946 740 1915
+ 0 774
* 10770 10770
+ 10771 0
+ 10772 4459
* 10773 10773
+ 10774 10772
+ 10775 1005
* 10776 10776
+ 10777 10775
+ 784 810
* 10779 10779
+ 10780 784
+ 10772 10781
* 10782 10782
+ 10783 10772
+ 10784 822
* 10785 10785
+ 10786 10784
= 10778 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
spec 10766 569 1915
+ 0 784
* 10811 10811
+ 10812 0
+ 10813 4395
* 10814 10814
+ 10815 10813
+ 10816 8604
* 10817 10817
+ 10818 10816
+ 785 10207
* 10820 10820
+ 10821 785
+ 10813 10822
* 10823 10823
+ 10824 10813
+ 10825 822
* 10826 10826
+ 10827 10825
= 10819 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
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
spec 10807 562 1915
+ 0 785
* 10849 10849
+ 10850 0
+ 10851 797
* 10852 10852
+ 10853 10851
+ 10854 816
* 10855 10855
+ 10856 10854
+ 10854 822
* 10858 10858
+ 10859 10854
= 10857 10860
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
spec 10845 414 1915
+ 0 789
* 10878 10878
+ 10879 0
+ 10880 905
* 10881 10881
+ 10882 10880
+ 10883 8498
* 10884 10884
+ 10885 10883
+ 740 118
* 10887 10887
+ 10888 740
+ 10889 819
* 10890 10890
+ 10891 10889
+ 10883 10892
* 10893 10893
+ 10894 10883
= 10886 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
spec 10874 133 1915
+ 0 790
* 10910 10910
+ 10911 0
+ 10912 3604
* 10913 10913
+ 10914 10912
+ 10915 8438
* 10916 10916
+ 10917 10915
+ 4207 819
* 10919 10919
+ 10920 4207
+ 10915 10921
* 10922 10922
+ 10923 10915
= 10918 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
spec 10906 118 1915
+ 0 791
* 10936 10936
+ 10937 0
+ 10938 1002
* 10939 10939
+ 10940 10938
+ 10941 1011
* 10942 10942
+ 10943 10941
+ 133 248
* 10945 10945
+ 10946 133
+ 810 10947
* 10948 10948
+ 10949 810
+ 10941 10950
* 10951 10951
+ 10952 10941
= 10944 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
spec 10932 17 1915
+ 0 804
* 10962 10962
+ 10963 0
+ 10964 8601
* 10965 10965
+ 10966 10964
+ 118 234
* 10968 10968
+ 10969 118
+ 8492 10970
* 10971 10971
+ 10972 8492
+ 10967 10973
* 10974 10974
+ 10975 10967
* 25 25
+ 10977 17
+ 118 10978
* 10979 10979
+ 10980 118
+ 8492 10981
* 10982 10982
+ 10983 8492
+ 10967 10984
* 10985 10985
+ 10986 10967
= 10976 10987
imp 10988 89
all 10989
imp 10990 89
spec 10958 5 1915
= 920 920
spec 10989 1 1915
refl 920
law 10995
mp 10993 10994 10996
intro 10997
mp 10991 10992 10998
intro 10999
mp 10960 10961 11000
intro 11001
mp 10934 10935 11002
intro 11003
mp 10908 10909 11004
intro 11005
mp 10876 10877 11006
intro 11007
mp 10847 10848 11008
intro 11009
mp 10809 10810 11010
intro 11011
mp 10768 10769 11012
intro 11013
gen 11014
gen 11015
gen 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
gen 11022
mp 957 10728 11023
intro 11024
imp 828 89
imp 827 11026
= 771 807
* 7391 7391
+ 11029 791
= 981 11030
= 978 791
imp 11032 4473
imp 11033 89
imp 11031 11034
= 3555 248
imp 11036 4540
all 11037
+ 973 17
* 11039 11039
+ 11040 973
= 11041 248
imp 4600 258
imp 11043 89
imp 11042 11044
all 11045
all 11046
spec 264 767 1915
spec 11047 768 11048
spec 11038 804 11049
spec 11035 740 11050
= 780 813
imp 11052 89
imp 11028 11053
= 783 816
+ 902 1
* 11056 11056
+ 11057 902
= 4270 11058
= 981 902
= 4267 1
imp 11061 89
imp 11060 11062
imp 11063 89
imp 11059 11064
= 4330 248
= 3555 5
= 4327 1
imp 11068 89
imp 11067 11069
imp 11070 89
imp 11066 11071
all 11072
+ 4255 17
* 11074 11074
+ 11075 4255
= 11076 248
= 4255 5
imp 11078 258
imp 11079 89
imp 11077 11080
all 11081
all 11082
spec 264 771 1915
spec 11083 780 11084
spec 11073 807 11085
spec 11065 813 11086
= 800 822
imp 11088 89
imp 11055 11089
+ 8604 1
* 11091 11091
+ 11092 8604
= 8864 11093
= 4270 8604
= 4398 1
imp 11096 89
imp 11095 11097
imp 11098 89
imp 11094 11099
= 8913 248
= 4330 5
= 4462 1
imp 11103 89
imp 11102 11104
imp 11105 89
imp 11101 11106
all 11107
+ 4389 17
* 11109 11109
+ 11110 4389
= 11111 248
= 4389 5
imp 11113 258
imp 11114 89
imp 11112 11115
all 11116
all 11117
spec 264 783 1915
spec 11118 800 11119
spec 11108 816 11120
spec 11100 822 11121
mp 826 11122 1915
mp 11055 1915 1915
intro 11124
intro 11125
mp 11090 11123 11126
intro 11127
dne 11128
mp 11055 11087 11129
mp 11028 1915 1915
intro 11131
intro 11132
mp 11054 11130 11133
intro 11134
dne 11135
mp 11028 11051 11136
mp 827 1915 1915
intro 11138
intro 11139
mp 11027 11137 11140
intro 11141
dne 11142
mp 827 1915 11143
mp 828 1915 1915
intro 11145
intro 11146
mp 11027 11137 11147
intro 11148
dne 11149
mp 828 1915 11150
= 777 810
imp 11152 89
imp 829 11153
* 6322 6322
+ 11155 740
= 4267 11156
= 4264 1
imp 11158 89
imp 828 11159
imp 11160 89
imp 11157 11161
= 4327 248
= 990 1
imp 11164 89
imp 4412 11165
imp 11166 89
imp 11163 11167
all 11168
+ 978 17
* 11170 11170
+ 11171 978
= 11172 248
imp 4471 258
imp 11174 89
imp 11173 11175
all 11176
all 11177
spec 264 772 1915
spec 11178 777 11179
spec 11169 569 11180
spec 11162 810 11181
mp 11052 1915 1915
intro 11183
intro 11184
mp 11054 11130 11185
intro 11186
dne 11187
mp 11052 11182 11188
mp 829 1915 1915
intro 11190
intro 11191
mp 11154 11189 11192
intro 11193
dne 11194
mp 829 1915 11195
imp 831 89
imp 830 11197
* 6313 6313
+ 11199 569
= 4264 11200
imp 829 4287
imp 11202 89
imp 11201 11203
= 990 248
imp 11205 4347
all 11206
+ 767 17
* 11208 11208
+ 11209 767
= 11210 248
imp 4412 258
imp 11212 89
imp 11211 11213
all 11214
all 11215
spec 264 773 1915
spec 11216 774 11217
spec 11207 562 11218
spec 11204 414 11219
mp 11152 1915 1915
intro 11221
intro 11222
mp 11154 11189 11223
intro 11224
dne 11225
mp 11152 11220 11226
mp 830 1915 1915
intro 11228
intro 11229
mp 11198 11227 11230
intro 11231
dne 11232
mp 830 1915 11233
mp 831 1915 1915
intro 11235
intro 11236
mp 11198 11227 11237
intro 11238
dne 11239
mp 831 1915 11240
imp 833 89
imp 832 11242
= 788 230
* 5617 5617
+ 11245 414
= 890 11246
imp 831 3953
imp 11248 89
imp 11247 11249
= 777 248
imp 3980 4222
imp 11252 89
imp 11251 11253
all 11254
+ 772 17
* 11256 11256
+ 11257 772
= 11258 248
imp 4285 258
imp 11260 89
imp 11259 11261
all 11262
all 11263
spec 264 784 1915
spec 11264 785 11265
spec 11255 133 11266
spec 11250 118 11267
= 797 819
imp 11269 89
imp 11244 11270
+ 8492 1
* 11272 11272
+ 11273 8492
= 4398 11274
= 890 8492
= 4395 1
imp 11277 89
imp 11276 11278
imp 11279 89
imp 11275 11280
= 4462 248
= 777 5
= 4459 1
imp 11284 89
imp 11283 11285
imp 11286 89
imp 11282 11287
all 11288
+ 4264 17
* 11290 11290
+ 11291 4264
= 11292 248
= 4264 5
imp 11294 258
imp 11295 89
imp 11293 11296
all 11297
all 11298
spec 264 788 1915
spec 11299 797 11300
spec 11289 230 11301
spec 11281 819 11302
mp 11088 1915 1915
intro 11304
intro 11305
mp 11090 11123 11306
intro 11307
dne 11308
mp 11088 11303 11309
mp 11244 1915 1915
intro 11311
intro 11312
mp 11271 11310 11313
intro 11314
dne 11315
mp 11244 11268 11316
mp 832 1915 1915
intro 11318
intro 11319
mp 11243 11317 11320
intro 11321
dne 11322
mp 832 1915 11323
mp 833 1915 1915
intro 11325
intro 11326
mp 11243 11317 11327
intro 11328
dne 11329
mp 833 1915 11330
= 794 248
imp 11332 89
imp 834 11333
* 119 119
+ 11335 118
= 4395 11336
= 3601 1
imp 11338 89
imp 833 11339
imp 11340 89
imp 11337 11341
= 4459 248
= 899 1
imp 11344 89
imp 8970 11345
imp 11346 89
imp 11343 11347
all 11348
+ 774 17
* 11350 11350
+ 11351 774
= 11352 248
imp 3951 258
imp 11354 89
imp 11353 11355
all 11356
all 11357
spec 264 789 1915
spec 11358 794 11359
spec 11349 17 11360
spec 11342 248 11361
mp 11269 1915 1915
intro 11363
intro 11364
mp 11271 11310 11365
intro 11366
dne 11367
mp 11269 11362 11368
mp 834 1915 1915
intro 11370
intro 11371
mp 11334 11369 11372
intro 11373
dne 11374
mp 834 1915 11375
= 3601 10978
imp 834 8875
imp 11378 89
imp 11377 11379
= 899 248
imp 11381 3528
all 11382
+ 784 17
* 11384 11384
+ 11385 784
= 11386 248
imp 8970 258
imp 11388 89
imp 11387 11389
all 11390
all 11391
spec 264 790 1915
spec 11392 791 11393
spec 11383 5 11394
spec 11380 1 11395
mp 11332 1915 1915
intro 11397
intro 11398
mp 11334 11369 11399
intro 11400
dne 11401
mp 11332 11396 11402
mp 835 1915 1915
intro 11404
intro 11405
mp 838 11403 11406
intro 11407
dne 11408
mp 835 1915 11409
mp 836 1915 1915
intro 11411
intro 11412
mp 838 11403 11413
intro 11414
dne 11415
mp 836 11410 11416
intro 11417
mp 839 11376 11418
intro 11419
mp 842 11331 11420
intro 11421
mp 845 11324 11422
intro 11423
mp 848 11241 11424
intro 11425
mp 851 11234 11426
intro 11427
mp 854 11196 11428
intro 11429
mp 857 11151 11430
intro 11431
mp 860 11144 11432
intro 11433
intro 11434
gen 11435
gen 11436
gen 11437
gen 11438
gen 11439
gen 11440
gen 11441
gen 11442
gen 11443
gen 11444
gen 11445
gen 11446
gen 11447
gen 11448
gen 11449
gen 11450
gen 11451
gen 11452
gen 11453
gen 11454
mp 884 11025 11455
intro 11456
imp 413 318
imp 279 11458
all 11459
+ 414 17
+ 11461 1
= 11462 5
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11460 11467
imp 11468 89
imp 11469 89
imp 279 11470
imp 11471 89
imp 11472 89
all 11473
+ 562 118
+ 11475 1
= 11476 5
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 321 11481
imp 11482 89
imp 11483 89
imp 279 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
spec 331 119 1915
spec 11489 5 11490
= 612 2073
imp 11492 89
all 11493
imp 11494 89
+ 2078 133
= 17 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
= 175 569
imp 11504 89
all 11505
imp 11506 89
imp 7058 375
imp 11507 11508
all 11509
all 11510
imp 11511 89
imp 11503 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 749 700
imp 733 11521
all 11522
all 11523
imp 11524 89
all 11525
= 5617 5
imp 11527 89
all 11528
imp 11529 89
= 8 414
imp 11531 89
all 11532
imp 11533 89
imp 11534 318
imp 279 11535
all 11536
imp 7058 700
imp 11507 11538
all 11539
all 11540
imp 11541 89
all 11542
imp 11543 89
imp 5626 11544
imp 11537 11545
imp 279 11546
= 6313 5
imp 11548 89
all 11549
imp 11550 89
imp 7245 700
imp 561 11552
all 11553
all 11554
imp 11555 89
all 11556
imp 11557 89
imp 11551 11558
imp 321 11559
imp 279 11560
all 11561
= 790 571
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
imp 568 11567
imp 11568 89
imp 11569 700
imp 561 11570
all 11571
all 11572
imp 11573 89
all 11574
imp 11575 89
imp 6326 11576
imp 321 11577
imp 279 11578
all 11579
all 11580
spec 713 133 1915
spec 11581 118 11582
spec 11562 17 11583
spec 11547 1 11584
mp 279 11585 1915
mp 11460 11586 1915
= 5617 11461
imp 11588 89
all 11589
imp 11590 89
= 5622 11475
imp 11592 89
all 11593
imp 11594 89
imp 11480 5626
imp 11595 11596
= 6313 17
imp 11598 89
all 11599
imp 11600 89
imp 114 11551
imp 11601 11602
all 11603
+ 133 5
spec 131 133 1915
spec 11604 11605 11606
spec 11597 1 11607
= 11605 11605
spec 11589 5 1915
refl 11605
law 11611
mp 11609 11610 11612
intro 11613
mp 11591 11608 11614
mp 11466 11615 1915
mp 11530 11587 11616
= 175 740
imp 11618 89
all 11619
imp 11620 89
imp 7245 375
imp 11621 11622
all 11623
all 11624
imp 11625 89
imp 1846 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
= 612 6027
imp 11635 89
all 11636
imp 11637 89
+ 6032 133
= 5 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 11638 11644
imp 11645 89
= 133 6639
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 6637 11651
imp 11652 89
= 118 6639
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 6637 11658
imp 11659 89
imp 11653 11660
imp 11507 11661
all 11662
all 11663
imp 11664 89
imp 11646 11665
imp 11666 89
imp 11667 89
all 11668
imp 11534 466
imp 279 11670
all 11671
imp 5630 547
imp 279 11673
all 11674
= 175 6064
imp 11676 89
all 11677
imp 11678 89
+ 6069 17
= 5 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
imp 11679 11685
imp 11686 89
= 414 571
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
imp 568 11692
imp 11693 89
imp 11694 585
imp 11621 11695
all 11696
all 11697
imp 11698 89
imp 11687 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 314 11704
imp 11675 11705
imp 543 11706
imp 314 418
imp 279 11708
all 11709
= 175 434
imp 11711 89
all 11712
imp 11713 89
+ 6105 17
= 5 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
= 562 742
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 739 11727
imp 11728 89
= 118 742
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
imp 739 11734
imp 11735 89
imp 11729 11736
imp 561 11737
all 11738
all 11739
imp 11740 89
imp 11722 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 413 11746
imp 11710 11747
imp 409 11748
all 11749
spec 601 1 1915
spec 600 5 11751
spec 11750 118 11752
spec 11707 17 11753
mp 275 11754 1915
mp 11672 11755 1915
= 11476 17
imp 11757 89
all 11758
imp 11759 89
= 119 11475
imp 11761 89
all 11762
imp 11763 89
+ 569 133
= 134 11765
imp 11766 89
all 11767
imp 11768 89
+ 11765 1
= 11770 5
imp 11771 89
all 11772
imp 11773 89
imp 11774 685
imp 11769 11775
= 5617 17
imp 11777 89
all 11778
imp 11779 89
imp 114 11530
imp 11780 11781
all 11782
spec 131 17 1915
spec 11783 11461 11784
spec 11776 5 11785
+ 17 414
= 11787 11461
spec 11762 414 1915
+ 1 118
= 119 11790
spec 15 17 1915
spec 11791 414 11792
mp 11788 11789 11793
intro 11794
mp 11764 11786 11795
mp 11760 11796 1915
mp 123 11756 11797
= 1477 2281
imp 11799 89
all 11800
imp 11801 89
+ 2286 562
= 17 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 11802 11808
imp 11809 89
= 175 804
imp 11811 89
all 11812
imp 11813 89
* 174 791
s 11815
= 7 11816
imp 11817 89
all 11818
imp 11819 89
* 1 11816
+ 11821 5
= 790 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11820 11827
imp 11828 89
imp 11829 375
imp 11814 11830
all 11831
all 11832
imp 11833 89
imp 11810 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
spec 11840 1 1915
imp 7058 11660
imp 11507 11844
all 11845
all 11846
imp 11847 89
imp 11646 11848
imp 11849 89
spec 11629 17 1915
mp 11646 1915 1915
= 414 6893
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 6891 11857
imp 11858 89
= 133 6893
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 6891 11864
imp 11865 89
imp 11859 11866
imp 2090 11867
= 414 742
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 739 11873
imp 11874 89
imp 11729 11875
imp 11814 11876
all 11877
spec 11878 5 1915
spec 11868 1 11879
mp 11507 11880 1915
imp 7020 11859
imp 2090 11882
imp 11829 11729
imp 11814 11884
all 11885
spec 11886 5 1915
spec 11883 1 11887
mp 11507 11888 1915
mp 7058 11889 1915
mp 11653 11881 11890
intro 11891
intro 11892
gen 11893
gen 11894
mp 11847 11852 11895
intro 11896
mp 11850 11851 11897
intro 11898
mp 11631 11843 11899
intro 11900
intro 11901
mp 11664 1915 1915
intro 11903
intro 11904
mp 11666 1915 11905
intro 11906
dne 11907
mp 11664 11902 11908
intro 11909
intro 11852
intro 11911
mp 11666 1915 11912
intro 11913
dne 11914
mp 11646 11910 11915
intro 11916
mp 11667 11917 1915
mp 11842 1915 11918
intro 11919
gen 11920
mp 11669 11798 11921
intro 11922
dne 11923
mp 11634 1915 11924
intro 11925
gen 11926
mp 11526 11617 11927
intro 11928
dne 11929
intro 11930
mp 11466 1915 1915
intro 11932
intro 11933
mp 11468 1915 11934
intro 11935
dne 11936
mp 11466 11931 11937
intro 11938
mp 11460 1915 1915
intro 11940
intro 11941
mp 11468 1915 11942
intro 11943
dne 11944
mp 11460 11939 11945
intro 11946
mp 11469 1915 1915
intro 11948
intro 11949
mp 11471 1915 11950
intro 11951
dne 11952
mp 11469 11947 11953
intro 11954
mp 279 1915 1915
intro 11956
intro 11957
mp 11471 1915 11958
intro 11959
dne 11960
mp 279 11955 11961
intro 11962
mp 11472 11963 1915
mp 11520 1915 11964
intro 11965
gen 11966
mp 11474 11491 11967
intro 11968
dne 11969
gen 11970
gen 11971
gen 11972
gen 11973
mp 766 11457 11974
intro 11975
= 175 133
imp 11977 89
all 11978
imp 11979 89
imp 749 11660
imp 11980 11981
all 11982
all 11983
imp 11984 89
all 11985
imp 11986 89
imp 314 11987
all 11988
= 25 17
imp 11990 89
all 11991
imp 11992 89
spec 11988 5 1915
spec 92 5 1915
mp 11993 11994 11995
intro 11996
= 175 611
imp 11998 89
all 11999
imp 12000 89
imp 12001 11981
all 12002
all 12003
imp 12004 89
all 12005
imp 12006 89
imp 473 12007
imp 11988 12008
all 12009
= 2 17
imp 12011 89
all 12012
imp 12013 89
= 175 0
imp 12015 89
all 12016
imp 12017 89
imp 12018 701
all 12019
all 12020
imp 12021 89
all 12022
imp 12023 89
imp 12014 12024
ind 11988
= 0 368
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 357 12031
imp 12032 89
imp 6646 12033
imp 12018 12034
all 12035
all 12036
spec 12022 0 1915
= 175 17
imp 12039 89
all 12040
imp 12041 89
spec 187 5 1915
imp 97 5794
imp 1196 12044
= 612 17
imp 12046 89
all 12047
imp 12048 89
imp 114 5566
imp 12049 12050
all 12051
spec 131 6 1915
spec 12052 0 12053
spec 12045 5 12054
mp 12018 12055 1915
spec 97 5 1915
mp 12014 12056 12057
mp 12042 12043 12058
intro 12059
dne 12060
intro 12061
intro 12062
gen 12063
gen 12064
mp 12037 12038 12065
intro 12066
intro 12067
mp 12025 12026 12068
mp 314 1915 1915
= 175 613
imp 12071 89
all 12072
imp 12073 89
imp 7058 585
imp 12074 12075
all 12076
all 12077
imp 12078 89
all 12079
imp 12080 89
imp 6900 89
all 12082
imp 749 89
all 12084
imp 12085 89
= 804 368
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 357 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
all 12096
spec 385 414 1915
spec 12097 133 12098
spec 12086 5 12099
= 175 1476
imp 12101 89
all 12102
imp 12103 89
imp 7245 11736
imp 12104 12105
all 12106
all 12107
imp 12108 89
all 12109
imp 12110 89
= 5 7293
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 7291 12116
imp 12117 89
imp 11875 11736
imp 733 12119
all 12120
all 12121
imp 12122 89
imp 12118 12123
imp 12124 89
imp 12125 89
all 12126
= 59 562
imp 12128 89
all 12129
imp 12130 89
imp 11534 12131
imp 279 12132
all 12133
= 5 7320
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 7318 12139
imp 12140 89
= 562 7051
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 7049 12146
imp 12147 89
= 118 7051
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 7049 12153
imp 12154 89
imp 12148 12155
imp 11507 12156
all 12157
all 12158
imp 12159 89
imp 12141 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 11534 12165
imp 12134 12166
imp 5553 12167
= 266 562
imp 12169 89
all 12170
imp 12171 89
= 59 569
imp 12173 89
all 12174
imp 12175 89
imp 314 12176
imp 279 12177
all 12178
= 5 7585
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 7583 12184
imp 12185 89
= 569 7238
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 7236 12191
imp 12192 89
= 118 7238
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 7236 12198
imp 12199 89
imp 12193 12200
imp 561 12201
all 12202
all 12203
imp 12204 89
imp 12186 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 5630 12210
imp 12179 12211
imp 12172 12212
all 12213
= 740 571
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 568 12219
imp 12220 89
imp 12221 585
imp 561 12222
all 12223
all 12224
imp 12225 89
imp 557 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 314 12231
imp 550 12232
imp 543 12233
all 12234
all 12235
spec 601 5 1915
spec 12236 118 12237
spec 12214 17 12238
spec 12168 1 12239
mp 409 12240 1915
= 8 569
imp 12242 89
all 12243
imp 12244 89
imp 12245 12131
imp 279 12246
spec 12247 1 1915
mp 279 12248 1915
= 134 562
imp 12250 89
all 12251
imp 12252 89
= 25 414
imp 12254 89
all 12255
imp 12256 89
imp 11530 114
imp 12257 12258
spec 131 1 1915
spec 130 118 12260
spec 12259 414 12261
mp 413 12262 1915
mp 12253 12263 1915
mp 5630 12249 12264
intro 12265
intro 12266
gen 12267
mp 421 12241 12268
= 6313 133
imp 12270 89
all 12271
imp 12272 89
= 25 740
imp 12274 89
all 12275
imp 12276 89
imp 6326 114
imp 12277 12278
spec 130 562 12260
spec 12279 118 12280
= 8 740
imp 12282 89
all 12283
imp 12284 89
imp 6949 12285
= 8 804
imp 12287 89
all 12288
imp 12289 89
imp 7058 12290
all 12291
= 8 791
imp 12293 89
all 12294
imp 12295 89
imp 7068 12296
all 12297
all 12298
spec 606 562 1915
spec 12299 414 12300
spec 12292 17 12301
spec 12286 1 12302
mp 6900 12303 1915
mp 12245 12281 12304
mp 12273 12305 1915
mp 413 12269 12306
imp 11829 12155
imp 6633 12308
all 12309
all 12310
imp 12311 89
all 12312
imp 12313 89
spec 12312 1 1915
= 5 414
imp 12316 89
= 562 6297
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 6295 12322
imp 12323 89
= 133 6297
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 6295 12329
imp 12330 89
imp 12324 12331
imp 1706 12332
= 414 7238
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 7236 12338
imp 12339 89
imp 12193 12340
imp 11621 12341
all 12342
spec 12343 5 1915
spec 12333 1 12344
mp 733 12345 1915
* 333 791
s 12347
= 7 12348
imp 12349 89
all 12350
imp 12351 89
* 1 12348
+ 12353 5
= 790 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 12352 12359
imp 12360 89
imp 12361 12324
imp 1706 12362
* 174 790
s 12364
= 7 12365
imp 12366 89
all 12367
imp 12368 89
* 1 12365
+ 12370 5
= 789 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12369 12376
imp 12377 89
imp 12378 12193
imp 11621 12379
all 12380
spec 12381 5 1915
spec 12363 1 12382
mp 733 12383 1915
mp 7245 12384 1915
mp 11875 12346 12385
intro 12386
= 25 562
imp 12388 89
all 12389
imp 12390 89
imp 258 5794
imp 127 12392
spec 216 5 1915
spec 12393 414 12394
= 715 6
imp 12396 89
all 12397
imp 12398 89
imp 12399 127
spec 302 5 1915
spec 12400 414 12401
mp 12104 12402 1915
mp 12391 12395 12403
mp 12317 12404 1915
mp 733 12387 12405
mp 11736 1915 12406
intro 12407
* 6 740
s 12409
= 175 12410
imp 12411 89
all 12412
imp 12413 89
* 1 12410
+ 12415 17
= 133 12416
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12414 12421
imp 12422 89
= 1 17
refl 5
law 12425
subst 12424 5 414 1915 12426
* 1476 804
s 12428
= 7 12429
imp 12430 89
all 12431
imp 12432 89
* 1 12429
+ 12434 5
= 791 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12433 12440
imp 12441 89
* 1941 740
s 12443
= 7 12444
imp 12445 89
all 12446
imp 12447 89
* 1 12444
+ 12449 5
= 133 12450
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 12448 12455
imp 12456 89
= 612 12429
imp 12458 89
all 12459
imp 12460 89
+ 12434 133
= 791 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 12461 12467
imp 12468 89
* 1941 791
s 12470
= 1394 12471
imp 12472 89
all 12473
imp 12474 89
* 1 12471
+ 12476 414
= 790 12477
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
imp 12475 12482
imp 12483 89
= 7 12471
imp 12485 89
all 12486
imp 12487 89
+ 12476 5
= 790 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 12488 12494
imp 12495 89
imp 12496 2756
imp 12484 12497
* 2038 790
s 12499
= 175 12500
imp 12501 89
all 12502
imp 12503 89
* 1 12500
+ 12505 17
= 789 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 12504 12511
imp 12512 89
= 7 12500
imp 12514 89
all 12515
imp 12516 89
+ 12505 5
= 789 12518
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 12517 12523
imp 12524 89
imp 12525 110
imp 12513 12526
all 12527
* 333 789
s 12529
= 175 12530
imp 12531 89
all 12532
imp 12533 89
* 1 12530
+ 12535 17
= 785 12536
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
imp 12534 12541
imp 12542 89
= 7 12530
imp 12544 89
all 12545
imp 12546 89
+ 12535 5
= 785 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12547 12553
imp 12554 89
imp 12555 110
imp 12543 12556
all 12557
all 12558
= 784 512
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 510 12564
imp 12565 89
= 784 667
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 666 12571
imp 12572 89
imp 12573 110
imp 12566 12574
all 12575
all 12576
all 12577
spec 680 804 1915
spec 12578 740 12579
spec 12559 414 12580
spec 12528 118 12581
spec 12498 1 12582
mp 12469 12583 1915
mp 12442 12584 1915
subst 12457 118 1 12585 1915
intro 12586
* 6 791
s 12588
= 175 12589
imp 12590 89
all 12591
imp 12592 89
* 1 12589
+ 12594 17
= 790 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12593 12600
imp 12601 89
= 1 562
refl 414
law 12604
subst 12603 414 5 12427 12605
subst 12602 5 414 12606 1915
mp 12442 12587 12607
subst 12423 414 5 12427 12608
mp 11736 1915 12609
intro 12610
mp 12317 12408 12611
intro 12612
dne 12613
intro 12614
intro 12615
gen 12616
gen 12617
mp 12108 12315 12618
intro 12619
intro 12620
mp 12122 1915 1915
intro 12622
intro 12623
mp 12124 1915 12624
intro 12625
dne 12626
mp 12122 12621 12627
intro 12628
mp 12118 1915 1915
intro 12630
intro 12631
mp 12124 1915 12632
intro 12633
dne 12634
mp 12118 12629 12635
intro 12636
mp 12125 12637 1915
mp 12314 1915 12638
intro 12639
gen 12640
mp 12127 12307 12641
intro 12642
dne 12643
mp 12111 1915 12644
intro 12645
gen 12646
mp 12083 12100 12647
intro 12648
dne 12649
mp 12081 1915 12650
intro 12651
gen 12652
mp 11986 12070 12653
intro 12654
dne 12655
intro 12656
= 25 174
imp 12658 89
all 12659
imp 12660 89
imp 192 114
imp 12661 12662
spec 130 199 12260
spec 12663 17 12664
spec 108 1 1915
mp 108 12665 12666
mp 473 12667 1915
mp 314 12657 12668
intro 12669
intro 12670
gen 12671
mp 12010 12069 12672
mp 11989 11997 12673
intro 12674
intro 12675
intro 12676
gen 12677
gen 12678
gen 12679
gen 12680
mp 714 11976 12681
intro 12682
+ 520 5
= 12684 414
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 666 12689
imp 12690 89
+ 520 17
= 12692 414
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 510 12697
imp 12698 89
= 715 7287
imp 12700 89
all 12701
imp 12702 89
* 7287 1
+ 12704 118
= 12705 562
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12703 12710
imp 12711 89
+ 12704 5
= 12713 562
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 7304 12718
imp 12719 89
imp 12720 257
imp 12712 12721
* 7314 1
+ 12723 17
= 12724 569
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 7318 12729
imp 12730 89
+ 12723 5
= 12732 569
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 7331 12737
imp 12738 89
imp 12739 110
imp 12731 12740
all 12741
= 637 740
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 636 12747
imp 12748 89
= 339 740
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 337 12754
imp 12755 89
imp 12756 110
imp 12749 12757
all 12758
all 12759
spec 656 133 1915
spec 12760 352 12761
spec 12742 5 12762
spec 12722 1 12763
imp 7312 12720
* 564 1
+ 12766 5
= 12767 569
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
imp 568 12772
imp 12773 89
imp 578 12774
all 12775
= 740 368
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 357 12781
imp 12782 89
= 359 740
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 357 12788
imp 12789 89
imp 12783 12790
all 12791
all 12792
spec 661 133 1915
spec 12793 118 12794
spec 12776 17 12795
spec 12765 5 12796
mp 519 12797 1915
mp 12699 12764 12798
spec 12765 1 12796
mp 674 12800 1915
mp 12691 12799 12801
intro 12802
intro 12803
gen 12804
gen 12805
gen 12806
gen 12807
gen 12808
mp 681 12683 12809
intro 12810
mp 357 1915 1915
intro 12812
intro 12813
mp 374 1915 12814
intro 12815
dne 12816
mp 357 1915 12817
mp 372 1915 1915
intro 12819
intro 12820
mp 374 1915 12821
intro 12822
dne 12823
spec 12694 1 1915
* 478 5
+ 12826 17
= 12827 1
subst 5760 133 368 1915 5762
= 12827 42
= 520 511
spec 66 353 1915
spec 12831 1 12832
refl 359
law 12834
subst 12830 358 367 12833 12835
subst 12828 368 133 12829 12836
mp 360 12825 12837
intro 12838
mp 12696 1915 12839
intro 12840
gen 12841
mp 371 12824 12842
intro 12843
dne 12844
mp 363 12818 12845
intro 12846
intro 12847
gen 12848
gen 12849
gen 12850
gen 12851
mp 662 12811 12852
intro 12853
imp 623 89
all 12855
+ 618 17
= 619 12857
= 5746 11790
imp 12859 3420
spec 5753 17 5754
spec 12860 618 12861
* 613 17
+ 12863 133
= 12864 1
* 613 1
+ 12866 118
+ 12863 118
= 12867 12868
= 1 5
imp 314 257
imp 127 12871
spec 220 5 1915
spec 12872 1 12873
= 715 613
imp 12875 89
all 12876
imp 12877 89
= 612 1476
imp 12879 89
all 12880
imp 12881 89
+ 2072 118
= 12883 562
+ 12866 133
= 12885 562
imp 12886 210
imp 12884 12887
imp 12882 12888
= 1394 1941
imp 12890 89
all 12891
imp 12892 89
+ 1832 133
= 12894 569
* 1476 1
+ 12896 414
= 12897 569
imp 12898 210
imp 12895 12899
imp 12893 12900
all 12901
= 1477 2038
imp 12903 89
all 12904
imp 12905 89
+ 2280 414
= 12907 740
* 1941 1
+ 12909 17
= 12910 740
imp 12911 210
imp 12908 12912
imp 12906 12913
all 12914
all 12915
+ 2481 118
= 12917 804
* 2038 1
+ 12919 17
= 12920 804
imp 12921 210
imp 12918 12922
imp 7378 12923
all 12924
all 12925
all 12926
all 5681
spec 631 414 1915
spec 12928 133 12929
spec 12927 17 12930
spec 12916 118 12931
spec 12902 1 12932
spec 12889 5 12933
mp 12878 12934 1915
mp 623 12935 1915
mp 620 12936 1915
mp 114 12874 12937
= 1394 1476
imp 12939 89
all 12940
imp 12941 89
= 12864 562
= 12867 562
imp 12944 314
imp 12943 12945
imp 12942 12946
= 1477 1941
imp 12948 89
all 12949
imp 12950 89
+ 1832 414
= 12952 569
+ 12896 133
= 12954 569
imp 12955 210
imp 12953 12956
imp 12951 12957
all 12958
= 1942 2038
imp 12960 89
all 12961
imp 12962 89
+ 2280 562
= 12964 740
imp 12965 12912
imp 12963 12966
all 12967
all 12968
spec 12927 118 12930
spec 12969 17 12970
spec 12959 5 12971
spec 12947 1 12972
mp 617 12973 1915
mp 620 12974 1915
mp 623 12975 1915
mp 210 12938 12976
subst 12424 5 1 12977 12426
refl 1
law 12979
subst 12870 1 5 12978 12980
refl 12857
law 12982
subst 12869 5 1 12981 12983
= 1 12883
refl 622
law 12986
subst 12985 622 414 1915 12987
subst 8629 622 12857 12984 12988
subst 12865 414 12857 12989 1915
mp 12858 12862 12990
mp 2728 1915 12991
intro 12992
gen 12993
mp 12856 1915 12994
intro 12995
dne 12996
mp 37 1915 12997
intro 12998
gen 12999
mp 640 1915 13000
intro 13001
dne 13002
intro 13003
mp 648 1915 1915
intro 13005
intro 13006
mp 650 1915 13007
intro 13008
dne 13009
mp 648 13004 13010
intro 13011
mp 337 1915 1915
intro 13013
intro 13014
mp 650 1915 13015
intro 13016
dne 13017
mp 337 13012 13018
intro 13019
mp 651 13020 1915
intro 13021
mp 641 1915 1915
intro 13023
intro 13024
mp 643 1915 13025
intro 13026
dne 13027
mp 641 13022 13028
intro 13029
mp 636 1915 1915
intro 13031
intro 13032
mp 643 1915 13033
intro 13034
dne 13035
mp 636 13030 13036
intro 13037
mp 644 13038 1915
intro 13039
intro 13040
gen 13041
gen 13042
gen 13043
gen 13044
mp 657 12854 13045
intro 13046
s 12864
+ 13048 1
= 13049 12864
imp 13050 89
all 13051
imp 13052 89
spec 187 619 1915
+ 12883 1
= 13055 12864
imp 13056 89
all 13057
imp 13058 89
= 13049 12883
imp 13060 89
all 13061
imp 13062 89
* 1476 118
+ 13064 414
s 13065
+ 13066 1
* 1476 17
+ 13068 133
= 13067 13069
imp 13070 89
all 13071
imp 13072 89
+ 13069 1
= 13074 5
imp 13075 89
all 13076
imp 13077 89
= 13067 5
imp 13079 89
all 13080
imp 13081 89
imp 13078 13082
imp 13073 13083
* 1941 133
+ 13085 562
s 13086
+ 13087 1
= 13088 17
imp 13089 89
all 13090
imp 13091 89
= 13088 5
imp 13093 89
all 13094
imp 13095 89
imp 114 13096
imp 13092 13097
all 13098
s 619
spec 131 13100 1915
spec 13099 622 13101
spec 13084 619 13102
+ 12863 613
+ 13104 1
= 13105 12883
imp 13106 89
all 13107
imp 13108 89
= 13049 13104
imp 13110 89
all 13111
imp 13112 89
+ 13064 1476
= 13067 13114
imp 13115 89
all 13116
imp 13117 89
+ 13114 1
= 13119 5
imp 13120 89
all 13121
imp 13122 89
imp 13123 13082
imp 13118 13124
+ 618 611
spec 13099 13126 13101
spec 13125 622 13127
+ 12863 611
+ 13129 1
= 13130 13104
imp 13131 89
all 13132
imp 13133 89
= 13049 13129
imp 13135 89
all 13136
imp 13137 89
+ 13064 613
= 13067 13139
imp 13140 89
all 13141
imp 13142 89
+ 13139 1
= 13144 5
imp 13145 89
all 13146
imp 13147 89
imp 13148 13082
imp 13143 13149
+ 618 333
spec 13099 13151 13101
spec 13150 13126 13152
= 13100 13151
= 13048 1
imp 13155 13082
spec 116 13100 1915
spec 13156 13151 13157
= 1 13129
addS 618 118
law 13160
refl 13151
law 13162
subst 13159 13151 13100 13161 13163
mp 13154 13158 13164
mp 13138 13153 13165
+ 12863 1
= 13167 12863
imp 13168 89
all 13169
imp 13170 89
+ 13064 1
= 13172 13064
imp 13173 89
all 13174
imp 13175 89
+ 13064 5
= 13144 13177
imp 13178 89
all 13179
imp 13180 89
imp 5823 13181
imp 13176 13182
+ 13085 1
= 13184 13085
imp 13185 89
all 13186
imp 13187 89
+ 13085 17
+ 13189 1
+ 13085 5
= 13190 13191
imp 13192 89
all 13193
imp 13194 89
imp 114 13195
imp 13188 13196
all 13197
* 2038 414
+ 13199 1
= 13200 118
imp 13201 89
all 13202
imp 13203 89
+ 13199 17
+ 13205 1
= 13206 141
imp 13207 89
all 13208
imp 13209 89
imp 114 13210
imp 13204 13211
all 13212
all 13213
spec 150 618 1915
spec 13214 618 13215
spec 13198 333 13216
spec 13183 611 13217
spec 92 618 1915
mp 13171 13218 13219
mp 617 13220 1915
mp 13134 13166 13221
mp 13113 13128 13222
+ 2072 1
= 13224 12883
imp 13225 89
all 13226
imp 13227 89
= 13105 2072
imp 13229 89
all 13230
imp 13231 89
= 13119 13068
imp 13233 89
all 13234
imp 13235 89
+ 13068 1
= 13237 5
imp 13238 89
all 13239
imp 13240 89
imp 13241 13123
imp 13236 13242
+ 13085 1941
+ 13244 1
= 13245 17
imp 13246 89
all 13247
imp 13248 89
= 13245 5
imp 13250 89
all 13251
imp 13252 89
imp 114 13253
imp 13249 13254
all 13255
spec 131 13126 1915
spec 13256 621 13257
spec 13243 622 13258
* 613 174
+ 13260 1
= 13261 2072
imp 13262 89
all 13263
imp 13264 89
= 13105 13260
imp 13266 89
all 13267
imp 13268 89
* 1476 333
= 13119 13270
imp 13271 89
all 13272
imp 13273 89
+ 13270 1
= 13275 5
imp 13276 89
all 13277
imp 13278 89
imp 13279 13123
imp 13274 13280
* 611 6
spec 13256 13282 13257
spec 13281 621 13283
= 13126 13282
= 13104 1
imp 13286 13123
spec 116 13126 1915
spec 13287 13282 13288
= 1 13260
mulS 611 5
law 13291
refl 13282
law 13293
subst 13290 13282 13126 13292 13294
mp 13285 13289 13295
mp 13269 13284 13296
= 13275 1832
imp 13298 89
all 13299
imp 13300 89
imp 5794 13301
imp 6047 13302
= 1942 1941
imp 13304 89
all 13305
imp 13306 89
* 1941 17
+ 13308 1
= 13309 2280
imp 13310 89
all 13311
imp 13312 89
imp 114 13313
imp 13307 13314
all 13315
= 2039 118
imp 13317 89
all 13318
imp 13319 89
* 2038 17
+ 13321 1
= 13322 154
imp 13323 89
all 13324
imp 13325 89
imp 114 13326
imp 13320 13327
all 13328
all 13329
spec 163 611 1915
spec 13330 611 13331
spec 13316 6 13332
spec 13303 1 13333
spec 92 611 1915
mp 6009 13334 13335
mp 192 13336 1915
mp 13265 13297 13337
mp 13232 13259 13338
= 622 622
spec 13226 17 1915
mp 13340 13341 12987
intro 13342
mp 13228 13339 13343
mp 13109 13223 13344
mp 13063 13103 13345
= 622 619
= 12883 1
imp 13348 13078
spec 116 622 1915
spec 13349 619 13350
= 1 12864
refl 619
law 13353
subst 13352 619 414 1915 13354
subst 13348 414 619 13355 1915
mp 13347 13351 13356
mp 13059 13346 13357
mp 13053 13054 13358
intro 13359
imp 210 89
spec 609 1 1915
spec 608 5 13362
mp 13361 13363 1915
mp 192 13360 13364
intro 13365
dne 13366
intro 13367
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
gen 13373
gen 13374
gen 13375
mp 632 13047 13376
intro 13377
imp 12870 89
spec 216 1 1915
spec 215 5 13380
imp 322 314
spec 212 5 1915
spec 13382 1 13383
mp 206 13384 1915
mp 210 13381 13385
imp 257 127
spec 116 5 1915
spec 13387 1 13388
subst 12870 1 5 1915 12980
mp 110 13389 13390
mp 114 1915 13391
intro 13392
mp 13379 13386 13393
intro 13394
gen 13395
gen 13396
mp 610 13378 13397
intro 13398
+ 5 367
= 13400 133
spec 12255 367 1915
* 5 478
+ 17 13403
= 13404 1
= 25 42
spec 15 5 1915
spec 13406 367 13407
subst 13405 368 133 12829 13408
mp 13401 13402 13409
intro 13410
mp 12257 1915 13411
intro 13412
gen 13413
mp 371 12824 13414
intro 13415
dne 13416
intro 13417
gen 13418
gen 13419
gen 13420
gen 13421
mp 607 13399 13422
intro 13423
= 7 133
imp 13425 89
all 13426
imp 13427 89
* 7833 1
* 7287 17
s 13430
= 13429 13431
imp 13432 89
all 13433
imp 13434 89
imp 13428 13435
all 13436
imp 13437 89
all 13438
imp 210 418
imp 279 13440
all 13441
* 6 562
s 13443
* 13444 1
* 6887 17
s 13446
= 13445 13447
imp 13448 89
all 13449
imp 13450 89
imp 473 13451
all 13452
imp 13453 89
all 13454
imp 13455 89
imp 13442 13456
imp 409 13457
spec 492 17 1915
spec 13458 5 13459
mp 543 13460 1915
mp 550 13461 1915
+ 7292 118
= 5 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 12703 13468
imp 13469 89
imp 749 11736
imp 733 13471
all 13472
all 13473
imp 13474 89
imp 13470 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
s 12826
* 477 414
+ 13482 17
* 13481 13483
+ 414 13484
= 13485 512
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 510 13490
imp 13491 89
* 7314 118
s 13493
* 7313 569
+ 13495 133
* 13494 13496
+ 569 13497
= 13498 571
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 568 13503
imp 13504 89
imp 578 13505
imp 561 13506
all 13507
all 13508
imp 13509 89
imp 13492 13510
imp 13511 89
s 358
* 352 133
+ 13514 5
* 13513 13515
+ 133 13516
spec 13478 13517 1915
= 25 477
imp 13519 89
all 13520
imp 13521 89
imp 127 12399
spec 181 5 1915
spec 13523 352 13524
= 134 477
imp 13526 89
all 13527
imp 13528 89
= 25 133
imp 13530 89
all 13531
imp 13532 89
imp 11530 127
imp 5616 13534
= 134 17
imp 13536 89
all 13537
imp 13538 89
imp 114 685
imp 13539 13540
all 13541
spec 131 5 1915
spec 13542 118 13543
spec 13535 352 13544
mp 13533 13545 1915
+ 6838 1
= 13547 477
imp 13548 89
all 13549
imp 13550 89
= 134 6838
imp 13552 89
all 13553
imp 13554 89
* 51 414
= 5617 13556
imp 13557 89
all 13558
imp 13559 89
+ 13556 1
= 13561 5
imp 13562 89
all 13563
imp 13564 89
imp 13565 11530
imp 13560 13566
= 5622 17
imp 13568 89
all 13569
imp 13570 89
imp 114 5626
imp 13571 13572
all 13573
spec 131 118 1915
spec 13574 2759 13575
spec 13567 352 13576
= 118 2759
imp 2756 11530
spec 116 118 1915
spec 13579 2759 13580
= 1 6838
spec 56 118 1915
refl 2759
law 13584
subst 13582 2759 118 13583 13585
mp 13578 13581 13586
mp 13555 13577 13587
= 134 133
imp 13589 89
all 13590
imp 13591 89
= 13561 618
imp 13593 89
all 13594
imp 13595 89
imp 11530 13596
imp 5562 13597
+ 2729 1
= 13599 2072
imp 13600 89
all 13601
imp 13602 89
imp 114 13603
imp 6833 13604
all 13605
= 13599 154
imp 13607 89
all 13608
imp 13609 89
imp 114 13610
imp 543 13611
all 13612
all 13613
spec 163 51 1915
spec 13614 174 13615
spec 13606 118 13616
spec 13598 118 13617
spec 270 17 1915
mp 5558 13618 13619
spec 92 118 1915
mp 13592 13620 13621
mp 13551 13588 13622
mp 13529 13546 13623
mp 13522 13525 13624
mp 510 1915 13625
* 1 13515
+ 13627 133
* 13628 353
+ 13629 5
= 13517 13630
spec 13487 13628 1915
s 520
* 13633 13483
+ 414 13634
* 1 13483
+ 13636 414
* 13637 478
+ 13638 17
= 13635 13639
s 12704
* 7286 562
+ 13642 5
* 13641 13643
+ 562 13644
* 1 13643
+ 13646 562
* 13647 7287
+ 13648 5
= 13645 13649
all 13650
s 12723
* 7313 17
+ 13653 5
* 13652 13654
+ 17 13655
* 1 13654
+ 13657 17
* 13658 7314
+ 13659 5
= 13656 13660
all 13661
all 13662
spec 505 352 1915
spec 13663 133 13664
spec 13651 5 13665
spec 13640 1 13666
mp 13631 13632 13667
intro 13668
mp 13489 13626 13669
intro 13670
mp 13492 1915 13671
= 12766 13497
imp 13673 89
all 13674
imp 13675 89
* 7579 1
= 13677 5
imp 13678 89
all 13679
imp 13680 89
+ 740 5
= 13682 7585
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 7583 13687
imp 13688 89
imp 13681 13689
imp 7592 13690
+ 13642 118
* 13431 13692
* 611 740
s 13694
= 175 13695
imp 13696 89
all 13697
imp 13698 89
* 1 13695
+ 13700 17
= 804 13701
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 13699 13706
imp 13707 89
* 13695 1
= 13709 5
imp 13710 89
all 13711
imp 13712 89
+ 804 5
= 13714 13701
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 13699 13719
imp 13720 89
imp 13713 13721
imp 13708 13722
all 13723
= 175 7007
imp 13725 89
all 13726
imp 13727 89
+ 7012 17
= 791 13729
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 13728 13734
imp 13735 89
* 7007 1
= 13737 5
imp 13738 89
all 13739
imp 13740 89
+ 791 5
= 13742 13729
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13728 13747
imp 13748 89
imp 13741 13749
imp 13736 13750
all 13751
all 13752
= 790 512
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 510 13758
imp 13759 89
+ 790 5
= 13761 512
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
imp 510 13766
imp 13767 89
imp 524 13768
imp 13760 13769
all 13770
all 13771
all 13772
spec 538 562 1915
spec 13773 414 13774
spec 13753 5 13775
spec 13724 1 13776
spec 13691 13693 13777
mp 578 13778 1915
= 12766 13494
imp 13780 89
all 13781
imp 13782 89
* 7343 133
s 13784
= 13677 13785
imp 13786 89
all 13787
imp 13788 89
* 13785 5
= 13677 13790
imp 13791 89
all 13792
imp 13793 89
imp 13789 13794
= 13709 17
imp 13796 89
all 13797
imp 13798 89
= 13709 69
imp 13800 89
all 13801
imp 13802 89
imp 13799 13803
all 13804
spec 299 7833 1915
spec 13805 13431 13806
spec 13795 13692 13807
= 7 562
imp 13809 89
all 13810
imp 13811 89
* 6 569
s 13813
* 13814 1
= 13815 13785
imp 13816 89
all 13817
imp 13818 89
imp 13812 13819
spec 13820 5 1915
mp 561 13821 1915
mp 13783 13808 13822
mp 13676 13779 13823
intro 13824
intro 13825
gen 13826
gen 13827
mp 13509 13672 13828
intro 13829
mp 13512 13518 13830
intro 13831
mp 13480 1915 13832
intro 13833
gen 13834
mp 13439 13462 13835
intro 13836
dne 13837
intro 13838
intro 13839
intro 13840
gen 13841
gen 13842
gen 13843
gen 13844
mp 602 13424 13845
intro 13846
mp 510 1915 1915
intro 13848
intro 13849
mp 518 1915 13850
intro 13851
dne 13852
mp 510 1915 13853
mp 516 1915 1915
intro 13855
intro 13856
mp 518 1915 13857
intro 13858
dne 13859
= 10481 13463
imp 13861 89
all 13862
imp 13863 89
= 12704 17
imp 13865 89
all 13866
+ 569 118
+ 7319 133
= 13868 13869
imp 13870 89
all 13871
imp 13872 89
* 8 7287
+ 13874 118
= 10481 13875
spec 13871 8 1915
* 18 7314
+ 13878 133
= 11790 13879
* 5 7287
+ 13881 118
= 1 569
refl 562
law 13884
subst 13883 562 13882 1915 13885
* 17 7314
+ 13887 133
+ 13888 1
= 13889 13879
* 7314 5
= 1 13891
refl 12704
law 13893
subst 13892 12704 17 1915 13894
subst 2265 17 12704 13895 2271
+ 13888 13891
= 13897 1
* 133 414
* 1 13899
* 5 13899
* 5 414
+ 13902 118
+ 13901 13903
+ 5 13904
+ 5824 13905
+ 13900 13906
+ 1 13907
= 1 13879
= 13879 1
+ 13901 13902
+ 5 13911
+ 5824 13912
+ 13900 13913
+ 1 13914
+ 13915 118
* 414 562
* 5 13917
* 5 562
* 17 13917
* 17 562
+ 13920 13921
+ 17 13922
+ 13919 13923
+ 13918 13924
+ 5 13925
+ 13926 133
= 13927 1
+ 13914 118
+ 1 13929
+ 13925 133
+ 5 13931
= 13932 8
= 13931 1
+ 13913 118
+ 13900 13935
+ 13924 133
+ 13918 13937
+ 13918 1
= 13938 13939
= 13937 1
+ 13912 118
+ 5824 13942
+ 13923 133
+ 13919 13944
+ 13919 1
= 13945 13946
= 13944 1
+ 13911 118
+ 5 13949
+ 13922 133
+ 17 13951
= 13952 25
+ 13922 1
+ 13921 1
+ 13920 13955
= 13954 13956
* 562 569
* 118 13958
+ 13959 5
+ 13960 1
+ 13959 8
= 13961 13962
all 13963
spec 23 13901 1915
spec 13964 13902 13965
spec 13957 118 13966
refl 13950
law 13968
subst 13953 13949 13904 13967 13969
+ 13923 1
+ 17 13954
= 13971 13972
+ 118 8
= 165 13974
all 13975
spec 23 5 1915
spec 13976 13911 13977
spec 13973 118 13978
subst 13948 13950 13905 13970 13979
refl 13943
law 13981
subst 13947 13942 13905 13980 13982
+ 13924 1
+ 13919 13971
= 13984 13985
* 17 569
+ 13987 5
+ 13988 1
+ 13987 8
= 13989 13990
all 13991
spec 23 5824 1915
spec 13992 13912 13993
spec 13986 118 13994
subst 13941 13943 13906 13983 13995
refl 13936
law 13997
subst 13940 13935 13906 13996 13998
+ 13925 1
+ 13918 13984
= 14000 14001
* 17 13958
+ 14003 5
+ 14004 1
+ 14003 8
= 14005 14006
all 14007
spec 23 13900 1915
spec 14008 13913 14009
spec 14002 118 14010
subst 13934 13936 13907 13999 14011
refl 13930
law 14013
subst 13933 13929 13907 14012 14014
+ 13926 1
+ 5 14000
= 14016 14017
spec 23 1 1915
spec 22 13914 14019
spec 14018 118 14020
subst 13928 13930 13908 14015 14021
= 13879 5746
= 13878 1
+ 13899 414
+ 51 14025
* 13 14026
+ 5 17
+ 13917 562
+ 51 14029
* 14028 14030
= 14031 1
+ 13900 5824
+ 1 14033
+ 14034 13912
+ 13918 13919
+ 5 14036
+ 14037 13923
= 14038 1
+ 14033 13912
+ 1 14040
+ 14036 13923
+ 5 14042
= 14043 8
+ 14036 1
+ 13918 13946
= 14045 14046
spec 14008 5824 14009
spec 14047 13912 14048
refl 14041
law 14050
subst 14044 14040 13914 14049 14051
+ 14037 1
+ 5 14045
= 14053 14054
spec 22 14033 14019
spec 14055 13912 14056
subst 14039 14041 13915 14052 14057
* 1 14026
* 5 14026
+ 14059 14060
* 5 14030
* 17 14030
+ 14062 14063
= 14064 1
+ 14034 14060
+ 14037 14063
= 14067 14053
= 14063 1
* 5 51
* 5 14025
+ 14070 14071
* 17 51
* 17 14029
+ 14073 14074
= 14075 1
+ 5 14071
+ 17 14074
= 14078 25
+ 13917 1
* 17 14080
+ 13920 70
= 14081 14082
* 118 8
+ 154 288
= 14084 14085
all 14086
spec 74 5 1915
spec 14087 13899 14088
spec 14083 414 14089
refl 14077
law 14091
subst 14079 14071 13911 14090 14092
+ 1 14074
= 14075 14094
spec 53 5 1915
refl 14072
law 14097
subst 14095 14070 5 14096 14098
subst 14076 14077 13912 14093 14099
* 17 266
+ 14073 70
= 14101 14102
spec 14087 51 14088
spec 14103 14025 14104
subst 14069 14072 13912 14100 14105
refl 14066
law 14107
subst 14068 14060 13912 14106 14108
+ 1 14063
= 14064 14110
= 14062 1
* 1 14025
+ 52 14113
* 5 14029
+ 14070 14115
= 14116 1
+ 1 14113
+ 5 14115
= 14119 8
* 5 14080
+ 13918 59
= 14121 14122
spec 74 1 1915
spec 73 13899 14124
spec 14123 414 14125
refl 14118
law 14127
subst 14120 14113 14033 14126 14128
+ 1 14115
= 14116 14130
spec 53 1 1915
refl 14114
law 14133
subst 14131 52 1 14132 14134
subst 14117 14118 14034 14129 14135
* 5 266
+ 14070 59
= 14137 14138
spec 73 51 14124
spec 14139 14025 14140
subst 14112 14114 14034 14136 14141
refl 14061
law 14143
subst 14111 14059 14034 14142 14144
subst 14065 14066 14035 14109 14145
* 14028 1
+ 59 70
= 14147 14148
spec 80 1 1915
spec 79 5 14150
spec 14149 14026 14151
subst 14032 14061 14035 14146 14152
subst 14032 14035 13915 14058 14153
* 13 7287
* 14028 7314
= 14156 14147
= 7314 1
+ 14025 51
+ 14029 51
= 14160 1
+ 51 414
+ 13899 14162
+ 13917 266
+ 51 14080
= 14164 14165
+ 13958 8
+ 13958 1
+ 5 14168
= 14167 14169
all 14170
spec 34 13899 1915
spec 14171 51 14172
spec 14166 414 14173
+ 414 51
+ 13899 14175
+ 562 51
+ 13917 14177
= 14178 14080
+ 1 562
= 5622 14180
spec 15 414 1915
spec 14181 51 14182
refl 14176
law 14184
subst 14179 14175 14162 14183 14185
+ 14029 1
+ 13917 5622
= 14187 14188
+ 13958 5
+ 14190 1
= 14191 14167
all 14192
spec 23 13899 1915
spec 14193 414 14194
spec 14189 51 14195
subst 14161 14176 14163 14186 14196
subst 14161 14163 14026 14174 14197
s 14025
= 1 14160
+ 14025 0
s 14201
+ 14029 0
s 14203
= 14204 199
add0 14025
law 14206
refl 14202
law 14208
subst 14205 14201 14025 14207 14209
addS 14025 0
law 14211
subst 14161 14202 14199 14210 14212
refl 14159
law 14214
subst 14200 14159 14199 14213 14215
= 7314 199
= 7313 1
+ 51 133
* 14219 414
* 14162 562
= 14221 1
+ 414 13899
spec 14181 13899 14182
+ 13556 13899
* 51 562
+ 14226 13917
+ 1 13917
= 14227 14228
spec 56 414 1915
refl 14225
law 14231
subst 14229 13556 414 14230 14232
* 14162 1
* 414 1
+ 55 14235
= 14234 14236
+ 51 5
* 14238 1
+ 55 59
= 14239 14240
all 14241
spec 80 51 1915
spec 14242 133 14243
spec 14237 414 14244
subst 14222 14225 14223 14233 14245
subst 14222 14223 14025 14224 14246
* 1 562
= 7313 14248
= 613 1
+ 133 51
= 5617 5749
spec 15 133 1915
spec 14252 51 14253
= 1 14175
= 14175 1
+ 133 0
s 14257
+ 414 0
s 14259
= 14260 199
add0 133
law 14262
refl 14258
law 14264
subst 14261 14257 133 14263 14265
addS 133 0
law 14267
subst 14256 14258 611 14266 14268
refl 14251
law 14270
subst 14255 14251 611 14269 14271
subst 14250 14251 14219 14254 14272
refl 7286
law 14274
subst 14249 611 14219 14273 14275
subst 14218 14220 14025 14247 14276
refl 7287
law 14278
subst 14217 7286 14025 14277 14279
subst 14158 14199 14159 14216 14280
subst 14158 14159 14026 14198 14281
refl 14155
law 14283
subst 14157 7287 14026 14282 14284
= 13878 7319
spec 13406 1 13407
refl 13874
law 14288
subst 14286 8 13 14287 14289
subst 14024 14155 14027 14285 14290
subst 14024 14027 13915 14154 14291
refl 13875
law 14293
subst 14023 13874 13915 14292 14294
subst 13910 13916 13908 14022 14295
subst 13909 13875 13908 14296 14294
+ 13905 14034
+ 13921 133
+ 13920 14299
+ 17 14300
+ 14301 14037
= 14302 1
+ 5824 13904
+ 13900 14304
+ 1 14305
+ 5 14306
+ 13919 14300
+ 13918 14308
+ 5 14309
+ 17 14310
= 14311 1
+ 5 14305
+ 1 14313
+ 17 14309
+ 5 14315
= 14316 8
= 14315 1
+ 5 14304
+ 13900 14319
+ 17 14308
+ 13918 14321
= 14322 13939
+ 17 13946
+ 13919 25
= 14324 14325
+ 5 119
= 13974 14327
all 14328
spec 34 5 1915
spec 14329 5824 14330
spec 14326 13904 14331
refl 14320
law 14333
subst 14323 14319 13906 14332 14334
+ 17 13939
+ 13918 25
= 14336 14337
spec 14329 13900 14330
spec 14338 14304 14339
subst 14318 14320 13907 14335 14340
refl 14314
law 14342
subst 14317 14313 13907 14341 14343
spec 14329 1 14330
spec 32 14305 14345
subst 14312 14314 13908 14344 14346
+ 13904 14034
+ 5 14348
+ 14300 14037
+ 17 14350
= 14351 25
= 14350 1
+ 5824 13903
+ 13900 14354
+ 1 14355
+ 13901 14356
+ 13919 14299
+ 13918 14358
+ 5 14359
+ 13920 14360
= 14361 1
+ 13901 14355
+ 1 14363
+ 13920 14359
+ 5 14365
= 14366 8
= 14365 1
+ 13901 14354
+ 13900 14369
+ 13920 14358
+ 13918 14371
= 14372 13939
+ 13920 13946
+ 13920 1
+ 13919 14375
= 14374 14376
+ 13959 1
+ 5 14378
= 13962 14379
all 14380
spec 34 13901 1915
spec 14381 5824 14382
spec 14377 13903 14383
refl 14370
law 14385
subst 14373 14369 14304 14384 14386
+ 13920 13939
+ 13918 14375
= 14388 14389
spec 14381 13900 14382
spec 14390 14354 14391
subst 14368 14370 14305 14387 14392
refl 14364
law 14394
subst 14367 14363 14305 14393 14395
+ 13920 8
+ 5 14375
= 14397 14398
spec 14381 1 14382
spec 14399 14355 14400
subst 14362 14364 14306 14396 14401
+ 13903 14034
+ 13901 14403
+ 14299 14037
+ 13920 14405
= 14406 14375
= 14405 1
+ 5824 118
+ 13900 14409
+ 1 14410
+ 13902 14411
+ 13919 133
+ 13918 14413
+ 5 14414
+ 13921 14415
= 14416 1
+ 13902 14410
+ 1 14418
+ 13921 14414
+ 5 14420
= 14421 8
= 14420 1
+ 13902 14409
+ 13900 14424
+ 13921 14413
+ 13918 14426
= 14427 13939
+ 13921 13946
+ 13919 13955
= 14429 14430
* 118 569
+ 14432 8
+ 14432 1
+ 5 14434
= 14433 14435
all 14436
spec 34 13902 1915
spec 14437 5824 14438
spec 14431 118 14439
refl 14425
law 14441
subst 14428 14424 14354 14440 14442
+ 13921 13939
+ 13918 13955
= 14444 14445
spec 14437 13900 14438
spec 14446 14409 14447
subst 14423 14425 14355 14443 14448
refl 14419
law 14450
subst 14422 14418 14355 14449 14451
+ 13921 8
+ 5 13955
= 14453 14454
spec 14437 1 14438
spec 14455 14410 14456
subst 14417 14419 14356 14452 14457
+ 118 14034
+ 13902 14459
+ 133 14037
+ 13921 14461
= 14462 13955
= 14461 1
+ 118 14033
+ 1 14465
+ 133 14036
+ 5 14467
= 14468 8
= 14467 1
+ 118 5824
+ 13900 14471
+ 133 13919
+ 13918 14473
= 14474 13939
= 134 5746
spec 15 118 1915
spec 14476 5824 14477
refl 14472
law 14479
subst 14475 14471 14409 14478 14480
+ 133 13939
+ 13918 134
= 14482 14483
+ 414 8
+ 5 5617
= 14485 14486
all 14487
spec 34 118 1915
spec 14488 13900 14489
spec 14484 5824 14490
subst 14470 14472 14410 14481 14491
refl 14466
law 14493
subst 14469 14465 14410 14492 14494
+ 133 8
+ 5 134
= 14496 14497
spec 14488 1 14489
spec 14498 14033 14499
subst 14464 14466 14411 14495 14500
refl 14460
law 14502
subst 14463 14459 14411 14501 14503
+ 14299 1
+ 13921 134
= 14505 14506
+ 14432 5
+ 14508 1
= 14509 14433
all 14510
spec 23 13902 1915
spec 14511 118 14512
spec 14507 14034 14513
subst 14408 14460 14412 14504 14514
subst 14408 14412 14356 14458 14515
refl 14404
law 14517
subst 14407 14403 14356 14516 14518
+ 14300 1
+ 13920 14505
= 14520 14521
spec 13964 13903 13965
spec 14522 14034 14523
subst 14353 14404 14357 14519 14524
subst 14353 14357 14306 14402 14525
refl 14349
law 14527
subst 14352 14348 14306 14526 14528
+ 14301 1
+ 17 14520
= 14530 14531
spec 13976 13904 13977
spec 14532 14034 14533
subst 14303 14349 14307 14529 14534
subst 14303 14307 13908 14347 14535
+ 13905 12704
+ 14301 13891
= 14538 14530
= 13891 1
* 14026 1
* 14030 5
= 14542 1
* 14025 1
+ 55 14544
* 14029 5
+ 1178 14546
= 14547 1
+ 1 14544
+ 5 14546
= 14550 8
= 14546 1
* 13899 1
+ 14553 14235
* 13917 5
* 562 5
+ 14555 14556
= 14557 1
+ 13900 14235
+ 13918 14556
= 14560 13939
* 562 1
= 14562 14248
spec 66 414 1915
spec 14563 1 14564
refl 14559
law 14566
subst 14561 14235 5824 14565 14567
+ 1 14556
= 14557 14569
= 14555 1
* 133 5824
* 414 13919
= 14573 1
* 1 133
* 14575 414
* 13902 1
* 5 14235
= 14577 14578
spec 86 1 1915
spec 85 133 14580
spec 14579 414 14581
* 133 1
* 14583 414
* 414 5
* 14585 562
= 14586 14248
= 14235 5824
spec 66 133 1915
spec 14588 1 14589
refl 14584
law 14591
subst 14587 14583 14575 14590 14592
= 1 14586
* 14585 1
* 414 59
= 14595 14596
* 14556 1
* 562 59
= 14598 14599
all 14600
spec 86 133 1915
spec 14601 1 14602
spec 14597 414 14603
subst 14594 14584 14572 14604 14592
subst 14574 14584 14576 14593 14605
subst 14574 14576 13900 14582 14606
* 133 14235
* 414 14556
= 14609 14235
refl 14608
law 14611
subst 14610 14235 5824 14565 14612
* 13917 1
* 414 14562
= 14614 14615
spec 14601 414 14602
spec 14616 1 14617
subst 14571 14608 14572 14613 14618
subst 14571 14572 13900 14607 14619
refl 14554
law 14621
subst 14570 14553 13900 14620 14622
subst 14558 14559 14033 14568 14623
* 14029 1
+ 14614 14562
= 14625 14626
* 14190 1
* 13958 1
+ 14629 59
= 14628 14630
all 14631
spec 80 13899 1915
spec 14632 414 14633
spec 14627 1 14634
subst 14552 14554 14033 14624 14635
refl 14549
law 14637
subst 14551 14544 14033 14636 14638
+ 1 14546
= 14547 14640
refl 14545
law 14642
subst 14641 55 1 9634 14643
subst 14548 14549 14034 14639 14644
* 14030 1
+ 55 14625
= 14646 14647
spec 14242 14025 14243
spec 14648 1 14649
subst 14543 14545 14034 14645 14650
= 13891 64
subst 14652 7287 14026 14282 13894
subst 14540 14541 14034 14651 14653
refl 14537
law 14655
subst 14539 12704 14034 14654 14656
+ 1 13891
= 13897 14658
= 13888 1
= 13888 5746
= 13887 1
= 13887 70
refl 13881
law 14664
subst 14663 7287 14026 14282 14665
subst 14662 14060 13912 14106 14666
refl 13882
law 14668
subst 14661 13881 13912 14667 14669
subst 14660 13942 13905 13980 14670
+ 13882 12704
refl 14672
law 14673
subst 14659 13882 13905 14671 14674
subst 13898 14537 14298 14657 14675
subst 13898 14298 13908 14536 14676
subst 13898 13908 13875 14297 14677
subst 13890 12704 17 13896 14678
subst 13880 13882 562 13886 14679
mp 13876 13877 14680
intro 14681
mp 13873 1915 14682
intro 14683
gen 14684
mp 13867 1915 14685
intro 14686
dne 14687
mp 13864 1915 14688
intro 14689
gen 14690
mp 515 13860 14691
intro 14692
dne 14693
mp 529 13854 14694
intro 14695
intro 14696
intro 14697
gen 14698
gen 14699
gen 14700
gen 14701
gen 14702
mp 539 13847 14703
intro 14704
* 716 1741
+ 118 14706
= 14707 1
* 5 118
* 1 14709
* 17 118
* 1 14711
* 118 118
* 17 14713
* 1 14714
+ 17 14711
+ 5 14716
+ 14715 14717
+ 14712 14718
+ 14710 14719
+ 64 14720
* 5 1741
+ 14722 118
* 14723 611
+ 14724 17
= 1 14725
= 14725 1
+ 14715 14716
+ 14712 14728
+ 14710 14729
+ 64 14730
+ 14731 5
* 5 17
* 17 133
* 5 14734
* 118 133
* 5 14736
* 133 133
* 118 14738
* 5 14739
+ 118 14736
+ 14740 14741
+ 14737 14742
+ 14735 14743
+ 14733 14744
+ 14745 17
= 14746 1
+ 14730 5
+ 64 14748
+ 14744 17
+ 14733 14750
+ 14733 1
= 14751 14752
= 14750 1
+ 14729 5
+ 14710 14755
+ 14743 17
+ 14735 14757
+ 14735 1
= 14758 14759
= 14757 1
+ 14728 5
+ 14712 14762
+ 14742 17
+ 14737 14764
+ 14737 1
= 14765 14766
= 14764 1
+ 14716 5
+ 14715 14769
+ 14741 17
+ 14740 14771
+ 14740 1
= 14772 14773
= 14771 1
+ 5 14711
+ 17 14776
+ 118 25
+ 17 119
= 14778 14779
all 14498
spec 34 17 1915
spec 14781 5 14782
spec 14780 14711 14783
+ 14711 5
+ 17 14785
+ 14736 17
+ 118 14787
= 14788 119
+ 14736 1
+ 1 14736
= 14790 14791
spec 15 14711 1915
spec 14792 5 14793
refl 14786
law 14795
subst 14789 14785 14776 14794 14796
+ 14741 1
+ 118 14790
= 14798 14799
+ 11605 1
= 14801 14496
all 14802
spec 23 17 1915
spec 14803 14711 14804
spec 14800 5 14805
subst 14775 14786 14777 14797 14806
subst 14775 14777 14717 14784 14807
refl 14770
law 14809
subst 14774 14769 14717 14808 14810
+ 14742 1
+ 14740 14798
= 14812 14813
* 414 414
* 133 14815
* 17 14816
+ 14817 5
+ 14818 1
+ 14817 8
= 14819 14820
all 14821
spec 23 14715 1915
spec 14822 14716 14823
spec 14814 5 14824
subst 14768 14770 14718 14811 14825
refl 14763
law 14827
subst 14767 14762 14718 14826 14828
+ 14743 1
+ 14737 14812
= 14830 14831
* 17 13899
+ 14833 5
+ 14834 1
+ 14833 8
= 14835 14836
all 14837
spec 23 14712 1915
spec 14838 14728 14839
spec 14832 5 14840
subst 14761 14763 14719 14829 14841
refl 14756
law 14843
subst 14760 14755 14719 14842 14844
+ 14744 1
+ 14735 14830
= 14846 14847
* 118 414
* 17 14849
+ 14850 5
+ 14851 1
+ 14850 8
= 14852 14853
all 14854
spec 23 14710 1915
spec 14855 14729 14856
spec 14848 5 14857
subst 14754 14756 14720 14845 14858
refl 14749
law 14860
subst 14753 14748 14720 14859 14861
+ 14745 1
+ 14733 14846
= 14863 14864
+ 14785 1
+ 14711 8
= 14866 14867
all 14868
spec 23 64 1915
spec 14869 14730 14870
spec 14865 5 14871
subst 14747 14749 14721 14862 14872
= 14725 42
= 14724 1
+ 14712 17
+ 64 14876
+ 51 118
* 14877 14878
+ 14737 118
+ 14733 14880
* 14881 14219
= 14882 1
+ 64 14710
+ 14884 14729
+ 14733 14735
+ 14886 1
+ 14733 14759
= 14887 14888
spec 14869 14710 14870
spec 14889 14729 14890
* 64 14878
* 14876 14878
+ 14892 14893
* 14733 14219
* 14880 14219
+ 14895 14896
= 14897 1
+ 14884 14893
+ 14886 14896
= 14900 14887
= 14896 1
+ 14712 14715
+ 14903 14716
+ 14737 14740
+ 14905 1
+ 14737 14773
= 14906 14907
spec 14838 14715 14839
spec 14908 14716 14909
* 14712 14878
* 17 14878
+ 14911 14912
* 14737 14219
* 118 14219
+ 14914 14915
= 14916 1
+ 14903 14912
+ 14905 14915
= 14919 14906
= 14915 1
+ 14073 14711
* 118 51
+ 14923 14736
= 14924 14791
spec 53 17 1915
refl 14922
law 14927
subst 14925 14073 17 14926 14928
* 118 266
+ 14923 288
= 14930 14931
* 133 8
+ 1750 14583
= 14933 14934
all 14935
spec 74 17 1915
spec 14936 51 14937
spec 14932 118 14938
subst 14921 14922 14716 14929 14939
refl 14918
law 14941
subst 14920 14912 14716 14940 14942
+ 1 14915
= 14916 14944
= 14914 1
* 14712 51
* 14712 118
+ 14947 14948
* 14737 51
* 14737 133
+ 14950 14951
= 14952 1
+ 14712 14948
+ 14737 14951
= 14955 14766
= 14951 1
* 14711 118
* 1 14958
* 14736 133
* 5 14960
= 14961 59
* 14736 1
* 118 14583
= 14963 14964
* 1750 1
* 133 59
= 14966 14967
all 14968
spec 86 17 1915
spec 14969 118 14970
spec 14965 118 14971
refl 14959
law 14973
subst 14962 14958 14714 14972 14974
* 14737 1
* 5 14963
= 14976 14977
spec 85 14711 14580
spec 14978 118 14979
subst 14957 14959 14715 14975 14980
refl 14954
law 14982
subst 14956 14948 14715 14981 14983
+ 1 14951
= 14952 14985
spec 53 14712 1915
refl 14949
law 14988
subst 14986 14947 14712 14987 14989
subst 14953 14954 14903 14984 14990
* 14737 266
+ 14950 14976
= 14992 14993
* 14833 8
* 14833 5
* 14833 1
+ 14996 14997
= 14995 14998
all 14999
spec 74 14712 1915
spec 15000 51 15001
spec 14994 118 15002
subst 14946 14949 14903 14991 15003
refl 14913
law 15005
subst 14945 14911 14903 15004 15006
subst 14917 14918 14904 14943 15007
* 14880 1
+ 14976 288
= 15009 15010
* 14834 1
+ 14997 59
= 15012 15013
all 15014
spec 80 14712 1915
spec 15015 17 15016
spec 15011 14878 15017
subst 14902 14913 14904 15008 15018
subst 14902 14904 14729 14910 15019
refl 14899
law 15021
subst 14901 14893 14729 15020 15022
+ 1 14896
= 14897 15024
= 14895 1
* 64 51
* 64 118
+ 15027 15028
* 14733 51
* 14733 133
+ 15030 15031
= 15032 1
+ 64 15028
+ 14733 15031
= 15035 14752
* 14733 1
* 5 70
= 15037 15038
spec 85 5 14580
spec 15039 118 15040
refl 15034
law 15042
subst 15036 15028 14710 15041 15043
+ 1 15031
= 15032 15045
spec 53 64 1915
refl 15029
law 15048
subst 15046 15027 64 15047 15049
subst 15033 15034 14884 15044 15050
* 14733 266
+ 15030 15037
= 15052 15053
* 14711 8
* 14711 5
* 14711 1
+ 15056 15057
= 15055 15058
all 15059
spec 74 64 1915
spec 15060 51 15061
spec 15054 118 15062
subst 15026 15029 14884 15051 15063
refl 14894
law 15065
subst 15025 14892 14884 15064 15066
subst 14898 14899 14885 15023 15067
* 14881 1
+ 15037 15009
= 15069 15070
* 14785 1
+ 15057 59
= 15072 15073
all 15074
spec 80 64 1915
spec 15075 14876 15076
spec 15071 14878 15077
subst 14883 14894 14885 15068 15078
subst 14883 14885 14731 14891 15079
* 14877 333
* 14881 611
= 15082 15069
= 611 1
+ 118 51
spec 14476 51 14477
= 1 14251
= 14251 1
+ 118 0
s 15089
= 14258 199
add0 118
law 15092
refl 15090
law 15094
subst 15091 15089 118 15093 15095
addS 118 0
law 15097
subst 15088 15090 333 15096 15098
refl 15085
law 15100
subst 15087 15085 333 15099 15101
subst 15084 15085 14878 15086 15102
refl 15081
law 15104
subst 15083 333 14878 15103 15105
* 1 611
= 14724 15107
= 14723 1
+ 64 14712
+ 15110 17
+ 14733 14737
+ 15112 1
+ 14733 14766
= 15113 15114
spec 14869 14712 14870
spec 15115 17 15116
= 14723 11790
= 14722 1
* 1 14776
* 5 25
+ 14733 59
= 15121 15122
spec 73 5 14124
spec 15123 14711 15124
= 14722 59
= 1741 1
= 1741 42
= 14583 14575
spec 66 118 1915
spec 15129 17 15130
refl 495
law 15132
subst 15128 398 14711 15131 15133
subst 15127 14785 14776 14794 15134
refl 498
law 15136
subst 15126 495 14776 15135 15137
subst 15119 15120 15110 15125 15138
refl 499
law 15140
subst 15118 498 15110 15139 15141
subst 15109 15111 14877 15117 15142
refl 500
law 15144
subst 15108 499 14877 15143 15145
subst 14875 15081 14879 15106 15146
subst 14875 14879 14731 15080 15147
refl 501
law 15149
subst 14874 500 14731 15148 15150
subst 14727 14732 14721 14873 15151
subst 14726 501 14721 15152 15150
+ 14715 14776
+ 14712 15154
+ 14710 15155
+ 64 15156
+ 17 15157
+ 17 14736
+ 14740 15159
+ 14737 15160
+ 14735 15161
+ 14733 15162
+ 118 15163
= 15164 1
+ 17 15156
+ 64 15166
+ 118 15162
+ 14733 15168
= 15169 14752
= 15168 1
+ 17 15155
+ 14710 15172
+ 118 15161
+ 14735 15174
= 15175 14759
= 15174 1
+ 17 15154
+ 14712 15178
+ 118 15160
+ 14737 15180
= 15181 14766
= 15180 1
+ 14715 14777
+ 118 15159
+ 14740 15185
= 15186 14773
refl 15184
law 15188
subst 15187 14777 14717 14784 15189
+ 118 14773
+ 14740 119
= 15191 15192
spec 14781 14715 14782
spec 15193 14776 15194
subst 15183 15184 14718 15190 15195
refl 15179
law 15197
subst 15182 15178 14718 15196 15198
+ 118 14766
+ 14737 119
= 15200 15201
spec 14781 14712 14782
spec 15202 15154 15203
subst 15177 15179 14719 15199 15204
refl 15173
law 15206
subst 15176 15172 14719 15205 15207
+ 118 14759
+ 14735 119
= 15209 15210
spec 14781 14710 14782
spec 15211 15155 15212
subst 15171 15173 14720 15208 15213
refl 15167
law 15215
subst 15170 15166 14720 15214 15216
+ 118 14752
+ 14733 119
= 15218 15219
spec 14781 64 14782
spec 15220 15156 15221
subst 15165 15167 14721 15217 15222
= 14707 119
= 14706 1
+ 1 5795
+ 51 15226
* 15227 14776
* 5 133
+ 5 15229
+ 51 15230
* 15231 15159
= 15232 1
+ 14710 14903
+ 64 15234
+ 14776 15235
+ 14735 14905
+ 14733 15237
+ 15159 15238
= 15239 1
+ 14715 14711
+ 14712 15241
+ 14710 15242
+ 64 15243
+ 5 15244
+ 14740 14736
+ 14737 15246
+ 14735 15247
+ 14733 15248
+ 17 15249
= 15250 1
+ 5 15243
+ 64 15252
+ 17 15248
+ 14733 15254
= 15255 14752
= 15254 1
+ 5 15242
+ 14710 15258
+ 17 15247
+ 14735 15260
= 15261 14759
= 15260 1
+ 5 15241
+ 14712 15264
+ 17 15246
+ 14737 15266
= 15267 14766
+ 17 14773
+ 14740 25
= 15269 15270
spec 14329 14715 14330
spec 15271 14711 15272
refl 15265
law 15274
subst 15268 15264 15154 15273 15275
+ 17 14766
+ 14737 25
= 15277 15278
spec 14329 14712 14330
spec 15279 15241 15280
subst 15263 15265 15155 15276 15281
refl 15259
law 15283
subst 15262 15258 15155 15282 15284
+ 17 14759
+ 14735 25
= 15286 15287
spec 14329 14710 14330
spec 15288 15242 15289
subst 15257 15259 15156 15285 15290
refl 15253
law 15292
subst 15256 15252 15156 15291 15293
+ 17 14752
+ 14733 25
= 15295 15296
spec 14329 64 14330
spec 15297 15243 15298
subst 15251 15253 15157 15294 15299
+ 14711 15235
+ 5 15301
+ 14736 15238
+ 17 15303
= 15304 25
= 15303 1
+ 14711 15234
+ 64 15307
+ 14736 15237
+ 14733 15309
= 15310 14752
= 15309 1
+ 14711 14903
+ 14710 15313
+ 14736 14905
+ 14735 15315
= 15316 14759
= 15315 1
+ 14711 14715
+ 14712 15319
+ 14736 14740
+ 14737 15321
= 15322 14766
spec 14792 14715 14793
refl 15320
law 15325
subst 15323 15319 15241 15324 15326
+ 14736 14766
+ 14737 14790
= 15328 15329
+ 13899 8
+ 13899 1
+ 5 15332
= 15331 15333
all 15334
spec 34 14711 1915
spec 15335 14712 15336
spec 15330 14715 15337
subst 15318 15320 15242 15327 15338
refl 15314
law 15340
subst 15317 15313 15242 15339 15341
+ 14736 14759
+ 14735 14790
= 15343 15344
spec 15335 14710 15336
spec 15345 14903 15346
subst 15312 15314 15243 15342 15347
refl 15308
law 15349
subst 15311 15307 15243 15348 15350
+ 14736 14752
+ 14733 14790
= 15352 15353
spec 15335 64 15336
spec 15354 15234 15355
subst 15306 15308 15244 15351 15356
refl 15302
law 15358
subst 15305 15301 15244 15357 15359
+ 15159 1
+ 17 14790
= 15361 15362
spec 13976 14711 13977
spec 15363 15235 15364
subst 15240 15302 15245 15360 15365
subst 15240 15245 15157 15300 15366
* 51 14776
* 15226 14776
+ 15368 15369
* 51 15159
* 15230 15159
+ 15371 15372
= 15373 1
+ 14776 15369
+ 15159 15372
= 15376 15361
= 15372 1
+ 14710 14715
+ 15110 15379
+ 14735 14740
+ 15112 15381
= 15382 1
+ 14712 15379
+ 64 15384
+ 14737 15381
+ 14733 15386
= 15387 14752
+ 14737 14759
+ 14735 14766
= 15389 15390
+ 14833 1
+ 5 15392
= 14836 15393
all 15394
spec 34 14712 1915
spec 15395 14710 15396
spec 15391 14715 15397
refl 15385
law 15399
subst 15388 15384 15234 15398 15400
spec 15115 15379 15116
subst 15383 15385 15235 15401 15402
* 5795 14776
+ 15120 15404
* 5 15159
* 15229 15159
+ 15406 15407
= 15408 1
+ 15110 15404
+ 15112 15407
= 15411 15113
= 15407 1
* 5795 5
* 5795 14711
+ 15414 15415
* 15229 17
* 15229 14736
+ 15417 15418
= 15419 1
+ 14710 15415
+ 14735 15418
= 15422 14759
= 15418 1
* 118 14711
* 1 15425
* 133 14736
* 5 15427
= 15428 59
= 15427 1
* 398 118
* 1740 133
= 15432 14575
refl 15431
law 15434
subst 15433 398 14711 15131 15435
= 1 15432
* 1740 1
* 133 288
= 15438 15439
all 14597
spec 86 118 1915
spec 15441 17 15442
spec 15440 118 15443
subst 15437 15431 15425 15444 15435
subst 15430 15431 14958 15436 15445
subst 15430 14958 14714 14972 15446
refl 15426
law 15448
subst 15429 15425 14714 15447 15449
* 15229 1
* 5 14583
= 15451 15452
spec 85 118 14580
spec 15453 14711 15454
subst 15424 15426 14715 15450 15455
refl 15421
law 15457
subst 15423 15415 14715 15456 15458
+ 1 15418
= 15419 15460
= 15417 1
* 1 154
* 5 152
= 15464 59
spec 15129 5 15130
refl 15463
law 15467
subst 15465 154 14709 15466 15468
spec 15453 5 15454
subst 15462 15463 14710 15469 15470
refl 15416
law 15472
subst 15461 15414 14710 15471 15473
subst 15420 15421 15379 15459 15474
* 15229 25
+ 15417 15451
= 15476 15477
* 17 414
* 15479 8
* 15479 5
* 15479 1
+ 15481 15482
= 15480 15483
all 15484
spec 74 5795 1915
spec 15485 5 15486
spec 15478 14711 15487
subst 15413 15416 15379 15475 15488
refl 15410
law 15490
subst 15412 15404 15379 15489 15491
+ 1 15407
= 15408 15493
refl 15405
law 15495
subst 15494 15120 15110 15125 15496
subst 15409 15410 15380 15492 15497
* 15230 1
+ 59 15451
= 15499 15500
spec 79 5795 14150
spec 15501 14776 15502
subst 15378 15405 15380 15498 15503
subst 15378 15380 15235 15403 15504
refl 15375
law 15506
subst 15377 15369 15235 15505 15507
+ 1 15372
= 15373 15509
= 15371 1
* 51 14711
+ 1178 15512
* 51 14736
+ 2729 15514
= 15515 1
+ 5 15512
+ 17 15514
= 15518 25
spec 56 14711 1915
refl 15517
law 15521
subst 15519 15512 14711 15520 15522
+ 1 15514
= 15515 15524
spec 56 5 1915
refl 15513
law 15527
subst 15525 1178 5 15526 15528
subst 15516 15517 14776 15523 15529
* 51 25
+ 2729 55
= 15531 15532
* 51 8
+ 1178 55
= 15534 15535
all 15536
spec 74 51 1915
spec 15537 5 15538
spec 15533 14711 15539
subst 15511 15513 14776 15530 15540
refl 15370
law 15542
subst 15510 15368 14776 15541 15543
subst 15374 15375 15236 15508 15544
* 15231 1
+ 55 15499
= 15546 15547
spec 14242 15226 14243
spec 15548 14776 15549
subst 15233 15370 15236 15545 15550
subst 15233 15236 15157 15367 15551
* 15227 495
* 15231 1741
= 15554 15546
refl 15553
law 15556
subst 15555 495 14776 15135 15557
* 1 1741
= 14706 15559
= 716 1
+ 15226 51
+ 15230 51
= 15563 1
+ 51 5795
+ 1 15565
+ 5 266
+ 51 8
= 15567 15568
spec 34 1 1915
spec 33 51 15570
spec 15569 5795 15571
+ 5795 51
+ 1 15573
+ 15229 51
+ 5 15575
= 15576 8
+ 15229 1
+ 1 15229
= 15578 15579
spec 15 5795 1915
spec 15580 51 15581
refl 15574
law 15583
subst 15577 15573 15565 15582 15584
+ 15230 1
+ 5 15578
= 15586 15587
spec 22 5795 14019
spec 15588 51 15589
subst 15564 15574 15566 15585 15590
subst 15564 15566 15227 15572 15591
s 15226
= 1 15563
+ 15226 0
s 15595
+ 15230 0
s 15597
= 15598 199
add0 15226
law 15600
refl 15596
law 15602
subst 15599 15595 15226 15601 15603
addS 15226 0
law 15605
subst 15564 15596 15593 15604 15606
refl 15562
law 15608
subst 15594 15562 15593 15607 15609
= 716 199
= 618 1
* 14878 1
* 14219 5
= 15614 1
+ 55 288
+ 1178 1750
= 15617 1
+ 1 288
+ 5 1750
= 15620 8
spec 15129 1 15130
refl 15619
law 15623
subst 15621 288 5795 15622 15624
+ 1 1750
= 15617 15626
refl 15616
law 15628
subst 15627 55 1 9634 15629
subst 15618 15619 15226 15625 15630
* 14219 1
+ 55 14583
= 15632 15633
spec 14242 118 14243
spec 15634 1 15635
subst 15615 15616 15226 15631 15636
= 618 64
refl 338
law 15639
subst 15638 333 14878 15103 15640
subst 15612 15613 15226 15637 15641
refl 494
law 15643
subst 15611 338 15226 15642 15644
subst 15561 15593 15562 15610 15645
subst 15561 15562 15227 15592 15646
refl 496
law 15648
subst 15560 494 15227 15647 15649
subst 15225 15553 15228 15558 15650
subst 15225 15228 15157 15552 15651
refl 497
law 15653
subst 15224 496 15157 15652 15654
subst 14708 15158 14721 15223 15655
subst 14708 14721 501 15153 15656
gen 15657
gen 15658
gen 15659
gen 15660
mp 506 14705 15661
intro 15662
imp 473 13435
all 15664
imp 15665 89
all 15666
imp 15667 89
imp 210 15668
all 15669
spec 15669 1 1915
spec 92 1 1915
mp 92 15671 15672
intro 15673
imp 337 13435
all 15675
imp 15676 89
all 15677
imp 15678 89
imp 429 15679
imp 15669 15680
all 15681
= 7 0
imp 15683 89
all 15684
imp 15685 89
imp 15686 484
all 15687
imp 15688 89
all 15689
imp 15690 89
imp 97 15691
ind 15669
s 5640
* 15694 1
* 353 0
s 15696
= 15695 15697
imp 15698 89
all 15699
imp 15700 89
imp 15686 15701
all 15702
spec 15689 0 1915
spec 187 1 1915
imp 97 192
imp 12018 15706
= 715 17
imp 15708 89
all 15709
imp 15710 89
imp 114 5794
imp 15711 15712
all 15713
spec 131 199 1915
spec 15714 0 15715
spec 15707 1 15716
mp 15686 15717 1915
spec 97 1 1915
mp 97 15718 15719
mp 186 15705 15720
intro 15721
dne 15722
intro 15723
gen 15724
mp 15703 15704 15725
intro 15726
intro 15727
mp 15692 15693 15728
spec 12663 5 12664
mp 108 15730 12666
mp 429 15731 1915
mp 210 1915 15732
= 7 611
imp 15734 89
all 15735
imp 15736 89
* 7314 17
s 15738
= 13445 15739
imp 15740 89
all 15741
imp 15742 89
imp 15737 15743
all 15744
imp 15745 89
all 15746
imp 15747 89
* 434 5
= 15749 13641
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
all 15754
= 175 118
imp 15756 89
all 15757
imp 15758 89
= 119 118
imp 15760 89
all 15761
imp 15762 89
* 564 5
= 15764 13652
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 13428 15771
imp 13592 15772
imp 12134 15773
imp 5553 15774
imp 5630 12176
imp 279 15776
all 15777
* 735 5
s 13677
= 15779 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
all 15785
imp 15786 89
imp 429 15787
imp 12257 15788
imp 15778 15789
imp 12172 15790
all 15791
= 266 569
imp 15793 89
all 15794
imp 15795 89
= 59 740
imp 15797 89
all 15798
imp 15799 89
imp 413 15800
imp 279 15801
all 15802
* 7045 5
* 6291 1
s 15805
= 15804 15806
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 429 15813
imp 425 15814
imp 15803 15815
imp 15796 15816
all 15817
all 15818
spec 450 118 1915
spec 15819 17 15820
spec 15792 17 15821
spec 15775 5 15822
mp 409 15823 1915
mp 421 15824 1915
spec 92 17 1915
mp 15763 15825 15826
mp 15759 15827 1915
= 7 613
imp 15829 89
all 15830
imp 15831 89
* 7343 17
s 15833
= 13815 15834
imp 15835 89
all 15836
imp 15837 89
imp 15832 15838
all 15839
imp 15840 89
all 15841
imp 15842 89
= 7 1476
imp 15844 89
all 15845
imp 15846 89
* 12410 1
* 12444 17
s 15849
= 15848 15850
imp 15851 89
all 15852
imp 15853 89
imp 15847 15854
all 15855
imp 15856 89
all 15857
imp 15858 89
* 133 15834
+ 15860 17
* 7343 15861
s 15862
= 13815 15863
imp 15864 89
all 15865
imp 15866 89
imp 15832 15867
all 15868
* 17 13641
+ 15870 1
spec 15857 15871 1915
* 7045 1
= 15873 5
imp 15874 89
all 15875
imp 15876 89
s 13891
* 13494 15878
* 118 15878
+ 15880 5
* 7314 15881
s 15882
= 1 15863
* 7343 1
s 15885
* 133 15886
+ 15887 1
* 7343 15888
s 15889
* 13785 15886
= 15890 15891
* 12444 1
s 15893
* 5 15894
+ 15895 1
* 12444 15896
s 15897
* 12444 5
s 15899
* 15900 15894
= 15898 15901
all 15902
spec 461 7314 1915
spec 15903 118 15904
spec 15892 5 15905
refl 15883
law 15907
subst 15884 15883 15879 15906 15908
imp 3384 89
* 13785 15834
= 13815 15911
imp 15912 89
all 15913
imp 15914 89
* 12444 414
s 15916
= 15873 15917
imp 15918 89
all 15919
imp 15920 89
* 15917 5
= 15873 15922
imp 15923 89
all 15924
imp 15925 89
imp 15921 15926
= 13737 17
imp 15928 89
all 15929
imp 15930 89
= 13737 69
imp 15932 89
all 15933
imp 15934 89
imp 15931 15935
all 15936
* 199 562
s 15938
spec 299 15939 1915
spec 15937 13494 15940
spec 15927 15878 15941
= 15848 15917
imp 15943 89
all 15944
imp 15945 89
imp 13812 15946
spec 15947 1 1915
spec 215 133 13380
spec 302 1 1915
spec 301 133 15950
mp 15832 15951 1915
mp 11534 15949 15952
mp 15910 15953 1915
mp 1749 15948 15954
mp 13819 15942 15955
mp 15915 1915 15956
intro 15957
* 12444 118
s 15959
* 15917 15960
= 15848 15961
imp 15962 89
all 15963
imp 15964 89
subst 12870 1 133 1915 12980
* 1476 740
s 15967
* 15968 1
= 15969 5
imp 15970 89
all 15971
imp 15972 89
* 15878 13494
= 1 15911
* 13785 1
* 1 13785
= 15976 15977
spec 66 13494 1915
spec 15978 15878 15979
refl 15879
law 15981
subst 15975 15879 15974 15980 15982
* 6253 1
= 15984 15834
imp 15985 89
all 15986
imp 15987 89
= 15969 15960
imp 15989 89
all 15990
imp 15991 89
* 15960 5
= 15969 15993
imp 15994 89
all 15995
imp 15996 89
imp 15992 15997
* 1941 804
s 15999
* 16000 1
= 16001 17
imp 16002 89
all 16003
imp 16004 89
= 16001 69
imp 16006 89
all 16007
imp 16008 89
imp 16005 16009
all 16010
spec 299 6216 1915
spec 16011 15878 16012
spec 15998 13494 16013
* 6216 17
= 16015 15878
spec 15986 17 1915
mp 16016 16017 1915
intro 16018
mp 15988 16014 16019
subst 15973 15974 15879 15983 16020
subst 15965 133 1 15966 16021
mp 15915 1915 16022
intro 16023
mp 15910 15958 16024
intro 16025
dne 16026
subst 15877 15879 15883 15909 16027
intro 16028
gen 16029
mp 15869 15872 16030
intro 16031
mp 15859 1915 16032
intro 16033
gen 16034
mp 15752 1915 16035
intro 16036
dne 16037
mp 15843 1915 16038
intro 16039
gen 16040
mp 15755 15828 16041
intro 16042
dne 16043
mp 15748 1915 16044
intro 16045
gen 16046
mp 15667 15733 16047
intro 16048
dne 16049
intro 16050
intro 16051
gen 16052
mp 15682 15729 16053
mp 15670 15674 16054
intro 16055
intro 16056
gen 16057
gen 16058
mp 493 15663 16059
intro 16060
s 154
* 17 16062
+ 16063 5
* 118 16064
s 16065
= 16066 1
* 17 17
* 5 16068
* 1 16069
+ 4047 14733
+ 16070 16071
+ 51 16072
s 398
* 16074 16062
= 1 16075
= 16075 1
+ 51 14733
+ 51 4047
* 16078 16079
+ 51 14711
+ 51 14709
* 16081 16082
= 16083 1
+ 16070 14733
+ 16079 16085
* 5 14714
+ 16087 14711
+ 16082 16088
= 16089 1
+ 4047 16085
+ 51 16091
+ 14709 16088
+ 51 16093
= 16094 266
+ 16087 1
+ 14709 16096
+ 14709 1
+ 16087 16098
= 16097 16099
+ 14734 8
+ 14734 1
+ 5 16102
= 16101 16103
all 16104
spec 34 4047 1915
spec 16105 16070 16106
spec 16100 14733 16107
refl 16092
law 16109
subst 16095 16091 16072 16108 16110
+ 16082 1
+ 51 16098
= 16112 16113
+ 14238 1
= 16115 15568
all 16116
spec 23 51 1915
spec 16117 4047 16118
spec 16114 16085 16119
subst 16090 16092 16073 16111 16120
* 51 16079
* 14733 16079
+ 16122 16123
* 51 16082
* 14711 16082
+ 16125 16126
= 16127 1
+ 16079 16123
+ 16082 16126
= 16130 16112
= 16126 1
+ 14733 16070
+ 14711 1
+ 1 14711
= 16134 16135
spec 15 14733 1915
spec 16136 16070 16137
* 14733 4047
+ 15030 16139
* 14711 51
* 14711 14709
+ 16141 16142
= 16143 1
+ 14733 16139
+ 14711 16142
= 16146 16134
= 16142 1
* 1 16068
* 5 16149
* 5 14713
* 17 16151
= 16152 1
* 64 16068
spec 15039 16068 15040
* 59 16068
* 69 14713
* 1 14713
= 16157 16158
= 70 4047
spec 66 5 1915
spec 16160 1 16161
refl 16156
law 16163
subst 16159 59 64 16162 16164
= 1 16157
* 154 1
* 118 59
= 16167 16168
all 16169
spec 86 5 1915
spec 16170 1 16171
spec 84 16068 16172
subst 16166 16156 16150 16173 16164
subst 16153 16156 16154 16165 16174
subst 16153 16154 16070 16155 16175
* 17 4047
* 5 16177
* 118 14709
* 17 16179
= 16180 70
= 16179 1
* 4047 17
* 14709 1
* 5 288
= 16184 16185
spec 85 17 14580
spec 16186 17 16187
* 70 17
* 154 118
= 16190 5795
= 288 5795
spec 66 17 1915
spec 16192 1 16193
refl 16189
law 16195
subst 16191 70 4047 16194 16196
= 1 16190
spec 14969 1 14970
spec 16169 17 16199
subst 16198 16189 16177 16200 16196
subst 16182 16189 16183 16197 16201
subst 16182 16183 16149 16188 16202
refl 16178
law 16204
subst 16181 16177 16149 16203 16205
* 17 288
= 15057 16207
spec 16170 17 16171
spec 16208 4047 16209
subst 16148 16178 16150 16206 16210
subst 16148 16150 16070 16176 16211
refl 16145
law 16213
subst 16147 16139 16070 16212 16214
+ 1 16142
= 16143 16216
spec 53 14733 1915
refl 16140
law 16219
subst 16217 15030 14733 16218 16220
subst 16144 16145 16133 16215 16221
* 14711 266
+ 16141 15057
= 16223 16224
* 14736 8
* 14736 5
+ 16227 14963
= 16226 16228
all 16229
spec 74 14733 1915
spec 16230 51 16231
spec 16225 4047 16232
subst 16132 16140 16133 16222 16233
subst 16132 16133 16085 16138 16234
refl 16129
law 16236
subst 16131 16123 16085 16235 16237
+ 1 16126
= 16127 16239
= 16125 1
* 51 51
* 51 4047
+ 16242 16243
* 51 14709
+ 16242 16245
= 16246 1
+ 51 16243
+ 51 16245
= 16249 266
spec 56 4047 1915
refl 16248
law 16252
subst 16250 16243 4047 16251 16253
+ 1 16245
= 16246 16255
spec 56 51 1915
refl 16244
law 16258
subst 16256 16242 51 16257 16259
subst 16247 16248 16079 16254 16260
* 51 266
+ 16242 55
= 16262 16263
spec 15537 51 15538
spec 16264 4047 16265
subst 16241 16244 16079 16261 16266
refl 16124
law 16268
subst 16240 16122 16079 16267 16269
subst 16128 16129 16086 16238 16270
* 16081 1
+ 55 15057
= 16272 16273
spec 14242 14733 14243
spec 16274 16079 16275
subst 16084 16124 16086 16271 16276
subst 16084 16086 16073 16121 16277
* 16078 452
* 16081 16062
= 16280 16272
= 16062 1
+ 4047 51
+ 1 14709
= 16098 16284
spec 15 4047 1915
spec 16285 51 16286
s 4047
+ 14709 51
= 1 16289
= 16289 1
+ 4047 0
s 16292
+ 14709 0
s 16294
= 16295 199
add0 4047
law 16297
refl 16293
law 16299
subst 16296 16292 4047 16298 16300
addS 4047 0
law 16302
subst 16291 16293 16288 16301 16303
refl 16283
law 16305
subst 16290 16283 16288 16304 16306
= 16062 199
refl 452
law 16309
subst 16308 70 4047 16194 16310
subst 16282 16288 16283 16307 16311
subst 16282 16283 16079 16287 16312
refl 16279
law 16314
subst 16281 452 16079 16313 16315
* 1 16062
= 16075 16317
= 16074 1
+ 14733 51
spec 16136 51 16137
s 14733
+ 14711 51
= 1 16323
= 16323 1
+ 14733 0
s 16326
+ 14711 0
s 16328
= 16329 199
add0 14733
law 16331
refl 16327
law 16333
subst 16330 16326 14733 16332 16334
addS 14733 0
law 16336
subst 16325 16327 16322 16335 16337
refl 16320
law 16339
subst 16324 16320 16322 16338 16340
= 16074 199
spec 16192 5 16193
refl 457
law 16344
subst 16342 69 14733 16343 16345
subst 16319 16322 16320 16341 16346
subst 16319 16320 16078 16321 16347
refl 458
law 16349
subst 16318 457 16078 16348 16350
subst 16077 16279 16080 16316 16351
subst 16077 16080 16073 16278 16352
subst 16076 458 16073 16353 16350
+ 16072 51
+ 14709 14711
+ 16087 16356
+ 16357 51
= 16358 1
+ 51 16071
+ 16070 16360
+ 16087 266
+ 51 16096
= 16362 16363
* 17 14739
+ 16365 8
+ 16365 1
+ 5 16367
= 16366 16368
all 16369
spec 34 16070 1915
spec 16370 51 16371
spec 16364 16071 16372
+ 16071 51
+ 16070 16374
+ 16356 51
+ 16087 16376
= 16377 16096
= 16376 1
+ 4047 16078
+ 14709 266
= 16381 16113
spec 16105 51 16106
spec 16382 14733 16383
+ 4047 16320
+ 14709 16323
= 16386 16098
refl 16385
law 16388
subst 16387 16320 16078 16321 16389
+ 16356 1
+ 14709 16134
= 16391 16392
+ 14734 5
+ 16394 1
= 16395 16101
all 16396
spec 23 4047 1915
spec 16397 14733 16398
spec 16393 51 16399
subst 16379 16385 16380 16390 16400
subst 16379 16380 16360 16384 16401
refl 16375
law 16403
subst 16378 16374 16360 16402 16404
+ 16357 1
+ 16087 16391
= 16406 16407
+ 16365 5
+ 16409 1
= 16410 16366
all 16411
spec 23 16070 1915
spec 16412 16071 16413
spec 16408 51 16414
subst 16359 16375 16361 16405 16415
subst 16359 16361 16073 16373 16416
s 16072
= 1 16358
+ 16072 0
s 16420
+ 16357 0
s 16422
= 16423 199
add0 16072
law 16425
refl 16421
law 16427
subst 16424 16420 16072 16426 16428
addS 16072 0
law 16430
subst 16359 16421 16418 16429 16431
refl 16355
law 16433
subst 16419 16355 16418 16432 16434
= 16066 199
= 16065 1
* 1 14733
+ 16438 5
+ 1 16439
* 17 16440
* 5 14711
+ 16442 17
+ 5 16443
* 118 16444
= 16445 1
* 17 16439
+ 70 16447
* 118 16443
+ 154 16449
= 16450 1
+ 4047 16447
+ 14709 16449
= 16453 16098
= 16449 1
* 17 16438
+ 16456 69
* 118 16442
+ 16458 398
= 16459 1
+ 16070 69
+ 16087 398
= 16462 16096
refl 16461
law 16464
subst 16463 69 14733 16343 16465
+ 1 398
= 16459 16467
= 16458 1
* 17 14733
* 1 16470
* 5 15425
= 16472 59
= 15425 1
* 14733 17
spec 16208 17 16209
* 69 17
= 15431 5795
refl 16477
law 16479
subst 16478 69 14733 16343 16480
= 1 15431
* 398 1
* 118 70
= 16483 16484
spec 14969 5 14970
spec 16485 17 16486
subst 16482 16477 16470 16487 16480
subst 16474 16477 16475 16481 16488
subst 16474 16475 16069 16476 16489
refl 16471
law 16491
subst 16473 16470 16069 16490 16492
* 4047 14733
spec 16186 14733 16187
* 70 14733
* 154 14711
= 16497 14712
refl 16496
law 16499
subst 16498 70 4047 16194 16500
= 1 16497
spec 16169 14733 16199
subst 16502 16496 16456 16503 16500
subst 16469 16496 16494 16501 16504
subst 16469 16494 16471 16495 16505
subst 16469 16471 16070 16493 16506
refl 16457
law 16508
subst 16468 16456 16070 16507 16509
subst 16460 16461 16085 16466 16510
+ 16442 1
* 118 16512
+ 16458 288
= 16513 16514
spec 14936 16438 14937
spec 16515 5 16516
subst 16455 16457 16085 16511 16517
refl 16452
law 16519
subst 16454 16447 16085 16518 16520
+ 1 16449
= 16450 16522
refl 16448
law 16524
subst 16523 70 4047 16194 16525
subst 16451 16452 16091 16521 16526
spec 14936 1 14937
spec 14086 16439 16528
subst 16446 16448 16091 16527 16529
subst 16446 16091 16072 16108 16530
= 16065 288
= 16064 1
+ 16439 1
+ 16443 5
= 16535 1
+ 16438 13
+ 16442 8
+ 5 16512
= 16538 16539
* 17 14736
+ 16541 8
+ 16541 1
+ 5 16543
= 16542 16544
all 16545
spec 34 16438 1915
spec 16546 1 16547
spec 16540 5 16548
+ 16438 8
+ 16442 18
= 16551 16512
refl 16550
law 16553
subst 16552 8 13 14287 16554
+ 16443 1
+ 16442 25
= 16556 16557
+ 16541 5
+ 16559 1
= 16560 16542
all 16561
spec 23 16438 1915
spec 16562 5 16563
spec 16558 1 16564
subst 16536 16550 16537 16555 16565
subst 16536 16537 16440 16549 16566
= 16064 13
= 16063 1
* 5 16079
* 17 16082
= 16571 1
+ 5 16438
spec 13406 16438 13407
* 5 4047
+ 14070 16575
* 17 14709
+ 14073 16577
= 16578 1
+ 5 16575
+ 17 16577
= 16581 25
= 16577 1
* 64 17
spec 15039 17 15040
* 59 17
* 69 118
= 16587 5795
refl 16586
law 16589
subst 16588 59 64 16162 16590
= 1 16587
spec 84 17 16172
subst 16592 16586 16575 16593 16590
subst 16583 16586 16584 16591 16594
subst 16583 16584 16438 16585 16595
refl 16580
law 16597
subst 16582 16575 16438 16596 16598
+ 1 16577
= 16578 16600
refl 16576
law 16602
subst 16601 14070 5 14096 16603
subst 16579 16580 16573 16599 16604
spec 14103 4047 14104
subst 16572 16576 16573 16605 16606
subst 16572 16573 16439 16574 16607
= 16063 70
refl 453
law 16610
subst 16609 452 16079 16313 16611
subst 16569 16570 16439 16608 16612
refl 454
law 16614
subst 16568 453 16439 16613 16615
subst 16533 16534 16440 16567 16616
refl 455
law 16618
subst 16532 454 16440 16617 16619
subst 16437 16441 16072 16531 16620
refl 456
law 16622
subst 16436 455 16072 16621 16623
subst 16067 16418 16355 16435 16624
subst 16067 16355 16073 16417 16625
subst 16067 16073 458 16354 16626
gen 16627
gen 16628
gen 16629
mp 462 16061 16630
intro 16631
* 6887 5
* 6216 1
s 16634
= 16633 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
= 58 414
imp 16643 89
all 16644
spec 12133 199 1915
spec 270 1 1915
mp 270 16646 16647
= 119 133
imp 16649 89
all 16650
imp 16651 89
imp 685 192
imp 11980 16653
spec 15714 17 15715
spec 16654 118 16655
+ 199 5
= 16657 17
spec 471 5 1915
+ 6 17
= 16660 1
+ 51 13
+ 174 5
= 1 16663
= 16663 1
+ 51 17
+ 16666 5
= 16667 1
+ 51 18
= 16669 266
refl 15568
law 16671
subst 16670 8 13 14287 16672
+ 16666 1
+ 51 25
= 16674 16675
spec 16117 5 16118
spec 16676 1 16677
subst 16668 15568 16662 16673 16678
= 16663 13
= 174 1
spec 13406 51 13407
+ 17 51
= 1 16683
= 16683 1
+ 17 0
s 16686
= 16687 199
add0 5
law 16689
refl 9620
law 16691
subst 16688 9619 5 16690 16692
addS 5 0
law 16694
subst 16685 9620 6 16693 16695
refl 9614
law 16697
subst 16684 9614 6 16696 16698
subst 16681 9614 14238 16682 16699
refl 7
law 16701
subst 16680 6 14238 16700 16702
subst 16665 16115 16662 16679 16703
subst 16664 7 16662 16704 16702
+ 266 5
spec 16117 1 16118
spec 16116 5 16707
= 16660 42
refl 16657
law 16710
subst 16709 199 266 9641 16711
subst 16661 16706 16662 16708 16712
subst 16661 16662 7 16705 16713
subst 16661 7 17 1915 16714
mp 16658 16659 16715
intro 16716
mp 473 16656 16717
mp 16652 16718 1915
mp 13428 16648 16719
* 6936 5
s 15984
= 16721 16722
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
* 6887 1
* 6886 6886
* 6886 16731
s 16732
= 16730 16733
imp 16734 89
all 16735
= 266 6886
imp 16737 89
all 16738
imp 16739 89
spec 396 430 1915
= 266 618
imp 16742 89
all 16743
imp 16744 89
imp 279 16745
imp 5562 16746
spec 286 174 1915
spec 16747 414 16748
mp 5558 16749 13619
mp 12172 16750 1915
mp 16740 16741 16751
* 6973 5
s 15969
= 16753 16754
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
* 611 6935
* 5897 16762
+ 16763 5
* 6936 16764
= 16765 16722
imp 16766 89
all 16767
imp 16768 89
* 333 6886
* 1319 16770
+ 16771 1
spec 16759 16772 1915
* 6887 16772
* 6216 16771
s 16775
= 16774 16776
spec 16767 16771 1915
= 16765 1
* 6887 16771
+ 16780 16730
* 6936 16763
+ 16782 16721
= 16783 1
+ 16780 16733
* 6935 6935
* 6935 16786
s 16787
+ 16782 16788
= 16789 1
* 563 16771
s 16791
+ 16780 16792
* 7578 16763
s 16794
+ 16782 16795
= 16796 1
+ 6887 563
* 16798 16771
s 16799
+ 6936 7578
* 16801 16763
s 16802
* 1 16763
s 16804
= 16803 16805
= 1 6253
= 6253 1
+ 333 174
* 16809 562
s 16810
+ 611 333
* 16812 569
s 16813
= 16814 1
+ 6886 563
s 16816
= 1 16801
+ 6936 1
+ 6935 1
s 16820
= 16819 16821
spec 11 6886 1915
spec 16822 563 16823
refl 16798
law 16825
subst 16818 16798 16817 16824 16826
= 16814 199
* 16812 1
+ 621 338
= 16829 16830
+ 613 5
* 16832 1
+ 12866 59
= 16833 16834
all 16835
spec 80 333 1915
spec 16836 174 16837
spec 16831 562 16838
refl 16811
law 16840
subst 16828 16810 16816 16839 16841
subst 16815 16817 16798 16827 16842
* 1 569
s 16844
= 6253 16845
+ 333 17
s 16847
= 1 16812
addS 333 17
law 16850
refl 16809
law 16852
subst 16849 16809 16848 16851 16853
= 613 199
+ 611 118
= 1 16856
refl 16847
law 16858
subst 16857 16847 133 1915 16859
refl 611
law 16861
subst 16855 133 16847 16860 16862
subst 14250 16848 16809 16854 16863
refl 6216
law 16865
subst 16846 611 16809 16864 16866
subst 16808 16811 16798 16843 16867
subst 16807 6216 16798 16868 16866
refl 16800
law 16870
subst 16806 16798 6216 16869 16871
+ 16780 16791
s 16873
+ 16782 16794
s 16875
= 16876 199
= 1 16802
* 16801 1
* 6936 1
* 7578 1
+ 16880 16881
= 16879 16882
+ 6973 5
* 16884 1
* 6973 1
+ 16886 59
= 16885 16887
all 16888
spec 80 6887 1915
spec 16889 563 16890
spec 16883 16771 16891
refl 16799
law 16893
subst 16878 16799 16873 16892 16894
refl 16874
law 16896
subst 16877 16873 16799 16895 16897
addS 16780 16791
law 16899
subst 16797 16874 16800 16898 16900
subst 16797 16800 16776 16872 16901
+ 16782 199
= 16789 16903
= 1 16794
= 16794 1
* 174 1319
* 562 16770
* 16907 16908
* 569 16762
* 1 16910
= 16911 16787
* 333 5897
= 1 16913
= 16913 1
* 333 5652
* 333 17
* 611 16917
= 16918 621
refl 16916
law 16920
subst 16919 5652 562 1915 16921
+ 16442 14709
+ 14733 16923
+ 5 16924
= 1 16918
= 16918 1
+ 5 14733
* 14878 16928
* 14219 14716
= 16930 1
+ 16928 16923
+ 14716 1
+ 17 16134
= 16933 16934
spec 13976 14733 13977
spec 16935 16923 16936
* 51 16928
* 118 16928
+ 16938 16939
* 51 14716
* 133 14716
+ 16941 16942
= 16943 1
+ 16928 16939
+ 14716 16942
= 16946 16933
= 16942 1
+ 14709 16442
+ 1 14734
= 16102 16950
spec 15 14709 1915
spec 16951 16442 16952
* 118 14733
+ 154 16954
* 133 14711
+ 152 16956
= 16957 1
+ 14709 16954
+ 14734 16956
= 16960 16102
= 16956 1
* 5 398
* 17 1740
= 16964 70
refl 16963
law 16966
subst 16965 398 14711 15131 16967
* 14709 17
* 14734 1
* 17 14583
= 16970 16971
spec 16170 118 16171
spec 16972 17 16973
* 154 17
* 152 118
= 16976 5795
refl 16975
law 16978
subst 16977 154 14709 15466 16979
= 1 16976
* 152 1
* 133 70
= 16982 16983
spec 15441 5 15442
spec 16984 17 16985
subst 16981 16975 16954 16986 16979
subst 16962 16975 16969 16980 16987
subst 16962 16969 16963 16974 16988
subst 16962 16963 16442 16968 16989
refl 16959
law 16991
subst 16961 16954 16442 16990 16992
+ 1 16956
= 16957 16994
refl 16955
law 16996
subst 16995 154 14709 15466 16997
subst 16958 16959 16949 16993 16998
* 133 25
+ 152 14583
= 17000 17001
* 414 8
+ 14585 14235
= 17003 17004
all 17005
spec 74 118 1915
spec 17006 5 17007
spec 17002 14733 17008
subst 16948 16955 16949 16999 17009
subst 16948 16949 16923 16953 17010
refl 16945
law 17012
subst 16947 16939 16923 17011 17013
+ 1 16942
= 16943 17015
= 16941 1
* 51 14733
+ 1178 17018
+ 2729 15512
= 17020 1
+ 5 17018
+ 17 15512
= 17023 25
spec 56 14733 1915
refl 17022
law 17026
subst 17024 17018 14733 17025 17027
+ 1 15512
= 17020 17029
refl 17019
law 17031
subst 17030 1178 5 15526 17032
subst 17021 17022 16928 17028 17033
spec 15533 14733 15539
subst 17017 17019 16928 17034 17035
refl 16940
law 17037
subst 17016 16938 16928 17036 17038
subst 16944 16945 16932 17014 17039
spec 15634 16928 15635
subst 16931 16940 16932 17040 17041
subst 16931 16932 16925 16937 17042
* 14878 5652
* 14219 16917
= 17045 15632
= 16917 1
* 16666 5
* 14878 17
= 17049 1
+ 1178 69
+ 2729 398
= 17052 1
+ 5 69
+ 17 398
= 17055 25
refl 17054
law 17057
subst 17056 69 14733 16343 17058
= 17052 16467
refl 17051
law 17061
subst 17060 1178 5 15526 17062
subst 17053 17054 16928 17059 17063
= 15613 15616
spec 14242 17 14243
spec 17065 5 17066
subst 17050 17051 16928 17064 17067
= 16917 4047
= 333 1
spec 11791 51 11792
= 1 15085
= 15085 1
= 15090 199
add0 17
law 17075
refl 16687
law 17077
subst 17074 16686 17 17076 17078
addS 17 0
law 17080
subst 17073 16687 174 17079 17081
refl 16683
law 17083
subst 17072 16683 174 17082 17084
subst 17070 16683 16666 17071 17085
refl 5652
law 17087
subst 17069 174 16666 17086 17088
subst 17047 17048 16928 17068 17089
refl 17044
law 17091
subst 17046 5652 16928 17090 17092
* 1 16917
= 16918 17094
subst 17095 333 14878 15103 16921
subst 16927 17044 16929 17093 17096
subst 16927 16929 16925 17043 17097
subst 16926 16916 16925 17098 16921
+ 5 14709
* 16666 17100
+ 17 14734
* 14878 17102
= 17103 1
+ 14733 16442
+ 17100 17105
+ 14711 16541
+ 17102 17107
= 17108 1
+ 14709 17105
+ 5 17110
+ 14734 17107
+ 17 17112
= 17113 25
= 17112 1
+ 14733 16949
+ 14734 16541
+ 14711 17117
= 17118 16134
refl 17116
law 17120
subst 17119 16949 16923 16953 17121
+ 14734 16134
+ 14711 16102
= 17123 17124
+ 14849 8
+ 14849 1
+ 5 17127
= 17126 17128
all 17129
spec 34 14709 1915
spec 17130 14733 17131
spec 17125 16442 17132
subst 17115 17116 16924 17122 17133
refl 17111
law 17135
subst 17114 17110 16924 17134 17136
+ 17102 1
+ 17 16102
= 17138 17139
spec 13976 14709 13977
spec 17140 17105 17141
subst 17109 17111 16925 17137 17142
* 51 17100
* 17 17100
+ 17144 17145
* 51 17102
* 118 17102
+ 17147 17148
= 17149 1
+ 17100 17145
+ 17102 17148
= 17152 17138
= 17148 1
+ 69 16577
* 118 14734
+ 398 17156
= 17157 1
+ 14733 16577
+ 14711 17156
= 17160 16134
= 17156 1
* 14733 118
spec 16208 118 16209
* 398 133
= 17165 14575
refl 16587
law 17167
subst 17166 69 14733 16343 17168
= 1 17165
spec 16485 118 16486
subst 17170 16587 16577 17171 17168
subst 17162 16587 17163 17169 17172
subst 17162 17163 16442 17164 17173
refl 17159
law 17175
subst 17161 16577 16442 17174 17176
+ 1 17156
= 17157 17178
refl 17155
law 17180
subst 17179 69 14733 16343 17181
subst 17158 17159 17105 17177 17182
* 118 25
+ 398 288
= 17184 17185
spec 14936 5 14937
spec 17186 14709 17187
subst 17154 17155 17105 17183 17188
refl 17151
law 17190
subst 17153 17145 17105 17189 17191
+ 1 17148
= 17149 17193
= 17147 1
+ 1178 16245
* 51 14734
+ 2729 17197
= 17198 1
+ 5 16245
+ 17 17197
= 17201 25
spec 56 14709 1915
refl 17200
law 17204
subst 17202 16245 14709 17203 17205
+ 1 17197
= 17198 17207
refl 17196
law 17209
subst 17208 1178 5 15526 17210
subst 17199 17200 17100 17206 17211
spec 15533 14709 15539
subst 17195 17196 17100 17212 17213
refl 17146
law 17215
subst 17194 17144 17100 17214 17216
subst 17150 17151 17106 17192 17217
spec 17065 17100 17066
subst 17104 17146 17106 17218 17219
subst 17104 17106 16925 17143 17220
* 16666 1319
* 14878 5897
= 17223 15613
= 5897 1
* 14878 5
* 14219 17
= 17227 1
+ 1178 154
+ 2729 152
= 17230 1
+ 5 154
+ 17 152
= 17233 25
refl 17232
law 17235
subst 17234 154 14709 15466 17236
+ 1 152
= 17230 17238
refl 17229
law 17240
subst 17239 1178 5 15526 17241
subst 17231 17232 17100 17237 17242
spec 15634 5 15635
subst 17228 17229 17100 17243 17244
= 5897 4047
refl 1319
law 17247
subst 17246 333 14878 15103 17248
subst 17225 17226 17100 17245 17249
refl 17222
law 17251
subst 17224 1319 17100 17250 17252
* 1 5897
= 16913 17254
refl 16907
law 17256
subst 17255 174 16666 17086 17257
subst 16915 17222 17101 17253 17258
subst 16915 17101 16925 17221 17259
subst 16915 16925 16916 17099 17260
subst 16915 16916 6886 16922 17261
subst 16914 16907 6886 17262 17257
* 6935 1
= 17264 16787
= 1 16910
= 16910 1
* 562 333
* 17268 6886
* 569 611
* 17270 6935
* 1 6935
= 17271 17272
* 569 1
= 17274 16844
spec 66 562 1915
spec 17275 333 17276
refl 17269
law 17278
subst 17273 17268 6886 17277 17279
= 1 17271
* 17270 1
* 569 621
= 17282 17283
* 740 5
* 17285 1
* 740 59
= 17286 17287
all 17288
spec 86 562 1915
spec 17289 333 17290
spec 17284 6886 17291
subst 17281 17269 16908 17292 17279
subst 17267 17269 16731 17280 17293
refl 16908
law 17295
subst 17266 16908 16731 17294 17296
refl 16732
law 17298
subst 17265 16731 16908 17297 17299
subst 16912 6886 16907 17263 17300
* 5897 1
* 7578 17302
* 16913 17274
= 17303 17304
* 13694 59
* 740 1
* 618 17307
= 17306 17308
all 17309
* 12863 59
* 2072 70
= 17311 17312
all 17313
all 17314
spec 404 174 1915
spec 17315 562 17316
spec 17310 1319 17317
spec 17305 16770 17318
subst 16906 16909 16732 17301 17319
refl 16791
law 17321
subst 16905 16791 16732 17320 17322
refl 16785
law 17324
subst 16904 16732 16791 17323 17325
subst 16790 16793 16776 16902 17326
+ 16782 1
= 16783 17328
refl 16781
law 17330
subst 17329 16730 16733 1915 17331
subst 16784 16785 16776 17327 17332
+ 16763 1
* 6936 17334
+ 16782 16880
= 17335 17336
* 6973 8
+ 16753 16886
= 17338 17339
all 17340
spec 74 6887 1915
spec 17341 16771 17342
spec 17337 1 17343
subst 16779 16781 16776 17333 17344
mp 16777 16778 17345
intro 17346
mp 16769 16773 17347
intro 17348
mp 16761 1915 17349
intro 17350
gen 17351
mp 16736 16752 17352
intro 17353
dne 17354
mp 16729 1915 17355
intro 17356
gen 17357
mp 16645 16720 17358
intro 17359
dne 17360
mp 16642 1915 17361
intro 17362
gen 17363
mp 428 1915 17364
intro 17365
dne 17366
intro 17367
intro 17368
intro 17369
intro 17370
gen 17371
gen 17372
gen 17373
gen 17374
mp 451 16632 17375
intro 17376
* 1740 69
= 17378 1
* 118 83
* 118 69
* 133 17381
= 17382 1
* 118 15038
* 152 154
= 1 17385
spec 16984 70 16985
refl 400
law 17388
subst 17386 400 17384 17387 17389
= 17382 14583
= 17381 1
* 17 154
= 1 17393
= 17393 1
= 17393 70
refl 15038
law 17397
subst 17396 70 4047 16194 17398
subst 17395 16575 16438 16596 17399
subst 17394 15038 16438 17400 17398
* 17 64
= 16954 1
* 1 69
= 16963 59
refl 17404
law 17406
subst 17405 69 14733 16343 17407
* 4047 5
spec 16186 5 16187
* 70 5
= 16975 4047
refl 17411
law 17413
subst 17412 70 4047 16194 17414
= 1 16975
spec 16169 5 16199
subst 17416 17411 17402 17417 17414
subst 17403 17411 17409 17415 17418
subst 17403 17409 17404 17410 17419
subst 17403 17404 16438 17408 17420
= 17381 288
refl 83
law 17423
subst 17422 59 64 16162 17424
subst 17392 17402 16438 17421 17425
subst 17392 16438 15038 17401 17426
refl 17380
law 17428
subst 17391 83 15038 17427 17429
subst 17383 17384 400 17390 17430
spec 15440 59 15443
subst 17379 17380 400 17431 17432
gen 17433
gen 17434
gen 17435
gen 17436
mp 405 17377 17437
intro 17438
spec 387 1 1915
mp 279 17440 1915
* 17 16068
s 17442
= 5655 17443
imp 17444 89
all 17445
imp 17446 89
s 59
* 6 17448
= 17449 391
spec 17445 17448 1915
s 64
* 199 17452
* 1 1
* 1 17454
s 17455
= 17453 17456
subst 12424 5 199 1915 12426
* 6 5
s 17459
* 7634 17460
= 17461 1
+ 17454 17455
+ 17454 17463
+ 17454 17464
+ 1 17465
+ 1 17466
+ 1 17467
+ 51 17468
+ 51 17469
* 199 199
* 199 17471
s 17472
* 6 6
* 6 17474
s 17475
= 1 17476
= 17476 1
+ 17469 51
+ 389 390
+ 389 17480
+ 389 17481
+ 5 17482
+ 5 17483
+ 5 17484
+ 51 17485
+ 17486 51
= 17487 1
+ 17468 51
+ 51 17489
+ 17485 51
+ 51 17491
= 17492 266
= 17491 1
+ 51 17467
+ 1 17495
spec 15569 17467 15571
+ 17467 51
+ 1 17498
+ 17484 51
+ 5 17500
= 17501 8
= 17500 1
+ 51 17466
+ 1 17504
spec 15569 17466 15571
+ 17466 51
+ 1 17507
+ 17483 51
+ 5 17509
= 17510 8
= 17509 1
+ 51 17465
+ 1 17513
spec 15569 17465 15571
+ 17465 51
+ 1 17516
+ 17482 51
+ 5 17518
= 17519 8
= 17518 1
+ 51 17464
+ 17454 17522
+ 389 266
+ 389 1
+ 51 17525
= 17524 17526
+ 16068 8
+ 16068 1
+ 5 17529
= 17528 17530
all 17531
spec 34 17454 1915
spec 17532 51 17533
spec 17527 17464 17534
+ 17464 51
+ 17454 17536
+ 17481 51
+ 389 17538
= 17539 17525
= 17538 1
+ 51 17463
+ 17454 17542
spec 17527 17463 17534
+ 17463 51
+ 17454 17545
+ 17480 51
+ 389 17547
= 17548 17525
= 17547 1
+ 51 17455
+ 17454 17551
spec 17527 17455 17534
+ 17455 51
+ 17454 17554
+ 390 51
+ 389 17556
= 17557 17525
+ 390 1
+ 1 390
= 17559 17560
spec 15 17455 1915
spec 17561 51 17562
refl 17555
law 17564
subst 17558 17554 17551 17563 17565
+ 17480 1
+ 389 17559
= 17567 17568
+ 16068 5
+ 17570 1
= 17571 17528
all 17572
spec 23 17454 1915
spec 17573 17455 17574
spec 17569 51 17575
subst 17550 17555 17552 17566 17576
subst 17550 17552 17542 17553 17577
refl 17546
law 17579
subst 17549 17545 17542 17578 17580
+ 17481 1
+ 389 17567
= 17582 17583
spec 17573 17463 17574
spec 17584 51 17585
subst 17541 17546 17543 17581 17586
subst 17541 17543 17522 17544 17587
refl 17537
law 17589
subst 17540 17536 17522 17588 17590
+ 17482 1
+ 389 17582
= 17592 17593
spec 17573 17464 17574
spec 17594 51 17595
subst 17521 17537 17523 17591 17596
subst 17521 17523 17513 17535 17597
refl 17517
law 17599
subst 17520 17516 17513 17598 17600
+ 17483 1
+ 5 17592
= 17602 17603
spec 22 17465 14019
spec 17604 51 17605
subst 17512 17517 17514 17601 17606
subst 17512 17514 17504 17515 17607
refl 17508
law 17609
subst 17511 17507 17504 17608 17610
+ 17484 1
+ 5 17602
= 17612 17613
spec 22 17466 14019
spec 17614 51 17615
subst 17503 17508 17505 17611 17616
subst 17503 17505 17495 17506 17617
refl 17499
law 17619
subst 17502 17498 17495 17618 17620
+ 17485 1
+ 5 17612
= 17622 17623
spec 22 17467 14019
spec 17624 51 17625
subst 17494 17499 17496 17621 17626
subst 17494 17496 17469 17497 17627
refl 17490
law 17629
subst 17493 17489 17469 17628 17630
+ 17486 1
+ 51 17622
= 17632 17633
spec 16117 17468 16118
spec 17634 51 17635
subst 17488 17490 17470 17631 17636
s 17469
= 1 17487
+ 17469 0
s 17640
+ 17486 0
s 17642
= 17643 199
add0 17469
law 17645
refl 17641
law 17647
subst 17644 17640 17469 17646 17648
addS 17469 0
law 17650
subst 17488 17641 17638 17649 17651
refl 17479
law 17653
subst 17639 17479 17638 17652 17654
= 17476 199
= 17475 1
+ 1 17454
+ 1 17658
+ 51 17659
* 266 17660
+ 5 389
+ 5 17662
+ 51 17663
* 14238 17664
= 17665 1
+ 1 17464
+ 17660 17667
+ 5 17481
+ 17664 17669
= 17670 1
+ 17659 17667
+ 51 17672
+ 17663 17669
+ 51 17674
= 17675 266
= 17674 1
+ 17658 17667
+ 1 17678
+ 17662 17669
+ 5 17680
= 17681 8
= 17680 1
+ 17454 17667
+ 1 17684
+ 389 17669
+ 5 17686
= 17687 8
+ 389 8
+ 5 17525
= 17689 17690
spec 17532 1 17533
spec 17691 17464 17692
refl 17685
law 17694
subst 17688 17684 17466 17693 17695
+ 17662 1
= 17697 17690
spec 22 17454 14019
spec 17698 17667 17699
subst 17683 17685 17467 17696 17700
refl 17679
law 17702
subst 17682 17678 17467 17701 17703
+ 17663 1
+ 5 17697
= 17705 17706
spec 22 17658 14019
spec 17707 17667 17708
subst 17677 17679 17468 17704 17709
refl 17673
law 17711
subst 17676 17672 17468 17710 17712
+ 17664 1
+ 51 17705
= 17714 17715
spec 16117 17659 16118
spec 17716 17667 17717
subst 17671 17673 17469 17713 17718
* 51 17660
* 1 17660
+ 17720 17721
* 51 17664
* 5 17664
+ 17723 17724
= 17725 1
+ 17660 17721
+ 17664 17724
= 17728 17714
= 17724 1
* 1 17659
+ 52 17731
* 5 17663
+ 14070 17733
= 17734 1
+ 1 17731
+ 5 17733
= 17737 8
= 17733 1
* 1 17658
+ 17454 17740
* 5 17662
+ 389 17742
= 17743 17525
* 5 8
+ 389 59
= 17745 17746
spec 73 1 14124
spec 17747 17454 17748
refl 17741
law 17750
subst 17744 17740 17463 17749 17751
spec 17747 17658 17748
subst 17739 17741 17464 17752 17753
refl 17736
law 17755
subst 17738 17731 17464 17754 17756
+ 1 17733
= 17734 17758
refl 17732
law 17760
subst 17759 52 1 14132 17761
subst 17735 17736 17667 17757 17762
spec 14139 17659 14140
subst 17730 17732 17667 17763 17764
refl 17727
law 17766
subst 17729 17721 17667 17765 17767
+ 1 17724
= 17725 17769
= 17723 1
* 51 17659
+ 16242 17772
* 51 17663
+ 16242 17774
= 17775 1
+ 51 17772
+ 51 17774
= 17778 266
= 17774 1
* 51 17658
+ 55 17781
* 51 17662
+ 1178 17783
= 17784 1
+ 1 17781
+ 5 17783
= 17787 8
= 17783 1
* 51 17454
+ 55 17790
* 51 389
+ 1178 17792
= 17793 1
+ 1 17790
+ 5 17792
= 17796 8
spec 56 17454 1915
refl 17795
law 17799
subst 17797 17790 17454 17798 17800
+ 1 17792
= 17793 17802
refl 17791
law 17804
subst 17803 55 1 9634 17805
subst 17794 17795 17658 17801 17806
spec 15537 1 15538
spec 15536 17454 17808
subst 17789 17791 17658 17807 17809
refl 17786
law 17811
subst 17788 17781 17658 17810 17812
+ 1 17783
= 17784 17814
refl 17782
law 17816
subst 17815 55 1 9634 17817
subst 17785 17786 17659 17813 17818
spec 15536 17658 17808
subst 17780 17782 17659 17819 17820
refl 17777
law 17822
subst 17779 17772 17659 17821 17823
+ 1 17774
= 17775 17825
refl 17773
law 17827
subst 17826 16242 51 16257 17828
subst 17776 17777 17660 17824 17829
spec 16264 17659 16265
subst 17771 17773 17660 17830 17831
refl 17722
law 17833
subst 17770 17720 17660 17832 17834
subst 17726 17727 17668 17768 17835
spec 14242 1 14243
spec 14241 17660 17837
subst 17666 17722 17668 17836 17838
subst 17666 17668 17469 17719 17839
* 266 17471
* 14238 17474
= 17842 14239
= 17474 1
* 266 266
* 14238 14238
= 17846 1
+ 266 17658
spec 16116 17658 16707
* 1 266
+ 16262 17850
* 51 14238
* 5 14238
+ 17852 17853
= 17854 1
+ 266 17850
+ 14238 17853
= 17857 16115
= 17853 1
+ 52 17454
+ 14070 389
+ 1 389
= 17861 17862
refl 17860
law 17864
subst 17863 52 1 14132 17865
spec 14139 1 14140
subst 17859 17860 17658 17866 17867
refl 17856
law 17869
subst 17858 17850 17658 17868 17870
+ 1 17853
= 17854 17872
= 17852 1
+ 16242 1178
= 17875 1
+ 51 55
+ 51 1178
= 17878 266
refl 17877
law 17880
subst 17879 55 1 9634 17881
+ 1 1178
= 17875 17883
refl 16263
law 17885
subst 17884 16242 51 16257 17886
subst 17876 17877 266 17882 17887
spec 16264 1 16265
subst 17874 16263 266 17888 17889
refl 17851
law 17891
subst 17873 16262 266 17890 17892
subst 17855 17856 17848 17871 17893
spec 14241 266 17837
subst 17847 17851 17848 17894 17895
subst 17847 17848 17660 17849 17896
* 266 199
* 14238 6
= 17899 14239
refl 17898
law 17901
subst 17900 199 266 9641 17902
* 1 6
= 17474 17904
refl 17471
law 17906
subst 17905 199 266 9641 17907
subst 17844 17898 17845 17903 17908
subst 17844 17845 17660 17897 17909
refl 17841
law 17911
subst 17843 17471 17660 17910 17912
* 1 17474
= 17475 17914
refl 17472
law 17916
subst 17915 199 266 9641 17917
subst 17657 17841 17661 17913 17918
subst 17657 17661 17469 17840 17919
refl 17473
law 17921
subst 17656 17472 17469 17920 17922
subst 17478 17638 17479 17655 17923
subst 17478 17479 17470 17637 17924
subst 17477 17473 17470 17925 17922
+ 51 266
+ 51 17658
* 17927 17928
+ 51 14238
+ 51 17662
* 17930 17931
= 17932 1
+ 1 17667
+ 51 17934
+ 17928 17935
+ 5 17669
+ 51 17937
+ 17931 17938
= 17939 1
+ 17658 17935
+ 51 17941
+ 17662 17938
+ 51 17943
= 17944 266
= 17943 1
+ 17454 17935
+ 1 17947
+ 389 17938
+ 5 17949
= 17950 8
= 17949 1
+ 17454 17934
+ 51 17953
+ 389 17937
+ 51 17955
= 17956 266
= 17955 1
spec 17691 17667 17692
subst 17958 17685 17467 17696 17959
refl 17954
law 17961
subst 17957 17953 17467 17960 17962
spec 17527 17934 17534
subst 17952 17954 17495 17963 17964
refl 17948
law 17966
subst 17951 17947 17495 17965 17967
spec 17698 17935 17699
subst 17946 17948 17496 17968 17969
subst 17946 17496 17469 17497 17970
refl 17942
law 17972
subst 17945 17941 17469 17971 17973
+ 17931 1
+ 51 17697
= 17975 17976
spec 16117 17658 16118
spec 17977 17935 17978
subst 17940 17942 17470 17974 17979
* 51 17928
* 266 17928
+ 17981 17982
* 51 17931
* 14238 17931
+ 17984 17985
= 17986 1
+ 17928 17982
+ 17931 17985
= 17989 17975
= 17985 1
+ 1 17463
+ 17928 17992
+ 5 17480
+ 17931 17994
= 17995 1
+ 17658 17992
+ 51 17997
+ 17662 17994
+ 51 17999
= 18000 266
= 17999 1
+ 17454 17992
+ 1 18003
+ 389 17994
+ 5 18005
= 18006 8
spec 17691 17463 17692
refl 18004
law 18009
subst 18007 18003 17667 18008 18010
spec 17698 17992 17699
subst 18002 18004 17934 18011 18012
refl 17998
law 18014
subst 18001 17997 17934 18013 18015
spec 17977 17992 17978
subst 17996 17998 17935 18016 18017
* 1 17928
+ 17981 18019
* 5 17931
+ 17984 18021
= 18022 1
+ 17928 18019
+ 17931 18021
= 18025 17975
= 18021 1
+ 52 17740
+ 14070 17742
= 18029 1
+ 1 17740
+ 5 17742
= 18032 8
refl 18031
law 18034
subst 18033 17740 17463 17749 18035
+ 1 17742
= 18029 18037
refl 18028
law 18039
subst 18038 52 1 14132 18040
subst 18030 18031 17992 18036 18041
spec 14139 17658 14140
subst 18027 18028 17992 18042 18043
refl 18024
law 18045
subst 18026 18019 17992 18044 18046
+ 1 18021
= 18022 18048
= 17984 1
+ 16242 17781
+ 16242 17783
= 18052 1
+ 51 17781
+ 51 17783
= 18055 266
refl 18054
law 18057
subst 18056 17781 17658 17810 18058
= 18052 17814
refl 18051
law 18061
subst 18060 16242 51 16257 18062
subst 18053 18054 17928 18059 18063
spec 16264 17658 16265
subst 18050 18051 17928 18064 18065
refl 18020
law 18067
subst 18049 17981 17928 18066 18068
subst 18023 18024 17993 18047 18069
spec 14241 17928 17837
subst 17991 18020 17993 18070 18071
subst 17991 17993 17935 18018 18072
refl 17988
law 18074
subst 17990 17982 17935 18073 18075
+ 1 17985
= 17986 18077
refl 17983
law 18079
subst 18078 17981 17928 18066 18080
subst 17987 17988 17936 18076 18081
* 17930 1
+ 55 14239
= 18083 18084
spec 14242 266 14243
spec 18085 17928 18086
subst 17933 17983 17936 18082 18087
subst 17933 17936 17470 17980 18088
* 199 1
s 18090
* 17927 18091
* 17930 17460
= 18093 18083
= 17460 1
+ 17658 51
+ 17662 51
= 18097 1
+ 51 17454
+ 1 18099
spec 15569 17454 15571
+ 17454 51
+ 1 18102
+ 389 51
+ 5 18104
= 18105 8
= 17525 17862
spec 15 17454 1915
spec 18107 51 18108
refl 18103
law 18110
subst 18106 18102 18099 18109 18111
spec 17698 51 17699
subst 18098 18103 18100 18112 18113
subst 18098 18100 17928 18101 18114
s 17658
= 1 18097
+ 17658 0
s 18118
+ 17662 0
s 18120
= 18121 199
add0 17658
law 18123
refl 18119
law 18125
subst 18122 18118 17658 18124 18126
addS 17658 0
law 18128
subst 18098 18119 18116 18127 18129
refl 18096
law 18131
subst 18117 18096 18116 18130 18132
= 17460 199
= 17459 1
* 266 1
* 14238 5
= 18137 1
+ 55 17454
+ 1178 389
= 18140 17862
refl 18139
law 18142
subst 18141 55 1 9634 18143
spec 14241 1 17837
subst 18138 18139 17658 18144 18145
= 17459 64
refl 18090
law 18148
subst 18147 199 266 9641 18149
subst 18135 18136 17658 18146 18150
refl 18091
law 18152
subst 18134 18090 17658 18151 18153
subst 18095 18116 18096 18133 18154
subst 18095 18096 17928 18115 18155
refl 18092
law 18157
subst 18094 18091 17928 18156 18158
* 1 17460
= 17461 18160
s 199
= 7634 1
+ 266 51
+ 14238 51
= 18165 1
+ 51 9611
+ 51 9614
= 18168 266
refl 18167
law 18170
subst 18169 9611 266 9613 18171
spec 16116 51 16707
subst 18166 18167 17927 18172 18173
s 266
= 1 18165
+ 266 0
s 18177
+ 14238 0
s 18179
= 18180 199
add0 266
law 18182
refl 18178
law 18184
subst 18181 18177 266 18183 18185
addS 266 0
law 18187
subst 18166 18178 18175 18186 18188
refl 18164
law 18190
subst 18176 18164 18175 18189 18191
= 7634 199
refl 18162
law 18194
subst 18193 199 266 9641 18195
subst 18163 18175 18164 18192 18196
subst 18163 18164 17927 18174 18197
* 18162 18091
refl 18199
law 18200
subst 18161 18162 17927 18198 18201
subst 17462 18092 17929 18159 18202
subst 17462 17929 17470 18089 18203
subst 17462 17470 17473 17926 18204
subst 17457 199 5 17458 18205
mp 17450 17451 18206
intro 18207
mp 17447 1915 18208
intro 18209
gen 18210
mp 202 17441 18211
intro 18212
dne 18213
intro 18214
gen 18215
mp 397 17439 18216
intro 18217
imp 279 6864
spec 195 0 1915
spec 18219 1 18220
mp 279 18221 1915
subst 12870 1 0 1915 12980
mp 6863 18222 18223
intro 18224
mp 198 2882 18225
intro 18226
gen 18227
mp 388 18218 18228
intro 18229
imp 366 89
all 18231
= 12684 17
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
imp 666 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
* 199 5
spec 350 18243 1915
spec 18242 17 18244
imp 674 89
all 18246
imp 18247 89
spec 18246 1 1915
imp 12691 674
* 431 1
+ 18251 5
= 18252 562
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 6637 18257
imp 18258 89
imp 18259 6646
all 18260
= 359 569
imp 18262 89
all 18263
imp 18264 89
imp 18265 89
imp 357 18266
imp 18267 89
= 569 368
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 357 18273
imp 18274 89
imp 18268 18275
all 18276
all 18277
spec 379 118 1915
spec 18278 17 18279
spec 18261 5 18280
spec 18250 1 18281
mp 366 18282 1915
mp 375 18249 18283
intro 18284
mp 18248 1915 18285
intro 18286
gen 18287
mp 18232 18245 18288
intro 18289
dne 18290
gen 18291
gen 18292
gen 18293
mp 386 18230 18294
intro 18295
mp 365 1915 12814
intro 18297
dne 18298
mp 357 1915 18299
mp 363 1915 1915
intro 18301
intro 18302
mp 365 1915 18303
intro 18304
dne 18305
spec 514 1 1915
= 1 12827
subst 18308 359 133 1915 12835
subst 5631 359 368 12836 18309
mp 369 18307 18310
intro 18311
mp 516 1915 18312
intro 18313
gen 18314
mp 362 18306 18315
intro 18316
dne 18317
mp 372 18300 18318
intro 18319
intro 18320
gen 18321
gen 18322
gen 18323
gen 18324
mp 380 18296 18325
intro 18326
= 339 174
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 337 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 349 18337
all 18338
= 7 174
imp 18340 89
all 18341
imp 18342 89
+ 5655 5
= 18344 0
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 18343 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
ind 349
+ 58 0
= 18356 0
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 270 18361
imp 18362 89
spec 18352 0 1915
mp 270 1915 16647
* 199 0
+ 18366 0
= 18367 0
spec 18358 0 1915
* 6 0
+ 18370 0
= 18371 1
mul0 199
law 18373
add0 18366
law 18375
subst 18372 18366 0 18374 18376
mp 18368 18369 18377
intro 18378
mp 18360 18365 18379
intro 18380
mp 18363 18364 18381
intro 18382
mp 18354 18355 18383
+ 621 5
= 18385 333
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 15737 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
mp 343 1915 1915
intro 18396
intro 18397
mp 345 1915 18398
intro 18399
dne 18400
+ 12866 5
= 18402 611
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 15832 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
= 6 333
imp 18413 89
+ 8024 1
= 18415 611
imp 18416 89
all 18417
imp 18418 89
+ 621 174
= 18420 333
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18419 18425
imp 18426 89
spec 18410 6 1915
imp 16681 89
+ 1197 1
= 18430 5
imp 18431 89
all 18432
imp 18433 89
imp 18429 18434
imp 5794 18435
spec 216 6 1915
spec 18436 333 18437
mp 12001 18438 1915
mp 18414 18439 1915
mp 18419 1915 18440
+ 338 6
= 18442 174
spec 18422 1 1915
+ 618 174
= 18445 1
s 339
s 12857
= 18448 199
refl 18447
law 18450
subst 18449 339 17 1915 18451
addS 338 5
law 18453
subst 18446 18447 174 18452 18454
mp 18443 18444 18455
intro 18456
mp 18424 18441 18457
intro 18458
mp 18427 18428 18459
intro 18460
mp 18412 1915 18461
intro 18462
+ 621 0
= 18464 333
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 5562 18469
imp 18470 89
spec 18410 0 1915
spec 270 118 1915
mp 5562 1915 18473
* 333 199
+ 18475 0
= 18476 174
spec 18466 199 1915
+ 13282 0
= 18479 1
+ 338 333
= 13126 1
+ 64 1
+ 64 174
= 18483 18484
= 1 611
= 1 174
refl 6
law 18488
subst 18487 6 333 1915 18489
refl 333
law 18491
subst 18486 333 6 18490 18492
+ 58 6
refl 18494
law 18495
subst 18485 6 333 18493 18496
subst 18482 18442 174 18455 18497
mulS 333 1
law 18499
add0 18475
law 18501
subst 18480 18475 18481 18500 18502
subst 18480 18481 174 18498 18503
mp 18477 18478 18504
intro 18505
mp 18468 18474 18506
intro 18507
mp 18471 18472 18508
intro 18509
mp 18412 1915 18510
intro 18511
mp 18414 18463 18512
intro 18513
dne 18514
mp 18412 1915 18515
intro 18516
gen 18517
mp 342 18401 18518
intro 18519
dne 18520
intro 18521
mp 345 1915 13015
intro 18523
dne 18524
mp 337 18522 18525
mp 18395 1915 18526
intro 18527
gen 18528
mp 348 1915 18529
intro 18530
dne 18531
intro 18532
gen 18533
mp 18339 18384 18534
gen 18535
mp 351 18327 18536
intro 18537
= 8 333
imp 18539 89
all 18540
imp 18541 89
imp 18542 318
imp 279 18543
all 18544
imp 18545 322
imp 18546 89
imp 18547 89
imp 279 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 330 18553
all 18554
= 8 0
imp 18556 89
all 18557
imp 18558 89
imp 18559 318
imp 279 18560
all 18561
imp 18562 206
imp 18563 89
imp 18564 89
imp 279 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
ind 330
= 59 174
imp 18572 89
all 18573
imp 18574 89
imp 18559 18575
imp 279 18576
all 18577
imp 108 89
imp 18578 18579
imp 18580 89
imp 18581 89
imp 270 18582
imp 18583 89
spec 18568 199 1915
spec 5571 1 5572
spec 5570 0 18586
mp 279 18587 1915
mp 18559 18588 1915
mp 8274 8275 18589
intro 18590
dne 18591
intro 18592
intro 18593
gen 18594
mp 18578 1915 18595
mp 108 18596 12666
intro 18597
mp 18581 18365 18598
intro 18599
mp 18584 18585 18600
intro 18601
mp 18570 18571 18602
= 8 611
imp 18604 89
all 18605
imp 18606 89
imp 18607 318
imp 279 18608
all 18609
imp 685 89
imp 18610 18611
imp 18612 89
imp 18613 89
imp 279 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
* 5 174
= 266 18620
imp 18621 89
all 18622
imp 18623 89
* 17 333
= 59 18625
imp 18626 89
all 18627
imp 18628 89
imp 18542 18629
imp 279 18630
all 18631
= 119 18620
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 18632 18637
imp 18638 89
imp 18639 89
imp 18624 18640
imp 18641 89
spec 18617 17904 1915
= 266 174
imp 18644 89
all 18645
imp 18646 89
spec 286 1 1915
spec 285 6 18648
mp 279 18649 1915
spec 270 5 1915
mp 18647 18650 18651
mp 18624 1915 18652
imp 18487 89
= 70 118
imp 18655 89
all 18656
imp 18657 89
= 70 154
imp 18659 89
all 18660
imp 18661 89
imp 18658 18662
spec 299 1 1915
spec 298 5 18664
spec 18663 174 18665
imp 413 466
imp 279 18667
spec 18668 1 1915
mp 279 18669 1915
spec 301 17 15950
spec 215 174 13380
mp 18542 18672 1915
mp 18654 18673 1915
mp 337 18671 18674
mp 314 18670 18675
mp 318 18666 18676
mp 18629 1915 18677
intro 18678
= 64 18620
spec 18627 5 1915
= 4047 18625
subst 12870 1 174 1915 12980
* 1 333
= 338 18684
spec 66 174 1915
spec 18685 5 18686
subst 18682 174 1 18683 18687
mp 18680 18681 18688
intro 18689
mp 18629 1915 18690
intro 18691
mp 18654 18679 18692
intro 18693
dne 18694
intro 18695
intro 18696
gen 18697
mp 18632 1915 18698
= 8 18620
imp 18700 89
all 18701
imp 18702 89
spec 11783 1 11784
spec 13541 17904 18704
mp 127 18705 1915
spec 309 1 1915
spec 308 6 18707
mp 18647 18708 18651
mp 18703 18706 18709
mp 18636 18699 18710
intro 18711
mp 18639 18653 18712
intro 18713
mp 18642 18643 18714
intro 18715
intro 18716
mp 127 1915 1915
intro 18718
intro 18719
mp 323 1915 18720
intro 18721
dne 18722
mp 127 18717 18723
intro 18724
mp 321 1915 1915
intro 18726
intro 18727
mp 323 1915 18728
intro 18729
dne 18730
mp 321 18725 18731
intro 18732
mp 324 1915 1915
intro 18734
intro 18735
mp 326 1915 18736
intro 18737
dne 18738
mp 324 18733 18739
intro 18740
mp 326 1915 11958
intro 18742
dne 18743
mp 279 18741 18744
intro 18745
mp 327 18746 1915
mp 18619 1915 18747
intro 18748
gen 18749
mp 329 1915 18750
intro 18751
dne 18752
intro 18753
gen 18754
mp 18555 18603 18755
gen 18756
mp 332 18538 18757
intro 18758
+ 14073 1
= 18760 69
imp 18761 89
all 18762
imp 18763 89
= 25 14073
imp 18765 89
all 18766
imp 18767 89
= 119 14923
imp 18769 89
all 18770
imp 18771 89
+ 14923 1
= 18773 5
imp 18774 89
all 18775
imp 18776 89
imp 18777 127
imp 18772 18778
spec 13542 14070 13543
spec 18779 59 18780
= 5 14070
spec 13387 14070 13388
= 1 14073
refl 14070
law 18785
subst 18784 14070 5 14096 18786
mp 18782 18783 18787
mp 18768 18781 18788
= 18773 154
imp 18790 89
all 18791
imp 18792 89
imp 279 18793
imp 15763 18794
= 153 1750
imp 18796 89
all 18797
imp 18798 89
imp 114 18799
imp 13592 18800
all 18801
* 414 17
+ 18803 1
= 18804 154
imp 18805 89
all 18806
imp 18807 89
imp 114 18808
imp 5621 18809
all 18810
all 18811
spec 163 5 1915
spec 18812 5 18813
spec 18802 51 18814
spec 18795 1 18815
mp 11993 18816 11995
mp 279 18817 1915
mp 18764 18789 18818
intro 18819
gen 18820
gen 18821
mp 310 18759 18822
intro 18823
+ 16683 1
= 18825 9614
imp 18826 89
all 18827
imp 18828 89
= 14801 18
imp 18830 89
all 18831
imp 18832 89
imp 18833 13539
all 18834
spec 172 5 1915
spec 18835 1 18836
spec 170 51 18837
= 175 9614
imp 18839 89
all 18840
imp 18841 89
= 18825 174
imp 18843 89
all 18844
imp 18845 89
+ 15085 1
= 18847 333
imp 18848 89
all 18849
imp 18850 89
= 18847 5
imp 18852 89
all 18853
imp 18854 89
imp 5794 18855
imp 18851 18856
+ 14251 1
= 18858 17
imp 18859 89
all 18860
imp 18861 89
= 18858 5
imp 18863 89
all 18864
imp 18865 89
imp 114 18866
imp 18862 18867
all 18868
spec 131 9614 1915
spec 18869 6 18870
spec 18857 9611 18871
= 9614 6
imp 16685 18855
spec 116 9614 1915
spec 18874 6 18875
subst 18487 6 14238 16700 18489
subst 16685 14238 6 18877 16682
mp 18873 18876 18878
mp 18846 18872 18879
= 7 9614
imp 18881 89
all 18882
imp 18883 89
imp 192 5794
imp 5639 18885
spec 12052 199 12053
spec 18886 9611 18887
mp 179 18888 1915
= 199 9611
imp 9608 192
spec 116 199 1915
spec 18891 9611 18892
subst 9615 9611 266 9613 9631
subst 9608 266 9611 18894 9641
mp 18890 18893 18895
mp 18884 18889 18896
mp 18842 18880 18897
mp 18829 18838 18898
intro 18899
gen 18900
gen 18901
mp 303 18824 18902
intro 18903
= 14583 398
imp 18905 89
all 18906
imp 18907 89
* 118 64
= 18909 69
spec 18906 64 1915
* 133 14733
= 18912 1
* 288 5
* 1750 17
= 18915 4047
refl 18914
law 18917
subst 18916 288 17 1915 18918
= 1 18915
spec 15441 1 15442
spec 14968 5 18921
subst 18920 18914 18909 18922 18918
subst 18913 18914 69 18919 18923
mp 18910 18911 18924
intro 18925
mp 18908 1915 18926
intro 18927
gen 18928
mp 291 1915 18929
intro 18930
dne 18931
intro 18932
gen 18933
gen 18934
gen 18935
mp 300 18904 18936
intro 18937
+ 16242 1
= 18939 69
imp 18940 89
all 18941
imp 18942 89
= 266 16242
imp 18944 89
all 18945
imp 18946 89
= 18939 5
imp 18948 89
all 18949
imp 18950 89
imp 18951 279
imp 18947 18952
spec 5571 16242 5572
spec 18953 59 18954
= 51 16242
= 51 1
imp 18957 279
spec 116 51 1915
spec 18958 16242 18959
= 1 16242
refl 16242
law 18962
subst 18961 16242 51 16257 18963
mp 18956 18960 18964
mp 18947 18955 18965
= 18939 154
imp 18967 89
all 18968
imp 18969 89
imp 279 18970
imp 543 18971
= 13599 1750
imp 18973 89
all 18974
imp 18975 89
imp 114 18976
imp 409 18977
all 18978
spec 13614 5 13615
spec 18979 51 18980
spec 18972 1 18981
mp 275 18982 1915
mp 279 18983 1915
mp 18943 18966 18984
intro 18985
intro 18986
gen 18987
gen 18988
mp 287 18938 18989
intro 18990
spec 5579 1 5580
mp 97 18992 15719
gen 18993
mp 271 18991 18994
intro 18995
mp 256 1915 1915
= 244 119
= 11790 13
imp 18999 256
= 5746 13
imp 19001 7967
all 19002
spec 46 17 1915
spec 19003 1 19004
spec 19000 118 19005
= 222 1
= 13 11605
subst 3384 118 5 1915 3386
subst 12424 5 118 19009 12426
refl 119
law 19011
subst 19008 118 5 19010 19012
subst 19007 8 119 19013 1915
mp 18998 19006 19014
mp 257 18997 19015
intro 19016
intro 19017
+ 245 5
= 246 19019
spec 5748 245 5755
= 230 1
+ 17454 17
+ 229 17
= 19023 19024
= 1 18
= 1 222
refl 244
law 19028
subst 19027 244 8 1915 19029
refl 8
law 19031
subst 19026 8 244 19030 19032
refl 19019
law 19034
subst 19025 244 8 19033 19035
subst 19022 248 19019 19036 1915
mp 19020 19021 19037
mp 256 19018 19038
intro 19039
= 230 10978
= 222 25
imp 19041 19042
= 8492 248
= 8490 8
imp 19044 19045
all 19046
= 10483 248
= 10481 8
imp 19048 19049
all 19050
all 19051
spec 254 118 1915
spec 19052 17 19053
spec 19047 5 19054
spec 19043 1 19055
mp 249 19056 1915
mp 250 19040 19057
intro 19058
gen 19059
gen 19060
gen 19061
gen 19062
mp 265 18996 19063
intro 19064
+ 222 1
= 19066 18
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
= 248 246
s 234
+ 19073 1
= 19074 230
imp 19075 89
all 19076
imp 19077 89
s 246
+ 19079 1
= 19080 5
imp 19081 89
all 19082
imp 19083 89
= 234 1
imp 19085 89
imp 19084 19086
spec 195 248 1915
spec 19087 246 19088
s 18
+ 19090 1
= 19091 222
imp 19092 89
all 19093
imp 19094 89
s 244
+ 19096 1
= 19097 525
imp 19098 89
all 19099
imp 19100 89
* 525 525
+ 19102 414
= 19080 19103
imp 19104 89
all 19105
imp 19106 89
imp 19101 19107
+ 414 118
s 19109
+ 19110 1
= 19111 18
imp 19112 89
all 19113
imp 19114 89
* 19109 19109
+ 19116 414
s 19117
+ 19118 1
= 19119 234
imp 19120 89
all 19121
imp 19122 89
imp 19115 19123
all 19124
all 19125
spec 242 5 1915
spec 19126 1 19127
spec 240 118 19128
spec 19108 17 19129
= 8 244
imp 19131 89
= 19 222
imp 19133 89
all 19134
imp 19135 89
+ 244 1
= 19137 5
imp 19138 89
all 19139
imp 19140 89
= 18 1
imp 19142 89
= 19097 5
imp 19144 89
all 19145
imp 19146 89
imp 19143 19147
imp 19141 19148
spec 216 8 1915
spec 19149 244 19150
+ 8490 1
= 19152 5
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
= 8 8490
imp 19158 89
all 19159
imp 19160 89
imp 19157 19161
spec 212 244 1915
spec 19162 8 19163
mp 19071 19164 1915
mp 19136 19151 19165
subst 19026 8 244 1915 19032
mp 250 1915 19167
intro 19168
mp 19132 19166 19169
mp 19095 19130 19170
mp 19078 19089 19171
= 1 230
refl 246
law 19174
subst 19173 246 248 1915 19175
mp 19072 19172 19176
mp 89 1915 19177
intro 19178
s 8492
+ 19180 1
= 19181 5
imp 19182 89
all 19183
imp 19184 89
imp 19022 89
imp 19185 19186
spec 195 246 1915
spec 19187 248 19188
s 8490
+ 19190 1
= 19191 141
imp 19192 89
all 19193
imp 19194 89
* 141 141
+ 19196 118
= 19181 19197
imp 19198 89
all 19199
imp 19200 89
imp 19195 19201
s 808
+ 19203 1
= 19204 18
imp 19205 89
all 19206
imp 19207 89
s 810
+ 19209 1
= 19210 234
imp 19211 89
all 19212
imp 19213 89
imp 19208 19214
all 19215
s 13868
+ 19217 1
= 19218 18
imp 19219 89
all 19220
imp 19221 89
* 13868 13868
+ 19223 569
s 19224
+ 19225 1
= 19226 234
imp 19227 89
all 19228
imp 19229 89
imp 19222 19230
all 19231
all 19232
spec 242 118 1915
spec 19233 17 19234
spec 19216 5 19235
spec 19202 1 19236
imp 250 89
imp 19007 89
= 19191 5
imp 19240 89
all 19241
imp 19242 89
imp 19239 19243
imp 19156 19244
spec 216 244 1915
spec 19245 8 19246
mp 19070 19247 1915
mp 19238 19248 1915
mp 228 19237 19249
mp 238 19189 19250
mp 249 19251 1915
mp 89 1915 19252
intro 19253
mp 19071 19179 19254
intro 19255
dne 19256
intro 19257
dne 19258
intro 19259
gen 19260
gen 19261
gen 19262
gen 19263
mp 255 19065 19264
intro 19265
+ 229 222
s 19267
+ 19268 1
= 19269 234
imp 19270 89
all 19271
imp 19272 89
= 232 19268
imp 19274 89
all 19275
imp 19276 89
+ 8491 8490
s 19278
= 19181 19279
imp 19280 89
all 19281
imp 19282 89
+ 19279 1
= 19284 5
imp 19285 89
all 19286
imp 19287 89
imp 19288 19185
imp 19283 19289
= 19210 17
imp 19291 89
all 19292
imp 19293 89
= 19210 5
imp 19295 89
all 19296
imp 19297 89
imp 114 19298
imp 19294 19299
all 19300
+ 245 244
s 19302
spec 131 19079 1915
spec 19301 19303 19304
spec 19290 248 19305
+ 230 1
= 19307 19267
imp 19308 89
all 19309
imp 19310 89
= 11272 5
imp 19312 89
all 19313
imp 19314 89
= 19181 6
imp 19316 89
all 19317
imp 19318 89
imp 19315 19319
spec 181 246 1915
spec 19320 19302 19321
= 134 222
imp 19323 89
all 19324
imp 19325 89
+ 229 1
= 19327 229
imp 19328 89
all 19329
imp 19330 89
+ 8491 1
= 19332 8491
imp 19333 89
all 19334
imp 19335 89
+ 8491 5
= 11272 19337
imp 19338 89
all 19339
imp 19340 89
imp 11530 19341
imp 19336 19342
+ 809 1
= 19344 809
imp 19345 89
all 19346
imp 19347 89
+ 809 17
+ 19349 1
+ 809 5
= 19350 19351
imp 19352 89
all 19353
imp 19354 89
imp 114 19355
imp 19348 19356
all 19357
+ 4206 1
= 19359 118
imp 19360 89
all 19361
imp 19362 89
+ 4206 17
+ 19364 1
= 19365 141
imp 19366 89
all 19367
imp 19368 89
imp 114 19369
imp 19363 19370
all 19371
all 19372
spec 150 245 1915
spec 19373 245 19374
spec 19358 118 19375
spec 19343 244 19376
spec 92 245 1915
mp 19331 19377 19378
= 5617 525
imp 19380 89
all 19381
imp 19382 89
spec 103 118 1915
spec 19383 17 19384
mp 19326 19379 19385
mp 19311 19322 19386
mp 19277 19306 19387
* 223 223
+ 19389 1
= 19390 234
imp 19391 89
all 19392
imp 19393 89
= 19269 19389
imp 19395 89
all 19396
imp 19397 89
* 19190 19190
= 19284 19399
imp 19400 89
all 19401
imp 19402 89
+ 19399 1
= 19404 5
imp 19405 89
all 19406
imp 19407 89
imp 19408 19288
imp 19403 19409
+ 809 808
s 19411
+ 19412 1
= 19413 17
imp 19414 89
all 19415
imp 19416 89
= 19413 5
imp 19418 89
all 19419
imp 19420 89
imp 114 19421
imp 19417 19422
all 19423
* 19096 19096
spec 131 19303 1915
spec 19424 19425 19426
spec 19410 248 19427
+ 19303 244
= 19429 19425
spec 19396 244 1915
+ 19268 222
= 19432 1
+ 118 14713
+ 118 19434
+ 14711 19435
+ 14711 19436
+ 16068 19437
+ 17 19438
+ 17 19439
+ 51 19440
= 1 19389
= 19389 1
+ 17 118
+ 51 19444
* 19445 19445
+ 118 133
+ 51 19447
* 19448 19448
= 19449 1
+ 14711 19434
+ 14711 19451
+ 16068 19452
+ 17 19453
+ 19445 19454
+ 133 14738
+ 14736 19456
+ 14736 19457
+ 14713 19458
+ 118 19459
+ 19448 19460
= 19461 1
+ 19444 19454
+ 51 19463
+ 19447 19460
+ 51 19465
= 19466 266
= 19465 1
+ 118 19454
+ 17 19469
+ 133 19460
+ 118 19471
= 19472 119
= 19471 1
+ 118 19453
+ 17 19475
+ 133 19459
+ 118 19477
= 19478 119
= 19477 1
+ 118 19452
+ 16068 19481
+ 133 19458
+ 14713 19483
+ 14713 1
= 19484 19485
= 19483 1
+ 118 19451
+ 14711 19488
+ 133 19457
+ 14736 19490
= 19491 14790
+ 133 14790
+ 14736 134
= 19493 19494
spec 14488 14711 14489
spec 19495 19434 19496
refl 19489
law 19498
subst 19492 19488 19436 19497 19499
spec 19495 19451 19496
subst 19487 19489 19437 19500 19501
refl 19482
law 19503
subst 19486 19481 19437 19502 19504
+ 133 19485
+ 14713 134
= 19506 19507
spec 14488 16068 14489
spec 19508 19452 19509
subst 19480 19482 19438 19505 19510
refl 19476
law 19512
subst 19479 19475 19438 19511 19513
+ 133 119
+ 118 134
= 19515 19516
spec 14488 17 14489
spec 19517 19453 19518
subst 19474 19476 19439 19514 19519
refl 19470
law 19521
subst 19473 19469 19439 19520 19522
+ 19447 1
= 19524 19516
spec 14803 118 14804
spec 19525 19454 19526
subst 19468 19470 19440 19523 19527
refl 19464
law 19529
subst 19467 19463 19440 19528 19530
+ 19448 1
+ 51 19524
= 19532 19533
spec 16117 19444 16118
spec 19534 19454 19535
subst 19462 19464 19441 19531 19536
* 51 19445
* 19444 19445
+ 19538 19539
* 51 19448
* 19447 19448
+ 19541 19542
= 19543 1
+ 19445 19539
+ 19448 19542
= 19546 19532
= 19542 1
+ 16068 14711
+ 17 19549
+ 19550 19451
+ 14713 14736
+ 118 19552
+ 19553 19457
= 19554 1
+ 19549 19451
+ 17 19556
+ 19552 19457
+ 118 19558
= 19559 119
+ 19552 1
+ 14713 14790
= 19561 19562
+ 14738 5
+ 19564 1
+ 14738 8
= 19565 19566
all 19567
spec 23 16068 1915
spec 19568 14711 19569
spec 19563 19451 19570
refl 19557
law 19572
subst 19560 19556 19453 19571 19573
+ 19553 1
+ 118 19561
= 19575 19576
spec 14803 19549 14804
spec 19577 19451 19578
subst 19555 19557 19454 19574 19579
* 17 19445
* 118 19445
+ 19581 19582
* 118 19448
* 133 19448
+ 19584 19585
= 19586 1
+ 19550 19582
+ 19553 19585
= 19589 19575
= 19585 1
+ 14711 14713
+ 118 19592
spec 19495 14713 19496
* 118 19444
+ 14923 19595
* 133 51
* 133 19447
+ 19597 19598
= 19599 1
+ 118 19595
+ 133 19598
= 19602 134
= 19598 1
+ 398 14713
+ 1740 14738
+ 1 14738
= 19606 19607
refl 19605
law 19609
subst 19608 398 14711 15131 19610
* 133 119
+ 1740 14583
= 19612 19613
spec 17006 17 17007
spec 19614 118 19615
subst 19604 19605 19592 19611 19616
refl 19601
law 19618
subst 19603 19595 19592 19617 19619
+ 1 19598
= 19599 19621
spec 53 118 1915
refl 19596
law 19624
subst 19622 14923 118 19623 19625
subst 19600 19601 19593 19620 19626
* 133 266
+ 19597 14583
= 19628 19629
spec 17006 51 17007
spec 19630 19444 19631
subst 19591 19596 19593 19627 19632
subst 19591 19593 19451 19594 19633
refl 19588
law 19635
subst 19590 19582 19451 19634 19636
+ 1 19585
= 19586 19638
= 19584 1
* 17 19444
+ 14073 19641
* 118 19447
+ 14923 19643
= 19644 1
+ 17 19641
+ 118 19643
= 19647 119
* 118 119
+ 14713 288
= 19649 19650
spec 14936 17 14937
spec 19651 118 19652
refl 19646
law 19654
subst 19648 19641 19549 19653 19655
+ 1 19643
= 19644 19657
refl 19642
law 19659
subst 19658 14073 17 14926 19660
subst 19645 19646 19550 19656 19661
spec 14932 19444 14938
subst 19640 19642 19550 19662 19663
refl 19583
law 19665
subst 19639 19581 19550 19664 19666
subst 19587 19588 19551 19637 19667
* 19447 1
+ 288 14583
= 19669 19670
* 11605 1
+ 14583 59
= 19672 19673
all 19674
spec 80 17 1915
spec 19675 118 19676
spec 19671 19445 19677
subst 19548 19583 19551 19668 19678
subst 19548 19551 19454 19580 19679
refl 19545
law 19681
subst 19547 19539 19454 19680 19682
+ 1 19542
= 19543 19684
= 19541 1
* 51 19444
+ 16242 19687
* 51 19447
+ 16242 19689
= 19690 1
+ 51 19687
+ 51 19689
= 19693 266
= 19689 1
+ 2729 2759
+ 2759 6838
= 19697 1
+ 17 2759
+ 118 6838
= 19700 119
refl 19699
law 19702
subst 19701 2759 118 13583 19703
+ 1 6838
= 19697 19705
spec 56 17 1915
refl 19696
law 19708
subst 19706 2729 17 19707 19709
subst 19698 19699 19444 19704 19710
* 51 119
+ 2759 55
= 19712 19713
spec 15537 17 15538
spec 19714 118 19715
subst 19695 19696 19444 19711 19716
refl 19692
law 19718
subst 19694 19687 19444 19717 19719
+ 1 19689
= 19690 19721
refl 19688
law 19723
subst 19722 16242 51 16257 19724
subst 19691 19692 19445 19720 19725
spec 16264 19444 16265
subst 19686 19688 19445 19726 19727
refl 19540
law 19729
subst 19685 19538 19445 19728 19730
subst 19544 19545 19455 19683 19731
* 19448 1
+ 55 19669
= 19733 19734
spec 14242 19444 14243
spec 19735 19445 19736
subst 19450 19540 19455 19732 19737
subst 19450 19455 19441 19537 19738
* 19445 19096
* 19448 223
= 19741 19733
= 223 1
+ 19444 51
+ 19447 51
= 19745 1
+ 17 14878
+ 118 266
+ 51 119
= 19748 19749
spec 14781 51 14782
spec 19750 118 19751
+ 17 15085
+ 118 14251
= 19754 119
refl 19753
law 19756
subst 19755 15085 14878 15086 19757
spec 19525 51 19526
subst 19746 19753 19747 19758 19759
subst 19746 19747 19445 19752 19760
s 19444
= 1 19745
+ 19444 0
s 19764
+ 19447 0
s 19766
= 19767 199
add0 19444
law 19769
refl 19765
law 19771
subst 19768 19764 19444 19770 19772
addS 19444 0
law 19774
subst 19746 19765 19762 19773 19775
refl 19744
law 19777
subst 19763 19744 19762 19776 19778
= 223 199
spec 14476 17 14477
refl 19096
law 19782
subst 19780 244 19444 19781 19783
subst 19743 19762 19744 19779 19784
subst 19743 19744 19445 19761 19785
refl 19740
law 19787
subst 19742 19096 19445 19786 19788
* 1 223
= 19389 19790
refl 19425
law 19792
subst 19791 19096 19445 19786 19793
subst 19443 19740 19446 19789 19794
subst 19443 19446 19441 19739 19795
subst 19442 19425 19441 19796 19793
+ 51 19454
+ 19798 19444
+ 51 19460
+ 19800 19447
= 19801 1
+ 19454 19444
+ 51 19803
+ 19460 19447
+ 51 19805
= 19806 266
= 19805 1
+ 19453 19444
+ 17 19809
+ 19459 19447
+ 118 19811
= 19812 119
= 19811 1
+ 17 19437
+ 16068 19815
+ 14713 119
+ 118 19485
= 19817 19818
+ 14738 1
+ 5 19820
= 19566 19821
all 19822
spec 34 16068 1915
spec 19823 17 19824
spec 19819 19437 19825
+ 19452 19444
+ 16068 19827
+ 19458 19447
+ 14713 19829
= 19830 19485
= 19829 1
+ 17 19436
+ 14711 19833
+ 14736 119
= 19835 14799
spec 15335 17 15336
spec 19836 19436 19837
+ 19451 19444
+ 14711 19839
+ 19457 19447
+ 14736 19841
= 19842 14790
= 19841 1
+ 17 19435
+ 14711 19845
spec 19836 19435 19837
+ 19434 19444
+ 14711 19848
+ 19456 19447
+ 14736 19850
= 19851 14790
= 19850 1
+ 17 19434
+ 118 19854
spec 19517 19434 19518
+ 14713 19444
+ 118 19857
+ 14738 19447
+ 133 19859
= 19860 134
= 19859 1
+ 14713 118
+ 17 19863
+ 14738 133
+ 118 19865
= 19866 119
= 19820 19607
spec 15 14713 1915
spec 19868 118 19869
refl 19864
law 19871
subst 19867 19863 19434 19870 19872
+ 14738 119
+ 118 19820
= 19874 19875
+ 14815 8
+ 14815 1
+ 5 19878
= 19877 19879
all 19880
spec 34 14713 1915
spec 19881 17 19882
spec 19876 118 19883
subst 19862 19864 19854 19873 19884
refl 19858
law 19886
subst 19861 19857 19854 19885 19887
+ 19456 1
+ 133 19820
= 19889 19890
+ 525 1
= 19892 14485
all 19893
spec 23 118 1915
spec 19894 14713 19895
spec 19891 19444 19896
subst 19853 19858 19855 19888 19897
subst 19853 19855 19845 19856 19898
refl 19849
law 19900
subst 19852 19848 19845 19899 19901
+ 19457 1
+ 14736 19889
= 19903 19904
+ 13899 5
+ 19906 1
= 19907 15331
all 19908
spec 23 14711 1915
spec 19909 19434 19910
spec 19905 19444 19911
subst 19844 19849 19846 19902 19912
subst 19844 19846 19833 19847 19913
refl 19840
law 19915
subst 19843 19839 19833 19914 19916
+ 19458 1
+ 14736 19903
= 19918 19919
spec 19909 19451 19910
spec 19920 19444 19921
subst 19832 19840 19834 19917 19922
subst 19832 19834 19815 19838 19923
refl 19828
law 19925
subst 19831 19827 19815 19924 19926
+ 19459 1
+ 14713 19918
= 19928 19929
spec 19568 19452 19569
spec 19930 19444 19931
subst 19814 19828 19816 19927 19932
subst 19814 19816 19439 19826 19933
refl 19810
law 19935
subst 19813 19809 19439 19934 19936
+ 19460 1
+ 118 19928
= 19938 19939
spec 14803 19453 14804
spec 19940 19444 19941
subst 19808 19810 19440 19937 19942
refl 19804
law 19944
subst 19807 19803 19440 19943 19945
+ 19800 1
+ 51 19938
= 19947 19948
spec 16117 19454 16118
spec 19949 19444 19950
subst 19802 19804 19441 19946 19951
+ 19798 244
+ 19800 222
= 19954 19947
refl 19953
law 19956
subst 19955 244 19444 19781 19957
+ 1 222
= 19432 19959
= 19268 1
+ 19454 51
+ 19460 51
= 19963 1
+ 51 19453
+ 17 19965
spec 19750 19453 19751
+ 19453 51
+ 17 19968
+ 19459 51
+ 118 19970
= 19971 119
= 19970 1
+ 51 19452
+ 16068 19974
+ 14713 266
+ 51 19485
= 19976 19977
spec 19823 51 19824
spec 19978 19452 19979
+ 19452 51
+ 16068 19981
+ 19458 51
+ 14713 19983
= 19984 19485
= 19983 1
+ 51 19451
+ 14711 19987
+ 14736 266
+ 51 14790
= 19989 19990
spec 15335 51 15336
spec 19991 19451 19992
+ 19451 51
+ 14711 19994
+ 19457 51
+ 14736 19996
= 19997 14790
= 19996 1
+ 51 19434
+ 14711 20000
spec 19991 19434 19992
+ 19434 51
+ 14711 20003
+ 19456 51
+ 14736 20005
= 20006 14790
= 20005 1
+ 51 14713
+ 118 20009
+ 133 266
+ 51 134
= 20011 20012
spec 14488 51 14489
spec 20013 14713 20014
+ 14713 51
+ 118 20016
+ 14738 51
+ 133 20018
= 20019 134
spec 19868 51 19869
refl 20017
law 20022
subst 20020 20016 20009 20021 20023
spec 19891 51 19896
subst 20008 20017 20010 20024 20025
subst 20008 20010 20000 20015 20026
refl 20004
law 20028
subst 20007 20003 20000 20027 20029
spec 19905 51 19911
subst 19999 20004 20001 20030 20031
subst 19999 20001 19987 20002 20032
refl 19995
law 20034
subst 19998 19994 19987 20033 20035
spec 19920 51 19921
subst 19986 19995 19988 20036 20037
subst 19986 19988 19974 19993 20038
refl 19982
law 20040
subst 19985 19981 19974 20039 20041
spec 19930 51 19931
subst 19973 19982 19975 20042 20043
subst 19973 19975 19965 19980 20044
refl 19969
law 20046
subst 19972 19968 19965 20045 20047
spec 19940 51 19941
subst 19964 19969 19966 20048 20049
subst 19964 19966 19798 19967 20050
s 19454
= 1 19963
+ 19454 0
s 20054
+ 19460 0
s 20056
= 20057 199
add0 19454
law 20059
refl 20055
law 20061
subst 20058 20054 19454 20060 20062
addS 19454 0
law 20064
subst 19964 20055 20052 20063 20065
refl 19962
law 20067
subst 20053 19962 20052 20066 20068
= 19268 199
= 19267 1
+ 14711 19592
+ 16068 20072
+ 20073 19444
+ 14736 14738
+ 14736 20075
+ 14713 20076
+ 20077 19447
= 20078 1
+ 17 19452
+ 16068 20080
spec 19819 19452 19825
+ 20072 19444
+ 16068 20083
+ 20076 19447
+ 14713 20085
= 20086 19485
= 20085 1
+ 17 19451
+ 14711 20089
spec 19836 19451 19837
+ 19592 19444
+ 14711 20092
+ 20075 19447
+ 14736 20094
= 20095 14790
= 20094 1
+ 14711 19854
spec 19836 19434 19837
+ 14711 19857
+ 14736 19859
= 20101 14790
refl 20100
law 20103
subst 20102 19857 19854 19885 20104
+ 20075 1
+ 14736 19820
= 20106 20107
spec 19909 14713 19910
spec 20108 19444 20109
subst 20097 20100 20098 20105 20110
subst 20097 20098 20089 20099 20111
refl 20093
law 20113
subst 20096 20092 20089 20112 20114
+ 20076 1
+ 14736 20106
= 20116 20117
spec 19909 19592 19910
spec 20118 19444 20119
subst 20088 20093 20090 20115 20120
subst 20088 20090 20080 20091 20121
refl 20084
law 20123
subst 20087 20083 20080 20122 20124
+ 20077 1
+ 14713 20116
= 20126 20127
spec 19568 20072 19569
spec 20128 19444 20129
subst 20079 20084 20081 20125 20130
subst 20079 20081 19454 20082 20131
+ 20073 244
+ 20077 222
= 20134 20126
refl 20133
law 20136
subst 20135 244 19444 19781 20137
= 19267 19959
= 229 1
* 19444 19444
* 19447 19447
= 20142 1
+ 19549 19592
spec 19563 19592 19570
+ 19641 19595
+ 19643 19598
= 20147 1
+ 19549 19595
+ 19552 19598
= 20150 19561
refl 20149
law 20152
subst 20151 19595 19592 19617 20153
= 20147 19621
refl 20146
law 20156
subst 20155 19641 19549 19653 20157
subst 20148 20149 20144 20154 20158
spec 19671 19444 19677
subst 20143 20146 20144 20159 20160
subst 20143 20144 20073 20145 20161
* 19444 244
* 19447 222
= 20164 19669
refl 20163
law 20166
subst 20165 244 19444 19781 20167
* 1 222
= 229 20169
refl 245
law 20171
subst 20170 244 19444 19781 20172
subst 20140 20163 20141 20168 20173
subst 20140 20141 20073 20162 20174
refl 19302
law 20176
subst 20139 245 20073 20175 20177
subst 20071 20133 20074 20138 20178
subst 20071 20074 19454 20132 20179
refl 19303
law 20181
subst 20070 19302 19454 20180 20182
subst 19961 20052 19962 20069 20183
subst 19961 19962 19798 20051 20184
refl 19429
law 20186
subst 19960 19303 19798 20185 20187
subst 19433 19953 19799 19958 20188
subst 19433 19799 19441 19952 20189
subst 19433 19441 19425 19797 20190
mp 19430 19431 20191
intro 20192
mp 19398 19428 20193
+ 233 1
= 20195 234
imp 20196 89
all 20197
imp 20198 89
= 19390 233
imp 20200 89
all 20201
imp 20202 89
= 19404 245
imp 20204 89
all 20205
imp 20206 89
+ 245 1
= 20208 5
imp 20209 89
all 20210
imp 20211 89
imp 20212 19408
imp 20207 20213
* 19203 19203
+ 20215 1
= 20216 17
imp 20217 89
all 20218
imp 20219 89
= 20216 5
imp 20221 89
all 20222
imp 20223 89
imp 114 20224
imp 20220 20225
all 20226
spec 131 19425 1915
spec 20227 247 20228
spec 20214 248 20229
= 19191 244
imp 20231 89
all 20232
imp 20233 89
* 244 5
= 19404 20235
imp 20236 89
all 20237
imp 20238 89
imp 19243 20239
imp 20234 20240
= 19204 222
imp 20242 89
all 20243
imp 20244 89
* 19203 17
+ 20246 1
* 222 5
= 20247 20248
imp 20249 89
all 20250
imp 20251 89
imp 114 20252
imp 20245 20253
all 20254
s 4205
+ 20256 1
= 20257 118
imp 20258 89
all 20259
imp 20260 89
* 20256 17
+ 20262 1
= 20263 154
imp 20264 89
all 20265
imp 20266 89
imp 114 20267
imp 20261 20268
all 20269
all 20270
spec 163 19096 1915
spec 20271 8 20272
spec 20255 19096 20273
spec 20241 8 20274
mp 228 20275 1915
mp 228 20276 1915
mp 20203 20230 20277
= 20208 19019
imp 20279 89
all 20280
imp 20281 89
spec 103 247 1915
spec 20282 5 20283
mp 20199 20278 20284
mp 19394 20194 20285
mp 19273 19388 20286
intro 20287
gen 20288
gen 20289
gen 20290
gen 20291
mp 243 19266 20292
intro 20293
spec 12052 1 12053
spec 15713 5 20295
spec 12393 1 12394
mp 114 20297 1915
mp 193 20298 1915
mp 192 20296 20299
mp 210 20300 1915
mp 12042 12043 20301
intro 20302
dne 20303
intro 20304
intro 20305
gen 20306
gen 20307
mp 221 20294 20308
intro 20309
= 612 118
imp 20311 89
all 20312
imp 20313 89
spec 20312 1 1915
+ 611 5
= 20316 1
= 1 139
refl 141
law 20319
subst 20318 141 17 1915 20320
subst 2265 17 141 20321 2271
= 20316 134
+ 51 11790
+ 118 199
+ 133 6
= 1 20326
= 20326 1
+ 133 14238
= 20329 1
+ 51 11605
= 20331 266
spec 14476 1 14477
refl 19749
law 20334
subst 20332 119 11790 20333 20335
spec 20013 1 20014
subst 20330 19749 20324 20336 20337
= 20326 134
refl 20325
law 20340
subst 20339 199 266 9641 20341
subst 20328 19748 20324 20338 20342
subst 20327 20325 20324 20343 20341
+ 14878 1
+ 14219 5
= 20346 1
+ 14219 1
= 20348 20012
spec 16117 118 16118
spec 20349 1 20350
subst 20347 19749 20324 20336 20351
= 20316 13
refl 715
law 20354
subst 20353 333 14878 15103 20355
subst 20317 20345 20324 20352 20356
subst 20317 20324 20325 20344 20357
subst 20323 199 5 17458 20358
subst 20317 141 17 20322 20359
mp 15708 20315 20360
intro 20361
mp 20314 1915 20362
intro 20363
gen 20364
mp 202 2883 20365
intro 20366
dne 20367
mp 15711 1915 20368
intro 20369
= 118 119
= 1 15089
refl 16686
law 20373
subst 20372 16686 17 17076 20374
subst 20371 0 1 18223 20375
subst 2069 25 5 1915 20376
mp 37 1915 20377
intro 20378
dne 20379
mp 15711 1915 20380
intro 20381
mp 198 20370 20382
intro 20383
dne 20384
mp 15711 1915 20385
intro 20386
gen 20387
mp 113 1915 20388
intro 20389
dne 20390
intro 20391
intro 20392
gen 20393
gen 20394
mp 217 20310 20395
intro 20396
imp 192 89
= 8 174
imp 20399 89
all 20400
imp 20401 89
imp 20398 20402
all 20403
imp 212 20404
all 20405
imp 97 89
imp 20407 18559
all 20408
ind 212
mp 97 1915 15719
intro 20411
dne 20412
intro 20413
gen 20414
mp 20409 20410 20415
= 25 333
imp 20417 89
all 20418
imp 20419 89
spec 181 1 1915
spec 180 17 20421
imp 18611 413
spec 20423 1 1915
imp 685 5600
spec 181 17 1915
spec 20425 1 20426
mp 127 20427 1915
subst 5566 199 5 17458 20428
mp 15711 1915 20429
intro 20430
mp 322 20424 20431
mp 314 20422 20432
subst 18607 199 5 17458 20433
mp 20420 1915 20434
intro 20435
gen 20436
mp 202 2883 20437
intro 20438
dne 20439
mp 20402 1915 20440
intro 20441
spec 97 6 1915
subst 18542 0 1 18223 20443
mp 20402 1915 20444
intro 20445
mp 198 20442 20446
intro 20447
dne 20448
intro 20449
gen 20450
intro 20451
gen 20452
mp 20406 20416 20453
mp 213 20397 20454
intro 20455
= 199 0
imp 20457 89
= 6 199
imp 20459 89
all 20460
imp 20461 89
imp 20458 20462
imp 204 20463
all 20464
= 0 0
imp 20466 89
= 0 199
imp 20468 89
all 20469
imp 20470 89
imp 20467 20471
ind 204
mp 20466 1915 6875
intro 20474
dne 20475
intro 20476
mp 20472 20473 20477
= 199 199
spec 20460 1 1915
refl 199
law 20481
mp 20479 20480 20482
intro 20483
intro 20484
intro 20485
gen 20486
mp 20465 20478 20487
mp 205 20456 20488
intro 20489
mp 192 20296 1915
spec 116 1 1915
spec 115 5 20492
subst 12424 5 1 1915 12426
mp 12870 20493 20494
mp 210 20491 20495
mp 12042 12043 20496
intro 20497
intro 20498
gen 20499
gen 20500
mp 196 20490 20501
intro 20502
nz 1
law 20504
+ 5 199
= 20506 9619
+ 1 6
= 20508 9617
= 6 0
imp 20509 20510
+ 1 174
= 20512 13
= 174 5
imp 20513 20514
all 20515
spec 46 199 1915
spec 20516 0 20517
spec 20511 5 20518
+ 17 6
= 20520 1
= 1 16686
refl 9619
law 20523
subst 20522 9619 5 16690 20524
subst 16665 5 9619 20525 1915
+ 17 14238
= 20527 1
+ 17 266
= 20529 16675
spec 14329 51 14330
spec 20530 1 20531
subst 20528 15568 16662 16673 20532
= 20520 25
refl 20506
law 20535
subst 20534 199 266 9641 20536
subst 20521 15567 16662 20533 20537
subst 20521 16662 7 16705 20538
subst 20521 7 9619 20526 20539
mp 20507 20519 20540
mp 20457 20505 20541
mp 89 1915 20542
intro 20543
gen 20544
mp 185 1915 20545
intro 20546
dne 20547
intro 20548
gen 20549
mp 188 20503 20550
intro 20551
spec 5637 1 1915
+ 333 5
= 20554 199
= 1 141
refl 25
law 20557
subst 20556 25 5 1915 20558
subst 12424 5 25 20559 12426
= 20554 1
+ 51 42
s 25
s 141
= 1 20564
= 20564 1
+ 42 51
+ 5 118
+ 20568 51
= 20569 1
+ 1 16666
spec 15569 17 15571
+ 1 16683
+ 5 15085
= 20574 8
refl 20573
law 20576
subst 20575 16683 16666 17071 20577
+ 20568 1
= 20579 14327
spec 22 17 14019
spec 20580 51 20581
subst 20570 20573 20571 20578 20582
subst 20570 20571 20562 20572 20583
s 42
= 1 20569
+ 42 0
s 20587
+ 20568 0
s 20589
= 20590 199
add0 42
law 20592
refl 20588
law 20594
subst 20591 20587 42 20593 20595
addS 42 0
law 20597
subst 20570 20588 20585 20596 20598
refl 20567
law 20600
subst 20586 20567 20585 20599 20601
= 20564 199
spec 11791 1 11792
refl 20563
law 20605
subst 20603 25 42 20604 20606
subst 20566 20585 20567 20602 20607
subst 20566 20567 20562 20584 20608
subst 20565 20563 20562 20609 20606
+ 14878 5
= 20611 1
+ 51 141
= 20613 266
refl 16675
law 20615
subst 20614 25 42 20604 20616
= 20345 19749
spec 16117 17 16118
spec 20618 1 20619
subst 20612 16675 20562 20617 20620
= 20554 13
refl 175
law 20623
subst 20622 174 16666 17086 20624
subst 20561 16674 20562 20621 20625
subst 20561 20562 20563 20610 20626
subst 20555 25 5 20560 20627
mp 176 20553 20628
intro 20629
mp 5639 1915 20630
intro 20631
gen 20632
mp 113 1915 20633
intro 20634
dne 20635
intro 20636
gen 20637
gen 20638
mp 182 20552 20639
intro 20640
spec 136 1 1915
+ 119 5
= 20643 18
= 14801 119
= 11605 118
imp 20645 20646
= 11462 8
= 11461 5
imp 20648 20649
all 20650
spec 40 119 1915
spec 20651 17 20652
spec 20647 5 20653
+ 11605 17
= 20655 1
+ 1 20568
+ 139 5
= 1 20658
= 20658 1
+ 17 133
+ 20661 5
= 20662 1
+ 5 11790
spec 32 118 14345
+ 17 11605
= 20666 25
refl 14327
law 20668
subst 20667 119 11790 20333 20669
+ 20661 1
+ 17 134
= 20671 20672
spec 13976 118 13977
spec 20673 1 20674
subst 20663 14327 20664 20670 20675
subst 20663 20664 20657 20665 20676
= 20658 13
spec 14476 5 14477
refl 165
law 20680
subst 20678 141 20568 20679 20681
subst 20660 20579 20657 20677 20682
subst 20659 165 20657 20683 20681
+ 11790 5
+ 5 133
+ 20686 17
= 20687 1
+ 1 141
+ 5 139
= 20690 8
refl 20689
law 20692
subst 20691 141 20568 20679 20693
+ 20686 1
= 20695 14497
spec 22 118 14019
spec 20696 5 20697
subst 20688 20689 20657 20694 20698
= 20655 42
refl 20643
law 20701
subst 20700 119 11790 20333 20702
subst 20656 20685 20657 20699 20703
subst 20656 20657 165 20684 20704
subst 20656 165 18 1915 20705
mp 20644 20654 20706
mp 120 20642 20707
intro 20708
mp 138 1915 20709
intro 20710
gen 20711
mp 168 1915 20712
intro 20713
dne 20714
intro 20715
gen 20716
gen 20717
gen 20718
mp 173 20641 20719
intro 20720
* 414 118
+ 20722 1
= 20723 152
imp 20724 89
all 20725
imp 20726 89
* 562 133
+ 20728 1
= 20729 20722
imp 20730 89
all 20731
imp 20732 89
+ 14709 14583
+ 20722 20734
= 20735 152
spec 20731 20734 1915
+ 14734 64
+ 20728 20738
= 20739 5795
= 1 10481
refl 525
law 20742
subst 20741 525 133 1915 20743
subst 5760 133 525 20744 5762
* 10481 5
+ 14734 20746
+ 20728 20747
* 10481 1
= 20748 20749
= 1 11605
subst 20751 119 17 1915 19012
subst 2265 17 119 20752 2271
= 20748 1
+ 14709 14849
+ 5824 20755
+ 64 20756
* 525 119
* 10481 11605
= 1 20759
= 20759 1
+ 5 414
* 20762 11790
+ 17 562
* 20764 20686
= 20765 1
+ 64 14709
+ 5824 14849
+ 20767 20768
+ 14733 14734
* 133 562
+ 13919 20771
+ 20770 20772
= 20773 1
+ 14709 20768
+ 64 20775
+ 14734 20772
+ 14733 20777
= 20778 14752
+ 14734 13946
+ 13919 16102
= 20780 20781
spec 17130 5824 17131
spec 20782 14849 20783
refl 20776
law 20785
subst 20779 20775 20756 20784 20786
+ 20770 1
+ 14733 16102
= 20788 20789
spec 14869 14709 14870
spec 20790 20768 20791
subst 20774 20776 20757 20787 20792
* 5 11790
* 414 11790
+ 20794 20795
* 17 20686
* 562 20686
+ 20797 20798
= 20799 1
+ 20767 20795
+ 20770 20798
= 20802 20788
= 20798 1
+ 14235 20722
+ 14556 20728
= 20806 1
+ 5824 20722
+ 13919 20728
= 20809 13946
spec 14563 118 14564
refl 20808
law 20812
subst 20810 20722 14849 20811 20813
+ 1 20728
= 20806 20815
refl 20805
law 20817
subst 20816 14235 5824 14565 20818
subst 20807 20808 20768 20814 20819
* 562 8
+ 14556 14562
= 20821 20822
* 569 8
* 569 5
+ 20825 17274
= 20824 20826
all 20827
spec 74 414 1915
spec 20828 1 20829
spec 20823 118 20830
subst 20804 20805 20768 20820 20831
refl 20801
law 20833
subst 20803 20795 20768 20832 20834
+ 1 20798
= 20799 20836
= 20797 1
+ 59 14709
+ 69 14734
= 20840 16950
refl 20839
law 20842
subst 20841 59 64 16162 20843
spec 14087 1 14088
spec 72 118 20845
subst 20838 20839 20767 20844 20846
refl 20796
law 20848
subst 20837 20794 20767 20847 20849
subst 20800 20801 20769 20835 20850
* 20764 1
+ 70 14562
= 20852 20853
* 141 1
+ 288 59
= 20855 20856
all 20857
spec 80 5 1915
spec 20858 414 20859
spec 20854 11790 20860
subst 20766 20796 20769 20851 20861
subst 20766 20769 20757 20793 20862
* 20762 119
* 20764 11605
= 20865 20852
refl 20864
law 20867
subst 20866 119 11790 20333 20868
* 1 11605
= 20759 20870
spec 14181 5 14182
refl 20758
law 20873
subst 20871 525 20762 20872 20874
subst 20761 20864 20763 20869 20875
subst 20761 20763 20757 20863 20876
subst 20760 20758 20757 20877 20874
+ 5824 14709
+ 64 20879
+ 14849 20880
+ 13919 14734
+ 14733 20882
+ 20771 20883
= 20884 1
+ 14849 20879
+ 64 20886
+ 20771 20882
+ 14733 20888
= 20889 14752
= 20888 1
+ 14849 14709
+ 5824 20892
+ 20771 14734
+ 13919 20894
= 20895 13946
+ 20771 1
+ 1 20771
= 20897 20898
spec 15 14849 1915
spec 20899 14709 20900
refl 20893
law 20902
subst 20896 20892 20755 20901 20903
+ 20771 13946
+ 13919 20897
= 20905 20906
* 414 569
+ 20908 8
+ 20908 1
+ 5 20910
= 20909 20911
all 20912
spec 34 14849 1915
spec 20913 5824 20914
spec 20907 14709 20915
subst 20891 20893 20756 20904 20916
refl 20887
law 20918
subst 20890 20886 20756 20917 20919
+ 20771 14752
+ 14733 20897
= 20921 20922
spec 20913 64 20914
spec 20923 20879 20924
subst 20885 20887 20757 20920 20925
* 525 1
+ 14709 20927
+ 14849 20928
+ 20771 20747
= 20930 20897
= 20747 1
+ 64 5824
+ 14709 20933
+ 14733 13919
+ 14734 20935
= 20936 1
+ 14709 5824
+ 64 20938
+ 14734 13919
+ 14733 20940
= 20941 14752
spec 16951 5824 16952
refl 20939
law 20944
subst 20942 20938 20879 20943 20945
+ 14734 14752
= 20947 20789
spec 17130 64 17131
spec 20948 5824 20949
subst 20937 20939 20880 20946 20950
= 20747 16102
= 20746 1
* 20762 1
* 20764 5
= 20955 1
+ 59 14235
+ 69 14556
= 20958 1
+ 64 14235
+ 14733 14556
= 20961 14752
refl 20960
law 20963
subst 20962 14235 5824 14565 20964
= 20958 14569
refl 20957
law 20967
subst 20966 59 64 16162 20968
subst 20959 20960 20933 20965 20969
spec 20854 1 20860
subst 20956 20957 20933 20970 20971
= 20746 64
refl 20927
law 20974
subst 20973 525 20762 20872 20975
subst 20953 20954 20933 20972 20976
refl 20928
law 20978
subst 20952 20927 20933 20977 20979
subst 20932 20934 20880 20951 20980
refl 20929
law 20982
subst 20931 20928 20880 20981 20983
+ 1 20747
= 20748 20985
+ 20722 20928
refl 20987
law 20988
subst 20986 20722 14849 20811 20989
subst 20754 20929 20881 20984 20990
subst 20754 20881 20757 20926 20991
subst 20754 20757 20758 20878 20992
subst 20750 119 17 20753 20993
subst 20740 525 133 20745 20994
mp 20736 20737 20995
intro 20996
mp 20733 1915 20997
intro 20998
gen 20999
mp 122 1915 21000
intro 21001
dne 21002
mp 20727 1915 21003
intro 21004
gen 21005
mp 137 1915 21006
intro 21007
dne 21008
intro 21009
intro 21010
gen 21011
gen 21012
gen 21013
gen 21014
mp 164 20721 21015
intro 21016
+ 19109 1
= 21018 139
imp 21019 89
all 21020
imp 21021 89
+ 562 133
+ 21023 1
= 21024 19109
imp 21025 89
all 21026
imp 21027 89
+ 19109 8
= 21029 139
spec 21026 8 1915
+ 21023 18
= 21032 11790
+ 10481 1
= 21032 21034
= 21032 1
+ 118 414
+ 5 21037
+ 1 21038
+ 525 119
+ 10481 11605
= 1 21041
= 21041 1
+ 20762 11790
+ 20764 20686
= 21045 1
+ 1 21037
+ 5 21047
spec 32 21037 14345
+ 414 11790
+ 5 21050
+ 562 20686
+ 17 21052
= 21053 25
= 21052 1
+ 1 19109
+ 5 21023
= 21057 8
spec 14181 118 14182
refl 21056
law 21060
subst 21058 19109 21037 21059 21061
+ 562 8
+ 5 5622
= 21063 21064
+ 569 8
+ 5 6313
= 21066 21067
all 21068
spec 34 414 1915
spec 21069 1 21070
spec 21065 118 21071
subst 21055 21056 21047 21062 21072
refl 21051
law 21074
subst 21054 21050 21047 21073 21075
+ 20764 1
+ 17 5622
= 21077 21078
spec 13976 414 13977
spec 21079 11790 21080
subst 21046 21051 21048 21076 21081
subst 21046 21048 21039 21049 21082
+ 20762 119
+ 20764 11605
= 21085 21077
refl 21084
law 21087
subst 21086 119 11790 20333 21088
+ 1 11605
= 21041 21090
refl 21040
law 21092
subst 21091 525 20762 20872 21093
subst 21043 21084 21044 21089 21094
subst 21043 21044 21039 21083 21095
subst 21042 21040 21039 21096 21093
+ 21037 13
+ 133 562
+ 21099 14028
= 21100 1
+ 1 20762
+ 118 21102
+ 5 20764
+ 133 21104
= 21105 1
+ 118 20762
+ 1 21107
+ 133 20764
+ 5 21109
= 21110 8
+ 133 25
= 21112 20672
spec 14488 5 14489
spec 21113 414 21114
refl 21108
law 21116
subst 21111 21107 21038 21115 21117
spec 14498 20762 14499
subst 21106 21108 21039 21118 21119
+ 414 13
+ 118 21121
+ 562 14028
+ 133 21123
= 21124 134
= 21123 1
+ 1 525
+ 5 10481
= 21128 8
refl 21127
law 21130
subst 21129 525 20762 20872 21131
spec 21065 5 21071
subst 21126 21127 21102 21132 21133
refl 21122
law 21135
subst 21125 21121 21102 21134 21136
+ 21099 1
+ 133 5622
= 21138 21139
spec 19894 414 19895
spec 21140 13 21141
subst 21101 21122 21103 21137 21142
subst 21101 21103 21039 21120 21143
+ 21037 8
+ 21099 18
= 21146 21138
refl 21145
law 21148
subst 21147 8 13 14287 21149
+ 1 18
= 21032 21151
refl 21029
law 21153
subst 21152 19109 21037 21059 21154
subst 21036 21145 21098 21150 21155
subst 21036 21098 21039 21144 21156
subst 21036 21039 21040 21097 21157
subst 21035 119 17 20753 21158
subst 21033 525 133 20745 21159
mp 21030 21031 21160
intro 21161
mp 21028 1915 21162
intro 21163
gen 21164
mp 122 1915 21165
intro 21166
dne 21167
mp 21022 1915 21168
intro 21169
gen 21170
mp 137 1915 21171
intro 21172
dne 21173
intro 21174
intro 21175
gen 21176
gen 21177
gen 21178
gen 21179
mp 151 21017 21180
intro 21181
= 14496 17
spec 5619 8 1915
+ 414 18
= 21185 1
= 21185 13
= 1 11461
subst 21188 11605 118 1915 11612
subst 3384 118 11605 21189 3386
+ 1 20686
+ 11461 5
= 1 21192
= 21192 1
+ 11787 5
= 21195 1
+ 5 5746
spec 32 133 14345
+ 17 525
= 21199 25
spec 14252 1 14253
refl 14497
law 21202
subst 21200 134 5746 21201 21203
+ 11787 1
+ 17 5617
= 21205 21206
spec 13976 133 13977
spec 21207 1 21208
subst 21196 14497 21197 21204 21209
subst 21196 21197 21191 21198 21210
= 21192 13
spec 14252 5 14253
refl 14801
law 21214
subst 21212 11605 20686 21213 21215
subst 21194 20695 21191 21211 21216
subst 21193 14801 21191 21217 21215
+ 133 13
+ 414 14028
= 21220 1
+ 5 11461
= 21222 8
refl 21090
law 21224
subst 21223 11605 20686 21213 21225
all 21065
spec 34 133 1915
spec 21227 1 21228
spec 14487 5 21229
subst 21221 21090 21191 21226 21230
= 21185 5617
refl 14496
law 21233
subst 21232 8 13 14287 21234
subst 21186 21219 21191 21231 21235
subst 21186 21191 14801 21218 21236
subst 21187 11605 118 21190 21237
subst 21186 119 17 20753 21238
mp 21183 21184 21239
intro 21240
mp 5621 1915 21241
intro 21242
gen 21243
mp 122 1915 21244
intro 21245
dne 21246
mp 13539 1915 21247
intro 21248
gen 21249
mp 122 1915 21250
intro 21251
dne 21252
intro 21253
intro 21254
gen 21255
gen 21256
gen 21257
mp 132 21182 21258
intro 21259
= 9619 1
spec 112 0 1915
= 16686 1
subst 21263 5 1 1915 16690
mp 21261 21262 21264
intro 21265
intro 21266
gen 21267
gen 21268
mp 117 21260 21269
intro 21270
= 9611 199
spec 106 51 1915
= 1 6
subst 21274 199 266 9641 20482
subst 9616 266 199 21275 9613
mp 21272 21273 21276
intro 21277
gen 21278
mp 109 21271 21279
intro 21280
= 8 8
spec 100 1 1915
mp 21282 21283 19032
intro 21284
gen 21285
gen 21286
mp 104 21281 21287
intro 21288
spec 95 1 1915
mp 3 21290 9654
intro 21291
gen 21292
mp 98 21289 21293
intro 21294
= 9617 1
spec 90 0 1915
mp 21296 21297 9623
intro 21298
gen 21299
mp 93 21295 21300
intro 21301
* 69 199
* 5 199
* 17 21304
= 21303 21305
imp 84 21306
all 21307
* 59 0
* 1 0
* 5 21310
= 21309 21311
ind 84
* 69 0
= 21314 1
* 5 0
* 17 0
= 21317 70
= 1 21316
mul0 1
law 21320
refl 21310
law 21322
subst 21319 21310 0 21321 21323
refl 21316
law 21325
subst 21318 0 21310 21324 21326
= 1 21317
mul0 5
law 21329
subst 21328 21316 0 21330 21326
subst 6863 21316 21311 21327 21331
mul0 59
law 21333
subst 21315 0 21311 21332 21334
mp 21312 21313 21335
* 398 6
= 21337 1
+ 82 69
* 398 5
+ 21340 398
= 21341 1
+ 83 69
+ 17381 398
= 21344 1
+ 59 5
* 17 21346
+ 69 17
* 118 21348
= 21349 288
* 17 6
= 1 21351
mulS 5 1
law 21353
refl 21304
law 21355
subst 21352 21304 21346 21354 21356
refl 21347
law 21358
subst 21350 21346 21304 21357 21359
= 1 21349
+ 69 1
* 118 21362
+ 17381 288
= 21363 21364
spec 14936 59 14937
spec 21365 5 21366
subst 21361 21347 21343 21367 21359
subst 21345 21347 21305 21360 21368
= 21341 16467
refl 21339
law 21371
subst 21370 82 83 1915 21372
subst 21342 21343 21305 21369 21373
mulS 69 1
law 21375
subst 21338 21339 21305 21374 21376
intro 21377
gen 21378
mp 21308 21336 21379
gen 21380
gen 21381
mp 87 21302 21382
intro 21383
= 20235 1
* 1 18
* 5 244
= 21387 1
+ 4047 64
+ 14709 14733
= 21390 1
+ 70 64
+ 154 14733
+ 154 1
= 21393 21394
spec 66 1 1915
spec 65 5 21396
refl 21392
law 21398
subst 21395 64 59 21397 21399
+ 1 14733
= 21390 21401
spec 65 17 21396
refl 21389
law 21404
subst 21402 4047 70 21403 21405
subst 21391 21392 77 21400 21406
* 5 119
+ 14709 59
= 21408 21409
spec 73 17 14124
spec 21410 5 21411
subst 21388 21389 77 21407 21412
* 244 1
* 1 244
= 21414 21415
spec 66 18 1915
spec 21416 1 21417
subst 21385 21386 77 21413 21418
gen 21419
gen 21420
gen 21421
mp 81 21384 21422
intro 21423
* 17 20506
* 17 199
+ 69 21426
= 21425 21427
imp 72 21428
all 21429
* 5 9617
+ 59 21316
= 21431 21432
ind 72
* 17 9619
= 21435 1
= 69 1
+ 59 0
+ 69 0
= 21439 21362
refl 21438
law 21441
subst 21440 0 21316 21331 21442
= 1 21439
add0 59
law 21445
subst 21444 21438 59 21446 21442
subst 21437 21438 21432 21443 21447
= 21435 70
refl 21431
law 21450
subst 21449 9617 1 9623 21451
subst 21436 59 21432 21448 21452
mp 21433 21434 21453
* 118 20520
= 21455 1
* 17 9
* 118 19090
= 21458 1
+ 68 17
* 118 18
+ 21461 118
= 21462 1
+ 71 17
+ 398 154
+ 21465 118
= 21466 1
+ 70 17
+ 69 21468
+ 154 118
+ 398 21470
+ 398 1
= 21471 21472
* 118 6
= 1 21474
mulS 17 1
law 21476
refl 21426
law 21478
subst 21475 21426 21468 21477 21479
refl 21469
law 21481
subst 21473 21468 21426 21480 21482
+ 21465 1
+ 398 21394
= 21484 21485
+ 1740 5
+ 21487 1
+ 1740 8
= 21488 21489
all 21490
spec 23 69 1915
spec 21491 70 21492
spec 21486 17 21493
subst 21467 21469 21427 21483 21494
= 21462 11790
refl 21460
law 21497
subst 21496 68 71 1915 21498
subst 21463 21464 21427 21495 21499
mulS 17 8
law 21501
subst 21459 21460 21427 21500 21502
= 21455 288
addS 5 1
law 21505
refl 21425
law 21507
subst 21504 20506 9 21506 21508
subst 21456 21457 21427 21503 21509
intro 21510
gen 21511
mp 21430 21454 21512
gen 21513
gen 21514
mp 75 21424 21515
intro 21516
= 21304 18243
imp 65 21518
all 21519
= 21310 48
ind 65
= 21316 1
* 0 5
= 1 21524
spec 49 1 1915
refl 48
law 21527
subst 21525 48 0 21526 21528
subst 21523 0 48 21529 21321
mp 21521 21522 21530
= 21351 1
= 21348 1
+ 64 5
= 1 8136
spec 62 1 1915
spec 61 5 21536
refl 18243
law 21538
subst 21535 18243 21534 21537 21539
= 21348 42
refl 21346
law 21542
subst 21541 59 64 1915 21543
subst 21533 21534 18243 21540 21544
subst 21532 21346 18243 21545 21354
intro 21546
gen 21547
mp 21520 21531 21548
gen 21549
mp 67 21517 21550
intro 21551
* 6 199
+ 21304 199
= 21553 21554
imp 61 21555
all 21556
+ 21310 0
= 18366 21558
ind 61
= 18370 1
+ 21316 0
= 1 21562
add0 21310
law 21564
refl 21558
law 21566
subst 21563 21558 21310 21565 21567
subst 6863 21310 21558 21568 21324
subst 21561 0 21558 21569 18374
mp 21559 21560 21570
* 174 6
= 21572 1
+ 5652 174
= 21574 1
+ 60 6
+ 69 5
+ 21577 174
= 21578 1
+ 60 5
s 21580
+ 21577 17
s 21582
= 21583 1
+ 21346 1
s 21585
+ 21348 5
s 21587
= 21588 1
+ 21346 199
+ 21348 6
= 21591 20508
refl 21590
law 21593
subst 21592 21346 21304 21357 21594
= 1 21591
addS 21346 1
law 21597
subst 21596 21590 21586 21598 21594
subst 21589 21590 21554 21595 21599
= 21583 199
+ 21577 1
+ 21362 5
= 21602 21603
+ 495 1
+ 21472 5
= 21605 21606
all 21607
spec 29 59 1915
spec 21608 1 21609
spec 21604 5 21610
refl 21581
law 21612
subst 21601 21580 21585 21611 21613
subst 21584 21586 21554 21600 21614
addS 60 5
law 21616
subst 21579 21581 21554 21615 21617
= 21574 20512
subst 21619 58 60 1915 18496
subst 21575 21576 21554 21618 21620
mulS 6 1
law 21622
subst 21573 18494 21554 21621 21623
intro 21624
gen 21625
mp 21557 21571 21626
gen 21627
mp 63 21552 21628
intro 21629
* 51 199
= 21631 199
imp 56 21632
all 21633
* 51 0
= 21635 0
ind 56
mul0 51
law 21638
mp 21636 21637 21639
* 51 6
= 21641 1
+ 55 51
+ 1178 51
= 21644 1
+ 55 0
s 21646
+ 1178 0
s 21648
= 21649 1
subst 9633 55 1 1915 9636
= 21649 199
add0 55
law 21653
refl 21647
law 21655
subst 21652 21646 55 21654 21656
subst 21650 9607 199 21651 21657
addS 55 0
law 21659
subst 21645 21647 199 21658 21660
mulS 51 1
law 21662
subst 21642 21643 199 21661 21663
intro 21664
gen 21665
mp 21634 21640 21666
mp 57 21630 21667
intro 21668
= 14070 1
+ 21310 1
+ 21316 5
= 21672 1
= 21672 13
refl 21671
law 21675
subst 21674 21310 0 21321 21676
subst 21673 2 1 9654 21677
mulS 1 0
law 21679
subst 21670 21671 1 21678 21680
gen 21681
mp 54 21669 21682
intro 21683
* 0 199
= 21685 0
imp 49 21686
all 21687
* 0 0
= 21689 0
ind 49
mul0 0
law 21692
mp 21690 21691 21693
* 0 6
= 21695 1
+ 48 0
+ 21524 0
= 21698 1
add0 48
law 21700
subst 21699 48 0 1915 21701
mulS 0 1
law 21703
subst 21696 21697 0 21702 21704
intro 21705
gen 21706
mp 21688 21694 21707
mp 50 21684 21708
intro 21709
= 119 25
imp 21711 2728
= 134 8
imp 21713 7967
all 21714
spec 40 17 1915
spec 21715 5 21716
spec 21712 1 21717
= 141 1
= 20568 1
spec 14 5 9612
subst 21720 13 8 21721 1915
subst 21719 42 8 21722 20604
mp 36 21718 21723
intro 21724
gen 21725
gen 21726
gen 21727
mp 47 21710 21728
intro 21729
+ 17 199
= 21731 20506
imp 21732 37
imp 38 21733
all 21734
= 9619 9617
imp 21736 110
ind 38
subst 21263 9617 1 9623 1915
subst 257 9619 1 21739 20525
intro 21740
mp 21737 21738 21741
= 20563 9
inj 25 8
law 21744
+ 118 6
= 21746 1
subst 21747 20506 9 21506 1915
= 1 21746
addS 17 1
law 21750
refl 21731
law 21752
subst 21749 21731 20563 21751 21753
subst 20566 21731 9 21748 21754
mp 21743 21745 21755
mp 36 1915 21756
intro 21757
intro 21758
gen 21759
mp 21735 21742 21760
gen 21761
gen 21762
mp 41 21730 21763
intro 21764
+ 118 18
= 21766 1
+ 244 5
= 21768 1
+ 14028 1
+ 19444 1
= 21771 14779
spec 13976 17 13977
spec 21772 1 21773
= 21768 13
spec 11791 5 11792
refl 19
law 21777
subst 21775 18 14028 21776 21778
subst 21769 21770 31 21774 21779
= 1 21768
= 19137 14778
spec 14803 5 14804
spec 21782 1 21783
subst 21781 19 20 21784 21778
subst 21767 19 31 21780 21785
gen 21786
gen 21787
gen 21788
mp 35 21765 21789
intro 21790
+ 17 13
+ 141 17
= 1 21793
spec 14803 1 14804
spec 13975 5 21795
refl 26
law 21797
subst 21794 26 21792 21796 21798
= 21766 119
refl 20
law 21801
subst 21800 8 13 14287 21802
subst 21767 21792 26 21799 21803
subst 21769 20 26 21804 21784
gen 21805
gen 21806
gen 21807
mp 30 21791 21808
intro 21809
+ 18 199
+ 17 20506
= 21811 21812
imp 21 21813
all 21814
+ 8 0
+ 5 9617
= 21816 21817
ind 21
+ 18 0
= 21820 1
= 18 25
= 1 9619
refl 9617
law 21824
subst 21823 9617 1 9623 21825
subst 21822 1 9617 21826 19032
add0 8
law 21828
subst 21821 8 21817 21827 21829
mp 21818 21819 21830
+ 244 6
= 21832 1
s 19
s 21768
= 21835 1
s 20
s 21766
= 21838 1
+ 17 9
+ 118 19090
= 21841 119
= 1 20520
subst 21843 20506 9 21506 20536
refl 21840
law 21845
subst 21842 9 20506 21844 21846
= 1 21841
addS 17 8
law 21849
subst 21848 21840 21837 21850 21846
subst 21839 21840 21812 21847 21851
= 21835 199
refl 21834
law 21854
subst 21853 19 20 1915 21855
subst 21836 21837 21812 21852 21856
addS 18 1
law 21858
subst 21833 21834 21812 21857 21859
intro 21860
gen 21861
mp 21815 21831 21862
gen 21863
gen 21864
mp 24 21810 21865
intro 21866
= 20506 16657
imp 14 21868
all 21869
= 9617 2
ind 14
+ 0 5
= 1 21873
refl 2
law 21875
subst 21874 2 1 9654 21876
subst 21261 1 2 21877 9623
mp 21871 21872 21878
= 19090 1
s 13
= 1 16660
spec 11 1 1915
spec 10 5 21883
subst 21882 16657 21881 21884 16711
= 19090 199
refl 9
law 21887
subst 21886 8 13 1915 21888
subst 21880 21881 16657 21885 21889
subst 20521 9 16657 21890 21506
intro 21891
gen 21892
mp 21870 21879 21893
gen 21894
mp 16 21867 21895
intro 21896
+ 6 199
s 20506
= 21898 21899
imp 10 21900
all 21901
+ 199 0
= 21903 9618
ind 10
+ 6 0
= 21906 1
subst 20459 1 9617 21826 20482
add0 199
law 21909
subst 21907 199 9618 21908 21910
mp 21904 21905 21911
+ 174 6
= 21913 1
s 7
s 16663
= 21916 1
s 9
s 19090
= 21919 199
refl 21918
law 21921
subst 21920 9 20506 21844 21922
= 21916 199
refl 21915
law 21925
subst 21924 7 9 1915 21926
subst 21917 21918 21899 21923 21927
addS 6 1
law 21929
subst 21914 21915 21899 21928 21930
intro 21931
gen 21932
mp 21902 21912 21933
gen 21934
mp 12 21897 21935
intro 21936
+ 0 199
= 21938 199
imp 3 21939
all 21940
+ 0 0
= 21942 0
ind 3
add0 0
law 21945
mp 21943 21944 21946
+ 0 6
= 21948 1
s 2
s 21873
= 21951 199
refl 21950
law 21953
subst 21952 2 1 1915 21954
addS 0 1
law 21956
subst 21949 21950 199 21955 21957
intro 21958
gen 21959
mp 21941 21947 21960
mp 4 21937 21961"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 4 result14 bodyOk)))))))))))))))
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
