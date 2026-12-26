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
v n3
s 22
+ 23 2
v n4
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
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n9
s 68
+ 69 2
= 70 45
imp 71 8
all 72
imp 73 8
= 4 0
imp 74 75
+ 45 2
= 77 68
imp 78 8
all 79
imp 80 8
v n8
+ 82 22
v n12
= 83 84
s 1
+ 86 2
= 87 6
imp 88 8
all 89
imp 90 8
+ 13 1
= 12 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
v n17
= 52 100
imp 101 8
all 102
imp 103 8
* 51 22
s 105
= 44 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 4
= 25 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
* 51 4
s 120
+ 121 2
s 51
* 123 22
s 124
= 122 125
imp 126 8
all 127
imp 128 8
* 2 125
+ 130 120
= 25 131
imp 132 8
all 133
imp 134 8
imp 135 8
imp 129 136
imp 137 8
imp 119 138
imp 104 139
all 140
all 141
+ 46 2
v n15
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 45
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 142 161
imp 162 8
imp 163 8
imp 99 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n13
= 52 173
imp 174 8
all 175
imp 176 8
imp 177 139
all 178
all 179
+ 26 2
v n11
s 182
* 183 4
s 184
= 181 185
imp 186 8
all 187
imp 188 8
* 2 185
+ 190 25
= 12 191
imp 192 8
all 193
imp 194 8
imp 195 8
imp 189 196
imp 197 8
imp 198 8
imp 180 199
imp 200 8
imp 201 8
imp 99 202
imp 203 8
imp 204 8
all 205
imp 206 8
imp 207 8
all 208
imp 209 8
= 52 82
imp 211 8
all 212
imp 213 8
imp 214 139
all 215
all 216
v n6
s 218
* 219 4
s 220
= 24 221
imp 222 8
all 223
imp 224 8
* 2 221
+ 226 22
= 12 227
imp 228 8
all 229
imp 230 8
imp 231 8
imp 225 232
imp 233 8
imp 234 8
imp 217 235
imp 236 8
imp 237 8
imp 99 238
imp 239 8
imp 240 8
all 241
imp 242 8
imp 243 8
all 244
imp 245 8
* 4 2
* 247 45
= 248 12
imp 249 8
imp 246 250
imp 251 8
imp 252 8
imp 210 253
imp 254 8
imp 255 8
imp 172 256
imp 257 8
imp 258 8
imp 85 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 81 273
imp 274 8
imp 76 275
imp 276 8
= 52 68
imp 278 8
all 279
imp 280 8
v n14
* 4 282
s 283
+ 284 2
= 285 125
imp 286 8
all 287
imp 288 8
+ 130 283
= 25 290
imp 291 8
all 292
imp 293 8
imp 294 8
imp 289 295
imp 296 8
imp 119 297
imp 281 298
all 299
all 300
v n7
s 302
* 303 4
s 304
= 24 305
imp 306 8
all 307
imp 308 8
* 2 305
+ 310 22
= 12 311
imp 312 8
all 313
imp 314 8
imp 315 8
imp 309 316
imp 317 8
imp 318 8
imp 301 319
imp 320 8
imp 321 8
imp 99 322
imp 323 8
imp 324 8
all 325
imp 326 8
imp 327 8
all 328
imp 329 8
= 12 247
imp 331 8
imp 330 332
imp 333 8
imp 334 8
imp 277 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 340 8
all 341
imp 342 8
+ 12 4
s 344
+ 345 2
s 23
* 347 25
s 348
= 346 349
imp 350 8
all 351
imp 352 8
* 2 349
+ 354 344
= 45 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 353 360
imp 361 8
imp 362 8
imp 343 363
imp 364 8
imp 365 8
imp 67 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 50 374
all 375
imp 376 8
imp 42 377
imp 378 8
imp 379 8
imp 21 380
imp 381 8
imp 382 8
all 383
imp 384 8
imp 385 8
all 386
imp 387 8
= 52 218
imp 389 8
all 390
imp 391 8
* 4 303
s 393
+ 394 2
= 395 125
imp 396 8
all 397
imp 398 8
+ 130 393
= 25 400
imp 401 8
all 402
imp 403 8
imp 404 8
imp 399 405
imp 406 8
imp 119 407
imp 392 408
all 409
all 410
* 26 4
s 412
= 24 413
imp 414 8
all 415
imp 416 8
* 2 413
+ 418 22
= 12 419
imp 420 8
all 421
imp 422 8
imp 423 8
imp 417 424
imp 425 8
imp 426 8
imp 411 427
imp 428 8
imp 429 8
imp 99 430
imp 431 8
imp 432 8
all 433
imp 434 8
imp 435 8
all 436
imp 437 8
imp 388 438
all 439
all 440
all 441
= 87 22
imp 443 8
all 444
imp 445 8
= 247 25
imp 447 8
all 448
imp 449 8
= 2 1
imp 451 8
= 2 22
imp 452 453
imp 450 454
all 455
imp 456 8
imp 446 457
imp 458 8
s 86
+ 460 2
= 461 22
imp 462 8
all 463
imp 464 8
* 22 2
= 466 12
imp 467 8
all 468
imp 469 8
= 52 302
imp 471 8
all 472
imp 473 8
* 4 219
s 475
+ 476 2
= 477 125
imp 478 8
all 479
imp 480 8
+ 130 475
= 25 482
imp 483 8
all 484
imp 485 8
imp 486 8
imp 481 487
imp 488 8
imp 119 489
imp 474 490
all 491
all 492
* 46 4
s 494
= 24 495
imp 496 8
all 497
imp 498 8
* 2 495
+ 500 22
= 12 501
imp 502 8
all 503
imp 504 8
imp 505 8
imp 499 506
imp 507 8
imp 508 8
imp 493 509
imp 510 8
imp 511 8
imp 99 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 8
all 518
imp 519 8
* 22 12
+ 1 521
* 22 22
* 523 12
* 524 2
+ 522 525
= 4 526
imp 527 8
all 528
imp 529 8
imp 520 530
imp 470 531
imp 465 532
imp 459 533
all 534
all 535
all 536
imp 442 537"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
* 51 5
s 252
= 246 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 0
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
= 7 0
imp 267 89
all 268
imp 269 89
s 127
* 271 142
s 272
= 184 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 17
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n9
s 288
+ 289 1
= 290 278
imp 291 89
all 292
imp 293 89
= 5 0
imp 294 295
+ 278 1
= 297 288
imp 298 89
all 299
imp 300 89
v n8
+ 302 127
v n12
= 303 304
s 51
+ 306 1
= 307 253
imp 308 89
all 309
imp 310 89
+ 258 51
= 17 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 311 317
imp 318 89
v n17
= 184 320
imp 321 89
all 322
imp 323 89
* 183 127
s 325
= 7 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 5
= 142 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
* 183 5
s 340
+ 341 1
s 183
* 343 127
s 344
= 342 345
imp 346 89
all 347
imp 348 89
* 1 345
+ 350 340
= 142 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
imp 339 358
imp 324 359
all 360
all 361
s 278
+ 363 1
v n15
s 365
* 366 5
s 367
= 364 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 278
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 381 89
imp 362 382
imp 383 89
imp 384 89
imp 319 385
imp 386 89
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
v n13
= 184 394
imp 395 89
all 396
imp 397 89
imp 398 359
all 399
all 400
s 142
+ 402 1
v n11
s 404
* 405 5
s 406
= 403 407
imp 408 89
all 409
imp 410 89
* 1 407
+ 412 142
= 17 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 420 89
imp 401 421
imp 422 89
imp 423 89
imp 319 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 429 89
all 430
imp 431 89
= 184 302
imp 433 89
all 434
imp 435 89
imp 436 359
all 437
all 438
+ 271 1
v n6
s 441
* 442 5
s 443
= 440 444
imp 445 89
all 446
imp 447 89
* 1 444
+ 449 127
= 17 450
imp 451 89
all 452
imp 453 89
imp 454 89
imp 448 455
imp 456 89
imp 457 89
imp 439 458
imp 459 89
imp 460 89
imp 319 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 89
all 467
imp 468 89
* 59 278
= 470 17
imp 471 89
imp 469 472
imp 473 89
imp 474 89
imp 432 475
imp 476 89
imp 477 89
imp 393 478
imp 479 89
imp 480 89
imp 305 481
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
imp 301 495
imp 496 89
imp 296 497
imp 498 89
= 184 288
imp 500 89
all 501
imp 502 89
* 5 304
s 504
+ 505 1
= 506 345
imp 507 89
all 508
imp 509 89
+ 350 504
= 142 511
imp 512 89
all 513
imp 514 89
imp 515 89
imp 510 516
imp 517 89
imp 339 518
imp 503 519
all 520
all 521
v n7
s 523
* 524 5
s 525
= 440 526
imp 527 89
all 528
imp 529 89
* 1 526
+ 531 127
= 17 532
imp 533 89
all 534
imp 535 89
imp 536 89
imp 530 537
imp 538 89
imp 539 89
imp 522 540
imp 541 89
imp 542 89
imp 319 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
= 17 59
imp 552 89
imp 551 553
imp 554 89
imp 555 89
imp 499 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
s 18
+ 565 1
s 271
* 567 142
s 568
= 566 569
imp 570 89
all 571
imp 572 89
* 1 569
+ 574 18
= 278 575
imp 576 89
all 577
imp 578 89
imp 579 89
imp 573 580
imp 581 89
imp 582 89
imp 564 583
imp 584 89
imp 585 89
imp 287 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 270 594
all 595
imp 596 89
imp 266 597
imp 598 89
imp 599 89
imp 266 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
= 0 0
imp 201 611
+ 142 127
= 613 278
v n10
= 184 615
imp 616 89
all 617
imp 618 89
imp 619 359
all 620
all 621
s 302
* 623 5
s 624
= 364 625
imp 626 89
all 627
imp 628 89
* 1 625
+ 630 278
= 17 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
imp 638 89
imp 622 639
imp 640 89
imp 641 89
imp 319 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 503 359
all 651
all 652
= 403 526
imp 654 89
all 655
imp 656 89
+ 531 142
= 17 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 665 89
imp 653 666
imp 667 89
imp 668 89
imp 319 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
* 59 0
= 678 17
imp 679 89
imp 469 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 89
imp 650 686
imp 687 89
imp 688 89
imp 614 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
imp 219 703
imp 704 89
imp 612 705
imp 706 89
imp 201 707
all 708
all 709
= 184 0
imp 711 89
all 712
imp 713 89
imp 714 359
all 715
all 716
imp 319 89
imp 717 718
imp 719 89
imp 720 89
imp 319 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
= 246 17
imp 730 89
all 731
imp 732 89
= 246 5
imp 734 89
all 735
imp 736 89
= 246 69
imp 738 89
all 739
imp 740 89
imp 737 741
imp 733 742
all 743
all 744
* 127 1
= 746 17
imp 747 89
all 748
imp 749 89
= 746 69
imp 751 89
all 752
imp 753 89
imp 750 754
all 755
all 756
all 757
imp 188 123
all 759
all 760
= 25 69
imp 762 89
all 763
imp 764 89
imp 737 765
all 766
all 767
= 8 127
imp 769 89
all 770
imp 771 89
= 59 17
imp 773 89
all 774
imp 775 89
imp 772 776
imp 737 777
all 778
imp 136 89
imp 779 780
imp 781 89
imp 782 89
imp 737 783
imp 784 89
imp 785 89
all 786
imp 787 89
all 788
all 789
= 7 271
imp 791 89
all 792
imp 793 89
* 271 1
+ 795 5
= 796 17
imp 797 89
all 798
imp 799 89
imp 800 89
imp 794 801
imp 802 89
imp 803 89
all 804
imp 805 89
all 806
all 807
* 326 1
+ 809 5
= 810 142
imp 811 89
all 812
imp 813 89
imp 814 89
imp 330 815
imp 816 89
imp 817 339
all 818
all 819
all 820
all 821
imp 339 89
all 823
imp 824 89
all 825
all 826
all 827
imp 737 212
all 829
* 5 5
* 5 831
s 832
= 58 833
imp 834 89
all 835
imp 836 89
imp 737 837
all 838
* 127 17
* 840 59
* 163 70
= 841 842
all 843
all 844
all 845
all 846
= 246 142
imp 848 89
all 849
imp 850 89
= 8 142
imp 852 89
all 853
imp 854 89
= 59 278
imp 856 89
all 857
imp 858 89
imp 855 859
imp 737 860
all 861
= 25 127
imp 863 89
all 864
imp 865 89
= 7 17
imp 867 89
all 868
imp 869 89
* 183 278
s 871
* 872 5
* 271 278
s 874
* 875 1
s 876
= 873 877
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 870 884
imp 866 885
imp 862 886
imp 851 887
all 888
all 889
all 890
all 891
s 70
* 5 893
+ 894 1
* 17 895
s 896
s 69
* 898 893
= 897 899
all 900
all 901
all 902
= 59 127
imp 904 89
all 905
imp 906 89
imp 219 907
imp 737 908
all 909
= 7 127
imp 911 89
all 912
imp 913 89
* 6 142
s 915
* 916 1
* 273 17
s 918
= 917 919
imp 920 89
all 921
imp 922 89
imp 914 923
all 924
imp 925 89
all 926
imp 927 89
imp 910 928
imp 733 929
all 930
all 931
s 795
+ 840 5
* 933 934
+ 17 935
* 1 934
+ 937 17
* 938 271
+ 939 5
= 936 940
all 941
all 942
all 943
all 944
* 273 1
= 946 5
imp 947 89
all 948
imp 949 89
+ 278 5
= 951 280
imp 952 89
all 953
imp 954 89
imp 955 89
imp 277 956
imp 957 89
imp 950 958
imp 287 959
all 960
all 961
all 962
all 963
all 964
= 246 127
imp 966 89
all 967
imp 968 89
= 59 142
imp 970 89
all 971
imp 972 89
imp 772 973
imp 737 974
all 975
= 5 280
imp 977 89
all 978
imp 979 89
imp 980 89
imp 277 981
imp 982 89
= 184 278
imp 984 89
all 985
imp 986 89
* 183 441
s 988
= 7 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 5
= 523 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
= 127 995
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 993 1007
imp 1008 89
imp 1002 1009
imp 987 1010
all 1011
all 1012
imp 1013 89
imp 983 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 772 1019
imp 976 1020
imp 969 1021
all 1022
all 1023
all 1024
all 1025
imp 339 855
all 1027
all 1028
all 1029
all 1030
imp 215 870
all 1032
all 1033
= 403 363
imp 1035 89
all 1036
imp 1037 89
* 402 5
+ 1039 127
= 1040 278
* 402 1
+ 1042 17
= 1043 278
imp 1044 219
imp 1041 1045
imp 1038 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
= 184 271
imp 1054 89
all 1055
imp 1056 89
+ 795 17
= 1058 142
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
= 796 142
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 794 1070
imp 1071 89
imp 1072 119
imp 1065 1073
all 1074
all 1075
all 1076
all 1077
imp 339 817
all 1079
all 1080
all 1081
all 1082
= 7 273
imp 1084 89
all 1085
imp 1086 89
+ 279 5
= 278 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 1095 119
imp 287 1096
all 1097
all 1098
all 1099
all 1100
all 1101
= 143 5
imp 1103 89
all 1104
imp 1105 89
* 183 142
s 1107
= 7 1108
imp 1109 89
all 1110
imp 1111 89
* 1 1108
+ 1113 5
= 127 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1112 1119
imp 1120 89
imp 1002 1121
imp 987 1122
all 1123
all 1124
imp 1125 89
all 1126
imp 1127 89
imp 1106 1128
imp 779 1129
imp 737 1130
all 1131
all 1132
all 1133
all 1134
s 1039
= 440 1136
imp 1137 89
all 1138
imp 1139 89
* 1 1136
+ 1141 127
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1140 1147
imp 1148 89
= 184 441
imp 1150 89
all 1151
imp 1152 89
* 183 523
s 1154
= 7 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 5
= 302 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 339
imp 1153 1169
all 1170
all 1171
imp 1172 89
imp 1149 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
all 1181
all 1182
all 1183
all 1184
* 183 302
s 1186
= 7 1187
imp 1188 89
all 1189
imp 1190 89
* 1 1187
+ 1192 5
= 288 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1191 1198
imp 1199 89
imp 1200 1002
imp 987 1201
all 1202
all 1203
= 184 127
imp 1205 89
all 1206
imp 1207 89
= 278 1114
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1112 1213
imp 1214 89
imp 1215 1002
imp 1208 1216
imp 1204 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
imp 1153 359
all 1226
all 1227
imp 1149 89
imp 1228 1229
imp 1230 89
imp 1231 89
imp 319 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
= 184 442
imp 1241 89
all 1242
imp 1243 89
imp 1244 359
all 1245
all 1246
* 402 127
s 1248
+ 1249 1
s 402
* 1251 5
s 1252
= 1250 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 1248
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 89
imp 1247 1267
imp 1268 89
imp 1269 89
imp 319 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1240 1278
all 1279
all 1280
imp 1240 89
all 1282
imp 1283 89
all 1284
+ 278 127
= 1286 441
= 184 404
imp 1288 89
all 1289
imp 1290 89
imp 1291 359
all 1292
all 1293
* 289 5
s 1295
= 364 1296
imp 1297 89
all 1298
imp 1299 89
* 1 1296
+ 1301 278
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1300 1307
imp 1308 89
imp 1309 89
imp 1294 1310
imp 1311 89
imp 1312 89
imp 319 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
= 403 625
imp 1322 89
all 1323
imp 1324 89
+ 630 142
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 89
imp 622 1334
imp 1335 89
imp 1336 89
imp 319 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
* 59 142
= 1346 17
+ 524 1
= 1348 441
imp 1349 89
all 1350
imp 1351 89
= 142 0
imp 1352 1353
+ 441 1
= 1355 523
imp 1356 89
all 1357
imp 1358 89
+ 288 127
= 1360 615
= 184 365
imp 1362 89
all 1363
imp 1364 89
imp 1365 359
all 1366
all 1367
s 394
* 1369 5
s 1370
= 364 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 278
= 17 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
imp 1384 89
imp 1368 1385
imp 1386 89
imp 1387 89
imp 319 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
v n14
= 184 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 359
all 1402
all 1403
s 304
* 1405 5
s 1406
= 403 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 142
= 17 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
imp 1420 89
imp 1404 1421
imp 1422 89
imp 1423 89
imp 319 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
* 59 302
= 1433 17
imp 1434 89
imp 469 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1396 1441
imp 1442 89
imp 1443 89
imp 1361 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1359 1458
imp 1459 89
imp 1354 1460
imp 1461 89
imp 1347 1462
imp 469 1463
imp 1345 1464
imp 1321 1465
imp 1287 1466
all 1467
all 1468
all 1469
all 1470
all 1471
all 1472
all 1473
= 51 0
imp 270 1475
+ 0 127
= 1477 142
= 364 526
imp 1479 89
all 1480
imp 1481 89
+ 531 278
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 1490 89
imp 653 1491
imp 1492 89
imp 1493 89
imp 319 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
= 403 253
imp 1503 89
all 1504
imp 1505 89
+ 258 142
= 17 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1506 1512
imp 1513 89
imp 1514 89
imp 717 1515
imp 1516 89
imp 1517 89
imp 319 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
* 59 51
= 1527 17
imp 1528 89
imp 469 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 1534 89
imp 1502 1535
imp 1536 89
imp 1537 89
imp 1478 1538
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
imp 112 1552
imp 1553 89
imp 1476 1554
imp 1555 89
all 1556
imp 201 89
imp 1558 219
all 1559
all 1560
= 440 253
imp 1562 89
all 1563
imp 1564 89
+ 258 127
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
imp 717 1574
imp 1575 89
imp 1576 89
imp 319 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 1 51
imp 1585 1586
all 1587
= 440 1253
imp 1589 89
all 1590
imp 1591 89
+ 1258 127
= 17 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
imp 1600 89
imp 1247 1601
imp 1602 89
imp 1603 89
imp 319 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
= 184 523
imp 1613 89
all 1614
imp 1615 89
imp 1616 359
all 1617
all 1618
* 363 5
s 1620
= 440 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 127
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1619 1635
imp 1636 89
imp 1637 89
imp 319 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
* 183 1
= 5 1647
imp 1648 89
imp 1646 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1612 1654
all 1655
all 1656
= 403 1621
imp 1658 89
all 1659
imp 1660 89
+ 1626 142
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1669 89
imp 1619 1670
imp 1671 89
imp 1672 89
imp 319 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1646 119
imp 1681 1682
all 1683
all 1684
all 1685
imp 469 1347
imp 1345 1687
imp 1321 1688
imp 1287 1689
imp 1462 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
+ 271 17
= 1699 142
= 364 142
imp 1701 89
all 1702
imp 1703 89
imp 1704 295
= 143 278
imp 1706 89
all 1707
imp 1708 89
+ 523 127
= 1710 302
= 364 407
imp 1712 89
all 1713
imp 1714 89
+ 412 278
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 1723 89
imp 401 1724
imp 1725 89
imp 1726 89
imp 319 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
= 184 304
imp 1736 89
all 1737
imp 1738 89
imp 1739 359
all 1740
all 1741
s 615
* 1743 5
s 1744
= 403 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 142
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1742 1759
imp 1760 89
imp 1761 89
imp 319 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 475
imp 1771 89
imp 1772 89
imp 1735 1773
imp 1774 89
imp 1775 89
imp 1711 1776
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
imp 1787 89
all 1788
imp 1789 89
imp 1709 1790
imp 1791 89
imp 1705 1792
imp 1793 89
= 364 402
imp 1795 89
all 1796
imp 1797 89
imp 1798 206
= 403 278
imp 1800 89
all 1801
imp 1802 89
+ 524 127
= 1804 302
= 184 1405
imp 1806 89
all 1807
imp 1808 89
imp 1809 359
all 1810
all 1811
s 1743
* 1813 5
s 1814
= 403 1815
imp 1816 89
all 1817
imp 1818 89
* 1 1815
+ 1820 142
= 17 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1819 1826
imp 1827 89
imp 1828 89
imp 1812 1829
imp 1830 89
imp 1831 89
imp 319 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1347 89
imp 469 1841
imp 1842 89
imp 1843 89
imp 1840 1844
imp 1845 89
imp 1846 89
imp 1735 1847
imp 1848 89
imp 1849 89
imp 1805 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1803 1864
imp 1865 89
imp 1799 1866
imp 1867 89
s 363
+ 1869 1
= 1870 402
imp 1871 89
all 1872
imp 1873 89
imp 1874 231
= 1804 623
= 184 1369
imp 1877 89
all 1878
imp 1879 89
imp 1880 359
all 1881
all 1882
s 405
* 1884 5
s 1885
= 364 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 278
= 17 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1899 89
imp 1883 1900
imp 1901 89
imp 1902 89
imp 319 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
+ 278 142
* 59 1912
= 1913 17
imp 1914 89
imp 469 1915
imp 1916 89
imp 1917 89
imp 1840 1918
imp 1919 89
imp 1920 89
imp 1911 1921
imp 1922 89
imp 1923 89
imp 1876 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1038 1938
imp 1939 89
imp 1875 1940
imp 1941 89
imp 1868 1942
imp 1794 1943
imp 1700 1944
all 1945
all 1946
all 1947
all 1948
all 1949
imp 1240 737
all 1951
all 1952
= 440 17
imp 1954 89
all 1955
imp 1956 89
imp 1957 206
imp 1345 1844
imp 1959 89
imp 1960 89
imp 1321 1961
imp 1962 89
imp 1963 89
imp 1287 1964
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
imp 866 1978
imp 1979 89
imp 1958 1980
imp 1981 89
imp 1982 206
imp 1957 1983
all 1984
all 1985
all 1986
= 403 127
imp 1988 89
all 1989
imp 1990 89
imp 1991 295
= 128 142
imp 1993 89
all 1994
imp 1995 89
+ 441 127
= 1997 523
= 364 1745
imp 1999 89
all 2000
imp 2001 89
+ 1750 278
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 2010 89
imp 1742 2011
imp 2012 89
imp 2013 89
imp 319 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 403 1296
imp 2023 89
all 2024
imp 2025 89
+ 1301 142
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2026 2032
imp 2033 89
imp 2034 89
imp 1294 2035
imp 2036 89
imp 2037 89
imp 319 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 475
imp 2047 89
imp 2048 89
imp 2022 2049
imp 2050 89
imp 2051 89
imp 1998 2052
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
imp 2063 89
all 2064
imp 2065 89
imp 1996 2066
imp 2067 89
imp 1992 2068
imp 2069 89
imp 1991 206
imp 2046 1844
imp 2072 89
imp 2073 89
imp 2022 2074
imp 2075 89
imp 2076 89
imp 1998 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 1996 2091
imp 2092 89
imp 2071 2093
imp 2094 89
imp 2095 119
imp 2070 2096
all 2097
all 2098
all 2099
all 2100
imp 195 1475
= 613 142
imp 677 1532
imp 2104 89
imp 2105 89
imp 1502 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
imp 2111 89
all 2112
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
imp 107 2123
imp 2124 89
imp 2102 2125
imp 2126 89
all 2127
= 403 271
imp 2129 89
all 2130
imp 2131 89
imp 2132 206
= 440 142
imp 2134 89
all 2135
imp 2136 89
+ 442 127
= 2138 523
= 184 405
imp 2140 89
all 2141
imp 2142 89
imp 2143 359
all 2144
all 2145
s 289
* 2147 5
s 2148
= 403 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 142
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
imp 2162 89
imp 2146 2163
imp 2164 89
imp 2165 89
imp 319 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1844
imp 2175 89
imp 2176 89
imp 2022 2177
imp 2178 89
imp 2179 89
imp 2139 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2137 2194
imp 2195 89
imp 2133 2196
imp 2197 89
+ 1251 1
= 2199 271
imp 2200 89
all 2201
imp 2202 89
imp 2203 231
= 440 402
imp 2205 89
all 2206
imp 2207 89
= 2138 524
= 364 1815
imp 2210 89
all 2211
imp 2212 89
+ 1820 278
= 17 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2221 89
imp 1812 2222
imp 2223 89
imp 2224 89
imp 319 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2174 1918
imp 2234 89
imp 2235 89
imp 2233 2236
imp 2237 89
imp 2238 89
imp 2209 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2208 2253
imp 2254 89
imp 2204 2255
imp 2256 89
imp 2198 2257
imp 2070 2258
all 2259
all 2260
all 2261
all 2262
imp 1982 89
all 2264
imp 2265 89
all 2266
all 2267
* 5 278
s 2269
+ 2270 1
= 2271 345
imp 2272 89
all 2273
imp 2274 89
+ 350 2269
= 142 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
imp 339 2283
imp 714 2284
all 2285
all 2286
imp 2287 718
imp 2288 89
imp 2289 89
imp 319 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
all 2298
* 5 523
s 2300
+ 2301 1
= 2302 345
imp 2303 89
all 2304
imp 2305 89
+ 350 2300
= 142 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 339 2314
imp 1153 2315
all 2316
all 2317
imp 2318 1229
imp 2319 89
imp 2320 89
imp 319 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 1244 2315
all 2330
all 2331
* 127 278
s 2333
+ 2334 1
= 2335 1253
imp 2336 89
all 2337
imp 2338 89
+ 1258 2333
= 17 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2339 2345
imp 2346 89
imp 2347 89
imp 2332 2348
imp 2349 89
imp 2350 89
imp 319 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2329 2359
all 2360
all 2361
all 2362
imp 2329 89
all 2364
imp 2365 89
all 2366
all 2367
= 7 441
imp 2369 89
all 2370
imp 2371 89
+ 1405 1
= 2373 278
imp 2374 89
all 2375
imp 2376 89
imp 2377 295
= 297 304
imp 2379 89
all 2380
imp 2381 89
= 303 365
v n20
= 184 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 359
all 2389
all 2390
v n18
s 2392
* 2393 5
s 2394
= 364 2395
imp 2396 89
all 2397
imp 2398 89
* 1 2395
+ 2400 278
= 17 2401
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2399 2406
imp 2407 89
imp 2408 89
imp 2391 2409
imp 2410 89
imp 2411 89
imp 319 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 478
imp 2421 89
imp 2422 89
imp 2383 2423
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
imp 2382 2437
imp 2438 89
imp 2378 2439
imp 2440 89
* 5 365
s 2442
+ 2443 1
= 2444 345
imp 2445 89
all 2446
imp 2447 89
+ 350 2442
= 142 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2448 2454
imp 2455 89
imp 339 2456
imp 503 2457
all 2458
all 2459
imp 2460 540
imp 2461 89
imp 2462 89
imp 319 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 553
imp 2472 89
imp 2473 89
imp 2441 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 583
imp 2483 89
imp 2484 89
imp 287 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2372 2493
all 2494
imp 2495 89
imp 1669 2496
imp 2497 89
imp 2498 89
imp 266 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
= 1348 278
imp 2508 89
all 2509
imp 2510 89
imp 2511 295
= 297 523
imp 2513 89
all 2514
imp 2515 89
= 303 615
imp 1396 478
imp 2518 89
imp 2519 89
imp 2517 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2516 2534
imp 2535 89
imp 2512 2536
imp 2537 89
* 5 615
s 2539
+ 2540 1
= 2541 345
imp 2542 89
all 2543
imp 2544 89
+ 350 2539
= 142 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 339 2553
imp 503 2554
all 2555
all 2556
imp 2557 540
imp 2558 89
imp 2559 89
imp 319 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 553
imp 2569 89
imp 2570 89
imp 2538 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
s 613
+ 2580 1
* 1869 5
s 2582
= 2581 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 613
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
= 7 442
imp 2597 89
all 2598
imp 2599 89
imp 2600 2493
all 2601
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 266 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2579 2614
imp 2507 2615
all 2616
all 2617
all 2618
all 2619
all 2620
= 7 278
imp 2622 89
all 2623
imp 2624 89
+ 405 1
= 2626 278
imp 2627 89
all 2628
imp 2629 89
imp 2630 295
= 297 404
imp 2632 89
all 2633
imp 2634 89
= 303 1397
v n19
= 184 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 359
all 2642
all 2643
s 320
* 2645 5
s 2646
= 364 2647
imp 2648 89
all 2649
imp 2650 89
* 1 2647
+ 2652 278
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2651 2658
imp 2659 89
imp 2660 89
imp 2644 2661
imp 2662 89
imp 2663 89
imp 319 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 478
imp 2673 89
imp 2674 89
imp 2636 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2635 2689
imp 2690 89
imp 2631 2691
imp 2692 89
* 5 1397
s 2694
+ 2695 1
= 2696 345
imp 2697 89
all 2698
imp 2699 89
+ 350 2694
= 142 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 339 2708
imp 503 2709
all 2710
all 2711
imp 2712 540
imp 2713 89
imp 2714 89
imp 319 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 553
imp 2724 89
imp 2725 89
imp 2693 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 583
imp 2735 89
imp 2736 89
imp 287 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2625 2745
all 2746
imp 2747 89
imp 1149 2748
imp 2749 89
imp 2750 89
imp 266 2751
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
all 2762
all 2763
all 2764
= 7 363
imp 2766 89
all 2767
imp 2768 89
imp 499 2726
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 583
imp 2778 89
imp 2779 89
imp 287 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2769 2788
all 2789
imp 2790 89
imp 1600 2791
imp 2792 89
imp 2793 89
imp 266 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
* 5 524
s 2803
+ 2804 1
= 2805 345
imp 2806 89
all 2807
imp 2808 89
+ 350 2803
= 142 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
imp 339 2817
imp 1153 2818
all 2819
all 2820
imp 2821 1229
imp 2822 89
imp 2823 89
imp 319 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2802 2832
all 2833
all 2834
all 2835
imp 2836 2835
all 2837
* 5 441
s 2839
+ 2840 1
= 2841 345
imp 2842 89
all 2843
imp 2844 89
+ 350 2839
= 142 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2845 2851
imp 2852 89
imp 339 2853
imp 714 2854
all 2855
all 2856
imp 2857 1574
imp 2858 89
imp 2859 89
imp 319 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 1586
all 2869
all 2870
imp 2332 1601
imp 2872 89
imp 2873 89
imp 319 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
* 5 302
s 2883
+ 2884 1
= 2885 345
imp 2886 89
all 2887
imp 2888 89
+ 350 2883
= 142 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
imp 339 2897
imp 1616 2898
all 2899
all 2900
imp 2901 1635
imp 2902 89
imp 2903 89
imp 319 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
* 1 127
= 5 2913
imp 2914 89
imp 2912 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2882 2920
all 2921
all 2922
all 2923
imp 2901 1670
imp 2925 89
imp 2926 89
imp 319 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2912 119
imp 2935 2936
all 2937
all 2938
all 2939
all 2940
imp 2769 2745
all 2942
imp 2943 89
imp 1600 2944
imp 2945 89
imp 2946 89
imp 266 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 403 444
imp 2956 89
all 2957
imp 2958 89
+ 449 142
= 17 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2959 2965
imp 2966 89
= 7 523
imp 2968 89
all 2969
imp 2970 89
+ 1369 1
= 2972 278
imp 2973 89
all 2974
imp 2975 89
imp 2976 295
= 297 394
imp 2978 89
all 2979
imp 2980 89
v n16
= 303 2982
v n21
= 184 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 359
all 2989
all 2990
s 2637
* 2992 5
s 2993
= 364 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 278
= 17 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
imp 3007 89
imp 2991 3008
imp 3009 89
imp 3010 89
imp 319 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 478
imp 3020 89
imp 3021 89
imp 2983 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 2981 3036
imp 3037 89
imp 2977 3038
imp 3039 89
* 5 2982
s 3041
+ 3042 1
= 3043 345
imp 3044 89
all 3045
imp 3046 89
+ 350 3041
= 142 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3047 3053
imp 3054 89
imp 339 3055
imp 503 3056
all 3057
all 3058
imp 3059 540
imp 3060 89
imp 3061 89
imp 319 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 553
imp 3071 89
imp 3072 89
imp 3040 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 583
imp 3082 89
imp 3083 89
imp 287 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 2971 3092
all 3093
imp 3094 89
imp 2967 3095
imp 3096 89
imp 3097 89
imp 266 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
+ 623 1
= 3107 441
imp 3108 89
all 3109
imp 3110 89
imp 3111 295
= 1355 302
imp 3113 89
all 3114
imp 3115 89
= 1360 404
= 184 2982
imp 3118 89
all 3119
imp 3120 89
imp 3121 359
all 3122
all 3123
s 1397
* 3125 5
s 3126
= 364 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 278
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3124 3141
imp 3142 89
imp 3143 89
imp 319 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 1432 475
imp 3153 89
imp 3154 89
imp 3152 3155
imp 3156 89
imp 3157 89
imp 3117 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3116 3172
imp 3173 89
imp 3112 3174
imp 3175 89
* 5 404
s 3177
+ 3178 1
= 3179 345
imp 3180 89
all 3181
imp 3182 89
+ 350 3177
= 142 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
imp 339 3191
imp 619 3192
all 3193
all 3194
= 440 625
imp 3196 89
all 3197
imp 3198 89
+ 630 127
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 89
imp 3195 3208
imp 3209 89
imp 3210 89
imp 319 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 553
imp 3220 89
imp 3221 89
imp 3176 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
= 17 8
imp 3231 89
imp 3230 3232
imp 3233 89
imp 3234 89
imp 3106 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 2955 3243
all 3244
all 3245
all 3246
all 3247
+ 1743 1
= 3249 278
imp 3250 89
all 3251
imp 3252 89
imp 3253 295
= 297 615
imp 3255 89
all 3256
imp 3257 89
= 303 394
= 184 2392
imp 3260 89
all 3261
imp 3262 89
imp 3263 359
all 3264
all 3265
s 2982
* 3267 5
s 3268
= 364 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 278
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 319 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 478
imp 3295 89
imp 3296 89
imp 3259 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3258 3311
imp 3312 89
imp 3254 3313
imp 3314 89
* 5 394
s 3316
+ 3317 1
= 3318 345
imp 3319 89
all 3320
imp 3321 89
+ 350 3316
= 142 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
imp 339 3330
imp 503 3331
all 3332
all 3333
imp 3334 540
imp 3335 89
imp 3336 89
imp 319 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 553
imp 3346 89
imp 3347 89
imp 3315 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 583
imp 3357 89
imp 3358 89
imp 287 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 270 3367
all 3368
imp 3369 89
imp 1573 3370
imp 3371 89
imp 3372 89
imp 266 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 206
all 3382
all 3383
all 3384
= 364 0
imp 3386 89
all 3387
imp 3388 89
imp 3389 295
= 2 278
imp 3391 89
all 3392
imp 3393 89
= 1477 302
imp 1526 475
imp 3396 89
imp 3397 89
imp 1735 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3394 3415
imp 3416 89
imp 3390 3417
imp 3418 89
imp 714 2898
all 3420
all 3421
imp 3422 1574
imp 3423 89
imp 3424 89
imp 319 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 553
imp 3434 89
imp 3435 89
imp 3419 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 1586
all 3445
all 3446
all 3447
* 306 5
s 3449
= 440 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 127
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
= 7 51
imp 3464 89
all 3465
imp 3466 89
imp 3467 3367
all 3468
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
imp 266 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 1586
all 3482
all 3483
all 3484
imp 3467 206
+ 51 127
= 3487 142
= 184 51
imp 3489 89
all 3490
imp 3491 89
imp 3492 359
all 3493
all 3494
= 403 3450
imp 3496 89
all 3497
imp 3498 89
+ 3455 142
= 17 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3499 3505
imp 3506 89
imp 3507 89
imp 3495 3508
imp 3509 89
imp 3510 89
imp 319 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 1844
imp 3520 89
imp 3521 89
imp 1502 3522
imp 3523 89
imp 3524 89
imp 3488 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 737 3539
imp 3540 89
imp 3486 3541
imp 3542 89
all 3543
imp 3492 206
= 3487 278
imp 650 3522
imp 3547 89
imp 3548 89
imp 3546 3549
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
imp 733 3563
imp 3564 89
imp 3545 3565
imp 3566 89
= 1 5
imp 3567 3568
all 3569
all 3570
imp 3492 2284
all 3572
all 3573
imp 3463 89
imp 3574 3575
imp 3576 89
imp 3577 89
imp 319 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
all 3586
= 364 51
imp 3588 89
all 3589
imp 3590 89
imp 3591 295
= 246 278
imp 3593 89
all 3594
imp 3595 89
= 3487 302
imp 3519 475
imp 3598 89
imp 3599 89
imp 1735 3600
imp 3601 89
imp 3602 89
imp 3597 3603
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
imp 3596 3617
imp 3618 89
imp 3592 3619
imp 3620 89
imp 3492 2898
all 3622
all 3623
imp 3624 3575
imp 3625 89
imp 3626 89
imp 319 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 553
imp 3636 89
imp 3637 89
imp 3621 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
= 1 69
imp 3646 3647
all 3648
all 3649
all 3650
imp 866 216
imp 132 206
imp 3653 89
imp 3652 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
all 3659
all 3660
imp 231 89
all 3662
imp 3663 89
imp 3664 206
all 3665
imp 776 776
imp 102 3667
all 3668
imp 3669 89
imp 92 3670
imp 3671 89
imp 3672 89
imp 102 3673
imp 3674 89
all 3675
+ 69 1
= 3677 127
imp 3678 89
imp 914 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 737 3687
all 3688
all 3689
= 17 0
= 1 127
imp 3691 3692
+ 746 5
= 3694 142
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 914 3699
imp 3700 89
imp 969 3701
imp 3702 89
imp 3693 3703
imp 3704 89
imp 3681 3705
all 3706
all 3707
all 3708
all 3709
= 1 17
imp 295 3711
+ 70 5
= 3713 127
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 870 3718
imp 3719 89
imp 733 3720
imp 3721 89
imp 3712 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
all 3727
all 3728
imp 907 776
imp 973 3730
all 3731
imp 3732 89
imp 776 3733
imp 3734 89
imp 3735 89
imp 907 3736
imp 3737 89
imp 973 776
imp 907 3739
all 3740
imp 3741 89
imp 907 3742
imp 3743 89
imp 3744 89
imp 776 3745
imp 3746 89
imp 3738 3747
all 3748
all 3749
all 3750
= 746 18
imp 3752 89
all 3753
imp 3754 89
= 746 5
imp 3756 89
all 3757
imp 3758 89
imp 3755 3759
imp 750 3760
all 3761
all 3762
all 3763
imp 3755 750
imp 3759 3765
all 3766
all 3767
all 3768
+ 17 163
+ 0 746
= 3770 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
= 70 5
imp 3779 89
all 3780
imp 3781 89
imp 3778 3782
all 3783
all 3784
* 278 5
+ 142 3786
* 278 1
+ 127 3788
= 3787 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
+ 127 3786
+ 17 3788
= 3797 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
= 3787 3798
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3805 3812
imp 3796 3813
all 3814
all 3815
all 3816
all 3817
* 142 5
+ 127 3819
* 142 1
+ 17 3821
= 3820 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
+ 17 3819
+ 127 3821
= 3830 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3829 3838
all 3839
all 3840
all 3841
= 3821 127
imp 3843 89
all 3844
imp 3845 89
imp 3829 3805
imp 3846 3847
all 3848
all 3849
all 3850
all 3851
imp 3782 3778
all 3853
all 3854
imp 859 776
imp 973 3856
all 3857
imp 3858 89
imp 973 3859
imp 3860 89
imp 3861 89
imp 907 3862
imp 3863 89
imp 907 3856
all 3865
imp 3866 89
imp 973 3867
imp 3868 89
imp 3869 89
imp 776 3870
imp 3871 89
imp 3864 3872
imp 3796 3873
all 3874
all 3875
all 3876
all 3877
imp 3691 295
= 7 142
imp 3880 89
all 3881
imp 3882 89
+ 840 1
= 3884 142
imp 3885 89
imp 3883 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 969 3891
imp 3892 89
imp 3879 3893
imp 3894 89
imp 3681 3895
all 3896
all 3897
all 3898
all 3899
imp 295 206
imp 733 3684
imp 3902 89
imp 3901 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
all 3908
all 3909
= 440 278
imp 3911 89
all 3912
imp 3913 89
* 142 127
+ 3915 17
= 3916 278
imp 3917 89
imp 3914 3918
imp 3919 89
+ 3819 1
= 3921 278
imp 3922 89
imp 2625 3923
imp 3924 89
= 127 5
= 17 1
imp 3927 89
imp 3926 3928
imp 3929 89
imp 3925 3930
imp 3920 3931
all 3932
all 3933
all 3934
all 3935
all 3936
all 3937
imp 3705 3681
imp 3895 3939
imp 969 3940
all 3941
all 3942
all 3943
all 3944
imp 3705 3678
imp 3895 3946
all 3947
all 3948
all 3949
all 3950
+ 142 746
= 3770 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3724 3959
all 3960
all 3961
all 3962
= 127 0
= 5 17
imp 3964 3965
= 184 142
imp 3967 89
all 3968
imp 3969 89
+ 3821 17
= 3971 127
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
imp 851 3978
imp 3979 89
imp 3966 3980
imp 3981 89
imp 859 3739
all 3983
imp 3984 89
imp 907 3985
imp 3986 89
imp 3987 89
imp 973 3988
imp 3989 89
imp 3872 3990
imp 3982 3991
all 3992
all 3993
all 3994
all 3995
imp 3738 89
all 3997
imp 3998 89
imp 866 3999
all 4000
all 4001
all 4002
all 3999
all 4004
imp 3782 3759
imp 750 4006
all 4007
all 4008
all 4009
* 840 1
= 4011 163
imp 4012 89
all 4013
imp 4014 89
imp 3782 4015
all 4016
all 4017
all 4018
imp 3691 89
imp 4015 3782
imp 4020 4021
all 4022
all 4023
all 4024
= 746 278
imp 4026 89
all 4027
imp 4028 89
= 746 142
imp 4030 89
all 4031
imp 4032 89
= 59 441
imp 4034 89
all 4035
imp 4036 89
imp 859 973
imp 4037 4038
all 4039
imp 4040 89
imp 4033 4041
imp 4042 89
imp 4043 89
imp 4029 4044
imp 4045 89
* 17 278
= 59 4047
imp 4048 89
all 4049
imp 4050 89
* 17 142
= 59 4052
imp 4053 89
all 4054
imp 4055 89
* 17 127
= 59 4057
imp 4058 89
all 4059
imp 4060 89
imp 4056 4061
imp 4051 4062
imp 4046 4063
all 4064
all 4065
all 4066
all 4067
all 4068
imp 119 3782
all 4070
all 4071
imp 776 1586
imp 907 4073
all 4074
= 55 17
imp 4076 89
all 4077
imp 4078 89
= 59 51
imp 4080 89
all 4081
imp 4082 89
imp 776 4083
imp 907 4084
all 4085
imp 4086 89
imp 97 4087
imp 4088 89
imp 4089 89
imp 4079 4090
imp 4091 89
imp 4075 4092
all 4093
all 4094
imp 907 1586
imp 776 4096
all 4097
= 59 840
imp 4099 89
all 4100
imp 4101 89
imp 4102 907
imp 907 4102
imp 4104 89
imp 4103 4105
imp 4106 89
imp 4098 4107
all 4108
all 4109
all 4110
imp 207 123
imp 3782 4112
all 4113
all 4114
= 48 5
imp 4116 89
all 4117
imp 4118 89
imp 4119 206
all 4120
imp 776 119
imp 3782 4122
all 4123
all 4124
imp 4083 1586
all 4126
= 307 5
imp 4128 89
all 4129
imp 4130 89
imp 1586 89
imp 4132 3568
imp 776 4133
all 4134
imp 4135 89
imp 4131 4136
imp 4137 89
imp 4083 89
imp 4138 4139
all 4140
imp 973 1586
imp 776 4142
all 4143
imp 4102 776
imp 776 4102
imp 4146 89
imp 4145 4147
imp 4148 89
imp 4144 4149
all 4150
all 4151
all 4152
imp 3759 132
imp 1240 4154
all 4155
all 4156
imp 4138 4157
all 4158
imp 1240 3782
imp 733 4160
all 4161
all 4162
+ 302 441
= 184 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 359
all 4169
all 4170
+ 441 142
s 4172
* 4173 5
s 4174
= 440 4175
imp 4176 89
all 4177
imp 4178 89
* 1 4175
+ 4180 127
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
imp 4188 89
imp 4171 4189
imp 4190 89
imp 4191 89
imp 319 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 3759
all 4201
all 4202
imp 1240 4203
all 4204
all 4205
imp 2967 89
imp 439 4207
imp 4208 89
imp 4209 89
imp 319 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 1646 3782
imp 4218 4219
all 4220
all 4221
imp 123 4222
all 4223
all 4224
imp 1240 3759
all 4226
imp 123 4227
imp 733 4228
all 4229
all 4230
= 307 278
imp 4232 89
all 4233
imp 4234 89
= 1 278
imp 4132 4236
imp 4037 4237
all 4238
imp 4239 89
imp 4235 4240
imp 4241 89
= 297 17
imp 4243 89
all 4244
imp 4245 89
+ 127 17
= 4247 5
imp 3970 206
= 143 17
imp 4250 89
all 4251
imp 4252 89
= 1710 278
imp 1770 1844
imp 4255 89
imp 4256 89
imp 650 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4253 4274
imp 4275 89
imp 4249 4276
imp 4277 89
= 3788 5
imp 4279 89
all 4280
imp 4281 89
imp 4278 4282
imp 4248 4283
imp 4246 4284
imp 3914 4285
imp 1803 4286
imp 4242 4287
all 4288
all 4289
all 4290
all 4291
all 4292
= 307 127
imp 4294 89
all 4295
imp 4296 89
imp 4132 3692
imp 973 4298
all 4299
imp 4300 89
imp 4297 4301
imp 4302 89
imp 132 120
imp 866 206
imp 4305 89
imp 4304 4306
imp 4307 89
imp 4308 3883
all 4309
imp 1208 206
= 1997 278
imp 650 2074
imp 4313 89
imp 4314 89
imp 4312 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 132 4329
imp 4330 89
imp 4311 4331
imp 4332 89
= 3821 5
imp 4334 89
all 4335
imp 4336 89
imp 4333 4337
all 4338
imp 136 4339
imp 4310 4340
imp 1208 4341
imp 4303 4342
all 4343
all 4344
all 4345
= 307 17
imp 4347 89
all 4348
imp 4349 89
imp 4132 3711
imp 907 4351
all 4352
imp 4353 89
imp 4350 4354
imp 4355 89
imp 1982 3759
all 4357
imp 870 4358
imp 207 4359
imp 4356 4360
all 4361
all 4362
* 5 288
s 4364
+ 4365 1
= 4366 345
imp 4367 89
all 4368
imp 4369 89
+ 350 4364
= 142 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4370 4376
imp 4377 89
imp 339 4378
imp 1153 4379
all 4380
all 4381
imp 4382 1229
imp 4383 89
imp 4384 89
imp 319 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4168 4379
all 4394
all 4395
* 278 127
s 4397
+ 4398 1
= 4399 4175
imp 4400 89
all 4401
imp 4402 89
+ 4180 4397
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4396 4412
imp 4413 89
imp 4414 89
imp 319 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4393 4423
all 4424
all 4425
imp 2329 4426
all 4427
all 4428
all 4429
imp 436 4379
all 4431
all 4432
imp 4433 4207
imp 4434 89
imp 4435 89
imp 319 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 1616 4379
all 4445
all 4446
imp 4447 1635
imp 4448 89
imp 4449 89
imp 319 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 3782
imp 4444 4459
imp 147 4460
all 4461
all 4462
all 4463
all 4464
all 4465
= 184 306
imp 4467 89
all 4468
imp 4469 89
imp 4470 2284
all 4471
all 4472
* 127 127
s 4474
+ 4475 1
s 306
* 4477 5
s 4478
= 4476 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 4474
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
imp 4492 89
imp 4473 4493
imp 4494 89
imp 4495 89
imp 319 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
all 4504
= 307 142
imp 4506 89
all 4507
imp 4508 89
= 1 142
imp 4132 4510
imp 859 4511
all 4512
imp 4513 89
imp 4509 4514
imp 4515 89
+ 4477 1
= 4517 142
imp 4518 89
all 4519
imp 4520 89
= 25 142
imp 4522 89
all 4523
imp 4524 89
+ 442 1
= 4526 142
imp 4527 89
all 4528
imp 4529 89
imp 4530 295
= 143 441
imp 4532 89
all 4533
imp 4534 89
= 1710 288
= 364 1407
imp 4537 89
all 4538
imp 4539 89
+ 1412 278
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4548 89
imp 1404 4549
imp 4550 89
imp 4551 89
imp 319 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 1773
imp 4561 89
imp 4562 89
imp 4536 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4535 4577
imp 4578 89
imp 4531 4579
imp 4580 89
imp 4433 458
imp 4582 89
imp 4583 89
imp 319 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 553
imp 4593 89
imp 4594 89
imp 4581 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
* 142 142
* 4604 127
* 4605 1
= 4606 5
imp 4607 89
all 4608
imp 4609 89
imp 4603 4610
imp 4525 4611
imp 4350 4612
imp 3846 4613
imp 4521 4614
imp 4516 4615
all 4616
all 4617
all 4618
all 4619
= 4517 17
imp 4621 89
all 4622
imp 4623 89
+ 306 17
+ 4625 1
= 4626 402
imp 4627 89
all 4628
imp 4629 89
+ 306 142
s 4631
* 4632 5
s 4633
= 440 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 127
= 17 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
+ 306 278
= 7 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 2745
all 4653
imp 4654 89
imp 4647 4655
imp 4656 89
imp 4657 89
imp 266 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
+ 51 3915
+ 4667 4606
= 5 4668
imp 4669 89
all 4670
imp 4671 89
imp 4666 4672
imp 4630 4673
all 4674
all 4675
imp 3782 4676
imp 4624 4677
imp 4356 4678
all 4679
all 4680
= 4517 127
imp 4682 89
all 4683
imp 4684 89
* 5 442
s 4686
+ 4687 1
= 4688 345
imp 4689 89
all 4690
imp 4691 89
+ 350 4686
= 142 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 339 4700
imp 1616 4701
all 4702
all 4703
imp 4704 1635
imp 4705 89
imp 4706 89
imp 319 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
+ 51 840
* 4474 17
* 4717 1
+ 4716 4718
= 5 4719
imp 4720 89
all 4721
imp 4722 89
imp 4715 4723
imp 750 4724
imp 4685 4725
imp 4303 4726
imp 2836 4727
all 4728
all 4729
all 4730
imp 436 2818
all 4732
all 4733
imp 4734 458
imp 4735 89
imp 4736 89
imp 319 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 4672
imp 3846 4746
imp 4521 4747
imp 4516 4748
imp 2836 4749
= 4517 278
imp 4751 89
all 4752
imp 4753 89
= 3788 17
imp 4755 89
all 4756
imp 4757 89
imp 503 4701
all 4759
all 4760
imp 4761 540
imp 4762 89
imp 4763 89
imp 319 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
* 278 17
+ 51 4773
* 278 278
* 4775 17
* 4776 1
+ 4774 4777
= 5 4778
imp 4779 89
all 4780
imp 4781 89
imp 4772 4782
imp 4758 4783
imp 4754 4784
imp 4242 4785
imp 2836 4786
all 4787
hyp
spec 4730 17 4789
spec 4788 5 4790
spec 4750 1 4791
mp 2836 4792 4789
gen 4793
gen 4794
gen 4795
intro 4796
intro 4797
= 307 271
imp 4799 89
all 4800
= 128 271
imp 4802 89
all 4803
imp 4804 89
imp 1106 4131
imp 4509 4806
imp 123 4131
imp 4350 4808
all 4809
spec 140 306 4789
spec 4810 17 4811
spec 4807 183 4812
mp 4297 4789 4789
intro 4814
intro 4815
mp 4302 4789 4816
intro 4817
dne 4818
mp 4297 4813 4819
spec 117 17 4789
mp 4805 4820 4821
= 17 4668
imp 4823 89
all 4824
imp 4825 89
s 524
* 4827 5
s 4828
= 440 4829
imp 4830 89
all 4831
imp 4832 89
* 1 4829
+ 4834 127
= 17 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4833 4840
imp 4841 89
= 7 623
imp 4843 89
all 4844
imp 4845 89
imp 4846 2493
all 4847
imp 4848 89
imp 4842 4849
imp 4850 89
imp 4851 89
imp 266 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 2625 3092
all 4863
imp 4864 89
imp 1149 4865
imp 4866 89
imp 4867 89
imp 266 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
+ 3125 1
= 4880 278
imp 4881 89
all 4882
imp 4883 89
imp 4884 295
= 297 1397
imp 4886 89
all 4887
imp 4888 89
= 303 320
v n22
= 184 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 359
all 4896
all 4897
s 2384
* 4899 5
s 4900
= 364 4901
imp 4902 89
all 4903
imp 4904 89
* 1 4901
+ 4906 278
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4905 4912
imp 4913 89
imp 4914 89
imp 4898 4915
imp 4916 89
imp 4917 89
imp 319 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 478
imp 4927 89
imp 4928 89
imp 4890 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4889 4943
imp 4944 89
imp 4885 4945
imp 4946 89
imp 4947 2726
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 583
imp 4956 89
imp 4957 89
imp 287 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 2625 4966
all 4967
imp 4968 89
imp 1149 4969
imp 4970 89
imp 4971 89
imp 266 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
all 4983
spec 2764 127 4789
spec 4984 17 4985
spec 4879 271 4986
* 278 142
+ 51 4988
* 4775 142
* 4990 1
+ 4989 4991
= 127 4992
imp 4993 89
all 4994
imp 4995 89
* 5 623
s 4997
+ 4998 1
= 4999 345
imp 5000 89
all 5001
imp 5002 89
+ 350 4997
= 142 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
imp 339 5011
imp 503 5012
all 5013
all 5014
imp 5015 540
imp 5016 89
imp 5017 89
imp 319 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
* 441 278
+ 51 5027
* 441 441
* 5029 278
* 5030 1
+ 5028 5031
= 5 5032
imp 5033 89
all 5034
imp 5035 89
refl 17
law 5037
subst 3692 17 1 4789 5038
imp 4652 2493
all 5040
imp 5041 89
imp 4647 5042
imp 5043 89
imp 5044 89
imp 266 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
= 4626 363
imp 5054 89
all 5055
imp 5056 89
+ 306 127
+ 5058 1
= 5059 442
imp 5060 89
all 5061
imp 5062 89
s 4648
* 5064 5
s 5065
= 440 5066
imp 5067 89
all 5068
imp 5069 89
* 1 5066
+ 5071 127
= 17 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5070 5077
imp 5078 89
+ 306 441
= 7 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 3092
all 5085
imp 5086 89
imp 5079 5087
imp 5088 89
imp 5089 89
imp 266 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 5036
imp 5063 5099
= 4626 524
imp 5101 89
all 5102
imp 5103 89
* 5 320
s 5105
+ 5106 1
= 5107 345
imp 5108 89
all 5109
imp 5110 89
+ 350 5105
= 142 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 339 5119
imp 503 5120
all 5121
all 5122
imp 5123 540
imp 5124 89
imp 5125 89
imp 319 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 553
imp 5135 89
imp 5136 89
imp 4947 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 583
imp 5146 89
imp 5147 89
imp 287 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 4652 5156
all 5157
imp 5158 89
imp 4647 5159
imp 5160 89
imp 5161 89
imp 266 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
* 523 441
+ 51 5171
* 523 523
* 5173 441
* 5174 1
+ 5172 5175
= 5 5176
imp 5177 89
all 5178
imp 5179 89
imp 5170 5180
imp 5104 5181
all 5182
= 3788 142
imp 5184 89
all 5185
imp 5186 89
= 307 441
imp 5188 89
all 5189
imp 5190 89
= 59 523
imp 5192 89
all 5193
imp 5194 89
= 1 441
imp 4132 5196
imp 5195 5197
all 5198
imp 5199 89
imp 5191 5200
imp 5201 89
= 4517 441
imp 5203 89
all 5204
imp 5205 89
* 441 1
= 5207 5
imp 5208 89
all 5209
imp 5210 89
= 4626 623
imp 5212 89
all 5213
imp 5214 89
+ 366 1
= 5216 278
imp 5217 89
all 5218
imp 5219 89
imp 5220 295
= 297 365
imp 5222 89
all 5223
imp 5224 89
= 303 2392
v n23
= 184 5227
imp 5228 89
all 5229
imp 5230 89
imp 5231 359
all 5232
all 5233
s 2984
* 5235 5
s 5236
= 364 5237
imp 5238 89
all 5239
imp 5240 89
* 1 5237
+ 5242 278
= 17 5243
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5241 5248
imp 5249 89
imp 5250 89
imp 5234 5251
imp 5252 89
imp 5253 89
imp 319 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 478
imp 5263 89
imp 5264 89
imp 5226 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5225 5279
imp 5280 89
imp 5221 5281
imp 5282 89
imp 5283 2726
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 583
imp 5292 89
imp 5293 89
imp 287 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 4652 5302
all 5303
imp 5304 89
imp 4647 5305
imp 5306 89
imp 5307 89
imp 266 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
* 302 127
+ 51 5317
* 302 302
* 5319 127
* 5320 1
+ 5318 5321
= 5 5322
imp 5323 89
all 5324
imp 5325 89
imp 5316 5326
imp 5215 5327
all 5328
all 5329
imp 5211 5330
imp 5206 5331
imp 5202 5332
spec 4680 142 4789
spec 5333 127 5334
mp 4242 5335 4789
mp 4754 5336 4789
mp 5187 5337 4789
spec 5183 5 5338
spec 5100 1 5339
+ 306 5
= 5341 402
= 4625 1
= 5059 5
imp 5344 89
all 5345
imp 5346 89
imp 5343 5347
spec 125 5341 4789
spec 5348 402 5349
mp 5342 5350 4789
mp 5057 5340 5351
* 271 5
s 5353
= 403 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 142
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 3883 3092
all 5368
imp 5369 89
imp 5367 5370
imp 5371 89
imp 5372 89
imp 266 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
= 1 4625
refl 5341
law 5383
subst 5382 5341 402 4789 5384
subst 5381 402 5341 5385 4789
mp 5053 5352 5386
subst 5036 1 17 5039 5387
intro 5388
imp 5015 1491
imp 5390 89
imp 5391 89
imp 319 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
* 5 289
s 5401
+ 5402 1
= 5403 345
imp 5404 89
all 5405
imp 5406 89
+ 350 5401
= 142 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 339 5415
imp 619 5416
all 5417
all 5418
= 4526 625
imp 5420 89
all 5421
imp 5422 89
+ 630 441
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 89
imp 5419 5432
imp 5433 89
imp 5434 89
imp 319 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5419 3208
imp 5444 89
imp 5445 89
imp 319 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
= 127 1
imp 5454 5455
imp 5443 5456
* 5 1743
s 5458
+ 5459 1
= 5460 345
imp 5461 89
all 5462
imp 5463 89
+ 350 5458
= 142 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
imp 339 5472
imp 1291 5473
all 5474
all 5475
imp 5476 2035
imp 5477 89
imp 5478 89
imp 319 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
= 440 1296
imp 5488 89
all 5489
imp 5490 89
+ 1301 127
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
imp 5499 89
imp 5476 5500
imp 5501 89
imp 5502 89
imp 319 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 119
imp 5487 5512
all 5513
* 5 405
s 5515
+ 5516 1
= 5517 345
imp 5518 89
all 5519
imp 5520 89
+ 350 5515
= 142 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
imp 339 5529
imp 1616 5530
all 5531
all 5532
imp 5533 1670
imp 5534 89
imp 5535 89
imp 319 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5533 1635
imp 5545 89
imp 5546 89
imp 319 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 119
imp 5544 5556
all 5557
all 5558
spec 2940 271 4789
spec 5559 142 5560
spec 5514 17 5561
spec 5457 1 5562
mp 5400 5563 4789
mp 5026 5564 4789
mp 3927 5389 5565
intro 5566
s 623
* 5568 5
s 5569
= 440 5570
imp 5571 89
all 5572
imp 5573 89
* 1 5570
+ 5575 127
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
= 7 289
imp 5584 89
all 5585
imp 5586 89
imp 5587 3092
all 5588
imp 5589 89
imp 5583 5590
imp 5591 89
imp 5592 89
imp 266 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 5454
imp 499 5137
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 583
imp 5611 89
imp 5612 89
imp 287 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 2769 5621
all 5622
imp 5623 89
imp 1600 5624
imp 5625 89
imp 5626 89
imp 266 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 1153 5473
all 5636
all 5637
imp 5638 1229
imp 5639 89
imp 5640 89
imp 319 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5635 5649
all 5650
spec 2837 127 4789
mp 2836 5652 4789
spec 5651 142 5653
spec 5602 1 5654
mp 4860 5655 4789
mp 5026 5567 5656
mp 4996 4789 5657
intro 5658
gen 5659
mp 4862 4987 5660
intro 5661
dne 5662
mp 4826 4789 5663
intro 5664
gen 5665
mp 4801 4822 5666
intro 5667
dne 5668
intro 5669
intro 5670
intro 5671
intro 5672
intro 5673
gen 5674
gen 5675
gen 5676
mp 4731 4798 5677
intro 5678
+ 306 183
+ 5680 1
= 5681 402
imp 5682 89
all 5683
imp 5684 89
+ 306 402
s 5686
* 5687 5
s 5688
= 440 5689
imp 5690 89
all 5691
imp 5692 89
* 1 5689
+ 5694 127
= 17 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5693 5700
imp 5701 89
+ 306 363
= 7 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 2745
all 5708
imp 5709 89
imp 5702 5710
imp 5711 89
imp 5712 89
imp 266 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 4672
imp 5685 5722
all 5723
imp 4675 5724
all 5725
+ 306 0
+ 5727 1
= 5728 271
imp 5729 89
all 5730
imp 5731 89
s 5727
* 5733 5
s 5734
= 440 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 127
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
= 7 5727
imp 5749 89
all 5750
imp 5751 89
imp 5752 3367
all 5753
imp 5754 89
imp 5748 5755
imp 5756 89
imp 5757 89
imp 266 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 4723
imp 5732 5767
all 5768
ind 4675
imp 3467 2493
all 5771
imp 5772 89
imp 3507 5773
imp 5774 89
imp 5775 89
imp 266 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
= 1348 51
imp 5785 89
all 5786
imp 5787 89
imp 5788 295
= 246 523
imp 5790 89
all 5791
imp 5792 89
= 3487 615
imp 1396 3600
imp 5795 89
imp 5796 89
imp 5794 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5793 5811
imp 5812 89
imp 5789 5813
imp 5814 89
imp 3492 2554
all 5816
all 5817
imp 5818 3575
imp 5819 89
imp 5820 89
imp 319 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 553
imp 5830 89
imp 5831 89
imp 5815 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 3232
imp 5841 89
imp 5842 89
imp 5784 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
= 440 4479
imp 5851 89
all 5852
imp 5853 89
+ 4484 127
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5854 5860
imp 5861 89
= 7 306
imp 5863 89
all 5864
imp 5865 89
imp 5866 3367
all 5867
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 89
imp 266 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5866 2745
all 5881
imp 5882 89
imp 5862 5883
imp 5884 89
imp 5885 89
imp 266 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 3467 3092
all 5895
imp 5896 89
imp 3507 5897
imp 5898 89
imp 5899 89
imp 266 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
= 3107 51
imp 5909 89
all 5910
imp 5911 89
imp 5912 295
= 246 302
imp 5914 89
all 5915
imp 5916 89
= 3487 404
imp 3152 3600
imp 5919 89
imp 5920 89
imp 5918 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5917 5935
imp 5936 89
imp 5913 5937
imp 5938 89
imp 3492 3192
all 5940
all 5941
imp 5942 3575
imp 5943 89
imp 5944 89
imp 319 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 553
imp 5954 89
imp 5955 89
imp 5939 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 3232
imp 5965 89
imp 5966 89
imp 5908 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5894 5975
imp 2769 2493
all 5977
imp 5978 89
imp 1600 5979
imp 5980 89
imp 5981 89
imp 266 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 2971 5156
all 5991
imp 5992 89
imp 2967 5993
imp 5994 89
imp 5995 89
imp 266 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
= 290 441
imp 6005 89
all 6006
imp 6007 89
imp 6008 295
= 1355 288
imp 6010 89
all 6011
imp 6012 89
= 1360 304
imp 393 3155
imp 6015 89
imp 6016 89
imp 6014 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6013 6031
imp 6032 89
imp 6009 6033
imp 6034 89
imp 619 519
all 6036
all 6037
imp 6038 3208
imp 6039 89
imp 6040 89
imp 319 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 553
imp 6050 89
imp 6051 89
imp 6035 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 3232
imp 6061 89
imp 6062 89
imp 6004 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 5990 6071
all 6072
imp 3040 2726
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 583
imp 6082 89
imp 6083 89
imp 287 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 2769 6092
all 6093
imp 6094 89
imp 1600 6095
imp 6096 89
imp 6097 89
imp 266 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 5283 3073
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 583
imp 6115 89
imp 6116 89
imp 287 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 2971 6125
all 6126
imp 6127 89
imp 2967 6128
imp 6129 89
imp 6130 89
imp 266 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
= 3249 441
imp 6140 89
all 6141
imp 6142 89
imp 6143 295
= 1355 615
imp 6145 89
all 6146
imp 6147 89
= 1360 394
imp 3294 3155
imp 6150 89
imp 6151 89
imp 6149 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6148 6166
imp 6167 89
imp 6144 6168
imp 6169 89
imp 6170 3222
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 3232
imp 6179 89
imp 6180 89
imp 6139 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6106 6189
all 6190
all 6191
spec 3247 17 4789
spec 6192 5 6193
spec 6073 51 6194
spec 5976 1 6195
imp 3883 2745
all 6197
imp 6198 89
imp 5367 6199
imp 6200 89
imp 6201 89
imp 266 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
= 5727 1
+ 51 51
= 1 306
= 1 6212
= 6212 1
+ 51 0
s 6216
= 6217 208
add0 51
law 6219
refl 6217
law 6221
subst 6218 6216 51 6220 6222
addS 51 0
law 6224
subst 6215 6217 306 6223 6225
refl 6212
law 6227
subst 6214 6212 306 6226 6228
refl 306
law 6230
subst 6213 306 6212 6229 6231
+ 6212 0
add0 6212
law 6234
+ 1 0
= 5727 6236
refl 5727
law 6238
subst 6237 306 6212 6229 6239
subst 6211 6233 6212 6235 6240
subst 6211 6212 306 6232 6241
subst 6210 5727 306 6242 4789
mp 5880 6196 6243
* 4605 0
+ 4667 6245
= 17 6246
spec 4994 0 4789
= 18 1
+ 51 5
= 6250 1
= 4989 1
* 127 142
+ 51 6253
* 4990 0
+ 4989 6255
= 1 6256
= 6256 1
+ 6254 0
add0 6254
law 6260
+ 6254 6245
* 142 278
+ 51 6263
+ 6264 6255
+ 6264 1
= 6265 6266
= 6255 1
* 127 4604
* 6269 0
mul0 6269
law 6271
* 1 0
= 6255 6273
= 4990 1
* 142 6253
* 278 6263
= 6277 1
* 6253 142
* 6263 1
* 142 3788
= 6280 6281
* 3786 1
* 278 59
= 6283 6284
all 6285
spec 86 127 4789
spec 6286 142 6287
spec 6282 142 6288
* 3915 142
* 4988 278
* 1 278
= 6291 6292
= 3788 6292
spec 66 142 4789
spec 6294 127 6295
refl 6290
law 6297
subst 6293 3915 6253 6296 6298
= 1 6291
* 4988 1
* 278 3821
= 6301 6302
* 441 5
* 6304 1
* 441 59
= 6305 6306
all 6307
spec 86 142 4789
spec 6308 127 6309
spec 6303 142 6310
subst 6300 6290 6276 6311 6298
subst 6278 6290 6279 6299 6312
subst 6278 6279 6269 6289 6313
* 142 3915
* 278 4988
= 6316 3788
refl 6315
law 6318
subst 6317 3915 6253 6296 6319
* 4775 1
* 278 3788
= 6321 6322
spec 6308 142 6309
spec 6323 127 6324
subst 6275 6315 6276 6320 6325
subst 6275 6276 6269 6314 6326
refl 6245
law 6328
subst 6274 4605 6269 6327 6329
subst 6268 6270 0 6272 6330
refl 6262
law 6332
subst 6267 6245 0 6331 6333
+ 1 6255
= 6256 6335
= 4989 246
refl 4667
law 6338
subst 6337 3915 6253 6296 6339
refl 6246
law 6341
subst 6336 4667 6254 6340 6342
subst 6258 6262 6259 6334 6343
subst 6258 6259 6254 6261 6344
subst 6257 6246 6254 6345 6342
subst 6252 6254 6246 6346 6340
= 6250 246
= 1 4988
imp 5964 6349
= 290 51
imp 6351 89
all 6352
imp 6353 89
imp 6354 295
= 246 288
imp 6356 89
all 6357
imp 6358 89
= 3487 304
imp 393 3600
imp 6361 89
imp 6362 89
imp 6360 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6359 6377
imp 6378 89
imp 6355 6379
imp 6380 89
imp 6381 3638
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
= 1 6304
imp 6389 6390
all 6391
spec 3650 142 4789
spec 6392 127 6393
spec 6350 1 6394
mp 5840 6395 4789
refl 246
law 6397
subst 6348 1 3915 6396 6398
subst 6251 4667 6246 6347 6399
= 18 13
imp 3463 5897
imp 6402 89
imp 6403 89
imp 266 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 1586
imp 4947 3348
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 583
imp 6422 89
imp 6423 89
imp 287 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 3467 6432
all 6433
imp 6434 89
imp 3463 6435
imp 6436 89
imp 6437 89
imp 266 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 1586
all 6447
spec 3484 142 4789
spec 6448 127 6449
spec 6413 5 6450
mp 5784 6451 4789
refl 8
law 6453
subst 6401 5 51 6452 6454
subst 6249 246 6246 6400 6455
subst 5455 8 6246 6456 4789
mp 6247 6248 6457
intro 6458
intro 6459
mp 3231 4789 4789
intro 6461
intro 6462
mp 5841 4789 6463
intro 6464
dne 6465
mp 3231 6460 6466
intro 6467
mp 5840 4789 4789
intro 6469
intro 6470
mp 5841 4789 6471
intro 6472
dne 6473
mp 5840 6468 6474
intro 6475
mp 5842 4789 4789
intro 6477
intro 6478
mp 5844 4789 6479
intro 6480
dne 6481
mp 5842 6476 6482
intro 6483
mp 5784 4789 4789
intro 6485
intro 6486
mp 5844 4789 6487
intro 6488
dne 6489
mp 5784 6484 6490
intro 6491
mp 5845 6492 4789
mp 4996 4789 6493
intro 6494
gen 6495
mp 5847 4789 6496
intro 6497
dne 6498
mp 4826 4789 6499
intro 6500
gen 6501
mp 5850 6244 6502
intro 6503
dne 6504
intro 6505
intro 6506
gen 6507
mp 5769 5770 6508
s 5080
* 6510 5
s 6511
= 403 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 142
= 17 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
+ 306 523
= 7 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 3092
all 6531
imp 6532 89
imp 6525 6533
imp 6534 89
imp 6535 89
imp 266 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
= 3107 5080
imp 6545 89
all 6546
imp 6547 89
imp 6548 295
+ 5080 1
= 6550 302
imp 6551 89
all 6552
imp 6553 89
+ 306 288
+ 6555 127
= 6556 404
+ 306 1397
= 184 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 359
all 6563
all 6564
+ 306 304
s 6566
* 6567 5
s 6568
= 403 6569
imp 6570 89
all 6571
imp 6572 89
* 1 6569
+ 6574 142
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6582 89
imp 6565 6583
imp 6584 89
imp 6585 89
imp 319 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 475
imp 6595 89
imp 6596 89
imp 3152 6597
imp 6598 89
imp 6599 89
imp 6557 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6554 6614
imp 6615 89
imp 6549 6616
imp 6617 89
+ 306 615
= 184 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 3192
all 6624
all 6625
+ 306 302
s 6627
* 6628 5
s 6629
= 440 6630
imp 6631 89
all 6632
imp 6633 89
* 1 6630
+ 6635 127
= 17 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6634 6641
imp 6642 89
imp 6643 89
imp 6626 6644
imp 6645 89
imp 6646 89
imp 319 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 553
imp 6656 89
imp 6657 89
imp 6618 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 3232
imp 6667 89
imp 6668 89
imp 6544 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
s 4632
* 6677 5
s 6678
= 440 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 127
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
= 7 5064
imp 6693 89
all 6694
imp 6695 89
imp 6696 2745
all 6697
imp 6698 89
imp 6692 6699
imp 6700 89
imp 6701 89
imp 266 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
s 5064
* 6711 5
s 6712
= 440 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 127
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
= 7 6510
imp 6727 89
all 6728
imp 6729 89
imp 6730 2493
all 6731
imp 6732 89
imp 6726 6733
imp 6734 89
imp 6735 89
imp 266 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
s 6526
* 6745 5
s 6746
= 403 6747
imp 6748 89
all 6749
imp 6750 89
* 1 6747
+ 6752 142
= 17 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 6751 6758
imp 6759 89
= 7 6627
imp 6761 89
all 6762
imp 6763 89
imp 6764 5156
all 6765
imp 6766 89
imp 6760 6767
imp 6768 89
imp 6769 89
imp 266 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
= 290 6526
imp 6779 89
all 6780
imp 6781 89
imp 6782 295
+ 6526 1
= 6784 288
imp 6785 89
all 6786
imp 6787 89
+ 6619 127
= 6789 304
+ 306 365
= 184 6791
imp 6792 89
all 6793
imp 6794 89
imp 6795 359
all 6796
all 6797
+ 306 394
s 6799
* 6800 5
s 6801
= 403 6802
imp 6803 89
all 6804
imp 6805 89
* 1 6802
+ 6807 142
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6806 6813
imp 6814 89
imp 6815 89
imp 6798 6816
imp 6817 89
imp 6818 89
imp 319 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 475
imp 6828 89
imp 6829 89
imp 393 6830
imp 6831 89
imp 6832 89
imp 6790 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6788 6847
imp 6848 89
imp 6783 6849
imp 6850 89
+ 306 404
= 184 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 519
all 6857
all 6858
s 6555
* 6860 5
s 6861
= 440 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 127
= 17 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
imp 6875 89
imp 6859 6876
imp 6877 89
imp 6878 89
imp 319 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 553
imp 6888 89
imp 6889 89
imp 6851 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 3232
imp 6899 89
imp 6900 89
imp 6778 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6744 6909
imp 2769 3092
all 6911
imp 6912 89
imp 1600 6913
imp 6914 89
imp 6915 89
imp 266 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
* 5 2392
s 6925
+ 6926 1
= 6927 345
imp 6928 89
all 6929
imp 6930 89
+ 350 6925
= 142 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6931 6937
imp 6938 89
imp 339 6939
imp 503 6940
all 6941
all 6942
imp 6943 540
imp 6944 89
imp 6945 89
imp 319 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 553
imp 6955 89
imp 6956 89
imp 5283 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 583
imp 6966 89
imp 6967 89
imp 287 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 2971 6976
all 6977
imp 6978 89
imp 2967 6979
imp 6980 89
imp 6981 89
imp 266 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 619 3331
all 6991
all 6992
imp 6993 3208
imp 6994 89
imp 6995 89
imp 319 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 553
imp 7005 89
imp 7006 89
imp 6170 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 3232
imp 7016 89
imp 7017 89
imp 6990 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 6924 7026
all 7027
imp 2769 4966
all 7029
imp 7030 89
imp 1600 7031
imp 7032 89
imp 7033 89
imp 266 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
+ 3267 1
= 7043 278
imp 7044 89
all 7045
imp 7046 89
imp 7047 295
= 297 2982
imp 7049 89
all 7050
imp 7051 89
= 303 2637
v n24
= 184 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 359
all 7059
all 7060
s 4891
* 7062 5
s 7063
= 364 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 278
= 17 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
imp 7077 89
imp 7061 7078
imp 7079 89
imp 7080 89
imp 319 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 478
imp 7090 89
imp 7091 89
imp 7053 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7052 7106
imp 7107 89
imp 7048 7108
imp 7109 89
imp 7110 3073
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 583
imp 7119 89
imp 7120 89
imp 287 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 2971 7129
all 7130
imp 7131 89
imp 2967 7132
imp 7133 89
imp 7134 89
imp 266 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
= 2626 441
imp 7144 89
all 7145
imp 7146 89
imp 7147 295
= 1355 404
imp 7149 89
all 7150
imp 7151 89
= 1360 1397
imp 2672 3155
imp 7154 89
imp 7155 89
imp 7153 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7152 7170
imp 7171 89
imp 7148 7172
imp 7173 89
imp 7174 3222
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 3232
imp 7183 89
imp 7184 89
imp 7143 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7042 7193
all 7194
all 7195
spec 3247 127 4789
spec 7196 17 7197
spec 7028 5341 7198
spec 6910 1 7199
imp 3883 2493
all 7201
imp 7202 89
imp 5367 7203
imp 7204 89
imp 7205 89
imp 266 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
+ 306 6
s 5341
= 5680 1
+ 51 6250
+ 51 7218
s 4625
= 1 7220
= 7220 1
+ 7218 51
+ 51 17
+ 51 7224
+ 7225 51
= 7226 1
+ 6250 51
+ 51 7228
+ 7224 51
+ 51 7230
= 7231 246
= 7230 1
+ 5 51
+ 51 7234
+ 17 51
+ 51 7236
= 7237 246
= 25 42
spec 15 5 4789
spec 7239 51 7240
refl 7235
law 7242
subst 7238 7234 6250 7241 7243
+ 7224 1
+ 51 25
= 7245 7246
+ 6250 1
+ 51 8
= 7248 7249
all 7250
spec 23 51 4789
spec 7251 5 7252
spec 7247 51 7253
subst 7233 7235 7218 7244 7254
refl 7229
law 7256
subst 7232 7228 7218 7255 7257
+ 7225 1
+ 51 7245
= 7259 7260
spec 7251 6250 7252
spec 7261 51 7262
subst 7227 7229 7219 7258 7263
s 7218
= 1 7226
+ 7218 0
s 7267
+ 7225 0
s 7269
= 7270 208
add0 7218
law 7272
refl 7268
law 7274
subst 7271 7267 7218 7273 7275
addS 7218 0
law 7277
subst 7227 7268 7265 7276 7278
refl 7223
law 7280
subst 7266 7223 7265 7279 7281
= 7220 208
+ 6212 5
+ 6212 1
+ 51 246
= 7285 7286
spec 7251 51 7252
spec 7287 5 7288
= 4625 42
subst 7290 306 6212 6229 5384
subst 5343 7284 7218 7289 7291
refl 7216
law 7293
subst 7283 5341 7218 7292 7294
subst 7222 7265 7223 7282 7295
subst 7222 7223 7219 7264 7296
subst 7221 7216 7219 7297 7294
+ 6212 6250
spec 7287 6250 7288
+ 6212 6
+ 6212 183
= 7302 7285
= 183 1
= 1 7236
= 7236 1
+ 5 0
s 7307
+ 17 0
s 7309
= 7310 208
add0 5
law 7312
refl 7308
law 7314
subst 7311 7307 5 7313 7315
addS 5 0
law 7317
subst 7306 7308 6 7316 7318
refl 7234
law 7320
subst 7305 7234 6 7319 7321
subst 7304 7234 6250 7241 7322
refl 7301
law 7324
subst 7303 6 6250 7323 7325
+ 1 183
= 5680 7327
refl 7215
law 7329
subst 7328 306 6212 6229 7330
subst 7217 7301 7299 7326 7331
subst 7217 7299 7219 7300 7332
subst 7217 7219 7216 7298 7333
subst 7214 7215 7216 7334 4789
mp 6710 7200 7335
= 17 4992
imp 7337 89
all 7338
imp 7339 89
= 127 5032
imp 7341 89
all 7342
imp 7343 89
= 17 5032
imp 7345 89
all 7346
+ 4631 1
= 7348 442
imp 7349 89
all 7350
imp 7351 89
+ 4648 1
= 7353 524
imp 7354 89
all 7355
imp 7356 89
= 440 6747
imp 7358 89
all 7359
imp 7360 89
+ 6752 127
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
imp 7369 6767
imp 7370 89
imp 7371 89
imp 266 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 5180
imp 7357 7381
spec 7382 5 4789
+ 4632 1
= 7384 442
imp 7385 89
all 7386
imp 7387 89
= 7348 4632
imp 7389 89
all 7390
imp 7391 89
= 7353 5064
imp 7393 89
all 7394
imp 7395 89
+ 5064 1
= 7397 5
imp 7398 89
all 7399
imp 7400 89
= 7353 5
imp 7402 89
all 7403
imp 7404 89
imp 7401 7405
imp 7396 7406
= 6550 17
imp 7408 89
all 7409
imp 7410 89
= 6550 5
imp 7412 89
all 7413
imp 7414 89
imp 123 7415
imp 7411 7416
all 7417
s 5058
spec 140 5058 4789
spec 7418 7419 7420
spec 7407 363 7421
spec 117 5058 4789
mp 7392 7422 7423
= 8 524
imp 7425 89
all 7426
imp 7427 89
+ 306 271
= 5686 1
+ 51 3487
+ 51 7431
= 1 4632
= 4632 1
+ 7431 51
+ 51 142
+ 51 7436
+ 7437 51
= 7438 1
+ 3487 51
+ 51 7440
+ 7436 51
+ 51 7442
= 7443 246
= 7442 1
+ 127 51
+ 51 7446
+ 142 51
+ 51 7448
= 7449 246
+ 1 142
= 143 7451
spec 15 127 4789
spec 7452 51 7453
refl 7447
law 7455
subst 7450 7446 3487 7454 7456
+ 7436 1
+ 51 143
= 7458 7459
spec 7251 127 7252
spec 7460 51 7461
subst 7445 7447 7431 7457 7462
refl 7441
law 7464
subst 7444 7440 7431 7463 7465
+ 7437 1
+ 51 7458
= 7467 7468
spec 7251 3487 7252
spec 7469 51 7470
subst 7439 7441 7432 7466 7471
s 7431
= 1 7438
+ 7431 0
s 7475
+ 7437 0
s 7477
= 7478 208
add0 7431
law 7480
refl 7476
law 7482
subst 7479 7475 7431 7481 7483
addS 7431 0
law 7485
subst 7439 7476 7473 7484 7486
refl 7435
law 7488
subst 7474 7435 7473 7487 7489
= 4632 208
= 4631 1
+ 6212 127
spec 7287 127 7288
= 4631 7451
refl 5058
law 7496
subst 7495 306 6212 6229 7497
subst 7492 7493 7431 7494 7498
refl 7419
law 7500
subst 7491 5058 7431 7499 7501
subst 7434 7473 7435 7490 7502
subst 7434 7435 7432 7472 7503
subst 7433 7419 7432 7504 7501
+ 6212 3487
spec 7287 3487 7288
+ 6212 271
+ 6212 402
= 7509 7285
= 402 1
= 1 7448
= 7448 1
+ 127 0
s 7514
+ 142 0
s 7516
= 7517 208
add0 127
law 7519
refl 7515
law 7521
subst 7518 7514 127 7520 7522
addS 127 0
law 7524
subst 7513 7515 271 7523 7525
refl 7446
law 7527
subst 7512 7446 271 7526 7528
subst 7511 7446 3487 7454 7529
refl 7508
law 7531
subst 7510 271 3487 7530 7532
+ 1 402
= 5686 7534
refl 7429
law 7536
subst 7535 306 6212 6229 7537
subst 7430 7508 7506 7533 7538
subst 7430 7506 7432 7507 7539
subst 7430 7432 7419 7505 7540
subst 7428 7429 7419 7541 4789
mp 7388 7424 7542
mp 7352 7383 7543
mp 6544 7544 4789
= 142 5176
imp 7546 89
all 7547
imp 7548 89
= 5175 17
imp 7550 89
all 7551
= 127 59
imp 7553 89
imp 6887 7554
imp 7555 89
imp 7556 89
imp 6851 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
= 7353 523
imp 7566 89
all 7567
imp 7568 89
= 307 4648
imp 7570 89
all 7571
imp 7572 89
* 523 1
= 7574 441
imp 7575 89
all 7576
imp 7577 89
= 4517 523
imp 7579 89
all 7580
imp 7581 89
= 307 523
imp 7583 89
all 7584
imp 7585 89
= 59 302
imp 7587 89
all 7588
imp 7589 89
= 1 523
imp 4132 7591
imp 7590 7592
all 7593
imp 7594 89
imp 7586 7595
imp 7596 89
= 307 302
imp 7598 89
all 7599
imp 7600 89
= 59 288
imp 7602 89
all 7603
imp 7604 89
= 1 302
imp 4132 7606
imp 7605 7607
all 7608
imp 7609 89
imp 7601 7610
imp 7611 89
= 4517 302
imp 7613 89
all 7614
imp 7615 89
* 302 1
= 7617 523
imp 7618 89
all 7619
imp 7620 89
= 307 5080
imp 7622 89
all 7623
imp 7624 89
= 3249 6627
imp 7626 89
all 7627
imp 7628 89
imp 7629 295
+ 6627 1
= 7631 615
imp 7632 89
all 7633
imp 7634 89
+ 6852 127
= 7636 394
+ 306 2982
= 184 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 359
all 7643
all 7644
s 6558
* 7646 5
s 7647
= 403 7648
imp 7649 89
all 7650
imp 7651 89
* 1 7648
+ 7653 142
= 17 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7652 7659
imp 7660 89
imp 7661 89
imp 7645 7662
imp 7663 89
imp 7664 89
imp 319 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 475
imp 7674 89
imp 7675 89
imp 3294 7676
imp 7677 89
imp 7678 89
imp 7637 7679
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
imp 7690 89
all 7691
imp 7692 89
imp 7635 7693
imp 7694 89
imp 7630 7695
imp 7696 89
= 184 6566
imp 7698 89
all 7699
imp 7700 89
imp 7701 3331
all 7702
all 7703
s 6619
* 7705 5
s 7706
= 440 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 127
= 17 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
imp 7720 89
imp 7704 7721
imp 7722 89
imp 7723 89
imp 319 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 553
imp 7733 89
imp 7734 89
imp 7697 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
* 5319 523
* 7744 1
= 7745 5
imp 7746 89
all 7747
imp 7748 89
imp 7743 7749
imp 6554 7750
imp 7625 7751
imp 7621 7752
imp 7616 7753
imp 7612 7754
= 307 288
imp 7756 89
all 7757
imp 7758 89
= 59 615
imp 7760 89
all 7761
imp 7762 89
= 1 288
imp 4132 7764
imp 7763 7765
all 7766
imp 7767 89
imp 7759 7768
imp 7769 89
= 4517 288
imp 7771 89
all 7772
imp 7773 89
* 288 1
= 7775 302
imp 7776 89
all 7777
imp 7778 89
= 25 288
imp 7780 89
all 7781
imp 7782 89
= 2626 142
imp 7784 89
all 7785
imp 7786 89
imp 7787 295
= 143 404
imp 7789 89
all 7790
imp 7791 89
= 1710 1397
imp 2672 1773
imp 7794 89
imp 7795 89
imp 7793 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7792 7810
imp 7811 89
imp 7788 7812
imp 7813 89
imp 436 2709
all 7815
all 7816
imp 7817 458
imp 7818 89
imp 7819 89
imp 319 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 553
imp 7829 89
imp 7830 89
imp 7814 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
* 288 288
* 7840 302
* 7841 1
= 7842 5
imp 7843 89
all 7844
imp 7845 89
imp 7839 7846
imp 7783 7847
imp 4350 7848
imp 7779 7849
imp 7774 7850
imp 7770 7851
all 7852
= 307 615
imp 7854 89
all 7855
imp 7856 89
= 59 404
imp 7858 89
all 7859
imp 7860 89
= 1 615
imp 4132 7862
imp 7861 7863
all 7864
imp 7865 89
imp 7857 7866
imp 7867 89
= 4517 615
imp 7869 89
all 7870
imp 7871 89
* 615 1
= 7873 127
imp 7874 89
all 7875
imp 7876 89
= 25 615
imp 7878 89
all 7879
imp 7880 89
= 2373 142
imp 7882 89
all 7883
imp 7884 89
imp 7885 295
= 143 304
imp 7887 89
all 7888
imp 7889 89
= 1710 365
imp 2420 1773
imp 7892 89
imp 7893 89
imp 7891 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7890 7908
imp 7909 89
imp 7886 7910
imp 7911 89
imp 7912 4595
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
* 615 615
* 7921 127
* 7922 1
= 7923 5
imp 7924 89
all 7925
imp 7926 89
imp 7920 7927
imp 7881 7928
imp 4350 7929
imp 7877 7930
imp 7872 7931
imp 7868 7932
all 7933
all 7934
spec 4619 441 4789
spec 7935 278 7936
spec 7853 4631 7937
spec 7755 5 7938
mp 7597 7939 4789
mp 7582 7940 4789
mp 7578 7941 4789
= 4631 4631
spec 7571 142 4789
refl 4631
law 7945
mp 7943 7944 7946
intro 7947
mp 7573 7942 7948
= 7397 524
imp 7950 89
all 7951
imp 7952 89
+ 6510 1
= 7954 6
imp 7955 89
all 7956
imp 7957 89
imp 7958 7415
spec 760 4631 4789
spec 7959 441 7960
= 8 623
imp 7962 89
all 7963
imp 7964 89
= 5703 1
+ 51 7437
= 1 5064
= 5064 1
+ 51 278
+ 51 7970
+ 7971 51
= 7972 1
+ 7970 51
+ 51 7974
= 7975 246
= 7974 1
+ 278 51
+ 51 7978
= 7979 246
+ 1 278
= 297 7981
spec 15 142 4789
spec 7982 51 7983
refl 7449
law 7985
subst 7980 7448 7436 7984 7986
+ 7970 1
+ 51 297
= 7988 7989
spec 7251 142 7252
spec 7990 51 7991
subst 7977 7449 7437 7987 7992
refl 7443
law 7994
subst 7976 7442 7437 7993 7995
+ 7971 1
+ 51 7988
= 7997 7998
spec 7251 7436 7252
spec 7999 51 8000
subst 7973 7443 7967 7996 8001
s 7437
= 1 7972
+ 7971 0
s 8005
= 8006 208
add0 7437
law 8008
refl 7478
law 8010
subst 8007 7477 7437 8009 8011
addS 7437 0
law 8013
subst 7973 7478 8003 8012 8014
refl 7438
law 8016
subst 8004 7438 8003 8015 8017
= 5064 208
= 4648 1
+ 6212 142
spec 7287 142 7288
= 4648 7981
subst 8023 306 6212 6229 7946
subst 8020 8021 7437 8022 8024
refl 4632
law 8026
subst 8019 4631 7437 8025 8027
subst 7969 8003 7438 8018 8028
subst 7969 7438 7967 8002 8029
subst 7968 4632 7967 8030 8027
+ 6212 7436
spec 7287 7436 7288
+ 6212 363
= 8034 7285
= 363 1
= 1 7978
= 7978 1
+ 278 0
s 8039
= 8040 208
add0 142
law 8042
refl 7517
law 8044
subst 8041 7516 142 8043 8045
addS 142 0
law 8047
subst 8038 7517 402 8046 8048
refl 7448
law 8050
subst 8037 7448 402 8049 8051
subst 8036 7448 7436 7984 8052
refl 7509
law 8054
subst 8035 402 7436 8053 8055
+ 1 363
= 5703 8057
refl 5686
law 8059
subst 8058 306 6212 6229 8060
subst 7966 7509 8032 8056 8061
subst 7966 8032 7967 8033 8062
subst 7966 7967 4632 8031 8063
subst 7965 5686 4632 8064 4789
mp 7953 7961 8065
mp 7569 7949 8066
mp 7565 8067 4789
* 302 523
+ 51 8069
+ 8070 7745
= 278 8071
imp 8072 89
all 8073
imp 8074 89
* 5174 8
+ 5172 8076
= 142 8077
spec 8073 8 4789
= 278 1
= 613 1
* 5174 5
+ 5172 8082
+ 8083 17
* 7744 17
+ 8070 8085
+ 8086 127
= 8087 1
+ 8083 5175
* 7744 5
+ 8086 8090
= 8091 1
* 441 5173
* 1 8093
* 5 8093
* 441 523
+ 8095 8096
+ 8094 8097
+ 51 8098
* 7744 18
+ 8070 8100
= 1 8101
= 8101 1
+ 51 8096
+ 8094 8095
+ 8104 8105
* 523 302
+ 51 8107
* 523 5319
* 5 8109
* 17 8109
+ 8110 8111
+ 8108 8112
= 8113 1
+ 8096 8105
+ 51 8115
+ 8107 8112
+ 51 8117
= 8118 246
= 8117 1
+ 8096 8095
+ 8094 8121
+ 8107 8111
+ 8110 8123
+ 8110 1
= 8124 8125
+ 8107 1
+ 1 8107
= 8127 8128
spec 15 8096 4789
spec 8129 8095 8130
refl 8122
law 8132
subst 8126 8121 8097 8131 8133
+ 8107 8125
+ 8110 8127
= 8135 8136
* 302 288
+ 8138 8
+ 8138 1
+ 5 8140
= 8139 8141
all 8142
spec 34 8096 4789
spec 8143 8094 8144
spec 8137 8095 8145
subst 8120 8122 8098 8134 8146
refl 8116
law 8148
subst 8119 8115 8098 8147 8149
+ 8108 1
+ 51 8127
= 8151 8152
spec 7251 8096 7252
spec 8153 8105 8154
subst 8114 8116 8099 8150 8155
+ 8104 8076
+ 8108 8100
= 8158 8151
= 8100 1
* 8093 13
+ 5 17
* 8109 8162
= 8163 1
* 8093 1
* 8093 5
+ 8165 8166
* 8109 5
* 8109 17
+ 8168 8169
= 8170 1
+ 8094 8166
+ 8110 8169
= 8173 8125
= 8169 1
* 5 5173
* 441 8176
* 17 5319
* 523 8178
= 8179 1
* 2839 5173
* 17 523
* 8182 1
* 17 7574
= 8183 8184
* 163 1
* 127 59
= 8186 8187
all 8188
spec 86 5 4789
spec 8189 441 8190
spec 8185 5173 8191
* 6304 5173
* 523 17
* 8194 5319
* 1 5319
= 8195 8196
* 1 523
= 7574 8198
spec 66 441 4789
spec 8199 5 8200
refl 8193
law 8202
subst 8197 6304 2839 8201 8203
= 1 8195
* 8194 1
* 523 70
= 8206 8207
* 302 5
* 8209 1
* 302 59
= 8210 8211
all 8212
spec 86 441 4789
spec 8213 5 8214
spec 8208 5173 8215
subst 8205 8193 8177 8216 8203
subst 8180 8193 8181 8204 8217
subst 8180 8181 8095 8192 8218
* 5173 5
* 441 8220
* 5319 17
* 523 8222
= 8223 7574
= 8222 1
* 523 2300
* 17 302
* 302 8227
= 8228 1
* 2300 523
* 8227 1
* 17 7617
= 8231 8232
spec 8189 523 8190
spec 8233 523 8234
* 523 5
* 8236 523
* 302 17
* 8238 302
* 1 302
= 8239 8240
= 7617 8240
spec 66 523 4789
spec 8242 5 8243
refl 8237
law 8245
subst 8241 8236 2300 8244 8246
= 1 8239
* 8238 1
* 302 70
= 8249 8250
* 288 5
* 8252 1
* 288 59
= 8253 8254
all 8255
spec 86 523 4789
spec 8256 5 8257
spec 8251 523 8258
subst 8248 8237 8226 8259 8246
subst 8229 8237 8230 8247 8260
subst 8229 8230 8176 8235 8261
* 523 8236
* 302 8238
= 8264 7617
refl 8263
law 8266
subst 8265 8236 2300 8244 8267
* 5319 1
* 302 7617
= 8269 8270
spec 8256 523 8257
spec 8271 5 8272
subst 8225 8263 8226 8268 8273
subst 8225 8226 8176 8262 8274
refl 8221
law 8276
subst 8224 8220 8176 8275 8277
* 8109 1
* 523 8269
= 8279 8280
spec 8213 5173 8214
spec 8281 5 8282
subst 8175 8221 8177 8278 8283
subst 8175 8177 8095 8219 8284
refl 8172
law 8286
subst 8174 8166 8095 8285 8287
+ 1 8169
= 8170 8289
= 8168 1
* 1 5173
* 441 8292
* 5 5319
* 523 8294
= 8295 1
* 1 441
* 8297 5173
* 2300 1
* 5 7574
= 8299 8300
spec 86 1 4789
spec 85 441 8302
spec 8301 5173 8303
* 5207 5173
* 8236 5319
= 8306 8196
spec 8199 1 8200
refl 8305
law 8309
subst 8307 5207 8297 8308 8310
= 1 8306
* 8236 1
* 523 59
= 8313 8314
spec 8213 1 8214
spec 8315 5173 8316
subst 8312 8305 8293 8317 8310
subst 8296 8305 8298 8311 8318
subst 8296 8298 8094 8304 8319
* 5173 1
* 441 8321
* 5319 5
* 523 8323
= 8324 7574
= 8323 1
* 523 8198
* 302 2883
= 8328 1
* 8198 523
* 2883 1
* 5 7617
= 8331 8332
spec 85 523 8302
spec 8333 523 8334
* 7574 523
* 8209 302
= 8337 8240
spec 8242 1 8243
refl 8336
law 8340
subst 8338 7574 8198 8339 8341
= 1 8337
spec 8256 1 8257
spec 8212 523 8344
subst 8343 8336 8327 8345 8341
subst 8329 8336 8330 8342 8346
subst 8329 8330 8292 8335 8347
* 523 7574
* 302 8209
= 8350 7617
refl 8349
law 8352
subst 8351 7574 8198 8339 8353
spec 8271 1 8272
subst 8326 8349 8327 8354 8355
subst 8326 8327 8292 8348 8356
refl 8322
law 8358
subst 8325 8321 8292 8357 8359
spec 8281 1 8282
subst 8291 8322 8293 8360 8361
subst 8291 8293 8094 8320 8362
refl 8167
law 8364
subst 8290 8165 8094 8363 8365
subst 8171 8172 8105 8288 8366
* 8109 8
+ 8168 8279
= 8368 8369
* 302 7840
* 8371 8
* 8371 5
* 8371 1
+ 8373 8374
= 8372 8375
all 8376
spec 74 8093 4789
spec 8377 1 8378
spec 8370 5 8379
subst 8164 8167 8105 8367 8380
* 8093 8
* 8109 18
= 8383 8279
spec 7239 1 7240
refl 8382
law 8386
subst 8384 8 13 8385 8387
* 1 18
= 8100 8389
= 7744 1
* 523 8096
* 302 8107
= 8393 1
* 8096 523
* 8107 1
* 523 7617
= 8396 8397
spec 8213 523 8214
spec 8398 523 8399
* 5171 523
* 8069 302
= 8402 8240
spec 8242 441 8243
refl 8401
law 8405
subst 8403 5171 8096 8404 8406
= 1 8402
* 8069 1
* 302 7574
= 8409 8410
spec 8256 441 8257
spec 8411 523 8412
subst 8408 8401 8392 8413 8406
subst 8394 8401 8395 8407 8414
subst 8394 8395 8093 8400 8415
* 523 5171
* 302 8069
= 8418 7617
refl 8417
law 8420
subst 8419 5171 8096 8404 8421
spec 8271 441 8272
subst 8391 8417 8392 8422 8423
subst 8391 8392 8093 8416 8424
refl 8076
law 8426
subst 8390 5174 8093 8425 8427
subst 8160 8382 8161 8388 8428
subst 8160 8161 8105 8381 8429
refl 8157
law 8431
subst 8159 8076 8105 8430 8432
+ 1 8100
= 8101 8434
= 8070 246
refl 5172
law 8437
subst 8436 5171 8096 8404 8438
refl 8077
law 8440
subst 8435 5172 8104 8439 8441
subst 8103 8157 8106 8433 8442
subst 8103 8106 8099 8156 8443
subst 8102 8077 8099 8444 8441
+ 51 8097
+ 8446 8094
+ 8111 8107
+ 51 8448
+ 8449 8110
= 8450 1
+ 8097 8094
+ 51 8452
+ 8448 8110
+ 51 8454
= 8455 246
= 8454 1
+ 8094 8096
+ 8095 8458
+ 8111 8125
+ 8111 1
+ 8110 8461
= 8460 8462
* 127 8371
+ 8464 8
+ 8464 1
+ 5 8466
= 8465 8467
all 8468
spec 34 8095 4789
spec 8469 8094 8470
spec 8463 8096 8471
+ 8096 8094
+ 8095 8473
+ 8107 8110
+ 8111 8475
= 8476 8461
spec 8129 8094 8130
refl 8474
law 8479
subst 8477 8473 8458 8478 8480
+ 8448 1
+ 8111 8127
= 8482 8483
+ 8464 5
+ 8485 1
= 8486 8465
all 8487
spec 23 8095 4789
spec 8488 8096 8489
spec 8484 8094 8490
subst 8457 8474 8459 8481 8491
subst 8457 8459 8098 8472 8492
refl 8453
law 8494
subst 8456 8452 8098 8493 8495
+ 8449 1
+ 51 8482
= 8497 8498
spec 7251 8097 7252
spec 8499 8094 8500
subst 8451 8453 8099 8496 8501
+ 8446 5175
+ 8449 8090
= 8504 8497
= 8090 1
= 8090 64
refl 5175
law 8508
subst 8507 5174 8093 8425 8509
subst 8506 8165 8094 8363 8510
refl 8503
law 8512
subst 8505 5175 8094 8511 8513
+ 1 8090
= 8091 8515
= 8086 1
+ 8104 8095
+ 8108 8111
= 8519 1
+ 51 8121
+ 51 8123
= 8522 246
refl 8521
law 8524
subst 8523 8121 8097 8131 8525
spec 8153 8095 8154
subst 8520 8521 8446 8526 8527
+ 8104 8082
+ 8108 8085
= 8530 8151
= 8085 1
* 1 17
= 8085 8533
refl 8082
law 8535
subst 8534 5174 8093 8425 8536
subst 8532 8166 8095 8285 8537
refl 8529
law 8539
subst 8531 8082 8095 8538 8540
+ 1 8085
= 8086 8542
refl 8083
law 8544
subst 8543 5172 8104 8439 8545
subst 8517 8529 8518 8541 8546
subst 8517 8518 8446 8528 8547
refl 8089
law 8549
subst 8516 8083 8446 8548 8550
subst 8092 8503 8447 8514 8551
subst 8092 8447 8099 8502 8552
subst 8092 8099 8077 8445 8553
+ 8086 1
= 8087 8555
= 1 8090
subst 8557 5175 17 4789 8509
refl 8084
law 8559
subst 8556 17 5175 8558 8560
subst 8088 8089 8077 8554 8561
+ 1 127
= 613 8563
refl 4247
law 8565
subst 8564 127 8083 4789 8566
subst 8081 8084 8077 8562 8567
subst 8080 4247 8077 8568 4789
mp 8078 8079 8569
intro 8570
mp 8075 4789 8571
intro 8572
gen 8573
mp 7552 8068 8574
intro 8575
dne 8576
mp 7549 4789 8577
intro 8578
gen 8579
mp 7347 7545 8580
intro 8581
dne 8582
intro 8583
mp 6667 4789 6463
intro 8585
dne 8586
mp 3231 8584 8587
intro 8588
mp 6666 4789 4789
intro 8590
intro 8591
mp 6667 4789 8592
intro 8593
dne 8594
mp 6666 8589 8595
intro 8596
mp 6668 4789 4789
intro 8598
intro 8599
mp 6670 4789 8600
intro 8601
dne 8602
mp 6668 8597 8603
intro 8604
mp 6544 4789 4789
intro 8606
intro 8607
mp 6670 4789 8608
intro 8609
dne 8610
mp 6544 8605 8611
intro 8612
mp 6671 8613 4789
mp 7344 4789 8614
intro 8615
gen 8616
mp 6673 4789 8617
intro 8618
dne 8619
mp 7340 4789 8620
intro 8621
gen 8622
mp 6676 7336 8623
intro 8624
dne 8625
intro 8626
intro 8627
gen 8628
intro 8629
gen 8630
mp 5726 6509 8631
intro 8632
intro 8633
intro 8634
gen 8635
gen 8636
mp 4681 5679 8637
intro 8638
= 4991 17
imp 8640 89
all 8641
imp 8642 89
= 5031 127
imp 8644 89
all 8645
imp 8646 89
= 127 278
imp 8648 89
= 403 441
imp 8650 89
all 8651
imp 8652 89
= 5207 17
imp 8654 89
all 8655
imp 2511 206
imp 432 1844
imp 8658 89
imp 8659 89
imp 1396 8660
imp 8661 89
imp 8662 89
imp 2517 8663
imp 8664 89
imp 8665 89
all 8666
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
imp 2516 8677
imp 8678 89
imp 8657 8679
imp 8680 89
= 7574 5
imp 8682 89
all 8683
imp 8684 89
imp 8681 8685
imp 3964 89
= 3107 17
imp 8688 89
all 8689
imp 8690 89
imp 8691 206
= 25 302
imp 8693 89
all 8694
imp 8695 89
= 1286 404
imp 3152 1961
imp 8698 89
imp 8699 89
imp 8697 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8696 8714
imp 8715 89
imp 8692 8716
imp 8717 89
= 7617 5
imp 8719 89
all 8720
imp 8721 89
imp 8718 8722
all 8723
imp 2971 8724
imp 207 8725
imp 7597 8726
spec 4362 278 4789
spec 8727 127 8728
mp 5202 8729 4789
= 0 127
= 0 1
imp 8732 89
imp 737 8733
spec 204 0 4789
spec 8734 127 8735
= 246 306
imp 8737 89
all 8738
imp 8739 89
imp 4131 737
imp 8740 8741
imp 123 737
imp 733 8743
all 8744
spec 140 51 4789
spec 8745 306 8746
spec 8742 127 8747
spec 250 51 4789
mp 8740 8748 8749
mp 4509 8750 4789
mp 851 8736 8751
refl 127
law 8753
subst 4510 127 0 4789 8754
mp 8731 8752 8755
intro 8756
mp 8687 8730 8757
mp 8653 8758 4789
spec 8686 5 8759
mp 4581 8760 4789
= 5175 142
imp 8762 89
all 8763
imp 8764 89
* 5029 1
= 8766 17
imp 8767 89
all 8768
imp 2557 666
imp 8770 89
imp 8771 89
imp 319 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 4470 2554
all 8781
all 8782
s 5319
+ 8784 1
= 8785 4479
imp 8786 89
all 8787
imp 8788 89
+ 4484 5319
= 17 8790
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 8789 8795
imp 8796 89
imp 8797 89
imp 8783 8798
imp 8799 89
imp 8800 89
imp 319 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 4470 3192
all 8810
all 8811
s 7840
+ 8813 1
= 8814 4479
imp 8815 89
all 8816
imp 8817 89
+ 4484 7840
= 17 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8818 8824
imp 8825 89
imp 8826 89
imp 8812 8827
imp 8828 89
imp 8829 89
imp 319 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
= 8321 5
imp 8839 89
all 8840
imp 8841 89
imp 3219 8842
imp 8838 8843
imp 5191 8844
imp 4470 519
all 8846
all 8847
= 403 4479
imp 8849 89
all 8850
imp 8851 89
+ 4484 142
= 17 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8852 8858
imp 8859 89
imp 8860 89
imp 8848 8861
imp 8862 89
imp 8863 89
imp 319 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 1291 519
all 8873
all 8874
imp 8875 5500
imp 8876 89
imp 8877 89
imp 319 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 3782
imp 8872 8887
imp 7586 8888
all 8889
imp 4470 3331
all 8891
all 8892
imp 8893 8861
imp 8894 89
imp 8895 89
imp 319 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 1616 3331
all 8905
all 8906
imp 8907 1635
imp 8908 89
imp 8909 89
imp 319 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 3782
imp 8904 8919
imp 4297 8920
all 8921
all 8922
imp 7817 4207
imp 8924 89
imp 8925 89
imp 319 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 1616 2709
all 8935
all 8936
imp 8937 1635
imp 8938 89
imp 8939 89
imp 319 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 3782
imp 8934 8949
imp 147 8950
all 8951
all 8952
all 8953
spec 4465 278 4789
spec 8954 306 8955
spec 8923 142 8956
spec 8890 4775 8957
spec 8845 5 8958
mp 4235 8959 4789
spec 4504 278 4789
mp 8809 8960 8961
mp 8780 8962 4789
= 7745 278
imp 8964 89
all 8965
imp 8966 89
= 7842 441
imp 8968 89
all 8969
imp 8970 89
* 70 5
* 7744 8972
= 8973 278
spec 8969 8972 4789
* 163 17
* 7841 8976
= 8977 1
* 8238 8220
* 288 127
* 8980 8222
= 8981 1
* 142 8220
* 278 8222
= 8984 1
refl 278
law 8986
subst 5196 278 3915 4789 8987
= 8984 3788
refl 8983
law 8990
subst 8989 8220 127 4789 8991
subst 8985 3915 278 8988 8992
* 1 8222
= 8981 8994
refl 8979
law 8996
subst 8995 8238 142 4789 8997
subst 8982 8983 278 8993 8998
* 8397 5
* 8238 9000
* 302 8252
* 9002 17
* 8980 9003
* 7617 17
* 8980 9005
= 9004 9006
refl 9001
law 9008
subst 9007 7617 523 4789 9009
* 5 8111
* 1 9011
= 1 9004
= 9004 1
* 5 8107
* 1 9015
* 8227 9016
* 127 288
* 17 8138
* 5 9019
* 9018 9020
= 9021 1
* 1 8110
* 17 9023
* 17 8371
* 5 9025
* 127 9026
= 9027 1
* 17 8110
* 1 9029
* 127 9025
* 5 9031
= 9032 59
= 9031 1
* 5 17
* 9035 8109
* 4057 1
* 17 746
= 9037 9038
spec 8189 17 8190
spec 9039 8109 9040
* 69 8109
* 840 8371
* 1 8371
= 9043 9044
= 746 2913
spec 66 17 4789
spec 9046 5 9047
refl 9042
law 9049
subst 9045 69 9035 9048 9050
= 1 9043
* 127 70
= 4011 9053
* 3819 1
* 142 59
= 9055 9056
all 9057
spec 86 17 4789
spec 9058 5 9059
spec 9054 8109 9060
subst 9052 9042 9029 9061 9050
subst 9034 9042 9036 9051 9062
subst 9034 9036 9011 9041 9063
refl 9030
law 9065
subst 9033 9029 9011 9064 9066
* 8533 8110
* 5 127
* 9069 1
* 5 746
= 9070 9071
spec 85 17 8302
spec 9072 8110 9073
* 70 8110
* 163 9025
* 1 9025
= 9076 9077
spec 9046 1 9047
refl 9075
law 9080
subst 9078 70 8533 9079 9081
= 1 9076
spec 9058 1 9059
spec 8188 8110 9084
subst 9083 9075 9024 9085 9081
subst 9028 9075 9068 9082 9086
subst 9028 9068 9030 9074 9087
subst 9028 9030 9012 9067 9088
* 302 9016
* 17 9090
* 288 9020
* 127 9092
= 9093 746
= 9092 1
* 302 9015
* 1 9096
* 288 9019
* 5 9098
= 9099 59
= 9098 1
* 5 8393
* 288 8138
* 17 9103
= 9104 70
= 9103 1
* 8107 302
* 8138 1
* 302 7775
= 9108 9109
spec 8256 302 8257
spec 9110 302 9111
* 288 302
* 9113 288
* 1 288
= 9114 9115
= 7775 9115
spec 66 302 4789
spec 9117 523 9118
refl 8402
law 9120
subst 9116 8069 8107 9119 9121
= 1 9114
* 9113 1
* 288 7617
= 9124 9125
* 615 5
* 9127 1
* 615 59
= 9128 9129
all 9130
spec 86 302 4789
spec 9131 523 9132
spec 9126 302 9133
subst 9123 8402 8393 9134 9121
subst 9106 8402 9107 9122 9135
subst 9106 9107 8109 9112 9136
refl 9102
law 9138
subst 9105 8393 8109 9137 9139
* 2883 8107
* 17 288
* 9142 1
* 17 7775
= 9143 9144
spec 8189 302 8190
spec 9145 8107 9146
* 8209 8107
* 288 17
* 9149 8138
* 1 8138
= 9150 9151
spec 9117 5 9118
refl 9148
law 9154
subst 9152 8209 2883 9153 9155
= 1 9150
* 9149 1
* 288 70
= 9158 9159
spec 9131 5 9132
spec 9160 8107 9161
subst 9157 9148 9096 9162 9155
subst 9101 9148 9141 9156 9163
subst 9101 9141 9102 9147 9164
subst 9101 9102 8110 9140 9165
refl 9097
law 9167
subst 9100 9096 8110 9166 9168
* 8240 9015
* 4364 1
* 5 7775
= 9171 9172
spec 85 302 8302
spec 9173 9015 9174
* 7617 9015
* 8252 9019
* 1 9019
= 9177 9178
spec 9117 1 9118
refl 9176
law 9181
subst 9179 7617 8240 9180 9182
= 1 9177
spec 9131 1 9132
spec 8255 9015 9185
subst 9184 9176 9090 9186 9182
subst 9095 9176 9170 9183 9187
subst 9095 9170 9097 9175 9188
subst 9095 9097 9023 9169 9189
refl 9091
law 9191
subst 9094 9090 9023 9190 9192
* 9018 1
* 127 7775
= 9194 9195
spec 9058 302 9059
spec 9196 9016 9197
subst 9022 9091 9024 9193 9198
subst 9022 9024 9012 9089 9199
* 8227 9000
* 9018 9003
= 9202 9194
= 9003 1
* 1 8107
* 9205 5
* 5 8138
* 9207 17
= 9208 1
* 8107 5
* 1 9210
* 8138 17
* 5 9212
= 9213 59
= 9212 1
* 523 2883
* 302 9142
= 9217 1
* 2300 302
spec 8233 302 8234
* 8236 302
* 8238 288
= 9222 9115
refl 9221
law 9224
subst 9223 8236 2300 8244 9225
= 1 9222
spec 8251 302 8258
subst 9227 9221 9216 9228 9225
subst 9218 9221 9219 9226 9229
subst 9218 9219 9015 9220 9230
* 523 8209
* 302 9149
= 9233 7617
refl 9232
law 9235
subst 9234 8209 2883 9153 9236
spec 9110 5 9111
subst 9215 9232 9216 9237 9238
subst 9215 9216 9015 9231 9239
refl 9211
law 9241
subst 9214 9210 9015 9240 9242
* 9207 1
* 5 9108
= 9244 9245
spec 85 8107 8302
spec 9246 5 9247
subst 9209 9211 9016 9243 9248
= 9003 8533
= 9002 1
* 523 8240
* 302 4364
= 9253 1
* 8198 302
spec 8333 302 8334
* 7574 302
* 8209 288
= 9258 9115
refl 9257
law 9260
subst 9259 7574 8198 8339 9261
= 1 9258
spec 8212 302 8344
subst 9263 9257 9252 9264 9261
subst 9254 9257 9255 9262 9265
subst 9254 9255 9205 9256 9266
= 9002 7617
refl 8397
law 9269
subst 9268 7617 8240 9180 9270
subst 9251 9252 9205 9267 9271
refl 9000
law 9273
subst 9250 8397 9205 9272 9274
subst 9204 9206 9016 9249 9275
refl 9201
law 9277
subst 9203 9000 9016 9276 9278
* 1 9003
= 9004 9280
spec 9117 17 9118
subst 9281 8238 8227 9282 9009
subst 9014 9201 9017 9279 9283
subst 9014 9017 9012 9200 9284
subst 9013 9001 9012 9285 9009
* 1 9035
* 8109 9287
* 5 4057
* 8371 9289
= 9290 1
* 5 8178
* 1 9292
* 523 9293
* 127 7840
* 17 9295
* 5 9296
* 302 9297
= 9298 1
* 523 9292
* 1 9300
* 302 9296
* 5 9302
= 9303 59
= 9302 1
* 5 8179
* 302 9295
* 17 9307
= 9308 70
= 9307 1
* 8182 5319
* 127 302
* 9312 1
* 127 7617
= 9313 9314
spec 9058 523 9059
spec 9315 5319 9316
* 5317 7840
* 1 7840
= 9318 9319
spec 8242 17 8243
refl 8195
law 9322
subst 9320 8194 8182 9321 9323
= 1 9318
* 5317 1
* 302 746
= 9326 9327
spec 8256 17 8257
spec 9328 5319 9329
subst 9325 8195 8179 9330 9323
subst 9310 8195 9311 9324 9331
subst 9310 9311 8111 9317 9332
refl 9306
law 9334
subst 9309 8179 8111 9333 9335
* 2300 8178
spec 8233 8178 8234
* 8236 8178
* 8238 9295
* 1 9295
= 9340 9341
refl 9339
law 9343
subst 9342 8236 2300 8244 9344
= 1 9340
spec 8251 8178 8258
subst 9346 9339 9300 9347 9344
subst 9305 9339 9337 9345 9348
subst 9305 9337 9306 9338 9349
subst 9305 9306 9011 9336 9350
refl 9301
law 9352
subst 9304 9300 9011 9351 9353
* 8198 9292
spec 8333 9292 8334
* 7574 9292
* 8209 9296
* 1 9296
= 9358 9359
refl 9357
law 9361
subst 9360 7574 8198 8339 9362
= 1 9358
spec 8212 9292 8344
subst 9364 9357 9294 9365 9362
subst 9299 9357 9355 9363 9366
subst 9299 9355 9301 9356 9367
subst 9299 9301 9012 9354 9368
* 5319 9287
* 523 9370
* 7840 9289
* 302 9372
= 9373 7617
= 9372 1
* 5 8227
* 1 9376
* 302 9377
* 17 9018
* 5 9379
* 288 9380
= 9381 1
* 302 9376
* 1 9383
* 288 9379
* 5 9385
= 9386 59
= 9385 1
* 5 8228
* 288 9018
* 17 9390
= 9391 70
= 9390 1
* 8227 302
spec 9196 302 9197
* 8980 288
= 9396 9115
refl 8239
law 9398
subst 9397 8238 8227 9282 9399
= 1 9396
* 8980 1
* 288 746
= 9402 9403
spec 9131 17 9132
spec 9404 302 9405
subst 9401 8239 8228 9406 9399
subst 9393 8239 9394 9400 9407
subst 9393 9394 8178 9395 9408
refl 9389
law 9410
subst 9392 8228 8178 9409 9411
* 2883 8227
spec 9145 8227 9146
* 8209 8227
* 9149 9018
* 1 9018
= 9416 9417
refl 9415
law 9419
subst 9418 8209 2883 9153 9420
= 1 9416
spec 9160 8227 9161
subst 9422 9415 9383 9423 9420
subst 9388 9415 9413 9421 9424
subst 9388 9413 9389 9414 9425
subst 9388 9389 9292 9412 9426
refl 9384
law 9428
subst 9387 9383 9292 9427 9429
* 8240 9376
spec 9173 9376 9174
* 7617 9376
* 8252 9379
* 1 9379
= 9434 9435
refl 9433
law 9437
subst 9436 7617 8240 9180 9438
= 1 9434
spec 8255 9376 9185
subst 9440 9433 9378 9441 9438
subst 9382 9433 9431 9439 9442
subst 9382 9431 9384 9432 9443
subst 9382 9384 9293 9430 9444
* 302 9287
* 302 9446
* 288 9289
* 288 9448
= 9449 7775
= 9448 1
* 302 9035
* 1 9452
* 288 4057
* 5 9454
= 9455 59
= 9454 1
* 5 8238
* 17 8980
= 9459 70
refl 9458
law 9461
subst 9460 8238 8227 9282 9462
* 2883 17
spec 9145 17 9146
* 8209 17
* 9149 127
= 9467 2913
refl 9466
law 9469
subst 9468 8209 2883 9153 9470
= 1 9467
spec 9160 17 9161
subst 9472 9466 9452 9473 9470
subst 9457 9466 9464 9471 9474
subst 9457 9464 9458 9465 9475
subst 9457 9458 9376 9463 9476
refl 9453
law 9478
subst 9456 9452 9376 9477 9479
* 8240 9035
spec 9173 9035 9174
* 7617 9035
* 8252 4057
* 1 4057
= 9484 9485
refl 9483
law 9487
subst 9486 7617 8240 9180 9488
= 1 9484
spec 8255 9035 9185
subst 9490 9483 9446 9491 9488
subst 9451 9483 9481 9489 9492
subst 9451 9481 9453 9482 9493
subst 9451 9453 9377 9480 9494
refl 9447
law 9496
subst 9450 9446 9377 9495 9497
* 7840 1
* 288 7775
= 9499 9500
spec 9131 302 9132
spec 9501 9287 9502
subst 9375 9447 9378 9498 9503
subst 9375 9378 9293 9445 9504
refl 9371
law 9506
subst 9374 9370 9293 9505 9507
* 302 9499
= 8374 9509
spec 8256 5319 8257
spec 9510 9287 9511
subst 9291 9371 9294 9508 9512
subst 9291 9294 9012 9369 9513
* 8109 8972
* 8371 8976
= 9516 8374
= 8976 1
* 8533 5
* 9069 17
= 9520 1
* 1 69
* 5 840
= 9523 59
refl 9522
law 9525
subst 9524 69 9035 9048 9526
spec 9072 5 9073
subst 9521 9522 9287 9527 9528
= 8976 8533
refl 8972
law 9531
subst 9530 70 8533 9079 9532
subst 9518 9519 9287 9529 9533
refl 9515
law 9535
subst 9517 8972 9287 9534 9536
* 1 8976
= 8977 9538
= 7841 1
* 288 9113
= 9541 7775
refl 8418
law 9543
subst 9542 8069 8107 9119 9544
spec 9501 523 9502
subst 9540 8418 8393 9545 9546
subst 9540 8393 8109 9137 9547
refl 8973
law 9549
subst 9539 7744 8109 9548 9550
subst 8978 9515 9288 9537 9551
subst 8978 9288 9012 9514 9552
subst 8978 9012 9001 9286 9553
subst 8978 9001 8979 9010 9554
subst 8978 8979 278 8999 9555
mp 8974 8975 9556
intro 9557
mp 8971 4789 9558
intro 9559
gen 9560
mp 7620 4789 9561
intro 9562
dne 9563
mp 8967 4789 9564
intro 9565
gen 9566
mp 8769 8963 9567
intro 9568
dne 9569
mp 8765 4789 9570
intro 9571
gen 9572
mp 8656 8761 9573
intro 9574
dne 9575
intro 9576
= 297 5
imp 9578 89
all 9579
imp 9580 89
= 142 1
imp 9582 89
= 364 5
imp 9584 89
all 9585
imp 9586 89
imp 9583 9587
imp 9581 9588
spec 225 127 4789
spec 9589 278 9590
mp 4535 9591 4789
mp 8649 9592 4789
mp 8653 9577 9593
mp 8647 4789 9594
intro 9595
* 4775 278
* 9597 1
= 9598 5
imp 9599 89
all 9600
= 184 4477
imp 9602 89
all 9603
imp 9604 89
imp 9605 4379
all 9606
all 9607
* 5173 523
s 9609
+ 9610 1
s 4477
* 9612 5
s 9613
= 9611 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 9609
= 17 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
imp 9627 89
imp 9608 9628
imp 9629 89
imp 9630 89
imp 319 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9605 2554
all 9640
all 9641
* 5319 302
s 9643
+ 9644 1
= 9645 9614
imp 9646 89
all 9647
imp 9648 89
+ 9619 9643
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 89
imp 9642 9658
imp 9659 89
imp 9660 89
imp 319 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
* 5029 441
* 9670 1
= 9671 5
imp 9672 89
all 9673
imp 9674 89
imp 2568 9675
imp 9669 9676
imp 4754 9677
imp 9605 3192
all 9679
all 9680
= 403 9614
imp 9682 89
all 9683
imp 9684 89
+ 9619 142
= 17 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 9693 89
imp 9681 9694
imp 9695 89
imp 9696 89
imp 319 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 3219 3782
imp 9705 9706
imp 5206 9707
all 9708
* 4604 142
imp 9605 519
all 9711
all 9712
imp 9713 9694
imp 9714 89
imp 9715 89
imp 319 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 1616 519
all 9725
all 9726
imp 9727 1635
imp 9728 89
imp 9729 89
imp 319 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 3782
imp 9724 9739
imp 4685 9740
all 9741
all 9742
imp 436 3331
all 9744
all 9745
imp 9746 4207
imp 9747 89
imp 9748 89
imp 319 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 8919
imp 147 9758
all 9759
all 9760
all 9761
spec 4465 142 4789
spec 9762 4477 9763
spec 9743 127 9764
spec 9709 9710 9765
spec 9678 1 9766
= 4517 5
imp 9768 89
all 9769
imp 9770 89
subst 4510 127 278 4789 8754
subst 9771 278 127 9772 4789
mp 4521 9767 9773
imp 4470 4379
all 9775
all 9776
s 5173
+ 9778 1
= 9779 4479
imp 9780 89
all 9781
imp 9782 89
+ 4484 5173
= 17 9784
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
imp 9783 9789
imp 9790 89
imp 9791 89
imp 9777 9792
imp 9793 89
imp 9794 89
imp 319 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 5862 89
imp 8783 9804
imp 9805 89
imp 9806 89
imp 319 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
s 9312
+ 9816 1
= 9817 9614
imp 9818 89
all 9819
imp 9820 89
+ 9619 9312
= 17 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
imp 9642 9830
imp 9831 89
imp 9832 89
imp 319 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9815 9841
imp 1153 3192
all 9843
all 9844
imp 9845 1229
imp 9846 89
imp 9847 89
imp 319 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 1244 3192
all 9857
all 9858
s 9018
+ 9860 1
= 9861 1253
imp 9862 89
all 9863
imp 9864 89
+ 1258 9018
= 17 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 89
imp 9859 9874
imp 9875 89
imp 9876 89
imp 319 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9856 9885
all 9886
spec 2362 142 4789
spec 9887 306 9888
spec 9842 4604 9889
spec 4504 142 4789
mp 9803 9890 9891
mp 9639 9774 9892
mp 4592 9893 4789
* 746 1
* 9895 5
* 5174 9896
= 9897 142
spec 8965 9896 4789
* 3819 5
* 9900 17
* 7744 9901
= 9902 1
* 9670 5
* 127 9904
* 9609 17
* 142 9906
= 9907 1
refl 142
law 9909
subst 4236 142 840 4789 9910
= 9907 3821
refl 9905
law 9913
subst 9912 9904 17 4789 9914
subst 9908 840 142 9911 9915
* 7574 7574
* 9917 441
* 9918 5
* 127 9919
* 8209 8209
* 9921 523
* 9922 17
* 142 9923
= 9924 1
* 441 7574
* 9926 441
* 9927 5
* 127 9928
* 9232 523
* 9930 17
* 142 9931
* 8336 17
* 142 9933
= 9932 9934
refl 9929
law 9936
subst 9935 7574 441 4789 9937
* 1 8209
* 9939 523
* 9940 17
* 142 9941
= 9924 9942
refl 9920
law 9944
subst 9943 7574 441 4789 9945
subst 9925 9929 9905 9938 9946
* 127 8093
* 5 9948
* 1 9949
* 1 9950
= 1 9924
* 1 8095
* 1 9953
* 127 9954
* 5 9011
* 142 9956
= 9957 1
* 127 9953
* 1 9959
* 142 9011
* 5 9961
= 9962 59
= 9961 1
* 127 8095
* 1 9965
* 142 8111
* 5 9967
= 9968 59
= 9967 1
* 9069 8093
* 4052 1
* 17 3821
= 9972 9973
spec 8189 127 8190
spec 9974 8093 9975
* 163 8093
* 161 8109
* 1 8109
= 9978 9979
* 1 142
= 3821 9981
spec 66 127 4789
spec 9982 5 9983
refl 9977
law 9985
subst 9980 163 9069 9984 9986
= 1 9978
* 161 1
* 142 70
= 9989 9990
spec 6286 5 6287
spec 9991 8093 9992
subst 9988 9977 9965 9993 9986
subst 9970 9977 9971 9987 9994
subst 9970 9971 9949 9976 9995
refl 9966
law 9997
subst 9969 9965 9949 9996 9998
* 2913 8095
* 5 142
* 10001 1
* 5 3821
= 10002 10003
spec 85 127 8302
spec 10004 8095 10005
* 746 8095
* 3819 8111
* 1 8111
= 10008 10009
spec 9982 1 9983
refl 10007
law 10012
subst 10010 746 2913 10011 10013
= 1 10008
spec 6286 1 6287
spec 9057 8095 10016
subst 10015 10007 9959 10017 10013
subst 9964 10007 10000 10014 10018
subst 9964 10000 9966 10006 10019
subst 9964 9966 9950 9999 10020
refl 9960
law 10022
subst 9963 9959 9950 10021 10023
* 2913 9953
spec 10004 9953 10005
* 746 9953
* 3819 9011
= 10028 9012
refl 10027
law 10030
subst 10029 746 2913 10011 10031
= 1 10028
spec 9057 9953 10016
subst 10033 10027 9955 10034 10031
subst 9958 10027 10025 10032 10035
subst 9958 10025 9960 10026 10036
subst 9958 9960 9951 10024 10037
= 9924 3821
= 9923 1
* 1 8094
* 10041 5
* 5 8110
* 10043 17
= 10044 1
* 8094 5
* 1 10046
* 8110 17
* 5 10048
= 10049 59
= 10048 1
* 1 8166
* 5 8169
= 10053 59
refl 10052
law 10055
subst 10054 8166 8095 8285 10056
* 8110 1
* 5 8279
= 10058 10059
spec 85 8093 8302
spec 10060 5 10061
subst 10051 10052 9953 10057 10062
refl 10047
law 10064
subst 10050 10046 9953 10063 10065
* 10043 1
* 5 10058
= 10067 10068
spec 85 8094 8302
spec 10069 5 10070
subst 10045 10047 9954 10066 10071
= 9923 8533
= 9922 1
* 1 8292
* 10075 441
* 5 8294
* 10077 523
= 10078 1
* 8292 441
* 1 10080
* 8294 523
* 5 10082
= 10083 59
= 10082 1
* 1 5174
* 5 7744
= 10087 59
refl 10086
law 10089
subst 10088 5174 8093 8425 10090
* 8294 1
* 5 8269
= 10092 10093
spec 85 5173 8302
spec 10094 441 10095
subst 10085 10086 8094 10091 10096
refl 10081
law 10098
subst 10084 10080 8094 10097 10099
* 10077 1
* 5 10092
= 10101 10102
spec 85 8292 8302
spec 10103 441 10104
subst 10079 10081 10041 10100 10105
= 9922 8198
= 9921 1
* 8198 8198
* 2883 2883
= 10110 1
* 1 8327
* 5 8328
= 10113 59
refl 10112
law 10115
subst 10114 8327 8292 8348 10116
spec 8333 8198 8334
subst 10111 10112 10075 10117 10118
* 8198 7574
* 2883 8209
= 10121 8331
refl 10120
law 10123
subst 10122 7574 8198 8339 10124
= 9921 9939
refl 9917
law 10127
subst 10126 7574 8198 8339 10128
subst 10108 10120 10109 10125 10129
subst 10108 10109 10075 10119 10130
refl 9918
law 10132
subst 10107 9917 10075 10131 10133
subst 10074 10076 10041 10106 10134
refl 9919
law 10136
subst 10073 9918 10041 10135 10137
subst 10040 10042 9954 10072 10138
subst 10039 9919 9954 10139 9945
subst 9925 9955 9951 10038 10140
subst 9952 9920 9951 10141 9945
* 1 9069
* 1 10143
* 8093 10144
* 5 4052
* 5 10146
* 8109 10147
= 10148 1
* 127 5173
* 5 10150
* 1 10151
* 1 10152
* 441 10153
* 142 5319
* 17 10155
* 5 10156
* 5 10157
* 523 10158
= 10159 1
* 441 10152
* 1 10161
* 523 10157
* 5 10163
= 10164 59
= 10163 1
* 441 10151
* 1 10167
* 523 10156
* 5 10169
= 10170 59
= 10169 1
* 441 10150
* 5 10173
* 523 10155
* 17 10175
= 10176 70
= 10175 1
* 127 441
* 10179 5173
* 142 523
* 10181 1
* 142 7574
= 10182 10183
spec 6286 441 6287
spec 10184 5173 10185
* 441 127
* 10187 5173
* 523 142
* 10189 5319
= 10190 8196
spec 8199 127 8200
refl 10188
law 10193
subst 10191 10187 10179 10192 10194
= 1 10190
* 10189 1
* 523 3821
= 10197 10198
spec 8213 127 8214
spec 10199 5173 10200
subst 10196 10188 10173 10201 10194
subst 10178 10188 10180 10195 10202
subst 10178 10180 9948 10186 10203
refl 10174
law 10205
subst 10177 10173 9948 10204 10206
* 2839 10150
spec 8185 10150 8191
* 6304 10150
* 8194 10155
* 1 10155
= 10211 10212
refl 10210
law 10214
subst 10213 6304 2839 8201 10215
= 1 10211
spec 8208 10150 8215
subst 10217 10210 10167 10218 10215
subst 10172 10210 10208 10216 10219
subst 10172 10208 10174 10209 10220
subst 10172 10174 9949 10207 10221
refl 10168
law 10223
subst 10171 10167 9949 10222 10224
* 8297 10151
spec 8301 10151 8303
* 5207 10151
* 8236 10156
* 1 10156
= 10229 10230
refl 10228
law 10232
subst 10231 5207 8297 8308 10233
= 1 10229
spec 8315 10151 8316
subst 10235 10228 10161 10236 10233
subst 10166 10228 10226 10234 10237
subst 10166 10226 10168 10227 10238
subst 10166 10168 9950 10225 10239
refl 10162
law 10241
subst 10165 10161 9950 10240 10242
* 8297 10152
spec 8301 10152 8303
* 5207 10152
* 8236 10157
* 1 10157
= 10247 10248
refl 10246
law 10250
subst 10249 5207 8297 8308 10251
= 1 10247
spec 8315 10152 8316
subst 10253 10246 10154 10254 10251
subst 10160 10246 10244 10252 10255
subst 10160 10244 10162 10245 10256
subst 10160 10162 9951 10243 10257
* 5173 10144
* 441 10259
* 5319 10147
* 523 10261
= 10262 7574
= 10261 1
* 127 523
* 5 10265
* 1 10266
* 1 10267
* 523 10268
* 142 302
* 17 10270
* 5 10271
* 5 10272
* 302 10273
= 10274 1
* 523 10267
* 1 10276
* 302 10272
* 5 10278
= 10279 59
= 10278 1
* 523 10266
* 1 10282
* 302 10271
* 5 10284
= 10285 59
= 10284 1
* 523 10265
* 5 10288
* 302 10270
* 17 10290
= 10291 70
= 10290 1
* 10265 523
* 10270 1
* 142 7617
= 10295 10296
spec 6286 523 6287
spec 10297 523 10298
* 523 127
* 10300 523
* 302 142
* 10302 302
= 10303 8240
spec 8242 127 8243
refl 10301
law 10306
subst 10304 10300 10265 10305 10307
= 1 10303
* 10302 1
* 302 3821
= 10310 10311
spec 8256 127 8257
spec 10312 523 10313
subst 10309 10301 10288 10314 10307
subst 10293 10301 10294 10308 10315
subst 10293 10294 10150 10299 10316
refl 10289
law 10318
subst 10292 10288 10150 10317 10319
* 2300 10265
spec 8233 10265 8234
* 8236 10265
* 8238 10270
* 1 10270
= 10324 10325
refl 10323
law 10327
subst 10326 8236 2300 8244 10328
= 1 10324
spec 8251 10265 8258
subst 10330 10323 10282 10331 10328
subst 10287 10323 10321 10329 10332
subst 10287 10321 10289 10322 10333
subst 10287 10289 10151 10320 10334
refl 10283
law 10336
subst 10286 10282 10151 10335 10337
* 8198 10266
spec 8333 10266 8334
* 7574 10266
* 8209 10271
* 1 10271
= 10342 10343
refl 10341
law 10345
subst 10344 7574 8198 8339 10346
= 1 10342
spec 8212 10266 8344
subst 10348 10341 10276 10349 10346
subst 10281 10341 10339 10347 10350
subst 10281 10339 10283 10340 10351
subst 10281 10283 10152 10338 10352
refl 10277
law 10354
subst 10280 10276 10152 10353 10355
* 8198 10267
spec 8333 10267 8334
* 7574 10267
* 8209 10272
* 1 10272
= 10360 10361
refl 10359
law 10363
subst 10362 7574 8198 8339 10364
= 1 10360
spec 8212 10267 8344
subst 10366 10359 10269 10367 10364
subst 10275 10359 10357 10365 10368
subst 10275 10357 10277 10358 10369
subst 10275 10277 10153 10356 10370
* 523 10144
* 523 10372
* 302 10147
* 302 10374
= 10375 7617
= 10374 1
* 523 10143
* 1 10378
* 302 10146
* 5 10380
= 10381 59
= 10380 1
* 523 9069
* 1 10384
* 302 4052
* 5 10386
= 10387 59
= 10386 1
* 5 10300
* 17 10302
= 10391 70
refl 10390
law 10393
subst 10392 10300 10265 10305 10394
* 2300 127
spec 8233 127 8234
* 8236 127
* 8238 142
= 10399 9981
refl 10398
law 10401
subst 10400 8236 2300 8244 10402
= 1 10399
spec 8251 127 8258
subst 10404 10398 10384 10405 10402
subst 10389 10398 10396 10403 10406
subst 10389 10396 10390 10397 10407
subst 10389 10390 10266 10395 10408
refl 10385
law 10410
subst 10388 10384 10266 10409 10411
* 8198 9069
spec 8333 9069 8334
* 7574 9069
* 8209 4052
* 1 4052
= 10416 10417
refl 10415
law 10419
subst 10418 7574 8198 8339 10420
= 1 10416
spec 8212 9069 8344
subst 10422 10415 10378 10423 10420
subst 10383 10415 10413 10421 10424
subst 10383 10413 10385 10414 10425
subst 10383 10385 10267 10412 10426
refl 10379
law 10428
subst 10382 10378 10267 10427 10429
* 8198 10143
spec 8333 10143 8334
* 7574 10143
* 8209 10146
* 1 10146
= 10434 10435
refl 10433
law 10437
subst 10436 7574 8198 8339 10438
= 1 10434
spec 8212 10143 8344
subst 10440 10433 10372 10441 10438
subst 10377 10433 10431 10439 10442
subst 10377 10431 10379 10432 10443
subst 10377 10379 10268 10430 10444
refl 10373
law 10446
subst 10376 10372 10268 10445 10447
spec 8271 10144 8272
subst 10264 10373 10269 10448 10449
subst 10264 10269 10153 10371 10450
refl 10260
law 10452
subst 10263 10259 10153 10451 10453
spec 8281 10144 8282
subst 10149 10260 10154 10454 10455
subst 10149 10154 9951 10258 10456
* 8093 9896
* 8109 9901
= 10459 8279
= 9901 1
* 1 2913
* 10462 5
* 5 10001
* 10464 17
= 10465 1
* 2913 5
* 1 10467
* 10001 17
* 5 10469
= 10470 59
= 10469 1
* 1 163
* 5 161
= 10474 59
refl 10473
law 10476
subst 10475 163 9069 9984 10477
spec 10004 5 10005
subst 10472 10473 10143 10478 10479
refl 10468
law 10481
subst 10471 10467 10143 10480 10482
* 10464 1
* 5 10002
= 10484 10485
spec 85 2913 8302
spec 10486 5 10487
subst 10466 10468 10144 10483 10488
= 9901 8533
= 9900 1
* 2913 1
* 10001 5
= 10493 1
* 1 746
* 5 3819
= 10496 59
refl 10495
law 10498
subst 10497 746 2913 10011 10499
spec 10004 1 10005
subst 10494 10495 10462 10500 10501
= 9900 64
refl 9895
law 10504
subst 10503 746 2913 10011 10505
subst 10491 10492 10462 10502 10506
refl 9896
law 10508
subst 10490 9895 10462 10507 10509
subst 10461 10463 10144 10489 10510
refl 10458
law 10512
subst 10460 9896 10144 10511 10513
* 1 9901
= 9902 10515
refl 9897
law 10517
subst 10516 5174 8093 8425 10518
subst 9903 10458 10145 10514 10519
subst 9903 10145 9951 10457 10520
subst 9903 9951 9920 10142 10521
subst 9903 9920 9905 9947 10522
subst 9903 9905 142 9916 10523
mp 9898 9899 10524
intro 10525
mp 8967 4789 10526
intro 10527
gen 10528
mp 7577 4789 10529
intro 10530
dne 10531
mp 8765 4789 10532
intro 10533
gen 10534
mp 9601 9894 10535
intro 10536
dne 10537
mp 8647 4789 10538
intro 10539
mp 8649 9596 10540
intro 10541
dne 10542
intro 10543
mp 552 4789 4789
intro 10545
intro 10546
mp 4593 4789 10547
intro 10548
dne 10549
mp 552 10544 10550
intro 10551
mp 4592 4789 4789
intro 10553
intro 10554
mp 4593 4789 10555
intro 10556
dne 10557
mp 4592 10552 10558
intro 10559
mp 4594 4789 4789
intro 10561
intro 10562
mp 4596 4789 10563
intro 10564
dne 10565
mp 4594 10560 10566
intro 10567
mp 4581 4789 4789
intro 10569
intro 10570
mp 4596 4789 10571
intro 10572
dne 10573
mp 4581 10568 10574
intro 10575
mp 4597 10576 4789
mp 8647 4789 10577
intro 10578
gen 10579
mp 4599 4789 10580
intro 10581
dne 10582
mp 8643 4789 10583
intro 10584
gen 10585
mp 4602 4789 10586
intro 10587
dne 10588
intro 10589
intro 10590
intro 10591
intro 10592
intro 10593
intro 10594
gen 10595
gen 10596
gen 10597
gen 10598
mp 4620 8639 10599
intro 10600
imp 3492 2854
all 10602
all 10603
imp 10604 3575
imp 10605 89
imp 10606 89
imp 319 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 4470 2854
all 10616
all 10617
s 6253
+ 10619 1
= 10620 4479
imp 10621 89
all 10622
imp 10623 89
+ 4484 6253
= 17 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10624 10630
imp 10631 89
imp 10632 89
imp 10618 10633
imp 10634 89
imp 10635 89
imp 319 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10615 10644
spec 2362 1 4789
spec 2361 51 10646
spec 10645 1 10647
spec 3586 1 4789
mp 3586 10648 10649
gen 10650
mp 4505 10601 10651
intro 10652
imp 9856 89
all 10654
imp 1153 519
all 10656
all 10657
imp 10658 1229
imp 10659 89
imp 10660 89
imp 319 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
spec 2367 278 4789
spec 10672 1 10673
imp 503 3192
all 10675
all 10676
imp 10677 1491
imp 10678 89
imp 10679 89
imp 319 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
s 10187
+ 10689 1
= 10690 526
imp 10691 89
all 10692
imp 10693 89
+ 531 10187
= 17 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10694 10700
imp 10701 89
imp 10702 89
imp 10677 10703
imp 10704 89
imp 10705 89
imp 319 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
s 10189
+ 10715 1
= 10716 625
imp 10717 89
all 10718
imp 10719 89
+ 630 10189
= 17 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10720 10726
imp 10727 89
imp 10728 89
imp 6038 10729
imp 10730 89
imp 10731 89
imp 319 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
= 3819 1
imp 6049 10741
imp 10740 10742
imp 1291 3331
all 10744
all 10745
imp 10746 2035
imp 10747 89
imp 10748 89
imp 319 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10746 5500
imp 10758 89
imp 10759 89
imp 319 10760
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 119
imp 10757 10769
all 10770
imp 8937 1670
imp 10772 89
imp 10773 89
imp 319 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 8948 119
imp 10782 10783
all 10784
all 10785
spec 2940 441 4789
spec 10786 142 10787
spec 10771 746 10788
spec 10743 17 10789
imp 987 519
all 10791
all 10792
= 10716 5354
imp 10794 89
all 10795
imp 10796 89
+ 5359 10189
= 17 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10797 10803
imp 10804 89
imp 10805 89
imp 10793 10806
imp 10807 89
imp 10808 89
imp 319 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
+ 404 523
= 184 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 519
all 10823
all 10824
s 10300
+ 10826 1
+ 288 278
s 10828
* 10829 5
s 10830
= 10827 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 10300
= 17 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
imp 10844 89
imp 10825 10845
imp 10846 89
imp 10847 89
imp 319 10848
imp 10849 89
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 9738 10856
imp 1153 3331
all 10858
all 10859
imp 10860 1229
imp 10861 89
imp 10862 89
imp 319 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
+ 304 441
= 184 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 3331
all 10877
all 10878
s 5317
+ 10880 1
+ 615 142
s 10882
* 10883 5
s 10884
= 10881 10885
imp 10886 89
all 10887
imp 10888 89
* 1 10885
+ 10890 5317
= 17 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10889 10896
imp 10897 89
imp 10898 89
imp 10879 10899
imp 10900 89
imp 10901 89
imp 319 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10871 10910
all 10911
imp 3195 5432
imp 10913 89
imp 10914 89
imp 319 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 1153 2709
all 10924
all 10925
imp 10926 1229
imp 10927 89
imp 10928 89
imp 319 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
+ 394 441
= 184 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 2709
all 10943
all 10944
+ 404 142
s 10946
* 10947 5
s 10948
= 4399 10949
imp 10950 89
all 10951
imp 10952 89
* 1 10949
+ 10954 4397
= 17 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10953 10960
imp 10961 89
imp 10962 89
imp 10945 10963
imp 10964 89
imp 10965 89
imp 319 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10937 10974
all 10975
all 10976
imp 8886 10977
imp 1153 2457
all 10979
all 10980
imp 10981 1229
imp 10982 89
imp 10983 89
imp 319 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 4168 2457
all 10993
all 10994
imp 10995 4412
imp 10996 89
imp 10997 89
imp 319 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 10992 11006
all 11007
all 11008
imp 10871 11009
all 11010
spec 4429 441 4789
spec 11011 278 11012
spec 10978 127 11013
mp 10923 11014 4789
spec 10912 5 11015
spec 10857 1 11016
mp 9856 11017 4789
subst 10817 951 142 4789 11018
mp 10714 10790 11019
mp 10688 11020 4789
= 746 746
= 3821 3819
imp 11023 89
spec 11024 1 4789
refl 746
law 11026
mp 11022 11025 11027
intro 11028
subst 4282 746 17 11021 11029
mp 3846 4789 11030
intro 11031
gen 11032
mp 10655 10674 11033
intro 11034
dne 11035
mp 750 4789 11036
intro 11037
gen 11038
mp 146 4789 11039
intro 11040
dne 11041
intro 11042
intro 11043
intro 11044
gen 11045
gen 11046
gen 11047
gen 11048
gen 11049
mp 4466 10653 11050
intro 11051
imp 1244 4379
all 11053
all 11054
imp 11055 1601
imp 11056 89
imp 11057 89
imp 319 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
+ 302 442
= 184 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 4379
all 11072
all 11073
+ 441 402
s 11075
* 11076 5
s 11077
= 4399 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 4397
= 17 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
imp 11091 89
imp 11074 11092
imp 11093 89
imp 11094 89
imp 319 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11066 11103
all 11104
imp 4425 11105
all 11106
+ 523 0
= 184 11108
imp 11109 89
all 11110
imp 11111 89
imp 11112 2898
all 11113
all 11114
s 3915
+ 11116 1
* 8040 5
s 11118
= 11117 11119
imp 11120 89
all 11121
imp 11122 89
* 1 11119
+ 11124 3915
= 17 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11123 11130
imp 11131 89
imp 11132 89
imp 11115 11133
imp 11134 89
imp 11135 89
imp 319 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 3433 11144
all 11145
ind 4425
+ 302 0
= 184 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 4379
all 11153
all 11154
+ 441 0
s 11156
* 11157 5
s 11158
= 440 11159
imp 11160 89
all 11161
imp 11162 89
* 1 11159
+ 11164 127
= 17 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11163 11170
imp 11171 89
imp 11172 89
imp 11155 11173
imp 11174 89
imp 11175 89
imp 319 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
= 70 17
imp 714 4379
all 11186
all 11187
imp 11188 1574
imp 11189 89
imp 11190 89
imp 319 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 1586
spec 2870 127 4789
spec 11200 1 11201
mp 3433 11202 4789
refl 1
law 11204
subst 3568 1 51 11203 11205
spec 53 5 4789
subst 11185 51 1 11206 11207
refl 59
law 11209
subst 3647 59 5 11208 11210
imp 987 4379
all 11212
all 11213
= 364 5354
imp 11215 89
all 11216
imp 11217 89
+ 5359 278
= 17 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 11218 11224
imp 11225 89
imp 11226 89
imp 11214 11227
imp 11228 89
imp 11229 89
imp 319 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
= 1 7514
add0 17
law 11240
refl 7309
law 11242
subst 11239 7309 17 11241 11243
subst 11238 17 7309 11244 4789
subst 11184 5 59 11211 11245
intro 11246
gen 11247
mp 11146 11147 11248
imp 1616 2554
all 11250
all 11251
imp 11252 1635
imp 11253 89
imp 11254 89
imp 319 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
= 5 6292
imp 11264 89
imp 11263 11265
imp 11266 89
imp 11267 89
all 11268
= 184 524
imp 11270 89
all 11271
imp 11272 89
imp 11273 2554
all 11274
all 11275
= 440 2583
imp 11277 89
all 11278
imp 11279 89
+ 2588 127
= 17 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 11288 89
imp 11276 11289
imp 11290 89
imp 11291 89
imp 319 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 436 3192
all 11301
all 11302
imp 11303 458
imp 11304 89
imp 11305 89
imp 319 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
= 5 8297
imp 11315 89
imp 11314 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11300 11321
imp 9859 1601
imp 11323 89
imp 11324 89
imp 319 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
= 5 8198
imp 11334 89
imp 9738 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11333 11340
all 11341
spec 2923 142 4789
spec 11342 5 11343
spec 11322 1 11344
mp 11066 11345 4789
+ 288 524
= 184 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 2554
all 11352
all 11353
* 441 142
s 11355
+ 11356 1
+ 523 363
s 11358
* 11359 5
s 11360
= 11357 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 11355
= 17 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
imp 11374 89
imp 11354 11375
imp 11376 89
imp 11377 89
imp 319 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
+ 615 623
= 184 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 3192
all 11392
all 11393
s 11067
* 11395 5
s 11396
= 440 11397
imp 11398 89
all 11399
imp 11400 89
* 1 11397
+ 11402 127
= 17 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11401 11408
imp 11409 89
imp 11410 89
imp 11394 11411
imp 11412 89
imp 11413 89
imp 319 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
* 746 278
* 3819 441
= 11424 1
* 127 6292
* 142 2839
= 11427 3821
refl 5
law 11429
subst 3711 5 6292 4789 11430
refl 11426
law 11432
subst 11428 6292 5 11431 11433
* 1 2333
= 1 11427
= 11427 1
* 2913 278
spec 10004 278 10005
= 11424 8297
refl 11423
law 11441
subst 11440 746 2913 10011 11442
= 1 11424
spec 9057 278 10016
subst 11444 11423 11426 11445 11442
subst 11437 11423 11438 11443 11446
subst 11437 11438 11435 11439 11447
subst 11436 11426 11435 11448 11433
subst 11425 11438 11435 11439 11443
subst 11425 11435 11426 11449 11450
subst 11425 11426 163 11434 11451
imp 987 3192
all 11453
all 11454
* 10189 288
s 11456
+ 11457 1
= 11458 5354
imp 11459 89
all 11460
imp 11461 89
+ 5359 11456
= 17 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11462 11468
imp 11469 89
imp 11470 89
imp 11455 11471
imp 11472 89
imp 11473 89
imp 319 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
s 148
+ 142 183
s 1286
= 11485 1
+ 17 142
+ 51 11487
+ 278 271
= 1 11489
= 11489 1
+ 142 7224
+ 278 3487
= 11493 1
+ 51 148
+ 51 1286
= 11496 246
spec 7982 17 7983
refl 11495
law 11499
subst 11497 148 11487 11498 11500
+ 278 246
= 11502 7989
+ 441 8
+ 5 1355
= 11504 11505
all 11506
spec 34 142 4789
spec 11507 51 11508
spec 11503 17 11509
subst 11494 11495 11488 11501 11510
= 11489 297
= 271 1
= 128 8563
spec 15 17 4789
spec 11514 51 11515
= 1 7446
= 7446 1
= 7515 208
refl 7310
law 11520
subst 11519 7309 17 11241 11521
addS 17 0
law 11523
subst 11518 7310 183 11522 11524
refl 7236
law 11526
subst 11517 7236 183 11525 11527
subst 11513 7236 7224 11516 11528
refl 11484
law 11530
subst 11512 183 7224 11529 11531
subst 11491 11492 11488 11511 11532
subst 11490 11484 11488 11533 11531
+ 11487 51
+ 127 278
+ 11536 51
= 11537 1
+ 17 7436
+ 127 246
+ 51 128
= 11540 11541
+ 142 8
+ 5 143
= 11543 11544
all 11545
spec 34 17 4789
spec 11546 51 11547
spec 11542 142 11548
+ 17 7448
+ 127 7978
= 11551 128
refl 11550
law 11553
subst 11552 7448 7436 7984 11554
+ 11536 1
+ 127 297
= 11556 11557
+ 142 5
+ 11559 1
= 11560 11543
all 11561
spec 23 17 4789
spec 11562 142 11563
spec 11558 51 11564
subst 11538 11550 11539 11555 11565
subst 11538 11539 11488 11549 11566
s 11487
= 1 11537
+ 11487 0
s 11570
+ 11536 0
s 11572
= 11573 208
add0 11487
law 11575
refl 11571
law 11577
subst 11574 11570 11487 11576 11578
addS 11487 0
law 11580
subst 11538 11571 11568 11579 11581
refl 11535
law 11583
subst 11569 11535 11568 11582 11584
= 11485 208
refl 11483
law 11587
subst 11586 148 11487 11498 11588
subst 11486 11568 11535 11585 11589
subst 11486 11535 11488 11567 11590
subst 11486 11488 11484 11534 11591
+ 288 523
= 184 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 2554
all 11598
all 11599
+ 523 278
s 11601
* 11602 5
s 11603
= 10690 11604
imp 11605 89
all 11606
imp 11607 89
* 1 11604
+ 11609 10187
= 17 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
imp 11617 89
imp 11600 11618
imp 11619 89
imp 11620 89
imp 319 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
+ 615 302
= 184 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 3192
all 11635
all 11636
s 4164
* 11638 5
s 11639
= 440 11640
imp 11641 89
all 11642
imp 11643 89
* 1 11640
+ 11645 127
= 17 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11644 11651
imp 11652 89
imp 11653 89
imp 11637 11654
imp 11655 89
imp 11656 89
imp 319 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
s 11630
= 184 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 3192
all 11671
all 11672
s 11638
* 11674 5
s 11675
= 9861 11676
imp 11677 89
all 11678
imp 11679 89
* 1 11676
+ 11681 9018
= 17 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11680 11687
imp 11688 89
imp 11689 89
imp 11673 11690
imp 11691 89
imp 11692 89
imp 319 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11665 11701
imp 1244 519
all 11703
all 11704
* 127 615
s 11706
+ 11707 1
= 11708 1253
imp 11709 89
all 11710
imp 11711 89
+ 1258 11706
= 17 11713
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 11712 11718
imp 11719 89
imp 11720 89
imp 11705 11721
imp 11722 89
imp 11723 89
imp 319 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 10669 11732
all 11733
spec 2362 278 4789
spec 11734 148 11735
spec 11702 746 11736
= 10827 11640
imp 11738 89
all 11739
imp 11740 89
+ 11645 10300
= 17 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
imp 11749 89
imp 11637 11750
imp 11751 89
imp 11752 89
imp 319 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11314 11761
spec 11762 1 4789
mp 11263 11763 4789
mp 11629 11737 11764
subst 11482 11483 11484 11592 11765
subst 11422 11423 163 11452 11766
intro 11767
mp 11264 4789 4789
intro 11769
intro 11770
mp 11266 4789 11771
intro 11772
dne 11773
mp 11264 11768 11774
intro 11775
mp 11263 4789 4789
intro 11777
intro 11778
mp 11266 4789 11779
intro 11780
dne 11781
mp 11263 11776 11782
intro 11783
mp 11267 11784 4789
mp 11386 4789 11785
intro 11786
gen 11787
mp 11269 11346 11788
intro 11789
dne 11790
intro 11791
gen 11792
intro 11793
gen 11794
mp 11107 11249 11795
intro 11796
gen 11797
gen 11798
gen 11799
mp 4430 11052 11800
intro 11801
= 25 17
imp 11803 89
all 11804
imp 11805 89
imp 3656 914
all 11807
imp 4308 2625
all 11809
imp 4333 4282
all 11811
imp 1106 11812
imp 11810 11813
imp 3970 11814
imp 4516 11815
all 11816
spec 4345 5 4789
spec 11817 1 11818
spec 4343 5 11819
mp 4356 11820 4789
mp 870 11821 4789
= 7248 127
imp 11823 89
all 11824
imp 11825 89
= 7 6250
imp 11827 89
all 11828
imp 11829 89
= 184 7224
imp 11831 89
all 11832
imp 11833 89
= 7245 5
imp 11835 89
all 11836
imp 11837 89
imp 11838 201
imp 11834 11839
= 440 5
imp 11841 89
all 11842
imp 11843 89
imp 123 11844
imp 1957 11845
all 11846
spec 140 208 4789
spec 11847 246 11848
spec 11840 17 11849
= 208 246
= 6 1
imp 11852 201
spec 125 208 4789
spec 11853 246 11854
+ 1 51
spec 15 1 4789
spec 14 51 11857
= 1 7234
= 7234 1
s 6236
= 7308 208
add0 1
law 11863
refl 11861
law 11865
subst 11862 6236 1 11864 11866
addS 1 0
law 11868
subst 11860 11861 208 11867 11869
refl 11856
law 11871
subst 11859 11856 208 11870 11872
subst 11852 11856 246 11858 11873
mp 11851 11855 11874
mp 11830 11850 11875
= 19 127
imp 11877 89
all 11878
imp 11879 89
= 7248 18
imp 11881 89
all 11882
imp 11883 89
= 7245 4247
imp 11885 89
all 11886
imp 11887 89
+ 4247 1
= 11889 5
imp 11890 89
all 11891
imp 11892 89
imp 11893 11838
imp 11888 11894
+ 3487 1
= 11896 17
imp 11897 89
all 11898
imp 11899 89
= 11896 5
imp 11901 89
all 11902
imp 11903 89
imp 123 11904
imp 11900 11905
all 11906
spec 140 246 4789
spec 11907 8 11908
spec 11895 17 11909
= 7245 150
imp 11911 89
all 11912
imp 11913 89
imp 123 11914
imp 969 11915
= 7245 11559
imp 11917 89
all 11918
imp 11919 89
imp 123 11920
imp 851 11921
all 11922
all 11916
all 11924
spec 159 51 4789
spec 11925 5 11926
spec 11923 1 11927
spec 11916 1 11928
= 0 5
imp 11930 89
= 2 17
imp 11932 89
all 11933
imp 11934 89
imp 8733 737
imp 112 11936
spec 225 0 4789
spec 11937 5 11938
spec 112 5 4789
mp 11935 11939 11940
refl 0
law 11942
subst 206 0 5 4789 11943
mp 295 4789 11944
intro 11945
mp 11931 11941 11946
mp 733 11929 11947
spec 107 1 4789
mp 107 11948 11949
mp 11884 11910 11950
imp 6249 11893
spec 125 8 4789
spec 11952 17 11953
mp 3652 4789 4789
intro 11955
intro 11956
mp 3655 4789 11957
intro 11958
dne 11959
= 25 183
imp 11961 89
all 11962
imp 11963 89
imp 11844 136
imp 4805 11965
imp 123 1106
imp 4253 11967
all 11968
spec 140 5 4789
spec 11969 6 11970
spec 11966 17 11971
spec 117 5 4789
mp 11964 11972 11973
mp 1208 11974 4789
mp 866 11960 11975
mp 216 11954 11976
mp 11880 11951 11977
mp 11826 11876 11978
intro 11979
gen 11980
mp 11808 11822 11981
spec 107 5 4789
mp 11806 11982 11983
intro 11984
intro 11985
intro 11986
gen 11987
gen 11988
mp 4363 11802 11989
intro 11990
imp 147 129
imp 1996 206
imp 11993 89
imp 11992 11994
imp 11995 89
imp 11996 89
all 11997
imp 4525 769
imp 4253 206
imp 12000 89
imp 11999 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
spec 3660 5 4789
spec 12006 17 12007
imp 2137 295
= 1710 441
imp 1321 1773
imp 12011 89
imp 12012 89
imp 12010 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 147 12027
imp 12028 89
imp 12009 12029
imp 12030 89
= 297 127
imp 12032 89
all 12033
imp 12034 89
= 364 441
imp 12036 89
all 12037
imp 12038 89
= 1355 142
imp 12040 89
all 12041
imp 12042 89
= 11559 127
imp 1803 206
= 297 142
imp 12046 89
all 12047
imp 12048 89
= 303 523
imp 2022 8660
imp 12051 89
imp 12052 89
imp 12050 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12049 12067
imp 12068 89
imp 12045 12069
imp 12070 89
imp 12071 5211
imp 12044 12072
imp 12043 12073
imp 1153 12074
imp 12039 12075
imp 5202 12076
= 4526 523
imp 12078 89
all 12079
imp 12080 89
= 440 523
imp 12082 89
all 12083
imp 12084 89
+ 523 1
= 12086 17
imp 12087 89
all 12088
imp 12089 89
+ 278 17
= 12091 5
imp 1153 206
= 1355 17
imp 12094 89
all 12095
imp 12096 89
= 1360 278
imp 1432 1844
imp 12099 89
imp 12100 89
imp 650 12101
imp 12102 89
imp 12103 89
imp 12098 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12097 12118
imp 12119 89
imp 12093 12120
imp 12121 89
imp 12122 8685
imp 12092 12123
imp 12090 12124
imp 12085 12125
imp 12081 12126
imp 7597 12127
all 12128
= 1348 302
imp 12130 89
all 12131
imp 12132 89
= 440 302
imp 12134 89
all 12135
imp 12136 89
+ 302 1
= 12138 17
imp 12139 89
all 12140
imp 12141 89
+ 441 17
= 12143 5
imp 1616 206
+ 615 127
= 12146 278
= 403 1371
imp 12148 89
all 12149
imp 12150 89
+ 1376 142
= 17 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12151 12157
imp 12158 89
imp 12159 89
imp 1368 12160
imp 12161 89
imp 12162 89
imp 319 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 1844
imp 12172 89
imp 12173 89
imp 650 12174
imp 12175 89
imp 12176 89
imp 12147 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12090 12191
imp 12192 89
imp 12145 12193
imp 12194 89
imp 12195 8722
imp 12144 12196
imp 12142 12197
imp 12137 12198
imp 12133 12199
imp 7612 12200
all 12201
all 12202
= 403 288
imp 12204 89
all 12205
imp 12206 89
= 440 288
imp 12208 89
all 12209
imp 12210 89
+ 288 1
= 12212 17
imp 12213 89
all 12214
imp 12215 89
= 7775 5
imp 12217 89
all 12218
imp 12219 89
imp 4278 12220
imp 4248 12221
imp 12216 12222
imp 12211 12223
imp 12207 12224
imp 7770 12225
all 12226
all 12227
all 12228
spec 4292 142 4789
spec 12229 127 12230
spec 12203 1 12231
spec 12129 17 12232
spec 12077 5 12233
mp 4242 12234 4789
mp 1803 12235 4789
imp 12049 144
imp 1709 206
imp 12238 89
imp 12237 12239
imp 12240 89
imp 12241 2372
spec 12242 1 4789
mp 11996 12243 4789
mp 2625 12236 12244
mp 12035 12245 4789
mp 11992 4789 4789
intro 12247
intro 12248
mp 11995 4789 12249
intro 12250
dne 12251
= 143 402
imp 12253 89
all 12254
imp 12255 89
= 297 363
imp 12257 89
all 12258
imp 12259 89
imp 9587 9581
imp 12260 12261
= 1355 5
imp 12263 89
all 12264
imp 12265 89
imp 123 12266
imp 12097 12267
all 12268
spec 140 127 4789
spec 12269 271 12270
spec 12262 17 12271
spec 117 127 4789
mp 12256 12272 12273
imp 12266 9587
imp 12039 12275
= 4526 17
imp 12277 89
all 12278
imp 12279 89
= 4526 5
imp 12281 89
all 12282
imp 12283 89
imp 123 12284
imp 12280 12285
all 12286
spec 140 271 4789
spec 12287 142 12288
spec 12276 17 12289
mp 1803 12290 4789
mp 12035 12291 4789
mp 1991 12274 12292
mp 147 12252 12293
mp 129 12246 12294
mp 12031 12295 4789
mp 4758 4789 12296
intro 12297
gen 12298
mp 11998 12008 12299
intro 12300
dne 12301
intro 12302
gen 12303
intro 12304
intro 12305
intro 12306
intro 12307
gen 12308
gen 12309
gen 12310
mp 4346 11991 12311
intro 12312
imp 1646 89
all 12314
spec 1284 5 4789
imp 8656 89
imp 622 3208
imp 12318 89
imp 12319 89
imp 319 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
spec 1284 142 4789
= 7574 127
imp 12332 89
all 12333
imp 12334 89
= 7617 142
imp 12336 89
all 12337
imp 12338 89
= 7617 3819
imp 12340 89
all 12341
imp 12342 89
imp 12343 12339
imp 12339 12343
imp 12345 89
imp 12344 12346
imp 7605 4073
all 12348
= 59 4773
imp 12350 89
all 12351
imp 12352 89
imp 12353 859
imp 859 12353
imp 12355 89
imp 12354 12356
imp 12357 89
imp 4098 12358
* 441 17
= 59 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 4037
imp 4037 12364
imp 12366 89
imp 12365 12367
imp 12368 89
imp 4098 12369
all 12370
spec 4110 127 4789
spec 12371 1 12372
spec 12359 523 12373
= 7775 17
imp 12375 89
all 12376
imp 12377 89
= 1348 523
imp 12379 89
all 12380
imp 12381 89
spec 196 441 4789
= 12212 523
imp 12384 89
all 12385
imp 12386 89
= 1348 288
imp 12388 89
all 12389
imp 12390 89
= 3107 615
imp 12392 89
all 12393
imp 12394 89
+ 615 1
= 12396 5
imp 12397 89
all 12398
imp 12399 89
= 3107 5
imp 12401 89
all 12402
imp 12403 89
imp 12400 12404
imp 12395 12405
= 290 17
imp 12407 89
all 12408
imp 12409 89
= 290 5
imp 12411 89
all 12412
imp 12413 89
imp 123 12414
imp 12410 12415
all 12416
spec 140 442 4789
spec 12417 302 12418
spec 12406 441 12419
mp 12391 12420 4789
= 440 1745
imp 12422 89
all 12423
imp 12424 89
+ 1750 127
= 17 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12425 12431
imp 12432 89
imp 12433 89
imp 1742 12434
imp 12435 89
imp 12436 89
imp 319 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
= 7873 5
imp 12446 89
all 12447
imp 12448 89
= 12396 302
imp 12450 89
all 12451
imp 12452 89
imp 12449 12453
imp 12445 12454
* 404 1
= 12456 5
imp 12457 89
all 12458
imp 12459 89
+ 404 1
= 12461 17
imp 12462 89
all 12463
imp 12464 89
imp 12460 12465
imp 1240 12466
all 12467
spec 4158 302 4789
mp 7770 12469 4789
spec 12468 441 12470
spec 12455 5 12471
mp 2046 12472 4789
mp 12378 12473 4789
mp 12387 12421 12474
mp 12382 12383 12475
intro 12476
mp 7767 4789 4789
intro 12478
intro 12479
mp 7769 4789 12480
intro 12481
dne 12482
spec 7766 1 12483
mp 7605 12484 4789
mp 4132 12485 4789
subst 907 1 302 12486 4789
mp 12378 12477 12487
intro 12488
dne 12489
intro 12490
intro 12491
gen 12492
mp 12349 12374 12493
mp 12344 4789 4789
intro 12495
intro 12496
mp 12347 12494 12497
intro 12498
dne 12499
* 3819 17
= 7617 12501
imp 12502 89
all 12503
imp 12504 89
imp 12505 12343
imp 12343 12505
imp 12507 89
imp 12506 12508
imp 7605 4096
all 12510
* 4773 127
= 59 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 12353
imp 12353 12516
imp 12518 89
imp 12517 12519
imp 12520 89
imp 4144 12521
* 10187 17
= 59 12523
imp 12524 89
all 12525
imp 12526 89
= 59 10187
imp 12528 89
all 12529
imp 12530 89
imp 12527 12531
imp 12531 12527
imp 12533 89
imp 12532 12534
imp 12535 89
imp 4098 12536
all 12537
spec 4110 746 4789
spec 12538 5 12539
spec 12522 523 12540
= 7775 127
imp 12542 89
all 12543
imp 12544 89
= 3107 302
imp 12546 89
all 12547
imp 12548 89
spec 196 523 4789
= 12212 302
imp 12551 89
all 12552
imp 12553 89
= 3107 288
imp 12555 89
all 12556
imp 12557 89
= 290 615
imp 12559 89
all 12560
imp 12561 89
imp 12400 12414
imp 12562 12563
= 3249 17
imp 12565 89
all 12566
imp 12567 89
= 3249 5
imp 12569 89
all 12570
imp 12571 89
imp 123 12572
imp 12568 12573
all 12574
spec 140 524 4789
spec 12575 302 12576
spec 12564 523 12577
mp 12558 12578 4789
= 440 407
imp 12580 89
all 12581
imp 12582 89
+ 412 127
= 17 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12583 12589
imp 12590 89
imp 12591 89
imp 401 12592
imp 12593 89
imp 12594 89
imp 319 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
= 12396 288
imp 12604 89
all 12605
imp 12606 89
imp 12449 12607
imp 12603 12608
spec 12468 523 12470
spec 12609 17 12610
mp 2022 12611 4789
mp 12545 12612 4789
mp 12554 12579 12613
mp 12549 12550 12614
intro 12615
subst 973 1 302 12486 4789
mp 12545 12616 12617
intro 12618
dne 12619
intro 12620
intro 12621
gen 12622
mp 12511 12541 12623
mp 12506 4789 4789
intro 12625
intro 12626
mp 12509 12624 12627
intro 12628
dne 12629
* 59 127
* 746 5
* 69 142
= 12633 1
= 1 12501
= 12501 1
= 12501 8533
refl 12632
law 12638
subst 12637 746 2913 10011 12639
subst 12636 10467 10143 10480 12640
subst 12635 12632 10143 12641 12639
* 64 127
* 9035 1
* 5 70
= 12644 12645
spec 85 5 8302
spec 12646 127 12647
= 12633 9981
= 70 8533
spec 66 5 4789
spec 12650 1 12651
refl 12631
law 12653
subst 12649 59 64 12652 12654
subst 12634 12643 10143 12648 12655
subst 12634 10143 12632 12642 12656
= 1 12633
+ 441 278
= 12659 142
= 364 523
imp 12661 89
all 12662
imp 12663 89
imp 12664 3964
= 12086 278
imp 12666 89
all 12667
imp 12668 89
= 12146 302
* 59 523
= 12671 17
imp 12672 89
imp 469 12673
imp 12674 89
imp 12675 89
imp 12171 12676
imp 12677 89
imp 12678 89
imp 1735 12679
imp 12680 89
imp 12681 89
imp 12670 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 12669 12696
imp 12697 89
imp 12665 12698
imp 12699 89
= 4526 302
imp 12701 89
all 12702
imp 12703 89
imp 12704 1353
= 12138 441
imp 12706 89
all 12707
imp 12708 89
+ 404 127
= 12710 288
= 403 3127
imp 12712 89
all 12713
imp 12714 89
+ 3132 142
= 17 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12715 12721
imp 12722 89
imp 12723 89
imp 3124 12724
imp 12725 89
imp 12726 89
imp 319 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 1438
imp 12736 89
imp 12737 89
imp 4560 12738
imp 12739 89
imp 12740 89
imp 12711 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12709 12755
imp 12756 89
imp 12705 12757
imp 12758 89
+ 523 441
= 12760 278
imp 622 5432
imp 12762 89
imp 12763 89
imp 319 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 1294 5500
imp 12773 89
imp 12774 89
imp 319 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
* 70 142
= 12784 127
imp 12783 12785
imp 2022 12786
imp 12772 12787
imp 12761 12788
imp 12759 12789
= 278 0
imp 12391 12791
+ 304 127
= 12793 615
= 403 368
imp 12795 89
all 12796
imp 12797 89
+ 373 142
= 17 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 89
imp 362 12807
imp 12808 89
imp 12809 89
imp 319 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
* 59 288
= 12819 17
imp 12820 89
imp 469 12821
imp 12822 89
imp 12823 89
imp 12818 12824
imp 12825 89
imp 12826 89
imp 1396 12827
imp 12828 89
imp 12829 89
imp 12794 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12387 12844
imp 12845 89
imp 12792 12846
imp 12847 89
+ 302 523
= 12849 441
= 1348 1296
imp 12851 89
all 12852
imp 12853 89
+ 1301 523
= 17 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12862 89
imp 1294 12863
imp 12864 89
imp 12865 89
imp 319 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
= 470 142
imp 12445 12875
imp 432 12876
imp 12874 12877
imp 12850 12878
imp 12848 12879
all 12880
= 441 0
imp 12395 12882
+ 394 127
= 12884 404
= 403 3269
imp 12886 89
all 12887
imp 12888 89
+ 3274 142
= 17 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 12897 89
imp 3266 12898
imp 12899 89
imp 12900 89
imp 319 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
* 59 615
= 12910 17
imp 12911 89
imp 469 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
imp 12917 89
imp 3152 12918
imp 12919 89
imp 12920 89
imp 12885 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
imp 12453 12935
imp 12936 89
imp 12883 12937
imp 12938 89
+ 288 302
= 12940 523
* 59 441
= 12942 17
imp 12603 12943
imp 1432 12944
imp 2022 12945
imp 12941 12946
imp 12939 12947
all 12948
all 12949
= 290 404
imp 12951 89
all 12952
imp 12953 89
= 523 0
imp 12954 12955
= 12461 288
imp 12957 89
all 12958
imp 12959 89
+ 1397 127
= 12961 304
= 403 2647
imp 12963 89
all 12964
imp 12965 89
+ 2652 142
= 17 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
imp 12974 89
imp 2644 12975
imp 12976 89
imp 12977 89
imp 319 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
* 59 404
= 12987 17
imp 12988 89
imp 469 12989
imp 12990 89
imp 12991 89
imp 12986 12992
imp 12993 89
imp 12994 89
imp 393 12995
imp 12996 89
imp 12997 89
imp 12962 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 12960 13012
imp 13013 89
imp 12956 13014
imp 13015 89
imp 469 12672
imp 12171 13017
imp 1735 13018
imp 12670 13019
imp 13016 13020
all 13021
all 13022
all 13023
= 3249 304
imp 13025 89
all 13026
imp 13027 89
imp 13028 1353
+ 304 1
= 13030 615
imp 13031 89
all 13032
imp 13033 89
+ 365 127
= 13035 394
= 403 2395
imp 13037 89
all 13038
imp 13039 89
+ 2400 142
= 17 13041
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 13040 13046
imp 13047 89
imp 13048 89
imp 2391 13049
imp 13050 89
imp 13051 89
imp 319 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 13060 1438
imp 13061 89
imp 13062 89
imp 3294 13063
imp 13064 89
imp 13065 89
imp 13036 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 13034 13080
imp 13081 89
imp 13029 13082
imp 13083 89
imp 12735 1687
imp 4560 13085
imp 12711 13086
imp 13084 13087
all 13088
all 13089
all 13090
all 13091
imp 7147 1353
imp 2672 1441
imp 13094 89
imp 13095 89
imp 7153 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 7152 13110
imp 13111 89
imp 13093 13112
imp 13113 89
= 1286 615
imp 1396 1688
imp 13115 13116
imp 13114 13117
all 13118
all 13119
all 13120
all 13121
all 13122
spec 1697 142 4789
spec 13123 441 13124
spec 13092 127 13125
spec 13024 278 13126
spec 12950 17 13127
spec 12881 5 13128
spec 12790 1 13129
mp 12700 13130 4789
mp 12660 13131 4789
mp 1502 13132 4789
mp 2046 13133 4789
mp 12328 13134 4789
subst 12658 12631 17 13135 12654
imp 12328 12220
= 12138 278
imp 13138 89
all 13139
imp 13140 89
= 12212 5
imp 13142 89
all 13143
imp 13144 89
imp 1240 12449
all 13146
imp 13145 13147
imp 6359 13148
spec 4230 523 4789
spec 13149 142 13150
spec 8742 523 8747
spec 117 51 4789
mp 8740 13152 13153
mp 7601 4789 4789
intro 13155
intro 13156
mp 7611 4789 13157
intro 13158
dne 13159
mp 7601 13154 13160
mp 5917 13151 13161
mp 13141 13162 4789
spec 13137 17 13163
mp 1502 13164 4789
subst 12220 17 12631 13136 13165
subst 12220 12631 12632 12657 13166
mp 12505 12630 13167
mp 12343 12500 13168
mp 12339 4789 13169
intro 13170
gen 13171
mp 12330 12331 13172
intro 13173
dne 13174
mp 12335 4789 13175
intro 13176
gen 13177
mp 12330 12331 13178
intro 13179
dne 13180
mp 12317 4789 13181
intro 13182
gen 13183
mp 12315 12316 13184
intro 13185
dne 13186
intro 13187
intro 13188
intro 13189
intro 13190
intro 13191
intro 13192
gen 13193
gen 13194
gen 13195
gen 13196
gen 13197
mp 4293 12313 13198
intro 13199
imp 469 89
all 13201
spec 1284 17 4789
= 3821 17
imp 13204 89
all 13205
imp 13206 89
imp 3782 4282
imp 4758 13208
imp 3782 5211
imp 12317 13210
all 13211
spec 4009 127 4789
spec 13212 1 13213
spec 13209 5 13214
imp 653 540
imp 13216 89
imp 13217 89
imp 319 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 4282
imp 3596 13227
spec 4162 127 4789
spec 13228 1 13229
mp 851 13230 4789
mp 469 13231 4789
mp 4337 13215 13232
imp 469 3782
imp 677 13234
imp 13226 3782
imp 1345 13236
all 13237
imp 2046 4219
all 13239
all 13240
imp 9581 13241
spec 4224 127 4789
spec 13242 17 13243
mp 147 13244 4789
spec 13238 1 13245
spec 13235 5 13246
mp 469 13247 4789
mp 1681 13248 4789
mp 776 13233 13249
mp 13207 4789 13250
intro 13251
gen 13252
mp 13202 13203 13253
intro 13254
dne 13255
intro 13256
gen 13257
intro 13258
intro 13259
gen 13260
gen 13261
mp 4231 13200 13262
intro 13263
= 184 10828
imp 13265 89
all 13266
imp 13267 89
imp 13268 359
all 13269
all 13270
s 1710
* 13272 5
s 13273
= 403 13274
imp 13275 89
all 13276
imp 13277 89
* 1 13274
+ 13279 142
= 17 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13278 13285
imp 13286 89
imp 13287 89
imp 13271 13288
imp 13289 89
imp 13290 89
imp 319 13291
imp 13292 89
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
+ 615 441
= 184 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 359
all 13305
all 13306
+ 302 142
s 13308
* 13309 5
s 13310
= 440 13311
imp 13312 89
all 13313
imp 13314 89
* 1 13311
+ 13316 127
= 17 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13315 13322
imp 13323 89
imp 13324 89
imp 13307 13325
imp 13326 89
imp 13327 89
imp 319 13328
imp 13329 89
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 4337
+ 404 441
= 184 13338
imp 13339 89
all 13340
imp 13341 89
imp 13342 359
all 13343
all 13344
+ 288 142
s 13346
* 13347 5
s 13348
= 440 13349
imp 13350 89
all 13351
imp 13352 89
* 1 13349
+ 13354 127
= 17 13355
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 13353 13360
imp 13361 89
imp 13362 89
imp 13345 13363
imp 13364 89
imp 13365 89
imp 319 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 4282
all 13375
imp 10876 359
all 13377
all 13378
= 440 10885
imp 13380 89
all 13381
imp 13382 89
+ 10890 127
= 17 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13383 13389
imp 13390 89
imp 13391 89
imp 13379 13392
imp 13393 89
imp 13394 89
imp 319 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13403 3759
all 13404
all 13405
imp 12328 13406
spec 4205 142 4789
spec 13407 17 13408
mp 1502 13409 4789
spec 13376 1 13410
spec 13337 5 13411
imp 987 359
all 13413
all 13414
imp 13415 11227
imp 13416 89
imp 13417 89
imp 319 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
= 1 951
refl 143
law 13428
subst 13427 143 127 4789 13429
subst 13426 127 143 13430 4789
mp 13299 13412 13431
mp 750 4789 13432
intro 13433
gen 13434
mp 146 4789 13435
intro 13436
dne 13437
intro 13438
intro 13439
gen 13440
gen 13441
intro 13442
gen 13443
gen 13444
mp 4225 13264 13445
intro 13446
imp 11071 359
all 13448
all 13449
= 440 11078
imp 13451 89
all 13452
imp 13453 89
+ 11083 127
= 17 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
imp 13462 89
imp 13450 13463
imp 13464 89
imp 13465 89
imp 319 13466
imp 13467 89
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 3759
all 13475
imp 4202 13476
all 13477
imp 11112 359
all 13479
all 13480
= 440 11119
imp 13482 89
all 13483
imp 13484 89
+ 11124 127
= 17 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
imp 13493 89
imp 13481 13494
imp 13495 89
imp 13496 89
imp 319 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
all 13503
imp 13504 89
imp 13505 3782
all 13506
ind 4202
imp 3927 3759
spec 4071 5 4789
spec 13509 1 13510
= 364 444
imp 13512 89
all 13513
imp 13514 89
+ 449 278
= 17 13516
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
imp 13515 13521
imp 13522 89
imp 13523 89
imp 439 13524
imp 13525 89
imp 13526 89
imp 319 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 469 3927
imp 13535 13536
imp 13226 119
imp 677 13538
all 13539
spec 1685 17 4789
spec 13540 5 13541
spec 13537 1 13542
mp 1681 13543 4789
imp 5367 89
imp 13415 13545
imp 13546 89
imp 13547 89
imp 319 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
subst 13556 7309 17 11241 4789
mp 1646 13544 13557
mp 119 13511 13558
intro 13559
gen 13560
mp 13507 13508 13561
imp 11597 359
all 13563
all 13564
= 440 11604
imp 13566 89
all 13567
imp 13568 89
+ 11609 127
= 17 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13569 13575
imp 13576 89
imp 13577 89
imp 13565 13578
imp 13579 89
imp 13580 89
imp 319 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
all 13587
imp 13588 89
* 11483 1
= 5 13590
imp 13591 89
imp 13589 13592
imp 13593 89
imp 13594 89
all 13595
= 184 11638
imp 13597 89
all 13598
imp 13599 89
imp 13600 359
all 13601
all 13602
s 4173
* 13604 5
s 13605
= 440 13606
imp 13607 89
all 13608
imp 13609 89
* 1 13606
+ 13611 127
= 17 13612
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 13610 13617
imp 13618 89
imp 13619 89
imp 13603 13620
imp 13621 89
imp 13622 89
imp 319 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
s 11593
= 184 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 359
all 13637
all 13638
s 11602
* 13640 5
s 13641
= 440 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 127
= 17 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
imp 13655 89
imp 13639 13656
imp 13657 89
imp 13658 89
imp 319 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 11634 359
all 13668
all 13669
imp 13670 11654
imp 13671 89
imp 13672 89
imp 319 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
all 13679
imp 13680 89
* 11485 1
= 5 13682
imp 13683 89
imp 13681 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13667 13689
spec 1656 150 4789
spec 13690 1 13691
+ 127 6
s 150
= 11484 1
+ 5 127
+ 51 13696
= 1 11483
= 11483 1
+ 13696 51
= 11535 1
+ 5 3487
+ 17 246
= 13703 7246
+ 127 8
+ 5 128
= 13705 13706
all 13707
spec 34 5 4789
spec 13708 51 13709
spec 13704 127 13710
+ 5 7446
= 11550 25
refl 13712
law 13714
subst 13713 7446 3487 7454 13715
+ 11487 1
+ 17 143
= 13717 13718
= 174 13705
all 13720
spec 23 5 4789
spec 13721 127 13722
spec 13719 51 13723
subst 13701 13712 13702 13716 13724
subst 13701 13702 13697 13711 13725
s 13696
= 1 11535
+ 13696 0
s 13729
= 11571 208
add0 13696
law 13732
refl 13730
law 13734
subst 13731 13729 13696 13733 13735
addS 13696 0
law 13737
subst 13701 13730 13727 13736 13738
refl 13700
law 13740
subst 13728 13700 13727 13739 13741
= 11483 208
spec 7452 5 7453
refl 13694
law 13745
subst 13743 150 13696 13744 13746
subst 13699 13727 13700 13742 13747
subst 13699 13700 13697 13726 13748
subst 13698 13694 13697 13749 13746
+ 127 6250
= 11492 1
+ 51 150
= 11495 246
refl 13753
law 13755
subst 13754 150 13696 13744 13756
+ 142 246
= 13758 7459
+ 278 8
+ 5 297
= 13760 13761
all 13762
spec 34 127 4789
spec 13763 51 13764
spec 13759 5 13765
subst 13752 13753 13697 13757 13766
= 11484 143
refl 13693
law 13769
subst 13768 6 6250 7323 13770
subst 13695 13751 13697 13767 13771
subst 13695 13697 13694 13750 13772
subst 13556 13693 13694 13773 4789
mp 13631 13692 13774
subst 3711 5 13590 4789 11430
* 1 11483
* 5 11485
= 13778 1
+ 8533 9981
+ 1 13780
* 11485 5
= 1 13782
= 13782 1
* 11488 1
+ 51 11536
* 13786 5
= 13787 1
* 11487 1
+ 55 13789
* 11536 5
+ 252 13791
= 13792 1
+ 1 13789
+ 5 13791
= 13795 8
= 13791 1
+ 70 3821
+ 163 3786
= 13799 1
+ 8533 3821
+ 9069 3786
+ 9069 1
= 13802 13803
spec 6294 1 6295
refl 13801
law 13806
subst 13804 3821 9981 13805 13807
+ 1 3786
= 13799 13809
refl 13798
law 13811
subst 13810 70 8533 9079 13812
subst 13800 13801 13780 13808 13813
* 11536 1
+ 746 3788
= 13815 13816
* 11559 1
+ 3821 59
= 13818 13819
all 13820
spec 80 17 4789
spec 13821 142 13822
spec 13817 1 13823
subst 13797 13798 13780 13814 13824
refl 13794
law 13826
subst 13796 13789 13780 13825 13827
+ 1 13791
= 13792 13829
spec 56 1 4789
refl 13790
law 13832
subst 13830 55 1 13831 13833
subst 13793 13794 13781 13828 13834
* 13786 1
+ 55 13815
= 13836 13837
* 6250 1
+ 55 59
= 13839 13840
all 13841
spec 80 51 4789
spec 13842 11487 13843
spec 13838 1 13844
subst 13788 13790 13781 13835 13845
= 13782 64
refl 13590
law 13848
subst 13847 11483 11488 11591 13849
subst 13784 13785 13781 13846 13850
subst 13783 13590 13781 13851 13849
* 1 11488
* 5 13786
= 13854 1
* 1 11487
+ 52 13856
* 5 51
* 5 11536
+ 13858 13859
= 13860 1
+ 1 13856
+ 5 13859
= 13863 8
* 5 128
+ 9069 59
= 13865 13866
spec 74 1 4789
spec 73 17 13868
spec 13867 142 13869
refl 13862
law 13871
subst 13864 13856 13780 13870 13872
+ 1 13859
= 13860 13874
spec 53 1 4789
refl 13857
law 13877
subst 13875 52 1 13876 13878
subst 13861 13862 13781 13873 13879
* 5 246
+ 13858 59
= 13881 13882
spec 73 51 13868
spec 13883 11487 13884
subst 13855 13857 13781 13880 13885
= 13778 59
refl 13777
law 13888
subst 13887 11483 11488 11591 13889
subst 13779 13853 13781 13886 13890
subst 13779 13781 13590 13852 13891
= 3788 69
imp 13893 89
all 13894
imp 13895 89
imp 4758 13896
= 5207 69
imp 13898 89
all 13899
imp 13900 89
imp 12317 13901
all 13902
spec 757 127 4789
spec 13903 1 13904
spec 13897 11483 13905
imp 13681 4282
spec 13907 1 4789
mp 13589 13908 4789
mp 4337 13906 13909
subst 4282 13777 13590 13892 13910
subst 4282 13590 5 13776 13911
intro 13912
mp 13591 4789 4789
intro 13914
intro 13915
mp 13593 4789 13916
intro 13917
dne 13918
mp 13591 13913 13919
intro 13920
mp 13589 4789 4789
intro 13922
intro 13923
mp 13593 4789 13924
intro 13925
dne 13926
mp 13589 13921 13927
intro 13928
mp 13594 13929 4789
mp 13207 4789 13930
intro 13931
gen 13932
mp 13596 13775 13933
intro 13934
dne 13935
intro 13936
gen 13937
intro 13938
gen 13939
mp 13478 13562 13940
intro 13941
gen 13942
gen 13943
mp 4206 13447 13944
intro 13945
= 17 208
imp 13947 89
all 13948
spec 829 5 4789
mp 733 13950 4789
= 17 58
imp 13952 89
imp 1240 13953
imp 13954 89
imp 13955 89
all 13956
= 184 363
imp 13958 89
all 13959
imp 13960 89
imp 13961 359
all 13962
all 13963
* 567 5
s 13965
= 403 13966
imp 13967 89
all 13968
imp 13969 89
* 1 13966
+ 13971 142
= 17 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13970 13977
imp 13978 89
imp 13979 89
imp 13964 13980
imp 13981 89
imp 13982 89
imp 319 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
spec 1656 1 4789
spec 1655 5 13992
subst 13426 17 208 4789 4789
mp 13991 13993 13994
spec 3844 1 4789
subst 3692 17 58 4789 5038
= 3819 64
subst 13998 127 6 4789 11027
subst 10741 58 17 13997 13999
mp 747 13996 14000
intro 14001
intro 14002
mp 13952 4789 4789
intro 14004
intro 14005
mp 13954 4789 14006
intro 14007
dne 14008
mp 13952 14003 14009
intro 14010
mp 1240 4789 4789
intro 14012
intro 14013
mp 13954 4789 14014
intro 14015
dne 14016
mp 1240 14011 14017
intro 14018
mp 13955 14019 4789
mp 3846 4789 14020
intro 14021
gen 14022
mp 13957 13995 14023
intro 14024
dne 14025
mp 750 4789 14026
intro 14027
gen 14028
mp 13949 13951 14029
intro 14030
dne 14031
intro 14032
intro 14033
gen 14034
gen 14035
mp 4163 13946 14036
intro 14037
= 128 183
imp 14039 89
all 14040
imp 14041 89
imp 3759 14042
imp 1612 14043
all 14044
imp 4156 14045
all 14046
= 25 0
imp 14048 89
all 14049
imp 14050 89
imp 3782 14051
imp 1585 14052
all 14053
ind 4156
= 70 51
imp 14056 89
all 14057
imp 14058 89
spec 4140 5 4789
mp 4356 14060 4789
spec 1587 1 4789
mp 1585 14062 4789
subst 3759 1 51 14063 4789
mp 14059 14061 14064
intro 14065
dne 14066
intro 14067
intro 14068
gen 14069
mp 14054 14055 14070
imp 11273 359
all 14072
all 14073
imp 14074 11289
imp 14075 89
imp 14076 89
imp 319 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
= 5 795
imp 14086 89
imp 469 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14085 14092
spec 1656 5 4789
spec 14093 1 14094
mp 1612 14095 4789
= 143 271
imp 14097 89
all 14098
imp 14099 89
= 3821 271
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 1106 9581
imp 12049 14106
spec 12269 17 12270
spec 14107 183 14108
imp 4282 12049
imp 469 14110
spec 14111 1 4789
mp 1646 14112 4789
= 3821 5353
imp 14114 89
all 14115
imp 14116 89
imp 14117 4337
imp 4337 14117
imp 14119 89
imp 14118 14120
= 59 402
imp 14122 89
all 14123
imp 14124 89
imp 14125 1586
imp 859 14126
all 14127
= 59 363
imp 14129 89
all 14130
imp 14131 89
imp 14132 1586
imp 776 14133
all 14134
* 402 17
= 59 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 776
imp 776 14140
imp 14142 89
imp 14141 14143
imp 14144 89
imp 14135 14145
= 59 442
imp 14147 89
all 14148
imp 14149 89
imp 14150 1586
imp 776 14151
all 14152
* 363 17
= 59 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 776
imp 776 14158
imp 14160 89
imp 14159 14161
imp 14162 89
imp 14153 14163
all 14164
spec 4152 183 4789
spec 14165 1 14166
spec 14146 127 14167
= 3788 402
imp 14169 89
all 14170
imp 14171 89
mp 4239 4789 4789
intro 14173
intro 14174
mp 4241 4789 14175
intro 14176
dne 14177
spec 4238 1 14178
mp 859 14179 4789
mp 4132 14180 4789
subst 14132 1 142 14181 4789
mp 14172 4789 14182
intro 14183
dne 14184
intro 14185
intro 14186
gen 14187
mp 14128 14168 14188
mp 14118 4789 4789
intro 14190
intro 14191
mp 14121 14189 14192
intro 14193
dne 14194
subst 4282 5 1647 4789 4789
mp 14117 14195 14196
mp 4337 14113 14197
mp 147 14109 14198
mp 4805 14199 4821
mp 14100 4789 14200
intro 14201
= 183 0
imp 14203 89
imp 207 9581
imp 4282 14205
spec 4114 127 4789
spec 14206 183 14207
mp 14104 14208 4789
nz 17
law 14210
mp 14204 14209 14211
mp 14100 4789 14212
intro 14213
mp 14105 14202 14214
intro 14215
dne 14216
intro 14217
mp 1648 4789 4789
intro 14219
intro 14220
mp 1650 4789 14221
intro 14222
dne 14223
mp 1648 14218 14224
intro 14225
mp 1646 4789 4789
intro 14227
intro 14228
mp 1650 4789 14229
intro 14230
dne 14231
mp 1646 14226 14232
intro 14233
mp 1651 14234 4789
mp 14100 4789 14235
intro 14236
gen 14237
mp 1653 14096 14238
intro 14239
dne 14240
intro 14241
intro 14242
gen 14243
intro 14244
gen 14245
mp 14047 14071 14246
intro 14247
gen 14248
mp 4159 14038 14249
intro 14250
imp 4061 776
imp 776 4061
imp 14253 89
imp 14252 14254
imp 859 1586
imp 776 14256
all 14257
= 59 6253
imp 14259 89
all 14260
imp 14261 89
imp 14262 907
imp 907 14262
imp 14264 89
imp 14263 14265
imp 14266 89
imp 14258 14267
= 59 161
imp 14269 89
all 14270
imp 14271 89
imp 14272 973
imp 973 14272
imp 14274 89
imp 14273 14275
imp 14276 89
imp 4098 14277
all 14278
spec 4110 5 4789
spec 14279 17 14280
spec 14268 1 14281
mp 4144 14282 4789
mp 14252 4789 4789
intro 14284
intro 14285
mp 14255 14283 14286
intro 14287
dne 14288
subst 3782 69 9035 9048 4789
mp 4061 14289 14290
intro 14291
mp 4145 4789 14292
= 1 840
refl 69
law 14295
subst 14294 69 9035 9048 14296
= 70 127
imp 14298 89
all 14299
imp 14300 89
= 70 163
imp 14302 89
all 14303
imp 14304 89
imp 14301 14305
spec 757 1 4789
spec 756 5 14307
spec 14306 17 14308
mp 776 14309 4789
subst 3782 9035 69 14297 14310
intro 14311
mp 4146 14293 14312
intro 14313
intro 14314
gen 14315
gen 14316
gen 14317
mp 4153 14251 14318
intro 14319
= 51 1
imp 14321 89
imp 4131 14322
spec 204 51 4789
spec 14323 1 14324
mp 4131 4789 4789
intro 14326
intro 14327
mp 4137 4789 14328
intro 14329
dne 14330
mp 4131 14325 14331
subst 3568 1 51 4789 11205
mp 14321 14332 14333
intro 14334
spec 4126 1 4789
mp 4083 14336 4789
mp 1586 14335 14337
intro 14338
intro 14339
gen 14340
mp 4141 14320 14341
intro 14342
spec 4124 1 4789
spec 4123 51 14344
mp 4083 14345 4789
spec 97 1 4789
mp 97 14346 14347
intro 14348
gen 14349
mp 4127 14343 14350
intro 14351
imp 295 89
imp 772 3927
imp 136 14354
spec 229 5 4789
spec 14355 1 14356
imp 207 136
imp 3759 14358
spec 4114 5 4789
spec 14359 1 14360
mp 3782 14361 4789
mp 207 14362 4789
mp 123 14357 14363
spec 4114 1 4789
spec 4113 5 14365
mp 776 14366 4789
mp 14353 14367 4789
mp 219 14364 14368
mp 119 4789 14369
intro 14370
subst 3711 5 0 4789 11430
subst 119 0 5 14372 4789
intro 14373
= 48 17
imp 14375 89
all 14376
imp 14377 89
spec 4120 5 4789
subst 907 1 0 4789 4789
mp 14378 14379 14380
mp 295 14374 14381
subst 3568 1 5 14382 11205
mp 119 4789 14383
intro 14384
mp 207 14371 14385
intro 14386
dne 14387
mp 119 4789 14388
intro 14389
subst 3568 1 0 4789 11205
subst 3927 0 1 14391 4789
intro 14392
spec 4120 1 4789
subst 776 5 0 4789 4789
mp 4119 14394 14395
mp 206 14393 14396
mp 119 4789 14397
intro 14398
mp 14353 14390 14399
intro 14400
dne 14401
intro 14402
intro 14403
gen 14404
gen 14405
mp 4125 14352 14406
intro 14407
spec 49 1 4789
* 0 5
= 1 14410
refl 48
law 14412
subst 14411 48 5 4789 14413
subst 3927 48 0 14409 14414
mp 295 4789 14415
intro 14416
gen 14417
mp 4118 4789 14418
intro 14419
dne 14420
intro 14421
gen 14422
mp 4121 14408 14423
intro 14424
+ 163 1
= 14426 17
imp 14427 89
all 14428
imp 14429 89
= 128 163
imp 14431 89
all 14432
imp 14433 89
= 143 161
imp 14435 89
all 14436
imp 14437 89
= 162 5
imp 14439 89
all 14440
imp 14441 89
imp 14442 1106
imp 14438 14443
imp 123 9581
imp 4246 14445
all 14446
spec 140 17 4789
spec 14447 70 14448
spec 14444 5 14449
= 143 3819
imp 14451 89
all 14452
imp 14453 89
imp 737 14454
spec 767 17 4789
spec 14455 1 14456
spec 11937 1 11938
spec 112 1 4789
mp 112 14458 14459
subst 206 0 1 4789 11943
mp 206 4789 14461
intro 14462
mp 8733 14460 14463
mp 737 14457 14464
mp 14434 14450 14465
= 163 1
imp 14467 14442
spec 125 70 4789
spec 14468 5 14469
mp 3779 14470 4789
mp 14430 14466 14471
intro 14472
* 17 0
mul0 17
law 14475
= 163 746
refl 70
law 14478
subst 14477 1 0 4789 14479
subst 14467 14474 0 14476 14480
= 1 163
subst 14482 70 5 4789 14479
subst 3927 70 0 14481 14483
mp 295 4789 14484
intro 14485
mp 207 14473 14486
mp 132 4789 14487
intro 14488
gen 14489
mp 3781 4789 14490
intro 14491
dne 14492
intro 14493
intro 14494
gen 14495
gen 14496
mp 4115 14425 14497
intro 14498
* 17 51
spec 53 17 4789
= 59 163
imp 14502 89
all 14503
imp 14504 89
imp 907 4083
imp 776 14506
all 14507
imp 14508 89
imp 4079 14509
imp 14510 89
imp 14511 89
imp 97 14512
imp 14513 89
= 55 127
imp 14515 89
all 14516
imp 14517 89
imp 973 4083
imp 907 14519
all 14520
imp 14521 89
imp 14518 14522
imp 14523 89
imp 14524 89
imp 4079 14525
imp 14526 89
= 59 3915
imp 14528 89
all 14529
imp 14530 89
* 142 51
= 59 14532
imp 14533 89
all 14534
imp 14535 89
imp 14531 14536
imp 14272 14537
imp 14527 14538
= 55 142
imp 14540 89
all 14541
imp 14542 89
imp 859 4083
imp 973 14544
all 14545
imp 14546 89
imp 14543 14547
imp 14548 89
imp 14549 89
imp 14518 14550
imp 14551 89
= 59 14500
imp 14553 89
all 14554
imp 14555 89
imp 4056 14556
imp 4061 14557
imp 14552 14558
all 14559
imp 4037 973
imp 859 14561
all 14562
imp 14563 89
imp 4029 14564
imp 14565 89
imp 14566 89
imp 4033 14567
imp 14568 89
imp 4051 4061
imp 4056 14570
imp 14569 14571
all 14572
all 14573
spec 4068 1 4789
spec 4067 5 14575
spec 14574 51 14576
spec 14560 17 14577
spec 14539 1 14578
spec 4094 1 4789
spec 4093 5 14580
mp 4098 14581 4789
mp 14514 14579 14582
= 8533 70
spec 14503 17 4789
subst 14482 70 8533 9079 14479
mp 14584 14585 14586
intro 14587
mp 14505 14583 14588
mp 4102 14589 4789
subst 3782 14500 17 14501 14590
intro 14591
mp 4103 4789 14592
= 70 142
imp 14594 89
all 14595
imp 14596 89
= 70 3819
imp 14598 89
all 14599
imp 14600 89
imp 14597 14601
spec 756 17 14307
spec 14602 5 14603
mp 907 14604 4789
intro 14605
mp 4104 14593 14606
intro 14607
intro 14608
gen 14609
gen 14610
gen 14611
mp 4111 14499 14612
intro 14613
spec 97 5 4789
mp 4079 4789 14615
mp 97 4789 14347
spec 4071 1 4789
spec 4070 51 14618
imp 973 4096
spec 14620 1 4789
mp 907 14621 4789
mp 776 14622 4789
mp 1586 14619 14623
intro 14624
intro 14625
gen 14626
mp 4086 14617 14627
intro 14628
mp 4089 14616 14629
intro 14630
intro 14631
gen 14632
gen 14633
mp 4095 14614 14634
intro 14635
spec 92 5 4789
subst 3759 5 1 4789 14637
intro 14638
gen 14639
gen 14640
mp 4072 14636 14641
intro 14642
= 59 10179
imp 14644 89
all 14645
imp 14646 89
= 59 2333
imp 14648 89
all 14649
imp 14650 89
= 59 10181
imp 14652 89
all 14653
imp 14654 89
* 142 441
= 59 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 776
imp 14655 14661
all 14662
imp 14663 89
imp 14651 14664
imp 14665 89
imp 14666 89
imp 14647 14667
imp 14668 89
imp 14669 89
all 14670
* 278 302
= 59 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 3730
all 14677
imp 14678 89
imp 776 14679
imp 14680 89
imp 14681 89
imp 14655 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
spec 4004 10001 4789
spec 14687 9069 14688
= 70 6253
imp 14690 89
all 14691
imp 14692 89
= 746 2333
imp 14694 89
all 14695
imp 14696 89
= 746 10179
imp 14698 89
all 14699
imp 14700 89
mp 14666 4789 4789
intro 14702
intro 14703
mp 14668 4789 14704
intro 14705
dne 14706
mp 14663 4789 4789
intro 14708
intro 14709
mp 14665 14707 14710
intro 14711
dne 14712
spec 14662 17 14713
= 4047 4047
spec 14699 278 4789
refl 4047
law 14717
mp 14715 14716 14718
intro 14719
mp 14701 14714 14720
= 4052 4052
spec 14695 142 4789
refl 4052
law 14724
mp 14722 14723 14725
intro 14726
mp 14697 14721 14727
= 746 6263
imp 14729 89
all 14730
imp 14731 89
= 70 6263
imp 14733 89
all 14734
imp 14735 89
imp 3759 4337
imp 3846 14737
all 13209
spec 4009 17 4789
spec 14739 5 14740
spec 14738 6253 14741
= 746 14656
imp 14743 89
all 14744
imp 14745 89
= 746 10181
imp 14747 89
all 14748
imp 14749 89
* 278 523
= 59 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 907
imp 14676 14756
= 70 14656
imp 14758 89
all 14759
imp 14760 89
all 14757
imp 14762 89
imp 14761 14763
= 70 10181
imp 14765 89
all 14766
imp 14767 89
imp 14764 89
imp 14769 89
imp 14768 14770
mp 14769 4789 4789
intro 14772
intro 14773
mp 14771 4789 14774
intro 14775
dne 14776
mp 14762 4789 4789
intro 14778
intro 14779
mp 14764 14777 14780
intro 14781
dne 14782
spec 14757 17 14783
mp 14750 14784 4789
mp 14746 14785 4789
mp 750 14742 14786
* 278 441
= 59 14788
imp 14789 89
all 14790
imp 14791 89
* 4773 1
= 14793 3786
imp 14794 89
all 14795
imp 14796 89
imp 3782 14797
* 12360 1
= 14799 6304
imp 14800 89
all 14801
imp 14802 89
imp 3782 14803
all 14804
spec 4018 127 4789
spec 14805 1 14806
spec 14798 142 14807
imp 5195 4037
imp 7590 14809
= 3788 441
imp 14811 89
all 14812
imp 14813 89
all 14810
imp 14815 89
imp 14814 14816
= 3788 523
imp 14818 89
all 14819
imp 14820 89
imp 14817 89
imp 14822 89
imp 14821 14823
mp 14822 4789 4789
intro 14825
intro 14826
mp 14824 4789 14827
intro 14828
dne 14829
mp 14815 4789 4789
intro 14831
intro 14832
mp 14817 14830 14833
intro 14834
dne 14835
spec 14810 1 14836
= 9055 10181
imp 14838 89
all 14839
imp 14840 89
imp 1353 89
imp 14797 3782
imp 14842 14843
imp 12791 89
imp 14803 3782
imp 14845 14846
all 14847
spec 4024 127 4789
spec 14848 1 14849
spec 14844 441 14850
mp 8687 14851 4789
= 1 3819
subst 14853 746 5 4789 11027
mp 14768 4789 4789
intro 14855
intro 14856
mp 14771 4789 14857
intro 14858
dne 14859
subst 14676 5 746 14854 14860
mp 14841 14852 14861
mp 5195 14837 14862
= 9055 14656
imp 14864 89
all 14865
imp 14866 89
spec 14844 278 14850
mp 8687 14868 4789
mp 14761 4789 4789
intro 14870
intro 14871
mp 14764 14777 14872
intro 14873
dne 14874
subst 14755 5 746 14854 14875
mp 14867 14869 14876
mp 4037 14863 14877
mp 859 14808 14878
subst 14792 746 5 4789 14879
mp 14736 14787 14880
mp 14732 4789 14881
intro 14882
gen 14883
mp 3758 14728 14884
intro 14885
dne 14886
mp 14693 4789 14887
intro 14888
gen 14889
mp 14671 14689 14890
intro 14891
dne 14892
mp 4061 4789 14893
intro 14894
= 1 4057
= 2913 0
spec 49 17 4789
subst 14897 0 5 14372 14898
refl 9035
law 14900
subst 14896 9035 0 14899 14901
spec 102 1 4789
subst 3782 0 9035 14902 14903
mp 4061 4789 14904
intro 14905
mp 14353 14895 14906
intro 14907
dne 14908
intro 14909
intro 14910
intro 14911
gen 14912
gen 14913
gen 14914
gen 14915
gen 14916
mp 4069 14643 14917
intro 14918
spec 748 1 4789
= 142 208
imp 14921 89
all 14922
spec 213 127 4789
mp 8687 14924 4789
= 163 17
* 163 208
= 14927 235
* 161 208
* 127 208
= 14929 14930
= 161 127
imp 14931 14932
* 4397 208
= 14934 236
= 4397 5
imp 14935 14936
all 14937
spec 244 163 4789
spec 14938 17 14939
spec 14933 1 14940
= 9989 746
* 161 278
= 14943 1
* 3915 5
* 4988 17
= 14946 1
spec 6294 17 6295
subst 14947 161 4052 14948 4789
* 5 6253
= 1 14946
* 6253 5
* 6263 17
= 14953 1
* 127 10001
* 142 4047
= 14956 1
* 9069 142
spec 9974 142 9975
* 163 142
= 14943 6292
refl 14960
law 14962
subst 14961 163 9069 9984 14963
= 1 14943
spec 9991 142 9992
subst 14965 14960 14955 14966 14963
subst 14957 14960 14958 14964 14967
subst 14957 14958 14950 14959 14968
* 127 3819
* 142 4773
= 14971 3821
spec 6294 5 6295
refl 14970
law 14974
subst 14972 3819 10001 14973 14975
spec 6282 5 6288
subst 14954 14970 14955 14976 14977
subst 14954 14955 14950 14969 14978
= 14946 8533
refl 14945
law 14981
subst 14980 3915 6253 6296 14982
subst 14947 14952 14950 14979 14983
subst 14951 14945 14950 14984 14982
subst 14944 14958 14950 14959 14964
subst 14944 14950 14945 14985 14986
subst 14944 14945 4052 14949 14987
subst 14942 142 208 4789 14988
mp 14928 14941 14989
mp 14926 4789 14990
intro 14991
gen 14992
mp 14923 14925 14993
intro 14994
dne 14995
mp 3779 14920 14996
intro 14997
mp 750 4789 14998
intro 14999
gen 15000
mp 4014 4789 15001
intro 15002
dne 15003
intro 15004
intro 15005
gen 15006
gen 15007
gen 15008
mp 4025 14919 15009
intro 15010
* 3915 1
= 15012 161
imp 15013 89
all 15014
imp 15015 89
spec 15014 1 4789
= 14945 1
* 142 163
= 15019 3821
refl 9053
law 15021
subst 15020 70 5 4789 15022
= 1 15019
= 15019 1
* 127 8533
* 142 9069
= 15027 1
* 1 840
* 5 3915
= 15030 59
spec 9982 17 9983
refl 15029
law 15033
subst 15031 840 4057 15032 15034
* 2913 17
spec 10004 17 10005
* 746 17
* 3819 127
= 15039 2913
refl 15038
law 15041
subst 15040 746 2913 10011 15042
= 1 15039
spec 9057 17 10016
subst 15044 15038 15026 15045 15042
subst 15028 15038 15036 15043 15046
subst 15028 15036 15029 15037 15047
subst 15028 15029 9485 15035 15048
subst 15020 70 8533 9079 15022
subst 15025 15026 9485 15049 15050
subst 15024 9053 9485 15051 15022
= 14952 1
* 17 2913
= 14955 1
* 8533 127
spec 9072 127 9073
* 70 127
= 14960 9981
refl 15058
law 15060
subst 15059 70 8533 9079 15061
= 1 14960
spec 8188 127 9084
subst 15063 15058 15054 15064 15061
subst 15055 15058 15056 15062 15065
subst 15055 15056 9485 15057 15066
= 14970 746
refl 9038
law 15069
subst 15068 746 2913 10011 15070
* 6253 1
* 127 3821
= 15072 15073
spec 9058 127 9059
spec 15074 1 15075
subst 15053 9038 15054 15071 15076
subst 15053 15054 9485 15067 15077
= 14945 64
refl 4011
law 15080
subst 15079 840 4057 15032 15081
subst 15018 9037 9485 15078 15082
subst 15018 9485 9053 15052 15083
subst 15018 9053 163 15023 15084
mp 4012 15017 15085
intro 15086
mp 15016 4789 15087
intro 15088
gen 15089
mp 3781 4789 15090
intro 15091
dne 15092
intro 15093
gen 15094
gen 15095
gen 15096
mp 4019 15011 15097
intro 15098
= 3788 127
imp 15100 89
all 15101
imp 15102 89
= 9056 17
spec 15101 59 4789
* 278 69
= 15106 1
* 4773 5
= 15108 1
= 15108 64
refl 9055
law 15111
subst 15110 3819 127 4789 15112
subst 15109 746 17 4789 15113
= 1 15108
* 278 70
= 14793 15116
spec 6308 5 6309
spec 15117 1 15118
subst 15115 9055 9056 15119 15112
subst 15107 9055 17 15114 15120
mp 15104 15105 15121
intro 15122
mp 15103 4789 15123
intro 15124
gen 15125
mp 749 4789 15126
intro 15127
dne 15128
mp 13207 4789 15129
intro 15130
gen 15131
mp 749 4789 15132
intro 15133
dne 15134
intro 15135
intro 15136
gen 15137
gen 15138
gen 15139
mp 4010 15099 15140
intro 15141
= 128 127
imp 15143 89
all 15144
imp 15145 89
imp 859 3730
all 15147
imp 15148 89
imp 776 15149
imp 15150 89
imp 15151 89
imp 973 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15146 15157
imp 4525 3999
all 15159
spec 4002 5 4789
spec 15160 5 15161
spec 15158 1 15162
mp 11806 15163 11983
gen 15164
gen 15165
mp 4005 15142 15166
intro 15167
= 25 271
imp 15169 89
all 15170
imp 15171 89
imp 15172 3999
all 15173
all 15174
imp 4002 15175
all 15176
imp 14051 3999
all 15178
all 15179
ind 4002
imp 907 3667
all 15182
imp 15183 89
imp 92 15184
imp 15185 89
imp 15186 89
imp 776 15187
imp 15188 89
spec 3997 1 4789
imp 11185 89
all 15191
imp 15192 89
imp 907 907
imp 776 15194
all 15195
imp 15196 89
imp 15193 15197
imp 15198 89
imp 15199 89
imp 3782 15200
imp 15201 89
spec 3665 5 4789
mp 14051 15203 4789
subst 3711 5 0 15204 11430
spec 3675 1 4789
subst 15202 0 5 15205 15206
mp 15189 15190 15207
intro 15208
intro 15209
gen 15210
gen 15211
mp 15180 15181 15212
imp 3691 3568
= 3694 17
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 914 15219
imp 15220 89
imp 969 15221
imp 15222 89
imp 15214 15223
imp 15224 89
imp 15225 89
all 15226
spec 3728 1 4789
spec 3727 5 15228
imp 3990 89
all 15230
imp 15231 89
imp 3872 89
all 15233
= 25 278
imp 15235 89
all 15236
imp 15237 89
imp 15238 3999
= 25 441
imp 15240 89
all 15241
imp 15242 89
imp 15243 3999
all 15244
spec 15245 1 4789
spec 15239 17 15246
= 7 402
imp 15248 89
all 15249
imp 15250 89
spec 760 1 4789
spec 759 127 15252
= 128 402
imp 15254 89
all 15255
imp 15256 89
imp 1106 201
imp 3970 15258
spec 11847 17 11848
spec 15259 271 15260
mp 15222 4789 4789
intro 15262
intro 15263
mp 15224 4789 15264
intro 15265
dne 15266
= 0 17
imp 15268 89
= 2 127
imp 15270 89
all 15271
imp 15272 89
spec 11937 17 11938
spec 112 17 4789
mp 15273 15274 15275
subst 206 0 17 4789 11943
mp 3691 4789 15277
intro 15278
mp 15269 15276 15279
mp 969 15267 15280
mp 914 4789 4789
intro 15282
intro 15283
mp 15220 15281 15284
intro 15285
dne 15286
mp 914 15261 15287
mp 15257 15288 4789
mp 15251 15253 15289
mp 855 15247 15290
imp 4037 3856
all 15292
imp 15293 89
imp 973 15294
imp 15295 89
imp 15296 89
imp 859 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
spec 15300 1 4789
= 17 127
imp 1353 15304
+ 3788 127
= 15306 142
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 3914 15311
imp 15312 89
imp 3596 15313
imp 15314 89
imp 15305 15315
imp 15316 89
imp 4037 776
imp 973 15318
all 15319
imp 15320 89
imp 859 15321
imp 15322 89
imp 15323 89
imp 907 15324
imp 15325 89
imp 15326 15299
imp 15317 15327
= 5 142
imp 12791 15329
= 246 441
imp 15331 89
all 15332
imp 15333 89
+ 5207 17
= 15335 278
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 1153 15340
imp 15341 89
imp 15334 15342
imp 15343 89
imp 15330 15344
imp 15345 89
imp 5195 776
imp 907 15347
all 15348
imp 15349 89
imp 4037 15350
imp 15351 89
imp 15352 89
imp 776 15353
imp 15354 89
imp 5195 15318
all 15356
imp 15357 89
imp 859 15358
imp 15359 89
imp 15360 89
imp 4037 15361
imp 15362 89
imp 15355 15363
imp 15346 15364
all 15365
imp 12882 3965
+ 7574 17
= 15368 127
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
imp 1616 15373
imp 15374 89
imp 5793 15375
imp 15376 89
imp 15367 15377
imp 15378 89
imp 7590 776
imp 907 15380
all 15381
imp 15382 89
imp 5195 15383
imp 15384 89
imp 15385 89
imp 776 15386
imp 15387 89
imp 7590 3739
all 15389
imp 15390 89
imp 907 15391
imp 15392 89
imp 15393 89
imp 5195 15394
imp 15395 89
imp 15388 15396
imp 15379 15397
all 15398
all 15399
spec 3995 127 4789
spec 15400 17 15401
spec 15366 5 15402
spec 15328 1 15403
mp 3982 15404 4789
mp 3872 15405 4789
mp 3990 15303 15406
intro 15407
mp 15302 4789 15408
intro 15409
gen 15410
mp 15234 15291 15411
intro 15412
dne 15413
mp 15232 4789 15414
intro 15415
gen 15416
mp 15227 15229 15417
intro 15418
dne 15419
mp 3999 4789 15420
intro 15421
subst 15202 0 5 14372 15206
mp 15189 15190 15423
intro 15424
mp 3999 4789 15425
intro 15426
mp 14353 15422 15427
intro 15428
dne 15429
intro 15430
gen 15431
gen 15432
intro 15433
gen 15434
mp 15177 15213 15435
mp 4003 15168 15436
intro 15437
imp 859 15318
all 15439
imp 15440 89
imp 859 15441
imp 15442 89
imp 15443 89
imp 973 15444
imp 15445 89
imp 15446 15299
imp 4037 3730
all 15448
imp 15449 89
imp 776 15450
imp 15451 89
imp 15452 89
imp 859 15453
imp 15454 89
imp 907 15318
all 15456
imp 15457 89
imp 859 15458
imp 15459 89
imp 15460 89
imp 776 15461
imp 15462 89
imp 15455 15463
all 15464
spec 3750 17 4789
spec 15465 127 15466
spec 15447 1 15467
+ 142 3788
= 3797 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
+ 142 6304
+ 278 5207
= 15477 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
imp 15326 15446
imp 15485 15486
+ 278 8236
+ 127 7574
= 15488 15489
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 859 15347
all 15497
imp 15498 89
imp 4037 15499
imp 15500 89
imp 15501 89
imp 973 15502
imp 15503 89
imp 15504 15355
imp 15496 15505
all 15506
+ 142 8209
+ 127 7617
= 15508 15509
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 973 15380
all 15517
imp 15518 89
imp 5195 15519
imp 15520 89
imp 15521 89
imp 907 15522
imp 15523 89
imp 15524 15388
imp 15516 15525
all 15526
all 15527
spec 3877 127 4789
spec 15528 5 15529
spec 15507 17 15530
spec 15487 1 15531
imp 1353 3692
+ 3788 5
= 15534 142
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
imp 2625 15539
imp 15540 89
imp 3596 15541
imp 15542 89
imp 15533 15543
imp 15544 89
+ 17 6304
= 15546 15478
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15545 15553
imp 295 4510
= 3713 278
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 870 15560
imp 15561 89
imp 733 15562
imp 15563 89
imp 15555 15564
imp 15565 89
+ 441 746
= 3770 15567
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15566 15574
all 15575
spec 3962 17 4789
spec 15576 127 15577
spec 15554 5 15578
mp 3982 15579 4789
mp 15476 15532 15580
mp 3872 15581 4789
mp 3864 15468 15582
intro 15583
intro 15584
gen 15585
gen 15586
gen 15587
gen 15588
mp 3996 15438 15589
intro 15590
imp 3691 206
= 14426 142
imp 15593 89
imp 3883 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
imp 969 15599
imp 15600 89
imp 15592 15601
imp 15602 89
imp 15603 89
all 15604
= 3677 278
imp 15606 89
imp 914 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 733 15612
imp 15613 89
imp 3901 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
spec 3909 17 4789
spec 15619 5 15620
+ 278 3821
= 3820 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
all 15627
imp 15628 89
spec 15627 1 4789
+ 5 70
+ 127 14474
= 15631 15632
spec 3954 0 4789
= 3770 1
+ 163 17
= 15636 1
* 127 0
+ 142 15638
= 1 15639
= 15639 1
= 15639 143
refl 15632
law 15643
subst 15642 14474 0 14476 15644
subst 15641 7514 127 7520 15645
subst 15640 15632 127 15646 15644
= 5 127
imp 3691 15648
+ 746 17
= 15650 142
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 1208 15655
imp 15656 89
imp 969 15657
imp 15658 89
imp 15649 15659
imp 15660 89
imp 3964 295
= 162 278
imp 15663 89
imp 2625 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 851 15669
imp 15670 89
imp 15662 15671
imp 15672 89
imp 3964 4510
+ 3821 5
= 15675 278
imp 15676 89
all 15677
imp 15678 89
imp 15679 89
imp 3883 15680
imp 15681 89
imp 851 15682
imp 15683 89
imp 15674 15684
imp 15685 89
imp 15686 15593
imp 15673 15687
imp 1353 295
+ 4773 1
= 15690 441
imp 15691 89
imp 2372 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 3596 15697
imp 15698 89
imp 15689 15699
imp 15700 89
imp 1353 4236
= 15534 441
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 2625 15707
imp 15708 89
imp 3596 15709
imp 15710 89
imp 15702 15711
imp 15712 89
imp 15713 3922
imp 15701 15714
all 15715
= 3884 523
imp 15717 89
imp 3883 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 969 15723
imp 15724 89
imp 3879 15725
imp 15726 89
imp 3691 5196
= 3694 523
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 914 15733
imp 15734 89
imp 969 15735
imp 15736 89
imp 15728 15737
imp 15738 89
= 3677 441
imp 15739 15740
imp 15727 15741
all 15742
all 15743
spec 3950 127 4789
spec 15744 17 15745
spec 15716 1 15746
spec 15688 5 15747
mp 15603 15748 4789
mp 15661 15749 4789
subst 15637 127 15632 15647 15750
+ 8533 5
= 1 15636
= 15636 42
refl 3713
law 15755
subst 15754 70 8533 9079 15756
subst 15753 3713 15752 15757 15756
+ 5 8533
spec 7239 8533 7240
= 3770 25
refl 15631
law 15762
subst 15761 70 8533 9079 15763
subst 15635 15759 15752 15760 15764
subst 15635 15752 3713 15758 15765
subst 15635 3713 15632 15751 15766
mp 15633 15634 15767
intro 15768
mp 3956 15630 15769
intro 15770
mp 15629 4789 15771
intro 15772
gen 15773
mp 15605 15621 15774
intro 15775
dne 15776
intro 15777
gen 15778
gen 15779
gen 15780
mp 3963 15591 15781
intro 15782
imp 3964 3691
+ 3915 1
= 15785 278
imp 15786 89
imp 2625 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
imp 851 15792
imp 15793 89
imp 15784 15794
imp 15795 89
imp 15686 3888
imp 15796 15797
imp 851 15798
imp 15713 3925
imp 15701 15800
imp 3596 15801
all 15802
imp 15740 89
imp 914 15804
imp 15805 89
imp 15739 15806
imp 15727 15807
imp 969 15808
all 15809
all 15810
spec 3944 127 4789
spec 15811 17 15812
spec 15803 5 15813
spec 15799 1 15814
mp 969 15815 15280
mp 3895 15816 4789
mp 3705 15817 4789
mp 3678 4789 4789
intro 15819
intro 15820
mp 3680 15818 15821
intro 15822
dne 15823
mp 3678 4789 15824
intro 15825
= 934 1
mp 3693 4789 4789
intro 15828
intro 15829
mp 3704 4789 15830
intro 15831
dne 15832
mp 3691 15833 4789
spec 3 1 4789
= 934 13
= 840 1
spec 49 5 4789
= 840 8533
subst 15839 17 0 4789 14296
subst 15837 14410 0 15838 15840
refl 3677
law 15842
subst 15836 69 0 15841 15843
subst 15827 2 1 15835 15844
subst 15827 1 127 15834 15845
mp 3678 4789 15846
intro 15847
mp 4020 15826 15848
intro 15849
dne 15850
intro 15851
intro 15852
gen 15853
gen 15854
gen 15855
gen 15856
mp 3951 15783 15857
intro 15858
mp 3892 4789 4789
intro 15860
intro 15861
mp 3894 4789 15862
intro 15863
dne 15864
mp 969 15865 4789
= 934 142
imp 15867 89
imp 3970 15868
imp 15869 89
= 3971 278
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 3970 15875
imp 15876 89
imp 3914 15872
imp 15878 89
+ 4988 1
= 15880 441
imp 15881 89
imp 2372 15882
imp 15883 89
imp 3965 89
imp 5455 15885
+ 3915 5
= 15887 278
imp 15888 89
imp 987 15889
imp 15890 89
= 440 441
imp 15892 89
all 15893
imp 15894 89
+ 4988 17
= 15896 441
imp 15897 89
imp 15895 15898
imp 15899 89
+ 3786 1
= 15901 441
imp 15902 89
imp 2372 15903
imp 15904 89
= 142 5
imp 15906 3928
imp 15907 89
imp 15905 15908
imp 15900 15909
= 403 523
imp 15911 89
all 15912
imp 15913 89
+ 5027 127
= 15915 523
imp 15916 89
imp 15914 15917
imp 15918 89
+ 6304 1
= 15920 523
imp 15921 89
imp 2971 15922
imp 15923 89
= 278 5
imp 5455 89
imp 15925 15926
imp 15927 89
imp 15924 15928
imp 15919 15929
all 15930
+ 5171 17
= 15932 302
imp 15933 89
imp 12137 15934
imp 15935 89
= 7 302
imp 15937 89
all 15938
imp 15939 89
+ 8236 1
= 15941 302
imp 15942 89
imp 15940 15943
imp 15944 89
= 441 5
imp 15946 3928
imp 15947 89
imp 15945 15948
imp 15936 15949
all 15950
all 15951
+ 5317 17
= 15953 288
imp 15954 89
imp 12211 15955
imp 15956 89
= 7 288
imp 15958 89
all 15959
imp 15960 89
+ 8209 1
= 15962 288
imp 15963 89
imp 15961 15964
imp 15965 89
imp 15966 3930
imp 15957 15967
all 15968
all 15969
all 15970
= 3916 615
imp 15972 89
imp 3914 15973
imp 15974 89
= 3921 615
imp 15976 89
imp 2625 15977
imp 15978 89
imp 15979 3930
imp 15975 15980
all 15981
all 15982
all 15983
all 15984
spec 3937 278 4789
spec 15985 142 15986
spec 15971 127 15987
spec 15952 5 15988
spec 15931 1 15989
spec 15910 17 15990
mp 15891 15991 4789
mp 15879 15992 4789
mp 3965 4789 4789
intro 15994
intro 15995
mp 15886 15993 15996
intro 15997
dne 15998
subst 15884 5 17 15999 4789
intro 16000
mp 3914 4789 4789
mp 15871 16002 4789
intro 16003
mp 15879 16001 16004
mp 3920 4789 16005
intro 16006
gen 16007
mp 15873 4789 16008
intro 16009
dne 16010
intro 16011
mp 15874 4789 4789
intro 16013
intro 16014
mp 15876 4789 16015
intro 16016
dne 16017
mp 15874 16012 16018
intro 16019
mp 3970 4789 4789
intro 16021
intro 16022
mp 15876 4789 16023
intro 16024
dne 16025
mp 3970 16020 16026
intro 16027
imp 3964 15329
imp 851 15877
imp 16030 89
imp 16029 16031
mp 16030 4789 4789
intro 16033
intro 16034
mp 16032 4789 16035
intro 16036
dne 16037
mp 851 16038 4789
mp 15877 16028 16039
intro 16040
mp 3885 4789 4789
intro 16042
intro 16043
mp 3887 4789 16044
intro 16045
dne 16046
mp 3885 16041 16047
intro 16048
mp 3883 4789 4789
intro 16050
intro 16051
mp 3887 4789 16052
intro 16053
dne 16054
mp 3883 16049 16055
intro 16056
mp 3888 16057 4789
mp 15870 4789 16058
intro 16059
gen 16060
mp 3890 15866 16061
intro 16062
dne 16063
intro 16064
intro 16065
intro 16066
gen 16067
gen 16068
gen 16069
gen 16070
mp 3945 15859 16071
intro 16072
= 278 208
imp 16074 89
all 16075
spec 829 142 4789
= 246 271
imp 16078 89
all 16079
imp 16080 89
= 246 402
imp 16082 89
all 16083
imp 16084 89
= 403 5
imp 16086 89
all 16087
imp 16088 89
imp 16089 737
imp 16085 16090
spec 8745 183 8746
spec 16091 142 16092
imp 112 250
spec 190 0 4789
spec 16094 17 16095
mp 15273 16096 15275
mp 16081 16093 16097
intro 16002
intro 16099
mp 3919 4789 16100
intro 16101
dne 16102
mp 3914 16098 16103
mp 3596 16077 16104
= 142 17
imp 3926 89
imp 16106 16107
imp 16108 89
= 403 6
imp 16110 89
all 16111
imp 16112 89
* 208 142
+ 16114 127
= 16115 441
imp 16116 89
imp 16113 16117
imp 16118 89
* 208 17
+ 16120 5
= 16121 441
imp 16122 89
imp 188 16123
imp 16124 89
= 128 278
imp 16126 89
all 16127
imp 16128 89
= 8 441
imp 16130 89
all 16131
imp 16132 89
imp 16133 8080
imp 12266 16134
spec 229 142 4789
spec 16135 17 16136
= 440 183
imp 16138 89
all 16139
imp 16140 89
* 6 127
+ 16142 17
= 16143 523
+ 58 142
= 16145 523
imp 16146 855
imp 16144 16147
imp 16141 16148
+ 340 127
= 16150 302
+ 1647 278
= 16152 302
imp 16153 219
imp 16151 16154
imp 2132 16155
all 16156
+ 5353 142
= 16158 288
= 1058 288
imp 16160 219
imp 16159 16161
imp 1798 16162
all 16163
all 16164
= 1040 615
= 1043 615
imp 16167 219
imp 16166 16168
imp 1038 16169
all 16170
all 16171
all 16172
= 1040 404
= 1043 404
imp 16175 219
imp 16174 16176
imp 1038 16177
all 16178
all 16179
all 16180
all 16181
spec 1052 441 4789
spec 16182 1 16183
spec 16173 5 16184
spec 16165 127 16185
spec 16157 17 16186
spec 16149 142 16187
mp 188 16188 4789
mp 16122 16189 4789
mp 16116 16190 4789
mp 12035 16137 16191
= 364 183
imp 16193 89
all 16194
imp 16195 89
* 6 278
+ 16197 142
= 16198 523
+ 58 17
= 16200 523
imp 16201 16133
imp 16199 16202
imp 16196 16203
= 4526 271
imp 16205 89
all 16206
imp 16207 89
+ 340 278
= 16209 302
+ 1647 127
= 16211 302
imp 16212 219
imp 16210 16213
imp 16208 16214
all 16215
= 1348 402
imp 16217 89
all 16218
imp 16219 89
+ 5353 441
= 16221 288
imp 16222 16161
imp 16220 16223
all 16224
all 16225
spec 16173 127 16184
spec 16226 5 16227
spec 16216 142 16228
spec 16204 17 16229
mp 16113 16230 4789
mp 16116 16231 4789
mp 16122 16232 4789
mp 16129 16192 16233
mp 16106 4789 16234
+ 16114 5
= 16115 16236
= 7451 42
imp 16238 16106
= 7981 13
imp 16240 15925
all 16241
spec 46 127 4789
spec 16242 5 16243
spec 16239 16114 16244
= 16198 1
= 523 1
= 16143 16200
subst 4236 142 17 16234 9910
refl 16121
law 16250
subst 16248 17 142 16249 16251
= 1 16143
subst 16253 16121 441 4789 16251
subst 16247 16121 16236 16252 16254
subst 16246 441 16236 16255 4789
mp 16237 16245 16256
mp 3926 16235 16257
intro 16258
intro 16259
mp 16122 4789 4789
intro 16261
intro 16262
mp 16124 4789 16263
intro 16264
dne 16265
mp 16122 16260 16266
intro 16267
mp 188 4789 4789
intro 16269
intro 16270
mp 16124 4789 16271
intro 16272
dne 16273
mp 188 16268 16274
intro 16275
+ 2913 17
= 16277 523
imp 16278 89
imp 11844 16279
imp 16280 89
subst 16281 278 208 4789 4789
mp 16125 16276 16282
intro 16283
mp 16116 4789 4789
intro 16285
intro 16286
mp 16118 4789 16287
intro 16288
dne 16289
mp 16116 16284 16290
intro 16291
mp 16113 4789 4789
intro 16293
intro 16294
mp 16118 4789 16295
intro 16296
dne 16297
mp 16113 16292 16298
intro 16299
+ 6292 142
= 16301 523
imp 16302 89
imp 9587 16303
imp 16304 89
subst 16305 278 208 4789 4789
mp 16119 16300 16306
mp 16109 4789 16307
intro 16308
gen 16309
mp 16076 16105 16310
intro 16311
dne 16312
intro 16313
intro 16314
gen 16315
gen 16316
gen 16317
gen 16318
gen 16319
gen 16320
mp 3938 16073 16321
intro 16322
= 3677 142
imp 16324 89
imp 914 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 737 16333
spec 3689 5 4789
spec 16334 1 16335
mp 737 16336 14464
imp 15605 89
imp 3964 206
imp 3925 89
all 16340
imp 16341 89
imp 851 16342
imp 16343 89
imp 16339 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
spec 16347 5 4789
imp 3888 15796
imp 3925 15701
all 16352
imp 15806 15727
all 16354
all 16355
spec 3899 127 4789
spec 16356 17 16357
spec 16353 5 16358
spec 16351 1 16359
mp 3681 16360 4789
mp 3895 16350 16361
intro 16362
mp 16349 4789 16363
intro 16364
gen 16365
mp 3683 4789 16366
intro 16367
dne 16368
mp 16338 4789 16369
intro 16370
gen 16371
mp 3686 16337 16372
intro 16373
dne 16374
mp 3908 4789 16375
intro 16376
imp 206 611
* 5 0
+ 16379 1
= 16380 17
imp 16381 89
imp 870 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 737 16387
imp 16388 89
imp 16378 16389
imp 16390 89
spec 3906 0 4789
intro 11943
mp 16378 4789 16393
spec 8734 1 8735
mp 737 16395 4789
mp 8732 16396 14391
intro 16397
dne 16398
intro 16399
mp 16388 16394 16400
intro 16401
mp 16391 16392 16402
intro 16403
mp 3908 4789 16404
intro 16405
mp 207 16377 16406
intro 16407
dne 16408
gen 16409
gen 16410
mp 3910 16323 16411
intro 16412
spec 8734 17 8735
= 246 183
imp 16415 89
all 16416
imp 16417 89
imp 201 737
imp 16418 16419
spec 8745 208 8746
spec 16420 17 16421
spec 16094 1 16095
mp 112 16423 14459
mp 250 16422 16424
mp 3680 4789 15284
intro 16426
dne 16427
mp 914 16425 16428
mp 969 16414 16429
subst 3692 17 0 4789 5038
mp 15268 16430 16431
intro 16432
dne 16433
intro 16434
mp 3879 4789 16435
spec 3889 1 4789
mp 3681 16437 4789
intro 16438
intro 16439
mp 3892 16436 16440
intro 16441
intro 16442
gen 16443
gen 16444
gen 16445
gen 16446
mp 3900 16413 16447
intro 16448
+ 127 69
+ 0 70
= 16450 16451
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
all 16456
imp 16457 89
spec 3784 1 4789
spec 3783 5 16459
+ 142 69
= 16461 16451
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
+ 142 70
= 16450 16469
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
+ 142 163
+ 278 746
= 16477 16478
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
+ 278 163
+ 17 746
= 16486 16487
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
= 16477 16487
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 16494 16501
imp 16485 16502
+ 278 3819
= 16504 3831
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
= 16504 3822
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 3829 16518
imp 16511 16519
all 16520
spec 3817 1 4789
spec 3816 5 16522
spec 16521 17 16523
spec 16503 0 16524
+ 127 70
= 16461 16526
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
= 3770 16478
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 16494 16540
spec 3841 1 4789
spec 3840 17 16542
spec 16541 5 16543
= 70 278
imp 16545 89
all 16546
imp 16547 89
+ 278 6304
+ 17 5207
= 16549 16550
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 16494
imp 16548 16558
= 746 441
imp 16560 89
all 16561
imp 16562 89
+ 127 8236
+ 17 7574
= 16564 16565
imp 16566 89
all 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 3829
imp 16563 16573
all 16574
spec 3851 1 4789
spec 3850 127 16576
spec 16575 17 16577
spec 16559 5 16578
mp 3861 4789 4789
intro 16580
intro 16581
mp 3863 4789 16582
intro 16583
dne 16584
mp 973 4789 4789
intro 16586
intro 16587
mp 3860 16585 16588
intro 16589
dne 16590
mp 973 16579 16591
mp 3796 16592 4789
mp 16533 16544 16593
mp 16476 16525 16594
spec 3854 1 4789
spec 3853 17 16596
mp 907 4789 4789
intro 16598
intro 16599
mp 3863 4789 16600
intro 16601
dne 16602
mp 907 16597 16603
mp 16468 16595 16604
mp 16458 16460 16605
mp 776 4789 16606
mp 973 4789 16591
imp 4037 907
imp 859 16609
all 16610
imp 16611 89
imp 16548 16612
imp 16613 89
imp 16614 89
imp 14597 16615
mp 16614 4789 4789
intro 16617
intro 16618
mp 16616 4789 16619
intro 16620
dne 16621
mp 16611 4789 4789
intro 16623
intro 16624
mp 16613 16622 16625
intro 16626
dne 16627
spec 16610 1 16628
+ 278 69
= 16630 16451
imp 16631 89
all 16632
imp 16633 89
imp 16634 89
all 16635
imp 16636 89
spec 3783 127 16459
= 16630 16469
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
+ 441 163
= 16646 16478
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
= 16646 16487
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16494 16660
imp 16653 16661
+ 523 3819
= 16663 3831
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
= 16663 3822
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 3829 16677
imp 16670 16678
all 16679
spec 3816 127 16522
spec 16680 17 16681
spec 16662 0 16682
+ 278 70
= 16461 16684
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
spec 16541 127 16543
= 70 441
imp 16693 89
all 16694
imp 16695 89
= 15488 16565
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 16703 16494
imp 16696 16704
= 746 523
imp 16706 89
all 16707
imp 16708 89
+ 127 8209
+ 17 7617
= 16710 16711
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16718 3829
imp 16709 16719
all 16720
spec 3850 142 16576
spec 16721 17 16722
spec 16705 127 16723
mp 859 16724 4789
+ 142 5207
= 16549 16726
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
+ 441 8236
= 16734 16565
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
+ 17 8236
+ 441 7574
= 16742 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16741 16750
+ 17 8209
= 16752 15509
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16718 16759
all 16760
spec 3841 142 4789
spec 16761 127 16762
spec 16751 17 16763
mp 16733 16764 4789
mp 15485 16725 16765
mp 16691 16692 16766
mp 16645 16683 16767
mp 907 16597 4789
mp 16468 16768 16769
mp 16637 16638 16770
mp 973 16629 16771
mp 859 16772 4789
intro 16773
intro 16774
gen 16775
mp 3866 16608 16776
intro 16777
mp 3869 16607 16778
intro 16779
intro 16780
intro 16781
gen 16782
gen 16783
gen 16784
gen 16785
mp 3878 16449 16786
intro 16787
+ 0 3821
= 3820 16789
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
+ 17 15638
= 16797 3771
imp 16798 89
all 16799
imp 16800 89
spec 16794 0 4789
+ 5 14474
= 16803 16451
spec 16799 1 4789
= 16797 1
+ 0 163
= 1 16807
= 16807 1
+ 0 8533
spec 3 8533 4789
= 16807 2
refl 16451
law 16813
subst 16812 70 8533 9079 16814
subst 16809 16810 8533 16811 16815
subst 16808 16451 8533 16816 16814
subst 14467 8533 16451 16817 9079
subst 3927 70 16451 16818 14483
= 16797 25
refl 16803
law 16821
subst 16820 14474 0 14476 16822
subst 16806 7307 5 7313 16823
subst 16806 5 16451 16819 16824
mp 16804 16805 16825
intro 16826
mp 16801 16802 16827
intro 16828
mp 16796 4789 16829
intro 16830
gen 16831
mp 3781 4789 16832
intro 16833
dne 16834
intro 16835
gen 16836
gen 16837
mp 3855 16788 16838
intro 16839
+ 127 5207
= 15477 16841
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
+ 142 7574
= 15488 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
+ 441 8209
+ 278 7617
= 16857 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
* 523 840
+ 278 16866
= 16867 16849
imp 16868 89
all 16869
imp 16870 89
spec 16863 69 4789
* 441 69
+ 142 16873
* 441 70
+ 127 16875
= 16874 16876
spec 16869 70 4789
= 16867 1
* 12360 5
+ 142 16880
* 10300 17
+ 278 16882
= 16883 1
+ 278 12360
= 16885 1
= 15477 1
+ 127 14799
* 10300 5
+ 142 16889
= 16890 1
* 17 441
* 1 16892
+ 16893 127
* 523 163
+ 142 16895
= 1 16896
= 16896 1
+ 127 16893
spec 7452 16893 7453
= 16896 143
= 16895 1
* 441 8533
= 10384 1
* 1 12360
= 10390 59
spec 8199 17 8200
refl 16905
law 16908
subst 16906 12360 16892 16907 16909
* 8297 17
spec 8301 17 8303
* 5207 17
= 10398 2913
refl 16913
law 16915
subst 16914 5207 8297 8308 16916
= 1 10398
spec 8315 17 8316
subst 16918 16913 16903 16919 16916
subst 16904 16913 16911 16917 16920
subst 16904 16911 16905 16912 16921
subst 16904 16905 16893 16910 16922
= 16895 7574
refl 16875
law 16925
subst 16924 70 8533 9079 16926
subst 16902 16903 16893 16923 16927
refl 16876
law 16929
subst 16901 16875 16893 16928 16930
subst 16898 16899 16894 16900 16931
subst 16897 16876 16894 16932 16930
= 16890 143
= 16889 1
* 16892 1
* 10265 5
= 16937 1
* 17 8297
* 127 2300
= 16940 1
* 8533 441
spec 9072 441 9073
* 70 441
* 163 523
= 16945 8198
refl 16944
law 16947
subst 16946 70 8533 9079 16948
= 1 16945
spec 8188 441 9084
subst 16950 16944 16939 16951 16948
subst 16941 16944 16942 16949 16952
subst 16941 16942 16893 16943 16953
* 17 5207
* 127 8236
= 16956 746
refl 16955
law 16958
subst 16957 5207 8297 8308 16959
* 10265 1
* 127 7574
= 16961 16962
spec 9058 441 9059
spec 16963 1 16964
subst 16938 16955 16939 16960 16965
subst 16938 16939 16893 16954 16966
= 16889 64
refl 14799
law 16969
subst 16968 12360 16892 16907 16970
subst 16935 16936 16893 16967 16971
refl 16888
law 16973
subst 16934 14799 16893 16972 16974
subst 16891 16899 16894 16900 16975
subst 16891 16894 16876 16933 16976
+ 142 64
= 15477 16978
= 1 10300
refl 12360
law 16981
subst 16980 12360 278 4789 16982
refl 3789
law 16984
subst 16979 278 12360 16983 16985
subst 16887 16888 16876 16977 16986
subst 16886 3789 16876 16987 4789
+ 278 8533
= 16883 16989
refl 16881
law 16991
subst 16990 12360 278 4789 16992
subst 16884 3787 16876 16988 16993
* 5 16892
+ 16995 142
= 1 16883
+ 142 16995
spec 7982 16995 7983
= 16883 297
= 16882 1
* 16892 5
* 10265 17
= 17003 1
* 17 2839
* 127 8182
= 17006 1
* 9035 441
spec 9039 441 9040
* 69 441
* 840 523
= 17011 8198
refl 17010
law 17013
subst 17012 69 9035 9048 17014
= 1 17011
spec 9054 441 9060
subst 17016 17010 17005 17017 17014
subst 17007 17010 17008 17015 17018
subst 17007 17008 16995 17009 17019
* 17 6304
* 127 8194
= 17022 746
refl 17021
law 17024
subst 17023 6304 2839 8201 17025
spec 16963 5 16964
subst 17004 17021 17005 17026 17027
subst 17004 17005 16995 17020 17028
= 16882 8533
refl 16880
law 17031
subst 17030 12360 16892 16907 17032
subst 17001 17002 16995 17029 17033
subst 17000 16880 16995 17034 16992
subst 16884 16998 16996 16999 17035
subst 16997 16881 16996 17036 16992
= 16867 297
= 16866 1
* 441 9035
* 523 4057
= 17041 1
* 5 12360
* 17 10300
= 17044 70
refl 17043
law 17046
subst 17045 12360 16892 16907 17047
* 2839 17
spec 8185 17 8191
* 6304 17
* 8194 127
= 17052 2913
refl 17051
law 17054
subst 17053 6304 2839 8201 17055
= 1 17052
spec 8208 17 8215
subst 17057 17051 17040 17058 17055
subst 17042 17051 17049 17056 17059
subst 17042 17049 17043 17050 17060
subst 17042 17043 16995 17048 17061
= 16866 7574
refl 16873
law 17064
subst 17063 69 9035 9048 17065
subst 17039 17040 16995 17062 17066
refl 16874
law 17068
subst 17038 16873 16995 17067 17069
subst 16879 16998 16996 16999 17070
subst 16879 16996 16881 17037 17071
subst 16879 16881 16876 16994 17072
mp 16877 16878 17073
intro 17074
mp 16871 16872 17075
intro 17076
mp 16865 4789 17077
intro 17078
gen 17079
mp 3792 4789 17080
intro 17081
dne 17082
mp 16856 4789 17083
intro 17084
gen 17085
mp 3795 4789 17086
intro 17087
dne 17088
mp 16848 4789 17089
intro 17090
gen 17091
mp 3845 4789 17092
intro 17093
dne 17094
intro 17095
intro 17096
gen 17097
gen 17098
gen 17099
gen 17100
mp 3852 16840 17101
intro 17102
spec 15483 1 4789
= 3822 3820
spec 15471 5 4789
+ 142 4773
= 1 17107
refl 3820
law 17109
subst 17108 3820 3822 4789 17110
mp 17105 17106 17111
intro 17112
mp 15473 17104 17113
intro 17114
mp 15485 4789 17115
intro 17116
gen 17117
mp 3825 4789 17118
intro 17119
dne 17120
mp 15476 4789 17121
intro 17122
gen 17123
mp 3828 4789 17124
intro 17125
dne 17126
intro 17127
gen 17128
gen 17129
gen 17130
mp 3842 17103 17131
intro 17132
= 16549 16841
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
= 16734 16849
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
all 17145
imp 17146 89
+ 523 8209
= 17148 16858
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
+ 302 8252
+ 441 7775
= 17156 17157
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
* 302 148
+ 523 17165
= 17166 16858
imp 17167 89
all 17168
imp 17169 89
spec 17162 150 4789
* 523 150
+ 441 17172
* 523 25
+ 142 17174
= 17173 17175
spec 17168 25 4789
= 17166 1
+ 441 10300
+ 17179 8236
+ 523 10302
+ 17181 8238
= 17182 1
+ 278 8194
+ 17184 8236
+ 441 5317
+ 17186 8238
= 17187 1
+ 15488 8194
+ 441 8238
+ 17190 5317
= 17191 1
+ 16849 8194
+ 278 8209
+ 17194 5317
= 17195 1
+ 8182 142
+ 8198 17197
* 302 150
+ 278 17199
= 1 17200
= 17200 1
+ 8198 8182
+ 142 17203
+ 2883 9312
+ 278 17205
= 17206 1
+ 142 8182
+ 8198 17208
+ 278 9312
+ 2883 17210
+ 2883 1
= 17211 17212
spec 7982 8182 7983
refl 17209
law 17215
subst 17213 17208 17197 17214 17216
+ 278 17212
+ 2883 297
= 17218 17219
spec 11507 8198 11508
spec 17220 8182 17221
subst 17207 17209 17198 17217 17222
= 17200 297
= 17199 1
* 523 42
* 302 13696
= 17227 1
+ 7574 8194
+ 8209 5317
= 17230 1
+ 8198 8194
+ 2883 5317
= 17233 17212
refl 17232
law 17235
subst 17234 8194 8182 9321 17236
+ 1 5317
= 17230 17238
refl 17229
law 17240
subst 17239 7574 8198 8339 17241
subst 17231 17232 17203 17237 17242
* 302 8
+ 8209 7617
= 17244 17245
* 288 8
+ 8252 7775
= 17247 17248
all 17249
spec 74 523 4789
spec 17250 1 17251
spec 17246 17 17252
subst 17228 17229 17203 17243 17253
= 17199 7617
spec 11514 1 11515
refl 17174
law 17257
subst 17255 25 42 17256 17258
subst 17225 17226 17203 17254 17259
refl 17175
law 17261
subst 17224 17174 17203 17260 17262
subst 17202 17204 17198 17223 17263
subst 17201 17175 17198 17264 17262
+ 8198 142
+ 17266 8182
+ 2883 278
+ 17268 9312
= 17269 1
+ 17268 1
= 17271 17219
+ 9142 5
+ 17273 1
+ 9142 8
= 17274 17275
all 17276
spec 23 8198 4789
spec 17277 142 17278
spec 17272 8182 17279
subst 17270 17209 17198 17217 17280
+ 17266 8194
+ 17268 5317
= 17283 17271
refl 17282
law 17285
subst 17284 8194 8182 9321 17286
= 17195 17238
= 17194 1
+ 142 8198
spec 7982 8198 7983
= 17194 297
refl 16849
law 17293
subst 17292 7574 8198 8339 17294
subst 17289 17290 17266 17291 17295
refl 17193
law 17297
subst 17288 16849 17266 17296 17298
subst 17196 17282 17267 17287 17299
subst 17196 17267 17198 17281 17300
subst 17196 17198 17175 17265 17301
= 17191 17238
refl 17189
law 17304
subst 17303 15488 16849 4789 17305
subst 17192 17193 17175 17302 17306
+ 8182 278
+ 2300 17308
= 1 17191
+ 2300 278
+ 17311 8182
+ 8227 441
+ 17313 9312
= 17314 1
+ 278 8182
+ 2300 17316
+ 441 9312
+ 8227 17318
+ 8227 1
= 17319 17320
+ 1 441
= 1355 17322
spec 15 278 4789
spec 17323 8182 17324
refl 17317
law 17326
subst 17321 17316 17308 17325 17327
+ 17313 1
+ 8227 1355
= 17329 17330
+ 9018 5
+ 17332 1
+ 9018 8
= 17333 17334
all 17335
spec 23 2300 4789
spec 17336 278 17337
spec 17331 8182 17338
subst 17315 17317 17309 17328 17339
+ 17311 8194
+ 17313 5317
= 17342 17329
refl 17341
law 17344
subst 17343 8194 8182 9321 17345
= 17190 1
+ 278 2300
spec 17323 2300 17324
= 17190 1355
refl 15488
law 17351
subst 17350 8236 2300 8244 17352
subst 17347 17348 17311 17349 17353
subst 17303 15488 17311 17354 17305
subst 17192 17341 17312 17346 17355
subst 17192 17312 17309 17340 17356
subst 17310 17189 17309 17357 17305
+ 17308 2300
+ 9312 441
+ 17360 8227
= 17361 1
+ 8182 17311
+ 9312 17320
+ 9312 1
+ 8227 17365
= 17364 17366
* 142 288
+ 17368 8
+ 17368 1
+ 5 17370
= 17369 17371
all 17372
spec 34 8182 4789
spec 17373 2300 17374
spec 17367 278 17375
+ 8182 17348
+ 441 8227
+ 9312 17378
= 17379 17365
refl 17377
law 17381
subst 17380 17348 17311 17349 17382
+ 17360 1
+ 9312 1355
= 17384 17385
+ 17368 5
+ 17387 1
= 17388 17369
all 17389
spec 23 8182 4789
spec 17390 278 17391
spec 17386 2300 17392
subst 17362 17377 17363 17383 17393
subst 17362 17363 17309 17376 17394
+ 17308 8236
+ 17360 8238
= 17397 17384
refl 17396
law 17399
subst 17398 8236 2300 8244 17400
+ 1 8238
= 17187 17402
= 17186 1
= 17186 1355
refl 17184
law 17406
subst 17405 8194 8182 9321 17407
subst 17404 17316 17308 17325 17408
refl 17185
law 17410
subst 17403 17184 17308 17409 17411
subst 17188 17396 17359 17401 17412
subst 17188 17359 17309 17395 17413
subst 17188 17309 17189 17358 17414
subst 17188 17189 17175 17307 17415
= 17182 17402
refl 17180
law 17418
subst 17417 17179 17184 4789 17419
subst 17183 17185 17175 17416 17420
+ 10265 441
+ 2300 17422
= 1 17182
+ 17422 2300
+ 10270 523
+ 17426 8227
= 17427 1
+ 2300 441
+ 10265 17429
+ 10270 17320
+ 10270 1
+ 8227 17432
= 17431 17433
* 278 288
+ 17435 8
+ 17435 1
+ 5 17437
= 17436 17438
all 17439
spec 34 10265 4789
spec 17440 2300 17441
spec 17434 441 17442
+ 441 2300
+ 10265 17444
+ 523 8227
+ 10270 17446
= 17447 17432
+ 1 523
= 12086 17449
spec 15 441 4789
spec 17450 2300 17451
refl 17445
law 17453
subst 17448 17444 17429 17452 17454
+ 17426 1
+ 10270 12086
= 17456 17457
+ 17435 5
+ 17459 1
= 17460 17436
all 17461
spec 23 10265 4789
spec 17462 441 17463
spec 17458 2300 17464
subst 17428 17445 17430 17455 17465
subst 17428 17430 17423 17443 17466
+ 17422 8236
+ 17426 8238
= 17469 17456
refl 17468
law 17471
subst 17470 8236 2300 8244 17472
= 17181 1
+ 441 10265
spec 17450 10265 17451
= 17181 12086
refl 17179
law 17478
subst 17477 10300 10265 10305 17479
subst 17474 17475 17422 17476 17480
subst 17417 17179 17422 17481 17419
subst 17183 17468 17425 17473 17482
subst 17183 17425 17423 17467 17483
subst 17424 17180 17423 17484 17419
+ 2300 10265
+ 441 17486
+ 8227 10270
+ 523 17488
= 17489 1
+ 2300 17475
+ 523 10270
+ 8227 17492
= 17493 17320
refl 17491
law 17495
subst 17494 17475 17422 17476 17496
+ 523 17320
+ 8227 12086
= 17498 17499
+ 302 8
+ 5 12138
= 17501 17502
all 17503
spec 34 441 4789
spec 17504 2300 17505
spec 17500 10265 17506
subst 17490 17491 17423 17497 17507
= 17166 12086
= 17165 1
* 523 13696
* 302 11487
= 17512 1
+ 8236 10300
+ 8238 10302
= 17515 1
+ 2300 10300
+ 8227 10302
= 17518 17320
refl 17517
law 17520
subst 17519 10300 10265 10305 17521
+ 1 10302
= 17515 17523
refl 17514
law 17525
subst 17524 8236 2300 8244 17526
subst 17516 17517 17486 17522 17527
* 302 25
+ 8238 7617
= 17529 17530
spec 17250 5 17251
spec 17531 127 17532
subst 17513 17514 17486 17528 17533
= 17165 7617
refl 17172
law 17536
subst 17535 150 13696 13744 17537
subst 17510 17511 17486 17534 17538
refl 17173
law 17540
subst 17509 17172 17486 17539 17541
subst 17178 17487 17423 17508 17542
subst 17178 17423 17180 17485 17543
subst 17178 17180 17175 17421 17544
mp 17176 17177 17545
intro 17546
mp 17170 17171 17547
intro 17548
mp 17164 4789 17549
intro 17550
gen 17551
mp 16852 4789 17552
intro 17553
dne 17554
mp 17155 4789 17555
intro 17556
gen 17557
mp 16855 4789 17558
intro 17559
dne 17560
mp 17147 4789 17561
intro 17562
gen 17563
mp 3792 4789 17564
intro 17565
dne 17566
mp 17140 4789 17567
intro 17568
gen 17569
mp 3795 4789 17570
intro 17571
dne 17572
intro 17573
intro 17574
gen 17575
gen 17576
gen 17577
gen 17578
mp 3818 17133 17579
intro 17580
+ 127 161
= 3821 17582
imp 17583 89
all 17584
imp 17585 89
= 3821 161
imp 17587 89
all 17588
imp 17589 89
= 3788 11559
imp 17591 89
all 17592
imp 17593 89
imp 17594 5187
imp 4282 17595
= 5207 18
imp 17597 89
all 17598
imp 17599 89
imp 17600 12317
imp 5211 17601
all 17602
spec 3768 127 4789
spec 17603 17 17604
spec 17596 163 17605
= 163 163
spec 17588 5 4789
refl 163
law 17609
mp 17607 17608 17610
intro 17611
mp 17590 17606 17612
= 746 3770
spec 17584 1 4789
= 1 17582
refl 3770
law 17617
subst 17616 3770 3771 4789 17618
+ 0 3819
= 1 17620
= 17620 1
+ 0 2913
spec 3 2913 4789
= 17620 2
refl 3771
law 17626
subst 17625 746 2913 10011 17627
subst 17622 17623 2913 17624 17628
subst 17621 3771 2913 17629 17627
subst 10741 2913 3771 17630 10011
subst 10741 3771 3770 17619 17631
mp 17614 17615 17632
intro 17633
mp 17586 17613 17634
mp 3846 4789 17635
intro 17636
gen 17637
mp 3774 4789 17638
intro 17639
dne 17640
mp 750 4789 17641
intro 17642
gen 17643
mp 3777 4789 17644
intro 17645
dne 17646
intro 17647
gen 17648
gen 17649
mp 3785 17581 17650
intro 17651
= 746 8162
imp 17653 89
all 17654
imp 17655 89
= 3821 18
imp 17657 89
all 17658
imp 17659 89
imp 17660 4337
imp 13207 17661
= 3788 18
imp 17663 89
all 17664
imp 17665 89
imp 17666 4282
imp 4758 17667
all 17668
spec 3763 17 4789
spec 17669 1 17670
spec 17662 5 17671
mp 3759 17672 4789
subst 4337 8 13 8385 4789
mp 17656 17673 17674
intro 17675
intro 17676
gen 17677
gen 17678
gen 17679
mp 3769 17652 17680
intro 17681
= 3821 4247
imp 17683 89
all 17684
+ 613 1
= 17686 142
imp 17687 89
all 17688
imp 17689 89
spec 102 142 4789
subst 5211 0 17 16431 17691
intro 17692
= 128 0
imp 17694 89
all 17695
imp 17696 89
spec 3665 17 4789
+ 127 142
+ 17699 1
+ 0 142
= 17700 17701
imp 17702 89
all 17703
imp 17704 89
+ 0 5
= 11560 17706
imp 17707 89
all 17708
imp 17709 89
= 143 0
imp 17711 89
all 17712
imp 17713 89
imp 17710 17714
+ 951 1
= 17716 18
imp 17717 89
all 17718
imp 17719 89
imp 17720 4246
all 17721
spec 181 17 4789
spec 17722 0 17723
spec 17715 127 17724
= 17686 17701
imp 17726 89
all 17727
imp 17728 89
= 17700 613
imp 17730 89
all 17731
imp 17732 89
+ 142 278
+ 17734 1
= 17735 1912
imp 17736 89
all 17737
imp 17738 89
+ 1912 1
= 17740 5
imp 17741 89
all 17742
imp 17743 89
= 17735 5
imp 17745 89
all 17746
imp 17747 89
imp 17744 17748
imp 17739 17749
+ 278 441
+ 17751 1
= 17752 17
imp 17753 89
all 17754
imp 17755 89
= 17752 5
imp 17757 89
all 17758
imp 17759 89
imp 123 17760
imp 17756 17761
all 17762
+ 17 127
spec 140 17764 4789
spec 17763 4247 17765
spec 17750 1477 17766
= 17764 4247
= 17699 1
imp 17769 17748
spec 125 17764 4789
spec 17770 4247 17771
= 1 613
spec 7452 17 7453
subst 17773 4247 17764 17774 8566
mp 17768 17772 17775
mp 17733 17767 17776
= 143 17701
imp 17778 89
all 17779
imp 17780 89
= 17740 278
imp 17782 89
all 17783
imp 17784 89
imp 9581 17744
imp 17785 17786
+ 12659 1
= 17788 17
imp 17789 89
all 17790
imp 17791 89
= 17788 5
imp 17793 89
all 17794
imp 17795 89
imp 123 17796
imp 17792 17797
all 17798
spec 140 4247 4789
spec 17799 127 17800
spec 17787 1477 17801
mp 17690 17802 4789
= 127 1477
imp 9582 9581
spec 125 127 4789
spec 17805 1477 17806
= 1 17701
spec 3 127 4789
refl 1477
law 17810
subst 17808 1477 127 17809 17811
mp 17804 17807 17812
mp 17781 17803 17813
mp 17729 17777 17814
mp 17705 17725 17815
mp 17697 17698 17816
mp 3691 17693 17817
intro 17818
= 15901 142
imp 17820 89
all 17821
imp 17822 89
= 17686 3786
imp 17824 89
all 17825
imp 17826 89
= 17740 12360
imp 17828 89
all 17829
imp 17830 89
+ 12360 1
= 17832 5
imp 17833 89
all 17834
imp 17835 89
imp 17836 17744
imp 17831 17837
spec 17799 3821 17800
spec 17838 127 17839
= 4247 3821
imp 8081 17744
spec 125 4247 4789
spec 17842 3821 17843
= 1 3786
refl 3821
law 17846
subst 17845 3821 4247 4789 17847
mp 17841 17844 17848
mp 17827 17840 17849
= 15690 142
imp 17851 89
all 17852
imp 17853 89
= 15901 4773
imp 17855 89
all 17856
imp 17857 89
= 17832 10187
imp 17859 89
all 17860
imp 17861 89
+ 10187 1
= 17863 5
imp 17864 89
all 17865
imp 17866 89
imp 17867 17836
imp 17862 17868
+ 10300 1
= 17870 17
imp 17871 89
all 17872
imp 17873 89
= 17870 5
imp 17875 89
all 17876
imp 17877 89
imp 123 17878
imp 17874 17879
all 17880
spec 140 3821 4789
spec 17881 3819 17882
spec 17869 127 17883
= 297 278
imp 17885 89
all 17886
imp 17887 89
= 1355 441
imp 17889 89
all 17890
imp 17891 89
= 17832 6304
imp 17893 89
all 17894
imp 17895 89
imp 123 17896
imp 17892 17897
= 12086 523
imp 17899 89
all 17900
imp 17901 89
+ 8194 1
= 17903 8236
imp 17904 89
all 17905
imp 17906 89
imp 123 17907
imp 17902 17908
all 17909
= 12138 127
imp 17911 89
all 17912
imp 17913 89
+ 8238 1
= 17915 163
imp 17916 89
all 17917
imp 17918 89
imp 123 17919
imp 17914 17920
all 17921
all 17922
spec 172 142 4789
spec 17923 142 17924
spec 17910 1 17925
spec 17898 5 17926
spec 107 142 4789
mp 17888 17927 17928
imp 780 772
spec 221 5 4789
spec 17930 1 17931
mp 215 17932 4789
mp 219 17929 17933
mp 17858 17884 17934
= 3819 127
= 4773 1
imp 17937 17867
spec 125 3819 4789
spec 17938 127 17939
mp 17936 17940 4789
mp 17854 17935 17941
mp 17823 17850 17942
mp 17690 17819 17943
mp 15103 4789 17944
intro 17945
= 5207 142
imp 17947 89
all 17948
imp 17949 89
spec 17948 1 4789
= 15469 613
+ 1 6304
= 17953 7451
= 6304 142
imp 17954 17955
+ 1 8194
= 17957 13
= 8194 5
imp 17958 17959
all 17960
spec 46 3788 4789
spec 17961 127 17962
spec 17956 142 17963
= 16549 1
+ 4773 3788
+ 10187 6304
= 17967 1
* 278 25
* 441 150
= 17970 1
= 17970 5207
refl 17969
law 17973
subst 17972 25 5 4789 17974
subst 17971 3786 613 4789 17975
= 1 17970
* 441 128
+ 10187 5207
= 17978 17979
* 523 8
+ 8236 7574
= 17981 17982
all 17983
spec 74 278 4789
spec 17984 17 17985
spec 17980 1 17986
subst 17977 17969 17966 17987 17974
subst 17968 17969 613 17976 17988
= 16549 17953
= 1 10187
refl 4773
law 17992
subst 17991 4773 142 4789 17993
refl 15469
law 17995
subst 17990 142 4773 17994 17996
subst 17965 17966 613 17989 17997
mp 17952 17964 17998
mp 15100 17951 17999
intro 18000
mp 17950 4789 18001
intro 18002
gen 18003
mp 122 4789 18004
intro 18005
dne 18006
mp 15103 4789 18007
intro 18008
mp 215 17946 18009
intro 18010
dne 18011
mp 15103 4789 18012
intro 18013
gen 18014
mp 17685 4789 18015
intro 18016
dne 18017
mp 13207 4789 18018
intro 18019
gen 18020
mp 749 4789 18021
intro 18022
dne 18023
intro 18024
intro 18025
gen 18026
gen 18027
gen 18028
mp 3764 17682 18029
intro 18030
mp 3735 4789 4789
intro 18032
intro 18033
mp 3737 4789 18034
intro 18035
dne 18036
mp 776 4789 4789
intro 18038
intro 18039
mp 3734 18037 18040
intro 18041
dne 18042
mp 776 4789 18043
mp 3737 4789 16600
intro 18045
dne 18046
mp 907 4789 18047
imp 973 907
imp 859 18049
all 18050
imp 18051 89
imp 14301 18052
imp 18053 89
imp 18054 89
imp 14597 18055
mp 18054 4789 4789
intro 18057
intro 18058
mp 18056 4789 18059
intro 18060
dne 18061
mp 18051 4789 4789
intro 18063
intro 18064
mp 18053 18062 18065
intro 18066
dne 18067
spec 18050 1 18068
mp 973 18069 4789
mp 907 18070 4789
intro 18071
intro 18072
gen 18073
mp 3741 18048 18074
intro 18075
mp 3744 18044 18076
intro 18077
intro 18078
gen 18079
gen 18080
gen 18081
mp 3751 18031 18082
intro 18083
imp 3705 89
all 18085
imp 18086 89
imp 15686 89
all 18088
imp 18089 89
spec 18088 1 4789
imp 3888 15686
imp 3925 15713
all 18093
imp 15806 15739
all 18095
all 18096
spec 3709 127 4789
spec 18097 17 18098
spec 18094 5 18099
spec 18092 1 18100
mp 3681 18101 4789
mp 3705 18091 18102
intro 18103
mp 18090 4789 18104
intro 18105
gen 18106
mp 3683 4789 18107
intro 18108
dne 18109
mp 18087 4789 18110
intro 18111
gen 18112
mp 3686 16337 18113
intro 18114
dne 18115
mp 3727 4789 18116
intro 18117
= 5 5
imp 206 18119
+ 59 17
= 18121 17
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 201 18126
imp 18127 89
imp 737 18128
imp 18129 89
imp 18120 18130
imp 18131 89
spec 3725 5 4789
intro 11430
mp 18120 4789 18134
mp 18129 18135 16400
intro 18136
mp 18132 18133 18137
intro 18138
mp 3727 4789 18139
intro 18140
mp 207 18118 18141
intro 18142
dne 18143
gen 18144
gen 18145
mp 3729 18084 18146
intro 18147
mp 3693 4789 16435
mp 914 4789 16428
spec 3696 5 4789
mp 3680 4789 15821
intro 18152
dne 18153
mp 3678 18151 18154
intro 18155
mp 3698 18150 18156
intro 18157
intro 18158
mp 3702 18149 18159
intro 18160
intro 18161
gen 18162
gen 18163
gen 18164
gen 18165
mp 3710 18148 18166
intro 18167
spec 829 1 4789
mp 737 18169 4789
imp 15599 89
all 18171
imp 18172 89
imp 15612 89
all 18174
imp 18175 89
subst 3711 5 208 4789 11430
= 7 183
imp 18178 89
all 18179
imp 18180 89
+ 1647 5
= 18182 142
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 18181 18187
imp 18188 89
imp 18189 89
all 18190
spec 807 1 4789
spec 806 17 18192
+ 5353 1
= 18194 278
imp 18195 89
imp 15251 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
+ 1039 1
= 18205 441
imp 18206 89
imp 2769 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
spec 18213 1 4789
imp 1057 18184
imp 18217 89
spec 18199 5 4789
mp 1057 4789 4789
mp 18183 18220 4789
intro 18221
mp 18218 18219 18222
intro 18223
mp 18201 18216 18224
intro 18225
mp 18215 4789 18226
intro 18227
gen 18228
mp 18185 4789 18229
intro 18230
dne 18231
intro 18232
mp 18186 4789 4789
intro 18234
intro 18235
mp 18188 4789 18236
intro 18237
dne 18238
mp 18186 18233 18239
intro 18240
mp 18181 4789 4789
intro 18242
intro 18243
mp 18188 4789 18244
intro 18245
dne 18246
mp 18181 18241 18247
intro 18248
mp 18189 18249 4789
mp 18204 4789 18250
intro 18251
gen 18252
mp 18191 18193 18253
intro 18254
dne 18255
subst 18176 208 5 18177 18256
mp 18173 4789 18257
intro 18258
gen 18259
mp 211 18170 18260
intro 18261
dne 18262
intro 18263
gen 18264
gen 18265
mp 3690 18168 18266
intro 18267
mp 102 4789 14903
spec 92 1 4789
mp 92 4789 18270
intro 4789
intro 18272
gen 18273
mp 3669 18271 18274
intro 18275
mp 3672 18269 18276
intro 18277
gen 18278
mp 3676 18268 18279
intro 18280
spec 229 1 4789
spec 228 0 18282
mp 3664 18283 4789
mp 112 18284 14459
intro 18285
gen 18286
mp 3666 18281 18287
intro 18288
imp 1996 863
imp 147 206
imp 18291 89
imp 18290 18292
imp 18293 89
imp 18294 89
all 18295
imp 18296 89
spec 18295 1 4789
mp 3652 4789 18272
mp 132 4789 4789
intro 18300
dne 18301
intro 18302
mp 3653 18299 18303
intro 18304
mp 3656 18298 18305
intro 18306
mp 18297 4789 18307
intro 18308
gen 18309
mp 218 17933 18310
intro 18311
dne 18312
mp 3659 4789 18313
intro 18314
= 6236 5
imp 219 18316
imp 123 611
imp 18318 89
imp 18317 18319
imp 18320 89
spec 3657 0 4789
= 7307 1
spec 228 5 18282
mp 219 18324 4789
mp 123 18325 4789
subst 18323 1 5 18326 11864
intro 18327
mp 18317 4789 18328
mp 18318 18329 16393
intro 18330
mp 18321 18322 18331
intro 18332
mp 3659 4789 18333
intro 18334
mp 215 18315 18335
intro 18336
dne 18337
gen 18338
gen 18339
mp 3661 18289 18340
intro 18341
= 5 840
= 17 3915
= 69 1
= 3786 3788
= 4526 3450
imp 18347 89
all 18348
imp 18349 89
+ 3455 441
= 17 18351
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
imp 18350 18356
imp 18357 89
imp 18358 89
imp 3624 18359
imp 18360 89
imp 18361 89
imp 319 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 3492 4379
all 18371
all 18372
imp 18373 3508
imp 18374 89
imp 18375 89
imp 319 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18373 3575
imp 18385 89
imp 18386 89
imp 319 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 18395 119
imp 18384 18396
imp 5818 3508
imp 18398 89
imp 18399 89
imp 319 18400
imp 18401 89
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 5829 119
imp 18408 18409
all 18410
imp 1616 3192
all 18412
all 18413
imp 18414 1670
imp 18415 89
imp 18416 89
imp 319 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18414 1635
imp 18426 89
imp 18427 89
imp 319 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 119
imp 18425 18437
all 18438
all 18439
spec 2940 127 4789
spec 18440 51 18441
spec 18411 1 18442
spec 18397 127 18443
mp 3635 18444 4789
spec 3586 127 4789
mp 18370 18445 18446
subst 18346 1 127 18447 17847
= 69 64
= 4526 51
imp 18450 89
all 18451
imp 18452 89
imp 18453 206
= 3487 288
imp 4560 3522
imp 18456 89
imp 18457 89
imp 18455 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
imp 15334 18472
imp 18473 89
imp 18454 18474
imp 18475 89
imp 18476 4236
spec 3570 142 4789
spec 18477 5 18478
mp 3621 18479 4789
subst 18449 5 142 18480 11210
subst 18345 3821 3915 18448 18481
subst 5455 59 3915 18482 4789
intro 18483
mp 3636 4789 10547
intro 18485
dne 18486
mp 552 18484 18487
intro 18488
mp 3635 4789 4789
intro 18490
intro 18491
mp 3636 4789 18492
intro 18493
dne 18494
mp 3635 18489 18495
intro 18496
mp 3637 4789 4789
intro 18498
intro 18499
mp 3639 4789 18500
intro 18501
dne 18502
mp 3637 18497 18503
intro 18504
mp 3621 4789 4789
intro 18506
intro 18507
mp 3639 4789 18508
intro 18509
dne 18510
mp 3621 18505 18511
intro 18512
mp 3640 18513 4789
mp 18344 4789 18514
intro 18515
gen 18516
mp 3642 4789 18517
intro 18518
dne 18519
mp 18343 4789 18520
intro 18521
gen 18522
mp 3645 4789 18523
intro 18524
dne 18525
intro 18526
gen 18527
gen 18528
gen 18529
mp 3651 18342 18530
intro 18531
= 10620 3450
imp 18533 89
all 18534
imp 18535 89
+ 3455 6253
= 17 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18536 18542
imp 18543 89
imp 18544 89
imp 10604 18545
imp 18546 89
imp 18547 89
imp 319 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 2868 18556
spec 2361 0 10646
spec 18557 51 18558
spec 2298 1 4789
mp 2298 18559 18560
subst 10615 55 1 13831 18561
gen 18562
mp 3587 18532 18563
intro 18564
imp 3492 295
imp 650 3600
imp 18567 89
imp 18568 89
imp 3546 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 733 18583
imp 18584 89
imp 18566 18585
imp 18586 89
= 440 51
imp 18588 89
all 18589
imp 18590 89
imp 18591 295
= 3487 441
imp 1321 3600
imp 18594 89
imp 18595 89
imp 18593 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 969 18610
imp 18611 89
imp 18592 18612
imp 18613 89
imp 18591 206
imp 1321 3522
imp 18616 89
imp 18617 89
imp 18593 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
imp 969 18632
imp 18633 89
imp 18615 18634
imp 18635 89
imp 18636 119
imp 18614 18637
= 403 51
imp 18639 89
all 18640
imp 18641 89
imp 18642 295
= 3487 523
imp 2022 3600
imp 18645 89
imp 18646 89
imp 18644 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 851 18661
imp 18662 89
imp 18643 18663
imp 18664 89
imp 18642 206
imp 2022 3522
imp 18667 89
imp 18668 89
imp 18644 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 851 18683
imp 18684 89
imp 18666 18685
imp 18686 89
imp 18687 119
imp 18665 18688
all 18689
= 364 127
imp 18691 89
all 18692
imp 18693 89
imp 18694 295
= 1997 302
imp 1735 2049
imp 18697 89
imp 18698 89
imp 18696 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 16129 18713
imp 18714 89
imp 18695 18715
imp 18716 89
imp 18694 206
imp 1735 2074
imp 18719 89
imp 18720 89
imp 18696 18721
imp 18722 89
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 16129 18735
imp 18736 89
imp 18718 18737
imp 18738 89
imp 18739 119
imp 18717 18740
all 18741
all 18742
spec 2100 5 4789
spec 18743 51 18744
spec 18690 1 18745
spec 18638 5 18746
mp 3567 18747 4789
spec 3543 5 4789
mp 18587 18748 18749
intro 18750
gen 18751
gen 18752
mp 3571 18565 18753
intro 18754
s 6
+ 18756 1
= 18757 51
imp 18758 89
all 18759
imp 18760 89
= 208 0
imp 18761 18762
= 3487 402
= 184 289
imp 18765 89
all 18766
imp 18767 89
imp 18768 359
all 18769
all 18770
= 364 4829
imp 18772 89
all 18773
imp 18774 89
+ 4834 278
= 17 18776
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
imp 18775 18781
imp 18782 89
imp 18783 89
imp 18771 18784
imp 18785 89
imp 18786 89
imp 319 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
* 59 402
= 18796 17
imp 18797 89
imp 469 18798
imp 18799 89
imp 18800 89
imp 3519 18801
imp 18802 89
imp 18803 89
imp 18795 18804
imp 18805 89
imp 18806 89
imp 18764 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
imp 250 18821
imp 18822 89
imp 18763 18823
imp 18824 89
imp 3543 18825
all 18826
= 246 51
imp 18828 89
all 18829
imp 18830 89
imp 18831 611
= 246 0
imp 18833 89
all 18834
imp 18835 89
= 3487 0
= 364 253
imp 18838 89
all 18839
imp 18840 89
+ 258 278
= 17 18842
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 18841 18847
imp 18848 89
imp 18849 89
imp 717 18850
imp 18851 89
imp 18852 89
imp 319 18853
imp 18854 89
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 3519 683
imp 18862 89
imp 18863 89
imp 18861 18864
imp 18865 89
imp 18866 89
imp 18837 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18836 18881
imp 18882 89
imp 18832 18883
imp 18884 89
ind 3543
imp 737 611
= 613 0
imp 18861 686
imp 18889 89
imp 18890 89
imp 18888 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 3664 18905
imp 18906 89
imp 18887 18907
imp 18908 89
imp 737 18909
spec 709 0 4789
spec 18910 51 18911
spec 107 51 4789
mp 18831 18912 18913
mp 18885 18886 18914
+ 343 1
= 18916 51
imp 18917 89
all 18918
imp 18919 89
imp 18920 206
= 3487 363
= 184 1743
imp 18923 89
all 18924
imp 18925 89
imp 18926 359
all 18927
all 18928
= 364 5570
imp 18930 89
all 18931
imp 18932 89
+ 5575 278
= 17 18934
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
imp 18933 18939
imp 18940 89
imp 18941 89
imp 18929 18942
imp 18943 89
imp 18944 89
imp 319 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 18953 3522
imp 18954 89
imp 18955 89
imp 18922 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 16418 18970
imp 18971 89
imp 18921 18972
imp 18973 89
= 1 6
refl 208
law 18976
subst 18975 208 246 11874 18977
imp 714 1475
= 1477 278
imp 650 1535
imp 18981 89
imp 18982 89
imp 18980 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 11935 18997
imp 18998 89
imp 18979 18999
imp 19000 89
imp 18920 18833
* 59 7436
= 19003 17
imp 19004 89
imp 469 19005
imp 19006 89
imp 19007 89
imp 3519 19008
imp 19009 89
imp 19010 89
imp 18953 19011
imp 19012 89
imp 19013 89
imp 18922 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 16418 19028
imp 19029 89
imp 19002 19030
imp 19031 89
imp 3567 19032
imp 19001 19033
= 440 0
imp 19035 89
all 19036
imp 19037 89
imp 19038 295
= 1477 441
imp 1321 3398
imp 19041 89
imp 19042 89
imp 19040 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
all 19055
imp 19056 89
imp 15273 19057
imp 19058 89
imp 19039 19059
imp 19060 89
+ 567 1
= 19062 51
imp 19063 89
all 19064
imp 19065 89
imp 19066 231
= 3487 442
= 364 2149
imp 19069 89
all 19070
imp 19071 89
+ 2154 278
= 17 19073
imp 19074 89
all 19075
imp 19076 89
imp 19077 89
imp 19072 19078
imp 19079 89
imp 19080 89
imp 2146 19081
imp 19082 89
imp 19083 89
imp 319 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
all 19090
imp 19091 89
imp 3519 1918
imp 19093 89
imp 19094 89
imp 19092 19095
imp 19096 89
imp 19097 89
imp 19068 19098
imp 19099 89
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 16081 19112
imp 19113 89
imp 19067 19114
imp 19115 89
imp 18636 19116
imp 19061 19117
all 19118
spec 2262 1 4789
spec 2261 0 19120
spec 19119 51 19121
spec 19034 1 19122
spec 1556 1 4789
mp 1556 19123 19124
mp 3543 19125 4789
subst 18974 246 208 18978 19126
intro 19127
gen 19128
mp 18827 18915 19129
mp 3544 18755 19130
intro 19131
imp 270 2493
all 19133
imp 19134 89
imp 1514 19135
imp 19136 89
imp 19137 89
imp 266 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
= 1348 0
imp 19147 89
all 19148
imp 19149 89
imp 19150 295
= 2 523
imp 19152 89
all 19153
imp 19154 89
= 1477 615
imp 1396 3398
imp 19157 89
imp 19158 89
imp 19156 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
all 19171
imp 19172 89
imp 19155 19173
imp 19174 89
imp 19151 19175
imp 19176 89
imp 714 2554
all 19178
all 19179
imp 19180 1574
imp 19181 89
imp 19182 89
imp 319 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
all 19189
imp 19190 89
imp 19191 553
imp 19192 89
imp 19193 89
imp 19177 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 3232
imp 19203 89
imp 19204 89
imp 19146 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 3467 2745
all 19213
imp 19214 89
imp 3463 19215
imp 19216 89
imp 19217 89
imp 266 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 270 3092
all 19227
imp 19228 89
imp 1514 19229
imp 19230 89
imp 19231 89
imp 266 19232
imp 19233 89
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
= 3107 0
imp 19241 89
all 19242
imp 19243 89
imp 19244 295
= 2 302
imp 19246 89
all 19247
imp 19248 89
= 1477 404
imp 3152 3398
imp 19251 89
imp 19252 89
imp 19250 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19249 19267
imp 19268 89
imp 19245 19269
imp 19270 89
imp 714 3192
all 19272
all 19273
imp 19274 1574
imp 19275 89
imp 19276 89
imp 319 19277
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 553
imp 19286 89
imp 19287 89
imp 19271 19288
imp 19289 89
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
all 19294
imp 19295 89
imp 19296 3232
imp 19297 89
imp 19298 89
imp 19240 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 19226 19307
spec 6073 0 6194
spec 19308 1 19309
mp 3481 19310 4789
= 5 51
= 17 51
= 17706 1
+ 0 51
spec 3 51 4789
= 17706 2
imp 19296 1586
= 290 0
imp 19319 89
all 19320
imp 19321 89
imp 19322 295
= 2 288
imp 19324 89
all 19325
imp 19326 89
= 1477 304
imp 393 3398
imp 19329 89
imp 19330 89
imp 19328 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
imp 19327 19345
imp 19346 89
imp 19323 19347
imp 19348 89
imp 19349 3436
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
imp 19357 1586
all 19358
spec 3447 142 4789
spec 19359 127 19360
spec 19318 1 19361
mp 19202 19362 4789
refl 2
law 19364
subst 19317 1 51 19363 19365
subst 19314 19315 51 19316 19366
imp 1573 19229
imp 19368 89
imp 19369 89
imp 266 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19378 206
imp 270 6432
all 19380
imp 19381 89
imp 1573 19382
imp 19383 89
imp 19384 89
imp 266 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 19393 206
all 19394
spec 3384 142 4789
spec 19395 127 19396
spec 19379 5 19397
mp 19146 19398 4789
subst 6401 5 0 19399 6454
subst 6249 2 51 19367 19400
subst 5455 8 51 19401 4789
intro 19402
mp 19203 4789 6463
intro 19404
dne 19405
mp 3231 19403 19406
intro 19407
mp 19202 4789 4789
intro 19409
intro 19410
mp 19203 4789 19411
intro 19412
dne 19413
mp 19202 19408 19414
intro 19415
mp 19204 4789 4789
intro 19417
intro 19418
mp 19206 4789 19419
intro 19420
dne 19421
mp 19204 19416 19422
intro 19423
mp 19146 4789 4789
intro 19425
intro 19426
mp 19206 4789 19427
intro 19428
dne 19429
mp 19146 19424 19430
intro 19431
mp 19207 19432 4789
mp 19313 4789 19433
intro 19434
gen 19435
mp 19209 4789 19436
intro 19437
dne 19438
mp 19312 4789 19439
intro 19440
gen 19441
mp 19212 19311 19442
intro 19443
dne 19444
intro 19445
gen 19446
gen 19447
gen 19448
mp 3485 19132 19449
intro 19450
= 252 1
* 51 51
spec 56 51 4789
= 252 55
refl 55
law 19456
subst 19455 1 51 11203 19457
subst 19452 19453 51 19454 19458
imp 3389 1475
imp 1735 1535
imp 19461 89
imp 19462 89
imp 3395 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
all 19475
imp 19476 89
imp 3394 19477
imp 19478 89
imp 19460 19479
imp 19480 89
= 4526 0
imp 19482 89
all 19483
imp 19484 89
imp 19485 3691
= 2 441
imp 19487 89
all 19488
imp 19489 89
= 1477 288
imp 12943 89
imp 469 19492
imp 19493 89
imp 19494 89
imp 1526 19495
imp 19496 89
imp 19497 89
imp 4560 19498
imp 19499 89
imp 19500 89
imp 19491 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19490 19515
imp 19516 89
imp 19486 19517
imp 19518 89
imp 19485 206
imp 1526 1844
imp 19521 89
imp 19522 89
imp 4560 19523
imp 19524 89
imp 19525 89
imp 19491 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19490 19540
imp 19541 89
imp 19520 19542
imp 19543 89
imp 19544 3927
imp 19519 19545
imp 19150 206
imp 1396 19523
imp 19548 89
imp 19549 89
imp 19156 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19155 19564
imp 19565 89
imp 19547 19566
imp 19567 89
imp 19568 119
imp 19177 19569
all 19570
= 3107 127
imp 19572 89
all 19573
imp 19574 89
imp 19575 295
= 128 302
imp 19577 89
all 19578
imp 19579 89
= 1997 404
imp 3152 2049
imp 19582 89
imp 19583 89
imp 19581 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19580 19598
imp 19599 89
imp 19576 19600
imp 19601 89
imp 19575 206
imp 3152 2074
imp 19604 89
imp 19605 89
imp 19581 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19580 19620
imp 19621 89
imp 19603 19622
imp 19623 89
imp 19624 119
imp 19602 19625
all 19626
all 19627
spec 2100 142 4789
spec 19628 0 19629
spec 19571 5 19630
spec 19546 51 19631
mp 3419 19632 4789
spec 1556 142 4789
mp 19481 19633 19634
subst 18449 5 51 19635 11210
subst 18345 55 51 19459 19636
subst 5455 59 51 19637 4789
intro 19638
mp 3434 4789 10547
intro 19640
dne 19641
mp 552 19639 19642
intro 19643
mp 3433 4789 4789
intro 19645
intro 19646
mp 3434 4789 19647
intro 19648
dne 19649
mp 3433 19644 19650
intro 19651
mp 3435 4789 4789
intro 19653
intro 19654
mp 3437 4789 19655
intro 19656
dne 19657
mp 3435 19652 19658
intro 19659
mp 3419 4789 4789
intro 19661
intro 19662
mp 3437 4789 19663
intro 19664
dne 19665
mp 3419 19660 19666
intro 19667
mp 3438 19668 4789
mp 19313 4789 19669
intro 19670
gen 19671
mp 3440 4789 19672
intro 19673
dne 19674
mp 19312 4789 19675
intro 19676
gen 19677
mp 3443 4789 19678
intro 19679
dne 19680
intro 19681
gen 19682
gen 19683
gen 19684
mp 3448 19451 19685
intro 19686
* 51 17
s 19688
= 403 19689
imp 19690 89
all 19691
imp 19692 89
* 1 19689
+ 19694 142
= 127 19695
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
imp 19693 19700
imp 19701 89
= 7 19689
imp 19703 89
all 19704
imp 19705 89
+ 19694 5
= 127 19707
imp 19708 89
all 19709
imp 19710 89
imp 19711 89
imp 19706 19712
imp 19713 89
imp 19714 5455
imp 19702 19715
* 51 127
s 19717
= 184 19718
imp 19719 89
all 19720
imp 19721 89
* 1 19718
+ 19723 17
= 142 19724
imp 19725 89
all 19726
imp 19727 89
imp 19728 89
imp 19722 19729
imp 19730 89
= 7 19718
imp 19732 89
all 19733
imp 19734 89
+ 19723 5
= 142 19736
imp 19737 89
all 19738
imp 19739 89
imp 19740 89
imp 19735 19741
imp 19742 89
imp 19743 119
imp 19731 19744
all 19745
= 441 280
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
imp 277 19751
imp 19752 89
= 441 1088
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 1087 19758
imp 19759 89
imp 19760 119
imp 19753 19761
all 19762
all 19763
all 19764
spec 1101 5 4789
spec 19765 1 19766
spec 1099 0 19767
spec 19746 17 19768
spec 19716 0 19769
mp 1573 19770 4789
mp 266 19771 4789
intro 19772
mp 3369 4789 4789
intro 19774
intro 19775
mp 3371 4789 19776
intro 19777
dne 19778
mp 3369 19773 19779
intro 19780
mp 1573 4789 4789
intro 19782
intro 19783
mp 3371 4789 19784
intro 19785
dne 19786
mp 1573 19781 19787
intro 19788
mp 3372 4789 4789
intro 19790
intro 19791
mp 3374 4789 19792
intro 19793
dne 19794
mp 3372 19789 19795
intro 19796
mp 266 4789 4789
intro 19798
intro 19799
mp 3374 4789 19800
intro 19801
dne 19802
mp 266 19797 19803
intro 19804
mp 3375 19805 4789
mp 3691 4789 19806
intro 19807
gen 19808
mp 3377 4789 19809
intro 19810
dne 19811
mp 295 4789 19812
intro 19813
gen 19814
mp 3380 4789 19815
intro 19816
dne 19817
intro 19818
gen 19819
gen 19820
gen 19821
mp 3385 19687 19822
intro 19823
imp 15940 5156
all 19825
imp 19826 89
imp 665 19827
imp 19828 89
imp 19829 89
imp 266 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
= 290 523
imp 19839 89
all 19840
imp 19841 89
imp 19842 295
= 12086 288
imp 19844 89
all 19845
imp 19846 89
= 12146 304
imp 12171 475
imp 19849 89
imp 19850 89
imp 393 19851
imp 19852 89
imp 19853 89
imp 19848 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19847 19868
imp 19869 89
imp 19843 19870
imp 19871 89
imp 8886 553
imp 19873 89
imp 19874 89
imp 19872 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
= 127 8
imp 19884 89
imp 19883 19885
imp 19886 89
imp 19887 89
imp 19838 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
imp 15961 6976
all 19897
imp 19898 89
imp 1333 19899
imp 19900 89
imp 19901 89
imp 266 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
= 3249 302
imp 19911 89
all 19912
imp 19913 89
imp 19914 295
= 12138 615
imp 19916 89
all 19917
imp 19918 89
= 12710 394
imp 12735 475
imp 19921 89
imp 19922 89
imp 3294 19923
imp 19924 89
imp 19925 89
imp 19920 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 19919 19940
imp 19941 89
imp 19915 19942
imp 19943 89
imp 1739 3331
all 19945
all 19946
imp 19947 12434
imp 19948 89
imp 19949 89
imp 319 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 553
imp 19959 89
imp 19960 89
imp 19944 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
= 142 8
imp 19970 89
imp 19969 19971
imp 19972 89
imp 19973 89
imp 19910 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
* 442 127
s 19983
= 184 19984
imp 19985 89
all 19986
imp 19987 89
* 1 19984
+ 19989 17
= 142 19990
imp 19991 89
all 19992
imp 19993 89
imp 19994 89
imp 19988 19995
imp 19996 89
s 442
* 19998 127
s 19999
= 566 20000
imp 20001 89
all 20002
imp 20003 89
* 1 20000
+ 20005 18
= 142 20006
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
imp 20004 20011
imp 20012 89
imp 20013 89
imp 19969 20014
imp 20015 89
imp 20016 89
imp 19997 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
all 20023
= 403 402
imp 20025 89
all 20026
imp 20027 89
spec 2942 127 4789
spec 107 271 4789
mp 20028 20029 20030
= 7 615
imp 20032 89
all 20033
imp 20034 89
* 5 2637
s 20036
+ 20037 1
= 20038 345
imp 20039 89
all 20040
imp 20041 89
+ 350 20036
= 142 20043
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
imp 20042 20048
imp 20049 89
imp 339 20050
imp 503 20051
all 20052
all 20053
imp 20054 540
imp 20055 89
imp 20056 89
imp 319 20057
imp 20058 89
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
all 20063
imp 20064 89
imp 20065 553
imp 20066 89
imp 20067 89
imp 7110 20068
imp 20069 89
imp 20070 89
all 20071
imp 20072 89
imp 20073 89
all 20074
imp 20075 89
imp 20076 583
imp 20077 89
imp 20078 89
imp 287 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20035 20087
all 20088
imp 20089 89
imp 2034 20090
imp 20091 89
imp 20092 89
imp 266 20093
imp 20094 89
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
all 20099
imp 20100 89
= 2626 288
imp 20102 89
all 20103
imp 20104 89
imp 20105 295
= 12212 404
imp 20107 89
all 20108
imp 20109 89
= 12793 1397
imp 12818 475
imp 20112 89
imp 20113 89
imp 2672 20114
imp 20115 89
imp 20116 89
imp 20111 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
imp 20110 20131
imp 20132 89
imp 20106 20133
imp 20134 89
imp 398 2709
all 20136
all 20137
imp 20138 12592
imp 20139 89
imp 20140 89
imp 319 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
all 20147
imp 20148 89
imp 20149 553
imp 20150 89
imp 20151 89
imp 20135 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
= 278 8
imp 20161 89
imp 20160 20162
imp 20163 89
imp 20164 89
imp 20101 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
= 7 404
imp 20174 89
all 20175
imp 20176 89
+ 2645 1
= 20178 278
imp 20179 89
all 20180
imp 20181 89
imp 20182 295
= 297 320
imp 20184 89
all 20185
imp 20186 89
= 303 2384
v n25
= 184 20189
imp 20190 89
all 20191
imp 20192 89
imp 20193 359
all 20194
all 20195
s 5227
* 20197 5
s 20198
= 364 20199
imp 20200 89
all 20201
imp 20202 89
* 1 20199
+ 20204 278
= 17 20205
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 20203 20210
imp 20211 89
imp 20212 89
imp 20196 20213
imp 20214 89
imp 20215 89
imp 319 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20224 478
imp 20225 89
imp 20226 89
imp 20188 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20187 20241
imp 20242 89
imp 20183 20243
imp 20244 89
* 5 2384
s 20246
+ 20247 1
= 20248 345
imp 20249 89
all 20250
imp 20251 89
+ 350 20246
= 142 20253
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
imp 20252 20258
imp 20259 89
imp 339 20260
imp 503 20261
all 20262
all 20263
imp 20264 540
imp 20265 89
imp 20266 89
imp 319 20267
imp 20268 89
imp 20269 89
all 20270
imp 20271 89
imp 20272 89
all 20273
imp 20274 89
imp 20275 553
imp 20276 89
imp 20277 89
imp 20245 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
imp 20286 583
imp 20287 89
imp 20288 89
imp 287 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20177 20297
all 20298
imp 20299 89
imp 1758 20300
imp 20301 89
imp 20302 89
imp 266 20303
imp 20304 89
imp 20305 89
all 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
= 2373 615
imp 20312 89
all 20313
imp 20314 89
imp 20315 295
= 12396 304
imp 20317 89
all 20318
imp 20319 89
= 12884 365
imp 12909 475
imp 20322 89
imp 20323 89
imp 2420 20324
imp 20325 89
imp 20326 89
imp 20321 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 20320 20341
imp 20342 89
imp 20316 20343
imp 20344 89
imp 1401 2457
all 20346
all 20347
= 440 1407
imp 20349 89
all 20350
imp 20351 89
+ 1412 127
= 17 20353
imp 20354 89
all 20355
imp 20356 89
imp 20357 89
imp 20352 20358
imp 20359 89
imp 20360 89
imp 20348 20361
imp 20362 89
imp 20363 89
imp 319 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
imp 20372 553
imp 20373 89
imp 20374 89
imp 20345 20375
imp 20376 89
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
all 20381
imp 20382 89
= 441 8
imp 20384 89
imp 20383 20385
imp 20386 89
imp 20387 89
imp 20311 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 1309 20090
imp 20397 89
imp 20398 89
imp 266 20399
imp 20400 89
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
all 20405
imp 20406 89
= 278 25
imp 20408 89
imp 20160 20409
imp 20410 89
imp 20411 89
imp 20407 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
spec 20394 5 4789
spec 20415 1 4789
= 278 259
imp 20420 89
all 20421
imp 20422 89
imp 20423 89
imp 257 20424
imp 20425 89
= 278 532
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
imp 530 20431
imp 20432 89
= 302 280
imp 20434 89
all 20435
imp 20436 89
imp 20437 89
imp 277 20438
imp 20439 89
= 302 575
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 573 20445
imp 20446 89
imp 20447 89
imp 5145 20448
imp 20449 89
imp 20450 89
imp 20440 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 15940 20459
all 20460
imp 20461 89
imp 20433 20462
imp 20463 89
imp 20464 89
imp 20426 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
spec 19908 127 4789
= 246 19718
imp 20472 89
all 20473
imp 20474 89
+ 19723 0
= 142 20476
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
imp 20475 20481
imp 20482 89
* 271 441
s 20484
= 184 20485
imp 20486 89
all 20487
imp 20488 89
* 1 20485
+ 20490 17
= 523 20491
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 20489 20496
imp 20497 89
* 567 441
s 20499
= 566 20500
imp 20501 89
all 20502
imp 20503 89
* 1 20500
+ 20505 18
= 523 20506
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 20504 20511
imp 20512 89
imp 20513 89
imp 3081 20514
imp 20515 89
imp 20516 89
imp 20498 20517
imp 20518 89
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 2971 20525
all 20526
imp 20527 89
imp 19997 20528
imp 20529 89
imp 20530 89
imp 20483 20531
imp 20532 89
spec 20468 17 4789
mp 20483 4789 4789
mp 19997 4789 4789
= 7 524
imp 20537 89
all 20538
imp 20539 89
* 271 523
s 20541
= 184 20542
imp 20543 89
all 20544
imp 20545 89
* 1 20542
+ 20547 17
= 302 20548
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
imp 20546 20553
imp 20554 89
* 567 523
s 20556
= 566 20557
imp 20558 89
all 20559
imp 20560 89
* 1 20557
+ 20562 18
= 302 20563
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
imp 20561 20568
imp 20569 89
imp 20570 89
imp 5145 20571
imp 20572 89
imp 20573 89
imp 20555 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 4846 20582
spec 20583 1 4789
= 12086 524
imp 20585 89
all 20586
imp 20587 89
= 12138 5
imp 20589 89
all 20590
imp 20591 89
imp 20592 201
imp 436 20593
spec 11847 441 11848
spec 20594 442 20595
mp 2971 20596 4789
spec 117 441 4789
mp 20588 20597 20598
mp 20540 20584 20599
intro 20600
gen 20601
mp 20527 20536 20602
intro 20603
mp 20530 20535 20604
intro 20605
mp 20533 20534 20606
intro 20607
mp 20470 20471 20608
intro 20609
mp 19910 4789 20610
mp 19969 4789 4789
= 364 20000
imp 20613 89
all 20614
imp 20615 89
+ 20005 278
= 142 20617
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
imp 20616 20622
imp 20623 89
* 4827 142
s 20625
= 4526 20626
imp 20627 89
all 20628
imp 20629 89
* 1 20626
+ 20631 441
= 278 20632
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 20630 20637
imp 20638 89
= 7 20626
imp 20640 89
all 20641
imp 20642 89
+ 20631 5
= 278 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 20643 20649
imp 20650 89
imp 20651 8080
imp 20639 20652
* 5568 278
s 20654
= 184 20655
imp 20656 89
all 20657
imp 20658 89
* 1 20655
+ 20660 17
= 441 20661
imp 20662 89
all 20663
imp 20664 89
imp 20665 89
imp 20659 20666
imp 20667 89
= 7 20655
imp 20669 89
all 20670
imp 20671 89
+ 20660 5
= 441 20673
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 20672 20678
imp 20679 89
imp 20680 119
imp 20668 20681
all 20682
= 7 20485
imp 20684 89
all 20685
imp 20686 89
+ 20490 5
= 523 20688
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
imp 20687 20693
imp 20694 89
imp 20695 119
imp 20498 20696
all 20697
all 20698
= 302 1088
imp 20700 89
all 20701
imp 20702 89
imp 20703 89
imp 1087 20704
imp 20705 89
imp 20706 119
imp 20440 20707
all 20708
all 20709
all 20710
spec 1101 127 4789
spec 20711 17 20712
spec 20699 363 20713
spec 20683 142 20714
spec 20653 8 20715
mp 20624 20716 4789
mp 20013 20717 4789
mp 19970 20612 20718
intro 20719
mp 19973 20611 20720
intro 20721
mp 19976 20419 20722
intro 20723
mp 20417 20418 20724
intro 20725
intro 20726
mp 20013 4789 4789
intro 20728
intro 20729
mp 20015 4789 20730
intro 20731
dne 20732
mp 20013 20727 20733
intro 20734
intro 20612
intro 20736
mp 20015 4789 20737
intro 20738
dne 20739
mp 19969 20735 20740
intro 20741
mp 20016 4789 4789
intro 20743
intro 20744
mp 20018 4789 20745
intro 20746
dne 20747
mp 20016 20742 20748
intro 20749
intro 20536
intro 20751
mp 20018 4789 20752
intro 20753
dne 20754
mp 19997 20750 20755
intro 20756
mp 20019 20757 4789
mp 20396 4789 20758
intro 20759
gen 20760
mp 20021 4789 20761
intro 20762
dne 20763
mp 20173 4789 20764
intro 20765
gen 20766
mp 20024 20031 20767
intro 20768
dne 20769
intro 20770
mp 2943 4789 4789
intro 20772
intro 20773
mp 2945 4789 20774
intro 20775
dne 20776
mp 2943 20771 20777
intro 20778
mp 1600 4789 4789
intro 20780
intro 20781
mp 2945 4789 20782
intro 20783
dne 20784
mp 1600 20779 20785
intro 20786
mp 2946 4789 4789
intro 20788
intro 20789
mp 2948 4789 20790
intro 20791
dne 20792
mp 2946 20787 20793
intro 20794
mp 2948 4789 19800
intro 20796
dne 20797
mp 266 20795 20798
intro 20799
mp 2949 20800 4789
mp 19982 4789 20801
intro 20802
gen 20803
mp 2951 4789 20804
intro 20805
dne 20806
mp 19896 4789 20807
intro 20808
gen 20809
mp 2954 4789 20810
intro 20811
dne 20812
intro 20813
gen 20814
gen 20815
gen 20816
gen 20817
mp 3248 19824 20818
intro 20819
imp 11273 2898
all 20821
all 20822
= 403 2583
imp 20824 89
all 20825
imp 20826 89
+ 2588 142
= 17 20828
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
imp 20827 20833
imp 20834 89
imp 20835 89
imp 20823 20836
imp 20837 89
imp 20838 89
imp 319 20839
imp 20840 89
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
all 20845
imp 20846 89
imp 20823 11289
imp 20848 89
imp 20849 89
imp 319 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
all 20856
imp 20857 89
imp 20858 119
imp 20847 20859
all 20860
all 20861
imp 2939 20862
all 20863
imp 714 2315
all 20865
all 20866
imp 20867 1515
imp 20868 89
imp 20869 89
imp 319 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20867 1574
imp 20879 89
imp 20880 89
imp 319 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 20889 119
imp 20878 20890
all 20891
all 20892
ind 2939
imp 3433 1586
spec 2870 17 4789
spec 20895 1 20896
mp 20889 20897 4789
subst 3568 1 51 20898 11205
spec 20895 5 20896
mp 20878 20900 4789
subst 3927 51 1 20899 20901
intro 20902
intro 20903
gen 20904
gen 20905
mp 20893 20894 20906
= 17 9981
imp 20908 89
imp 4592 20909
imp 20910 89
imp 20911 89
all 20912
= 184 623
imp 20914 89
all 20915
imp 20916 89
imp 20917 4379
all 20918
all 20919
* 19998 5
s 20921
= 440 20922
imp 20923 89
all 20924
imp 20925 89
* 1 20922
+ 20927 127
= 17 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20926 20933
imp 20934 89
imp 20935 89
imp 20920 20936
imp 20937 89
imp 20938 89
imp 319 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 2568 11265
imp 20948 89
imp 20949 89
all 20950
imp 20951 89
imp 20947 20952
imp 1244 2554
all 20954
all 20955
imp 20956 1601
imp 20957 89
imp 20958 89
imp 319 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 18436 11316
imp 20968 89
imp 20969 89
all 20970
imp 20971 89
imp 20967 20972
all 20973
spec 2923 127 4789
spec 20974 17 20975
spec 20953 5 20976
mp 20847 20977 4789
= 17 6292
imp 20979 89
imp 2568 20980
imp 20981 89
imp 20982 89
all 20983
= 403 20922
imp 20985 89
all 20986
imp 20987 89
+ 20927 142
= 17 20989
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
imp 20988 20994
imp 20995 89
imp 20996 89
imp 20920 20997
imp 20998 89
imp 20999 89
imp 319 21000
imp 21001 89
imp 21002 89
all 21003
imp 21004 89
imp 21005 89
all 21006
imp 21007 89
imp 18768 2554
all 21009
all 21010
imp 4842 89
imp 21011 21012
imp 21013 89
imp 21014 89
imp 319 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
all 21021
imp 21022 89
imp 3219 11316
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21023 21028
spec 11342 127 11343
spec 21029 5 21030
mp 21008 21031 4789
= 127 17
= 16892 1
mp 20979 4789 4789
intro 21035
intro 21036
mp 20981 4789 21037
intro 21038
dne 21039
subst 3692 17 6292 21040 5038
= 16892 8297
imp 3195 639
imp 21043 89
imp 21044 89
imp 319 21045
imp 21046 89
imp 21047 89
all 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
imp 3219 3927
imp 21053 21054
imp 8875 2035
imp 21056 89
imp 21057 89
imp 319 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
all 21064
imp 21065 89
imp 8886 119
imp 21066 21067
all 21068
spec 21069 5 4789
spec 21055 1 21070
= 127 2269
imp 21072 89
imp 8780 21073
mp 8780 4789 4789
intro 21075
intro 21076
mp 21074 4789 21077
intro 21078
dne 21079
mp 8780 21071 21080
mp 2568 4789 4789
intro 21082
intro 21083
mp 20981 4789 21084
intro 21085
dne 21086
mp 2568 21081 21087
refl 2269
law 21089
subst 21042 5 1 21088 21090
subst 21034 6292 17 21041 21091
mp 21072 4789 4789
intro 21093
intro 21094
mp 21074 4789 21095
intro 21096
dne 21097
subst 9582 2269 17 21092 21098
mp 21033 4789 21099
intro 21100
gen 21101
mp 20984 21032 21102
intro 21103
dne 21104
mp 37 4789 21105
intro 21106
gen 21107
mp 20913 20978 21108
intro 21109
dne 21110
intro 21111
intro 21112
gen 21113
gen 21114
intro 21115
gen 21116
mp 20864 20907 21117
gen 21118
mp 2941 20820 21119
intro 21120
imp 20913 89
= 127 6292
imp 21123 89
imp 2568 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
s 14154
= 7 21130
imp 21131 89
all 21132
imp 21133 89
* 1 21130
+ 21135 5
= 127 21136
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
imp 21134 21141
imp 21142 89
imp 21143 89
all 21144
= 278 332
imp 21146 89
all 21147
imp 21148 89
imp 21149 89
imp 330 21150
imp 21151 89
imp 21152 89
all 21153
imp 21154 89
all 21155
spec 827 5 4789
spec 21156 1 21157
spec 825 127 21158
= 142 8297
imp 21160 89
imp 3219 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
spec 21164 1 4789
= 142 312
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
imp 311 21172
imp 21173 89
= 441 332
imp 21175 89
all 21176
imp 21177 89
imp 21178 89
imp 330 21179
imp 21180 89
= 441 4371
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
imp 4370 21186
imp 21187 89
imp 21181 21188
imp 436 21189
all 21190
all 21191
= 184 444
imp 21193 89
all 21194
imp 21195 89
+ 449 17
= 142 21197
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
imp 21196 21202
imp 21203 89
imp 21204 89
imp 21192 21205
imp 21206 89
imp 21207 89
imp 21174 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
spec 2566 17 4789
= 307 19689
imp 21215 89
all 21216
imp 21217 89
+ 19694 51
= 127 21219
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 21218 21224
imp 21225 89
* 343 142
s 21227
= 2885 21228
imp 21229 89
all 21230
imp 21231 89
* 1 21228
+ 21233 2883
= 278 21234
imp 21235 89
all 21236
imp 21237 89
imp 21238 89
imp 21232 21239
imp 21240 89
imp 1215 21241
imp 1616 21242
all 21243
all 21244
imp 21245 21144
imp 21246 89
imp 21247 89
imp 21226 21248
imp 21249 89
spec 21211 5 4789
mp 21226 4789 4789
= 440 623
imp 21253 89
all 21254
imp 21255 89
= 7 875
imp 21257 89
all 21258
imp 21259 89
* 1 875
+ 21261 5
= 441 21262
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
imp 21260 21267
imp 21268 89
* 567 278
s 21270
= 4366 21271
imp 21272 89
all 21273
imp 21274 89
* 1 21271
+ 21276 4364
= 441 21277
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 21275 21282
imp 21283 89
imp 21269 21284
imp 21256 21285
* 343 441
s 21287
= 2541 21288
imp 21289 89
all 21290
imp 21291 89
* 1 21288
+ 21293 2539
= 523 21294
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
imp 21292 21299
imp 21300 89
imp 1002 21301
imp 18768 21302
all 21303
spec 21304 5 4789
spec 21286 1 21305
imp 20592 11844
imp 12137 21307
= 403 17
imp 21309 89
all 21310
imp 21311 89
imp 123 16089
imp 21312 21313
all 21314
spec 140 6 4789
spec 21315 441 21316
spec 21308 442 21317
mp 1616 21318 4789
mp 20588 21319 20598
mp 11273 21306 21320
mp 1215 21321 4789
intro 21322
intro 21323
gen 21324
gen 21325
mp 21245 4789 21326
mp 21143 21327 4789
intro 21328
mp 21247 21252 21329
intro 21330
mp 21250 21251 21331
intro 21332
mp 21213 21214 21333
intro 21334
mp 2568 4789 21335
* 1869 17
s 21337
= 2841 21338
imp 21339 89
all 21340
imp 21341 89
* 1 21338
+ 21343 2839
= 127 21344
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
imp 21342 21349
imp 21350 89
= 403 21338
imp 21352 89
all 21353
imp 21354 89
+ 21343 142
= 127 21356
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
imp 21355 21361
imp 21362 89
= 7 20000
imp 21364 89
all 21365
imp 21366 89
+ 20005 5
= 142 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21367 21373
imp 21374 89
imp 21375 9582
imp 20624 21376
= 184 20626
imp 21378 89
all 21379
imp 21380 89
+ 20631 17
= 278 21382
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
imp 21381 21387
imp 21388 89
imp 20651 119
imp 21389 21390
all 21391
= 184 875
imp 21393 89
all 21394
imp 21395 89
+ 21261 17
= 441 21397
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
imp 21396 21402
imp 21403 89
imp 21269 119
imp 21404 21405
all 21406
all 21407
= 523 280
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 277 21413
imp 21414 89
= 523 1088
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 1087 21420
imp 21421 89
imp 21422 119
imp 21415 21423
all 21424
all 21425
all 21426
spec 1101 17 4789
spec 21427 5 21428
spec 21408 402 21429
spec 21392 127 21430
spec 21377 6292 21431
mp 21363 21432 4789
= 364 363
imp 21434 89
all 21435
imp 21436 89
= 4526 442
imp 21438 89
all 21439
imp 21440 89
= 7 19984
imp 21442 89
all 21443
imp 21444 89
+ 19989 5
= 142 21446
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21445 21451
imp 21452 89
= 2302 20000
imp 21454 89
all 21455
imp 21456 89
+ 20005 2300
= 142 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21457 21463
imp 21464 89
imp 21453 21465
imp 21441 21466
imp 11273 21242
all 21468
spec 21469 142 4789
spec 21467 1 21470
spec 107 402 4789
mp 21437 21471 21472
mp 21143 21473 4789
mp 21351 21433 21474
mp 21123 21336 21475
intro 21476
mp 21126 21167 21477
intro 21478
mp 21166 4789 21479
intro 21480
gen 21481
mp 21145 21159 21482
intro 21483
dne 21484
intro 21485
mp 2872 4789 20782
intro 21487
dne 21488
mp 1600 21486 21489
intro 21490
mp 2332 4789 4789
intro 21492
intro 21493
mp 2872 4789 21494
intro 21495
dne 21496
mp 2332 21491 21497
intro 21498
mp 2873 4789 4789
intro 21500
intro 21501
mp 2875 4789 21502
intro 21503
dne 21504
mp 2873 21499 21505
intro 21506
mp 319 4789 4789
intro 21508
intro 21509
mp 2875 4789 21510
intro 21511
dne 21512
mp 319 21507 21513
intro 21514
mp 2876 21515 4789
mp 21129 4789 21516
intro 21517
gen 21518
mp 2878 4789 21519
intro 21520
dne 21521
mp 21122 4789 21522
intro 21523
gen 21524
mp 2881 4789 21525
intro 21526
dne 21527
intro 21528
gen 21529
gen 21530
gen 21531
mp 2924 21121 21532
intro 21533
spec 19716 51 19769
mp 1573 21535 4789
mp 319 21536 4789
intro 21537
mp 2858 4789 19784
intro 21539
dne 21540
mp 1573 21538 21541
intro 21542
mp 2857 4789 4789
intro 21544
intro 21545
mp 2858 4789 21546
intro 21547
dne 21548
mp 2857 21543 21549
intro 21550
mp 2859 4789 4789
intro 21552
intro 21553
mp 2861 4789 21554
intro 21555
dne 21556
mp 2859 21551 21557
intro 21558
mp 2861 4789 21510
intro 21560
dne 21561
mp 319 21559 21562
intro 21563
mp 2862 21564 4789
mp 19313 4789 21565
intro 21566
gen 21567
mp 2864 4789 21568
intro 21569
dne 21570
mp 19312 4789 21571
intro 21572
gen 21573
mp 2867 4789 21574
intro 21575
dne 21576
intro 21577
gen 21578
gen 21579
mp 2871 21534 21580
intro 21581
spec 2835 1 4789
intro 21583
gen 21584
mp 2838 21582 21585
intro 21586
imp 2955 89
all 21588
imp 21589 89
imp 2762 21590
all 21591
imp 3381 89
all 21593
imp 21594 89
ind 2762
spec 21593 0 4789
imp 3315 556
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
all 21603
imp 21604 89
imp 21605 583
imp 21606 89
imp 21607 89
imp 287 21608
imp 21609 89
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 270 21616
all 21617
imp 21618 89
imp 266 21619
imp 21620 89
imp 21621 89
imp 266 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
spec 609 5 4789
spec 21630 1 21631
mp 608 21597 21632
intro 21633
mp 21595 21596 21634
imp 11288 2603
imp 21636 89
imp 21637 89
imp 266 21638
imp 21639 89
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
all 21644
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
imp 2579 89
all 21650
imp 18739 89
all 21652
imp 12280 206
= 1286 288
imp 4560 1961
imp 21656 89
imp 21657 89
imp 21655 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 15243 21672
imp 21673 89
imp 21654 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
spec 2267 127 4789
spec 21679 5 21680
imp 3230 89
all 21682
imp 21683 89
imp 4592 89
all 21685
imp 1153 2554
all 21687
all 21688
imp 21689 1229
imp 21690 89
imp 21691 89
imp 319 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
spec 2367 127 4789
spec 21703 17 21704
imp 19883 89
all 21706
imp 21707 89
= 840 59
imp 21709 89
imp 3219 21710
imp 21711 89
imp 21712 89
imp 3176 21713
imp 21714 89
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
spec 21706 59 4789
imp 2511 3691
imp 432 19495
imp 21724 89
imp 21725 89
imp 1396 21726
imp 21727 89
imp 21728 89
imp 2517 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
all 21741
imp 21742 89
imp 2516 21743
imp 21744 89
imp 21723 21745
imp 21746 89
= 69 70
imp 21748 89
imp 2568 21749
imp 21750 89
imp 21751 89
imp 21747 21752
imp 21753 89
imp 21754 89
all 21755
imp 21756 89
spec 21719 5 4789
= 59 59
imp 21759 89
imp 4592 21760
imp 21761 89
imp 21762 89
imp 4581 21763
imp 21764 89
spec 21755 1 4789
mp 21759 10553 11210
intro 21767
mp 21762 10569 21768
intro 21769
mp 21765 21766 21770
intro 21771
mp 21757 21758 21772
intro 21773
mp 21721 21722 21774
intro 21775
mp 21708 4789 21776
intro 21777
gen 21778
mp 21686 21705 21779
intro 21780
dne 21781
mp 21684 4789 21782
intro 21783
gen 21784
mp 21653 21681 21785
intro 21786
dne 21787
imp 20540 3092
all 21789
imp 21790 89
imp 20935 21791
imp 21792 89
imp 21793 89
imp 266 21794
imp 21795 89
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
imp 21802 89
all 21803
imp 21804 89
spec 21803 8 4789
imp 13523 3095
imp 21807 89
imp 21808 89
imp 266 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
+ 11485 1
= 21818 20922
imp 21819 89
all 21820
imp 21821 89
+ 20927 1286
= 17 21823
imp 21824 89
all 21825
imp 21826 89
imp 21827 89
imp 21822 21828
imp 21829 89
imp 21830 21791
imp 21831 89
imp 21832 89
imp 266 21833
imp 21834 89
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
imp 3230 21841
imp 21817 21842
= 2581 4829
imp 21844 89
all 21845
imp 21846 89
+ 4834 613
= 17 21848
imp 21849 89
all 21850
imp 21851 89
imp 21852 89
imp 21847 21853
imp 21854 89
imp 4846 5156
all 21856
imp 21857 89
imp 21855 21858
imp 21859 89
imp 21860 89
imp 266 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21866 89
all 21867
imp 21868 89
imp 19883 21869
imp 19838 21870
all 21871
imp 2372 6976
all 21873
imp 21874 89
imp 1669 21875
imp 21876 89
imp 21877 89
imp 266 21878
imp 21879 89
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 2600 6976
all 21887
imp 21888 89
imp 2596 21889
imp 21890 89
imp 21891 89
imp 266 21892
imp 21893 89
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
imp 3356 21900
imp 21886 21901
all 21902
all 21903
imp 7110 2474
imp 21905 89
imp 21906 89
all 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 583
imp 21913 89
imp 21914 89
imp 287 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
imp 21920 89
all 21921
imp 21922 89
imp 2372 21923
all 21924
imp 21925 89
imp 1669 21926
imp 21927 89
imp 21928 89
imp 266 21929
imp 21930 89
imp 21931 89
all 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 2693 2571
imp 21938 89
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
all 21943
imp 21944 89
imp 2600 21923
all 21946
imp 21947 89
imp 2596 21948
imp 21949 89
imp 21950 89
imp 266 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
imp 21956 89
all 21957
imp 21958 89
imp 21945 21959
imp 21937 21960
all 21961
all 21962
all 21963
spec 2620 142 4789
spec 21964 127 21965
spec 21904 17 21966
spec 21872 5 21967
spec 21843 1 21968
mp 2507 21969 4789
mp 2579 21970 4789
mp 2614 21806 21971
intro 21972
mp 21805 4789 21973
intro 21974
gen 21975
mp 21651 21788 21976
intro 21977
dne 21978
mp 21649 4789 21979
intro 21980
gen 21981
mp 2761 4789 21982
intro 21983
dne 21984
intro 21985
gen 21986
mp 21592 21635 21987
gen 21988
gen 21989
mp 2765 21587 21990
intro 21991
s 1912
+ 21993 1
= 21994 20922
imp 21995 89
all 21996
imp 21997 89
+ 20927 1912
= 17 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21998 22004
imp 22005 89
imp 22006 21791
imp 22007 89
imp 22008 89
imp 266 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
s 12659
+ 22018 1
= 22019 4829
imp 22020 89
all 22021
imp 22022 89
+ 4834 12659
= 17 22024
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
imp 22023 22029
imp 22030 89
imp 22031 21858
imp 22032 89
imp 22033 89
imp 266 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
= 7 872
imp 22043 89
all 22044
imp 22045 89
* 1 872
+ 22047 5
= 441 22048
imp 22049 89
all 22050
imp 22051 89
imp 22052 89
imp 22046 22053
imp 22054 89
imp 22055 339
imp 18768 22056
all 22057
all 22058
imp 22059 89
imp 22031 22060
imp 22061 89
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
all 22066
imp 1002 339
imp 18926 22068
all 22069
all 22070
imp 22071 89
imp 5583 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
all 22078
imp 22079 89
= 288 1161
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
imp 1159 22085
imp 22086 89
imp 22087 339
imp 1153 22088
all 22089
all 22090
imp 22091 89
imp 1149 22092
imp 22093 89
imp 22094 89
all 22095
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
all 22100
all 22101
spec 1184 5 4789
spec 22102 1 22103
spec 1182 402 22104
spec 22080 4247 22105
s 12760
+ 22107 1
= 22108 5570
imp 22109 89
all 22110
imp 22111 89
+ 5575 12760
= 17 22113
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 22112 22118
imp 22119 89
imp 5587 6976
all 22121
imp 22122 89
imp 22120 22123
imp 22124 89
imp 22125 89
imp 266 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
s 12849
+ 22135 1
= 22136 2149
imp 22137 89
all 22138
imp 22139 89
+ 2154 12849
= 17 22141
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
imp 22140 22146
imp 22147 89
= 7 1743
imp 22149 89
all 22150
imp 22151 89
imp 22152 20087
all 22153
imp 22154 89
imp 22148 22155
imp 22156 89
imp 22157 89
imp 266 22158
imp 22159 89
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
all 22164
imp 22165 89
= 127 259
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 257 22171
imp 22172 89
= 127 22113
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 22112 22178
imp 22179 89
= 441 575
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
imp 573 22185
imp 22186 89
imp 22187 89
imp 6965 22188
imp 22189 89
imp 22190 89
imp 19753 22191
imp 22192 89
imp 22193 89
all 22194
imp 22195 89
imp 22196 89
all 22197
imp 22198 89
imp 5587 22199
all 22200
imp 22201 89
imp 22180 22202
imp 22203 89
imp 22204 89
imp 22173 22205
imp 22206 89
imp 22207 89
all 22208
imp 22209 89
spec 22164 5 4789
spec 22208 1 4789
= 246 524
imp 22213 89
all 22214
imp 22215 89
= 246 623
imp 22217 89
all 22218
imp 22219 89
* 51 142
s 22221
= 7 22222
imp 22223 89
all 22224
imp 22225 89
* 1 22222
+ 22227 5
= 278 22228
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
imp 22226 22233
imp 22234 89
imp 22235 19714
imp 22220 22236
spec 22058 0 4789
spec 22237 0 22238
spec 250 441 4789
mp 22216 22239 22240
mp 20483 22241 4789
mp 266 4789 22242
mp 22031 4789 4789
imp 7591 89
imp 5145 20514
imp 22246 89
imp 22247 89
imp 20498 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
all 22254
imp 6965 20571
imp 22256 89
imp 22257 89
imp 20555 22258
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
all 22264
imp 22265 89
imp 15961 22266
spec 22267 1 4789
mp 15940 22268 4789
* 402 278
s 22270
= 184 22271
imp 22272 89
all 22273
imp 22274 89
* 1 22271
+ 22276 17
= 441 22277
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
imp 22275 22282
imp 22283 89
= 5216 441
imp 22285 89
all 22286
imp 22287 89
imp 22288 295
= 1355 365
imp 22290 89
all 22291
imp 22292 89
= 1360 2392
imp 5262 3155
imp 22295 89
imp 22296 89
imp 22294 22297
imp 22298 89
imp 22299 89
all 22300
imp 22301 89
imp 22302 89
all 22303
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 22293 22311
imp 22312 89
imp 22289 22313
imp 22314 89
imp 619 6940
all 22316
all 22317
imp 22318 3208
imp 22319 89
imp 22320 89
imp 319 22321
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
imp 22329 553
imp 22330 89
imp 22331 89
imp 22315 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
* 1251 278
s 22341
= 566 22342
imp 22343 89
all 22344
imp 22345 89
* 1 22342
+ 22347 18
= 441 22348
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 22346 22353
imp 22354 89
imp 22355 89
imp 22340 22356
imp 22357 89
imp 22358 89
imp 22284 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
* 363 441
s 22368
= 184 22369
imp 22370 89
all 22371
imp 22372 89
* 1 22369
+ 22374 17
= 523 22375
imp 22376 89
all 22377
imp 22378 89
imp 22379 89
imp 22373 22380
imp 22381 89
= 7043 523
imp 22383 89
all 22384
imp 22385 89
imp 22386 295
= 12086 2982
imp 22388 89
all 22389
imp 22390 89
= 12146 2637
imp 7089 19851
imp 22393 89
imp 22394 89
imp 22392 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
imp 22391 22409
imp 22410 89
imp 22387 22411
imp 22412 89
imp 1291 20051
all 22414
all 22415
imp 22416 5500
imp 22417 89
imp 22418 89
imp 319 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
all 22425
imp 22426 89
imp 22427 553
imp 22428 89
imp 22429 89
imp 22413 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
* 1869 441
s 22439
= 566 22440
imp 22441 89
all 22442
imp 22443 89
* 1 22440
+ 22445 18
= 523 22446
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22444 22451
imp 22452 89
imp 22453 89
imp 22438 22454
imp 22455 89
imp 22456 89
imp 22382 22457
imp 22458 89
imp 22459 89
all 22460
imp 22461 89
imp 22462 89
all 22463
imp 22464 89
= 440 22271
imp 22466 89
all 22467
imp 22468 89
+ 22276 127
= 441 22470
imp 22471 89
all 22472
imp 22473 89
imp 22474 89
imp 22469 22475
imp 22476 89
+ 13694 1
= 22478 22342
imp 22479 89
all 22480
imp 22481 89
+ 22347 150
= 441 22483
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
imp 22482 22488
imp 22489 89
imp 22490 89
imp 22340 22491
imp 22492 89
imp 22493 89
imp 22477 22494
imp 22495 89
imp 22496 89
all 22497
imp 22498 89
spec 22463 5 4789
spec 22497 1 4789
= 440 1743
imp 22502 89
all 22503
imp 22504 89
= 403 405
imp 22506 89
all 22507
imp 22508 89
* 402 523
s 22510
= 7 22511
imp 22512 89
all 22513
imp 22514 89
* 1 22511
+ 22516 5
= 302 22517
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
imp 22515 22522
imp 22523 89
= 7 22271
imp 22525 89
all 22526
imp 22527 89
+ 22276 5
= 441 22529
imp 22530 89
all 22531
imp 22532 89
imp 22533 89
imp 22528 22534
imp 22535 89
imp 22524 22536
imp 22509 22537
imp 1809 1201
all 22539
spec 22540 17 4789
spec 22538 5 22541
mp 22505 22542 4789
mp 20498 22543 4789
mp 287 4789 22544
mp 5145 4789 4789
= 19062 1743
imp 22547 89
all 22548
imp 22549 89
= 2199 405
imp 22551 89
all 22552
imp 22553 89
* 1251 523
s 22555
= 7 22556
imp 22557 89
all 22558
imp 22559 89
* 1 22556
+ 22561 5
= 302 22562
imp 22563 89
all 22564
imp 22565 89
imp 22566 89
imp 22560 22567
imp 22568 89
= 7 22342
imp 22570 89
all 22571
imp 22572 89
+ 22347 5
= 441 22574
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
imp 22573 22579
imp 22580 89
imp 22569 22581
imp 22554 22582
spec 22540 183 4789
spec 22583 8 22584
= 440 615
imp 22586 89
all 22587
imp 22588 89
= 2199 6
imp 22590 89
all 22591
imp 22592 89
imp 16089 22593
spec 190 183 4789
spec 22594 288 22595
mp 22589 22596 4789
mp 22550 22585 22597
mp 20513 22598 4789
mp 582 22546 22599
intro 22600
mp 5147 22545 22601
intro 22602
mp 5150 22501 22603
intro 22604
mp 22499 22500 22605
intro 22606
intro 22607
mp 20513 4789 4789
intro 22609
intro 22610
mp 22246 4789 22611
intro 22612
dne 22613
mp 20513 22608 22614
intro 22615
intro 22546
intro 22617
mp 22246 4789 22618
intro 22619
dne 22620
mp 5145 22616 22621
intro 22622
mp 22247 4789 4789
intro 22624
intro 22625
mp 22249 4789 22626
intro 22627
dne 22628
mp 22247 22623 22629
intro 22630
mp 20498 4789 4789
intro 22632
intro 22633
mp 22249 4789 22634
intro 22635
dne 22636
mp 20498 22631 22637
intro 22638
mp 22250 22639 4789
mp 22465 4789 22640
intro 22641
gen 22642
mp 22252 4789 22643
intro 22644
dne 22645
mp 22367 4789 22646
intro 22647
gen 22648
mp 22255 22269 22649
intro 22650
dne 22651
intro 22652
= 8 302
imp 22654 89
all 22655
imp 22656 89
spec 225 1 4789
spec 224 523 22658
spec 759 523 15252
mp 4846 22660 4789
mp 22657 22659 22661
mp 22245 22662 4789
mp 15940 22653 22663
mp 5156 4789 22664
intro 22665
= 566 21271
imp 22667 89
all 22668
imp 22669 89
+ 21276 18
= 441 22671
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
imp 22670 22676
imp 22677 89
imp 22678 89
imp 6965 22679
imp 22680 89
imp 22681 89
imp 21404 22682
imp 22683 89
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
all 22688
imp 22689 89
subst 3568 1 523 4789 11205
* 289 127
s 22692
= 3107 22693
imp 22694 89
all 22695
imp 22696 89
* 1 22693
+ 22698 302
= 142 22699
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
imp 22697 22704
imp 22705 89
= 2972 404
imp 22707 89
all 22708
imp 22709 89
imp 22710 295
= 12461 394
imp 22712 89
all 22713
imp 22714 89
= 12961 2982
imp 12986 475
imp 22717 89
imp 22718 89
imp 3019 22719
imp 22720 89
imp 22721 89
imp 22716 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
all 22731
imp 22732 89
imp 22733 89
all 22734
imp 22735 89
imp 22715 22736
imp 22737 89
imp 22711 22738
imp 22739 89
imp 1365 3056
all 22741
all 22742
= 440 1371
imp 22744 89
all 22745
imp 22746 89
+ 1376 127
= 17 22748
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 22747 22753
imp 22754 89
imp 22755 89
imp 22743 22756
imp 22757 89
imp 22758 89
imp 319 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 22764 89
all 22765
imp 22766 89
imp 22767 553
imp 22768 89
imp 22769 89
imp 22740 22770
imp 22771 89
imp 22772 89
all 22773
imp 22774 89
imp 22775 89
all 22776
imp 22777 89
+ 302 5
s 22779
+ 22780 1
* 2147 127
s 22782
= 22781 22783
imp 22784 89
all 22785
imp 22786 89
* 1 22783
+ 22788 22779
= 142 22789
imp 22790 89
all 22791
imp 22792 89
imp 22793 89
imp 22787 22794
imp 22795 89
imp 22796 89
imp 22778 22797
imp 22798 89
imp 22799 89
imp 22706 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
* 1743 142
s 22806
= 184 22807
imp 22808 89
all 22809
imp 22810 89
* 1 22807
+ 22812 17
= 278 22813
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
imp 22811 22818
imp 22819 89
= 4880 304
imp 22821 89
all 22822
imp 22823 89
imp 22824 295
= 13030 1397
imp 22826 89
all 22827
imp 22828 89
= 13035 320
imp 13060 475
imp 22831 89
imp 22832 89
imp 4926 22833
imp 22834 89
imp 22835 89
imp 22830 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
all 22842
imp 22843 89
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 22829 22850
imp 22851 89
imp 22825 22852
imp 22853 89
imp 3121 5120
all 22855
all 22856
= 440 3127
imp 22858 89
all 22859
imp 22860 89
+ 3132 127
= 17 22862
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
imp 22861 22867
imp 22868 89
imp 22869 89
imp 22857 22870
imp 22871 89
imp 22872 89
imp 319 22873
imp 22874 89
imp 22875 89
all 22876
imp 22877 89
imp 22878 89
all 22879
imp 22880 89
imp 22881 553
imp 22882 89
imp 22883 89
imp 22854 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
* 1813 142
s 22893
= 566 22894
imp 22895 89
all 22896
imp 22897 89
* 1 22894
+ 22899 18
= 278 22900
imp 22901 89
all 22902
imp 22903 89
imp 22904 89
imp 22898 22905
imp 22906 89
imp 22907 89
imp 22892 22908
imp 22909 89
imp 22910 89
imp 22820 22911
imp 22912 89
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
spec 22917 441 4789
* 623 17
s 22919
= 1348 22920
imp 22921 89
all 22922
imp 22923 89
* 1 22920
+ 22925 523
= 127 22926
imp 22927 89
all 22928
imp 22929 89
imp 22930 89
imp 22924 22931
imp 22932 89
= 523 59
imp 22934 89
imp 20372 22935
imp 22936 89
imp 22937 89
imp 20345 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
all 22944
imp 22945 89
* 5568 17
s 22947
= 22108 22948
imp 22949 89
all 22950
imp 22951 89
* 1 22948
+ 22953 12760
= 127 22954
imp 22955 89
all 22956
imp 22957 89
imp 22958 89
imp 22952 22959
imp 22960 89
imp 22961 89
imp 22946 22962
imp 22963 89
imp 22964 89
imp 22933 22965
imp 22966 89
spec 22803 278 4789
* 623 142
s 22969
= 1348 22970
imp 22971 89
all 22972
imp 22973 89
* 1 22970
+ 22975 523
= 278 22976
imp 22977 89
all 22978
imp 22979 89
imp 22980 89
imp 22974 22981
imp 22982 89
= 3107 623
imp 22984 89
all 22985
imp 22986 89
= 290 289
imp 22988 89
all 22989
imp 22990 89
* 289 278
s 22992
= 7 22993
imp 22994 89
all 22995
imp 22996 89
* 1 22993
+ 22998 5
= 441 22999
imp 23000 89
all 23001
imp 23002 89
imp 23003 89
imp 22997 23004
imp 23005 89
= 7 22693
imp 23007 89
all 23008
imp 23009 89
+ 22698 5
= 142 23011
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
imp 23010 23016
imp 23017 89
imp 23006 23018
imp 22991 23019
imp 1002 1215
imp 18926 23021
all 23022
spec 23023 523 4789
spec 23020 441 23024
spec 107 524 4789
mp 22987 23025 23026
mp 22983 23027 4789
mp 22933 4789 23028
mp 22946 4789 4789
mp 22961 23030 4789
intro 23031
mp 22964 23029 23032
intro 23033
mp 22967 22968 23034
intro 23035
mp 22805 22918 23036
intro 23037
subst 22690 523 1 22691 23038
mp 5156 4789 23039
intro 23040
mp 22245 22666 23041
intro 23042
dne 23043
intro 23044
gen 23045
mp 21857 22244 23046
intro 23047
mp 22033 22243 23048
intro 23049
mp 22036 22212 23050
intro 23051
mp 22210 22211 23052
intro 23053
intro 23054
mp 22059 4789 4789
intro 23056
intro 23057
mp 22061 4789 23058
intro 23059
dne 23060
mp 22059 23055 23061
intro 23062
intro 22244
intro 23064
mp 22061 4789 23065
intro 23066
dne 23067
mp 22031 23063 23068
intro 23069
mp 22062 23070 4789
mp 22166 4789 23071
intro 23072
gen 23073
mp 22064 4789 23074
intro 23075
dne 23076
mp 22134 4789 23077
intro 23078
gen 23079
mp 22067 22106 23080
intro 23081
dne 23082
intro 23083
mp 2495 4789 4789
intro 23085
intro 23086
mp 2497 4789 23087
intro 23088
dne 23089
mp 2495 23084 23090
intro 23091
mp 1669 4789 4789
intro 23093
intro 23094
mp 2497 4789 23095
intro 23096
dne 23097
mp 1669 23092 23098
intro 23099
mp 2498 4789 4789
intro 23101
intro 23102
mp 2500 4789 23103
intro 23104
dne 23105
mp 2498 23100 23106
intro 23107
mp 2500 4789 19800
intro 23109
dne 23110
mp 266 23108 23111
intro 23112
mp 2501 23113 4789
mp 22042 4789 23114
intro 23115
gen 23116
mp 2503 4789 23117
intro 23118
dne 23119
mp 22017 4789 23120
intro 23121
gen 23122
mp 2506 4789 23123
intro 23124
dne 23125
intro 23126
intro 23127
gen 23128
gen 23129
gen 23130
gen 23131
gen 23132
mp 2621 21992 23133
intro 23134
imp 2882 89
all 23136
imp 23137 89
imp 2366 23138
all 23139
imp 2868 89
all 23141
imp 23142 89
ind 2366
spec 23141 51 4789
mp 2298 23145 18560
intro 23146
mp 23143 23144 23147
imp 20858 89
all 23149
imp 23150 89
spec 23149 8533 4789
s 10179
+ 23153 1
= 23154 2583
imp 23155 89
all 23156
imp 23157 89
+ 2588 10179
= 17 23159
imp 23160 89
all 23161
imp 23162 89
imp 23163 89
imp 23158 23164
imp 23165 89
imp 23166 89
imp 20823 23167
imp 23168 89
imp 23169 89
imp 319 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
imp 2912 23178
s 10265
+ 23180 1
= 23181 1253
imp 23182 89
all 23183
imp 23184 89
+ 1258 10265
= 17 23186
imp 23187 89
all 23188
imp 23189 89
imp 23190 89
imp 23185 23191
imp 23192 89
imp 23193 89
imp 11055 23194
imp 23195 89
imp 23196 89
imp 319 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
imp 4393 23205
all 23206
spec 2362 17 4789
spec 23207 5 23208
spec 23179 1 23209
mp 2329 23210 4789
mp 2359 23152 23211
intro 23212
mp 23151 4789 23213
intro 23214
gen 23215
mp 2365 4789 23216
intro 23217
dne 23218
intro 23219
gen 23220
mp 23140 23148 23221
gen 23222
mp 2368 23135 23223
intro 23224
s 14656
+ 23226 1
= 23227 2583
imp 23228 89
all 23229
imp 23230 89
+ 2588 14656
= 17 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
imp 23231 23237
imp 23238 89
imp 23239 89
imp 20823 23240
imp 23241 89
imp 23242 89
imp 319 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
s 14751
+ 23252 1
= 23253 20922
imp 23254 89
all 23255
imp 23256 89
+ 20927 14751
= 17 23258
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
imp 23257 23263
imp 23264 89
imp 23265 89
imp 20920 23266
imp 23267 89
imp 23268 89
imp 319 23269
imp 23270 89
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 20917 22056
all 23278
all 23279
imp 23280 89
imp 23265 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
all 23287
imp 18768 22068
all 23289
all 23290
imp 23291 89
imp 4842 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 23297 89
all 23298
imp 23299 89
spec 1182 271 22104
spec 23300 4052 23301
* 441 302
s 23303
+ 23304 1
= 23305 4829
imp 23306 89
all 23307
imp 23308 89
+ 4834 23303
= 17 23310
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
imp 23309 23315
imp 23316 89
imp 23317 89
imp 21011 23318
imp 23319 89
imp 23320 89
imp 319 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 18926 3192
all 23330
all 23331
* 523 288
s 23333
+ 23334 1
= 23335 5570
imp 23336 89
all 23337
imp 23338 89
+ 5575 23333
= 17 23340
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
imp 23339 23345
imp 23346 89
imp 23347 89
imp 23332 23348
imp 23349 89
imp 23350 89
imp 319 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
= 127 312
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 311 23364
imp 23365 89
= 278 2546
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
imp 2545 23371
imp 23372 89
imp 21152 23373
imp 18768 23374
all 23375
all 23376
= 127 23310
imp 23378 89
all 23379
imp 23380 89
imp 23381 89
imp 23309 23382
imp 23383 89
imp 23384 89
imp 23377 23385
imp 23386 89
imp 23387 89
imp 23366 23388
imp 23389 89
imp 23390 89
all 23391
imp 23392 89
spec 23357 5 4789
spec 23391 1 4789
= 307 19718
imp 23396 89
all 23397
imp 23398 89
+ 19723 51
= 142 23400
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
imp 23399 23405
imp 23406 89
= 246 442
imp 23408 89
all 23409
imp 23410 89
imp 22216 22236
spec 23279 0 4789
spec 23412 51 23413
spec 250 278 4789
mp 23411 23414 23415
mp 23407 23416 4789
mp 319 4789 23417
= 5 523
imp 23419 89
* 343 278
s 23421
= 4366 23422
imp 23423 89
all 23424
imp 23425 89
* 1 23422
+ 23427 4364
= 441 23428
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
imp 23426 23433
imp 23434 89
= 18916 623
imp 23436 89
all 23437
imp 23438 89
= 19062 289
imp 23440 89
all 23441
imp 23442 89
= 7 20500
imp 23444 89
all 23445
imp 23446 89
+ 20505 5
= 523 23448
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
imp 23447 23453
imp 23454 89
= 7 569
imp 23456 89
all 23457
imp 23458 89
+ 574 5
= 278 23460
imp 23461 89
all 23462
imp 23463 89
imp 23464 89
imp 23459 23465
imp 23466 89
imp 23455 23467
imp 23443 23468
imp 1168 22055
imp 18926 23470
all 23471
spec 23472 6 4789
spec 23469 8240 23473
= 19062 6
imp 23475 89
all 23476
imp 23477 89
imp 11844 23478
spec 190 6 4789
spec 23479 523 23480
mp 436 23481 4789
mp 23439 23474 23482
= 2541 20500
imp 23484 89
all 23485
imp 23486 89
+ 20505 2539
= 523 23488
imp 23489 89
all 23490
imp 23491 89
imp 23492 89
imp 23487 23493
imp 23494 89
imp 20695 23495
imp 12211 23496
* 343 523
s 23498
= 3179 23499
imp 23500 89
all 23501
imp 23502 89
* 1 23499
+ 23504 3177
= 302 23505
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
imp 23503 23510
imp 23511 89
imp 1168 23512
imp 619 23513
all 23514
spec 23515 5 4789
spec 23497 1 23516
mp 436 23517 4789
all 23472
imp 2143 1201
all 23520
all 23521
= 440 289
imp 23523 89
all 23524
imp 23525 89
imp 1095 20695
imp 23526 23527
imp 23522 23528
* 183 288
s 23530
= 7 23531
imp 23532 89
all 23533
imp 23534 89
* 1 23531
+ 23536 5
= 615 23537
imp 23538 89
all 23539
imp 23540 89
imp 23541 89
imp 23535 23542
imp 23543 89
imp 23544 1168
imp 1809 23545
all 23546
all 23547
imp 22055 1168
imp 18926 23549
imp 23548 23550
all 23551
* 183 615
s 23553
= 7 23554
imp 23555 89
all 23556
imp 23557 89
* 1 23554
+ 23559 5
= 404 23560
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
imp 23558 23565
imp 23566 89
imp 23567 1200
imp 987 23568
all 23569
all 23570
imp 1002 1200
imp 1208 23572
imp 23571 23573
all 23574
all 23575
* 183 404
s 23577
= 7 23578
imp 23579 89
all 23580
imp 23581 89
* 1 23578
+ 23583 5
= 304 23584
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
imp 23582 23589
imp 23590 89
= 615 995
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
imp 993 23596
imp 23597 89
imp 23591 23598
imp 987 23599
all 23600
all 23601
= 302 1114
imp 23603 89
all 23604
imp 23605 89
imp 23606 89
imp 1112 23607
imp 23608 89
imp 23609 23544
imp 1208 23610
imp 23602 23611
all 23612
all 23613
all 23614
* 183 304
s 23616
= 7 23617
imp 23618 89
all 23619
imp 23620 89
* 1 23617
+ 23622 5
= 394 23623
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
imp 23621 23628
imp 23629 89
imp 23630 1002
imp 987 23631
all 23632
all 23633
imp 1215 23567
imp 1208 23635
imp 23634 23636
all 23637
all 23638
all 23639
all 23640
= 1397 1193
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
imp 1191 23646
imp 23647 89
imp 23648 1002
imp 987 23649
all 23650
all 23651
= 304 995
imp 23653 89
all 23654
imp 23655 89
imp 23656 89
imp 993 23657
imp 23658 89
imp 1215 23659
imp 1208 23660
imp 23652 23661
all 23662
all 23663
all 23664
all 23665
all 23666
spec 1224 278 4789
spec 23667 142 23668
spec 23641 127 23669
spec 23615 17 23670
spec 23576 524 23671
spec 23552 5 23672
spec 23529 1 23673
mp 23519 23674 4789
mp 20917 23675 4789
mp 339 23676 4789
mp 22055 23518 23677
mp 23435 23483 23678
intro 23679
imp 3928 11844
imp 136 23681
spec 225 5 4789
spec 23682 523 23683
= 440 6
imp 23685 89
all 23686
imp 23687 89
imp 23688 136
spec 760 5 4789
spec 23689 523 23690
mp 20917 23691 4789
mp 8696 23684 23692
mp 23420 23693 4789
mp 436 23680 23694
mp 4378 4789 23695
intro 23696
* 17 615
s 23698
+ 23699 1
* 18756 142
s 23701
= 23700 23702
imp 23703 89
all 23704
imp 23705 89
* 1 23702
+ 23707 23698
= 278 23708
imp 23709 89
all 23710
imp 23711 89
imp 23712 89
imp 23706 23713
imp 23714 89
subst 3711 5 523 4789 11430
* 2147 142
s 23717
= 2541 23718
imp 23719 89
all 23720
imp 23721 89
* 1 23718
+ 23723 2539
= 278 23724
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
imp 23722 23729
imp 23730 89
* 623 127
s 23732
= 7 23733
imp 23734 89
all 23735
imp 23736 89
* 1 23733
+ 23738 5
= 142 23739
imp 23740 89
all 23741
imp 23742 89
imp 23743 89
imp 23737 23744
imp 23745 89
= 1348 23733
imp 23747 89
all 23748
imp 23749 89
+ 23738 523
= 142 23751
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
imp 23750 23756
imp 23757 89
* 289 142
s 23759
= 3107 23760
imp 23761 89
all 23762
imp 23763 89
* 1 23760
+ 23765 302
= 278 23766
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
imp 23764 23771
imp 23772 89
= 7 23760
imp 23774 89
all 23775
imp 23776 89
+ 23765 5
= 278 23778
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
imp 23777 23783
imp 23784 89
imp 23785 16247
imp 23773 23786
* 1743 278
s 23788
= 184 23789
imp 23790 89
all 23791
imp 23792 89
* 1 23789
+ 23794 17
= 441 23795
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
imp 23793 23800
imp 23801 89
= 7 23789
imp 23803 89
all 23804
imp 23805 89
+ 23794 5
= 441 23807
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
imp 23806 23812
imp 23813 89
imp 23814 119
imp 23802 23815
all 23816
spec 20699 523 20713
spec 23817 441 23818
spec 23787 1 23819
* 623 278
s 23821
= 1348 23822
imp 23823 89
all 23824
imp 23825 89
* 1 23822
+ 23827 523
= 441 23828
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
imp 23826 23833
imp 23834 89
* 289 441
s 23836
= 7 23837
imp 23838 89
all 23839
imp 23840 89
* 1 23837
+ 23842 5
= 523 23843
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
imp 23841 23848
imp 23849 89
imp 23850 23785
imp 22991 23851
spec 23472 523 4789
spec 23852 441 23853
mp 22987 23854 23026
mp 23835 23855 4789
mp 23758 23820 23856
= 184 916
imp 23858 89
all 23859
imp 23860 89
* 1 916
+ 23862 17
= 278 23863
imp 23864 89
all 23865
imp 23866 89
imp 23867 89
imp 23861 23868
imp 23869 89
subst 23870 5 523 4789 4789
mp 23746 23857 23871
subst 23731 441 1 23872 4789
subst 23715 523 5 23716 23873
mp 4378 4789 23874
intro 23875
mp 23420 23697 23876
intro 23877
dne 23878
intro 23879
intro 23880
gen 23881
gen 23882
mp 20920 4789 23883
mp 23265 23884 4789
intro 23885
mp 23268 23418 23886
intro 23887
mp 23271 23395 23888
intro 23889
mp 23393 23394 23890
intro 23891
intro 23892
mp 23280 4789 4789
intro 23894
intro 23895
mp 23282 4789 23896
intro 23897
dne 23898
mp 23280 23893 23899
intro 23900
mp 23265 4789 4789
intro 23902
intro 23903
mp 23282 4789 23904
intro 23905
dne 23906
mp 23265 23901 23907
intro 23908
mp 23283 23909 4789
mp 23359 4789 23910
intro 23911
gen 23912
mp 23285 4789 23913
intro 23914
dne 23915
mp 23329 4789 23916
intro 23917
gen 23918
mp 23288 23302 23919
intro 23920
dne 23921
intro 23922
mp 1149 4789 4789
intro 23924
intro 23925
mp 2319 4789 23926
intro 23927
dne 23928
mp 1149 23923 23929
intro 23930
mp 2318 4789 4789
intro 23932
intro 23933
mp 2319 4789 23934
intro 23935
dne 23936
mp 2318 23931 23937
intro 23938
mp 2320 4789 4789
intro 23940
intro 23941
mp 2322 4789 23942
intro 23943
dne 23944
mp 2320 23939 23945
intro 23946
mp 2322 4789 21510
intro 23948
dne 23949
mp 319 23947 23950
intro 23951
mp 2323 23952 4789
mp 23277 4789 23953
intro 23954
gen 23955
mp 2325 4789 23956
intro 23957
dne 23958
mp 23251 4789 23959
intro 23960
gen 23961
mp 2328 4789 23962
intro 23963
dne 23964
intro 23965
gen 23966
gen 23967
gen 23968
mp 2363 23225 23969
intro 23970
= 51 312
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 311 23976
imp 23977 89
= 51 332
imp 23979 89
all 23980
imp 23981 89
imp 23982 89
imp 330 23983
imp 23984 89
s 10001
+ 23986 1
= 23987 345
imp 23988 89
all 23989
imp 23990 89
+ 350 10001
= 51 23992
imp 23993 89
all 23994
imp 23995 89
imp 23996 89
imp 23991 23997
imp 23998 89
imp 23985 23999
imp 714 24000
all 24001
all 24002
imp 23978 89
imp 24003 24004
imp 24005 89
imp 24006 89
imp 23978 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
spec 2296 51 4789
s 19453
= 307 24014
imp 24015 89
all 24016
imp 24017 89
* 1 24014
+ 24019 51
= 51 24020
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 24018 24025
imp 24026 89
* 183 51
s 24028
= 7 24029
imp 24030 89
all 24031
imp 24032 89
* 1 24029
+ 24034 5
= 51 24035
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
imp 24033 24040
imp 24041 89
s 9069
+ 24043 1
* 343 51
s 24045
= 24044 24046
imp 24047 89
all 24048
imp 24049 89
* 1 24046
+ 24051 9069
= 51 24052
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
imp 24050 24057
imp 24058 89
imp 24042 24059
imp 714 24060
all 24061
all 24062
imp 24027 89
imp 24063 24064
imp 24065 89
imp 24066 89
imp 24027 24067
imp 24068 89
spec 24010 51 4789
= 5727 24014
spec 24016 0 4789
= 1 24014
= 24014 1
= 24014 208
refl 24014
law 24076
subst 24075 19453 51 19454 24077
subst 24074 306 6212 6229 24078
subst 24073 24014 6212 24079 24077
subst 6211 6212 24014 24080 6241
mp 24071 24072 24081
intro 24082
mp 24018 4789 24083
* 0 24014
+ 24085 51
= 51 24086
spec 24022 0 4789
= 1 24086
= 24086 1
= 24086 11856
= 24085 1
* 0 6212
spec 49 6212 4789
= 24085 48
refl 24085
law 24096
subst 24095 24014 6212 24079 24097
subst 24092 24093 0 24094 24098
refl 24086
law 24100
subst 24091 24085 0 24099 24101
subst 24090 19315 51 19316 24102
subst 24089 24086 51 24103 24101
mp 24087 24088 24104
intro 24105
mp 24024 24084 24106
intro 24107
mp 24027 4789 24108
= 184 17
imp 24110 89
all 24111
imp 24112 89
spec 196 5 4789
imp 112 11844
imp 19038 24115
spec 21315 0 21316
spec 24116 5 24117
mp 714 24118 4789
mp 11935 24119 11940
mp 24113 24114 24120
intro 24121
dne 24122
intro 24123
intro 24124
gen 24125
gen 24126
mp 24063 4789 24127
mp 24027 24128 24108
intro 24129
mp 24066 24109 24130
intro 24131
mp 24069 24070 24132
intro 24133
mp 24012 24013 24134
intro 24135
gen 24136
mp 2299 23971 24137
intro 24138
= 19062 17
imp 24140 89
all 24141
imp 24142 89
imp 24143 206
= 1286 442
imp 19092 1961
imp 24146 89
imp 24147 89
imp 24145 24148
imp 24149 89
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 24159 89
all 24160
imp 24161 89
imp 15172 24162
imp 24163 89
imp 24144 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
all 24169
imp 2267 24170
all 24171
imp 733 206
= 1286 0
imp 18861 1961
imp 24175 89
imp 24176 89
imp 24174 24177
imp 24178 89
imp 24179 89
all 24180
imp 24181 89
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 14051 24191
imp 24192 89
imp 24173 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
all 24198
ind 2267
spec 24196 0 4789
spec 18910 1 18911
mp 737 24202 14464
mp 18909 24201 24203
intro 24204
mp 24198 4789 24205
intro 24206
imp 737 1475
imp 18861 2106
imp 24209 89
imp 24210 89
imp 18888 24211
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
imp 3664 24225
imp 24226 89
imp 24208 24227
imp 24228 89
spec 24196 51 4789
spec 1556 0 4789
subst 24229 0 1 14391 24231
mp 24229 24230 24232
intro 24233
mp 24198 4789 24234
intro 24235
mp 207 24207 24236
intro 24237
dne 24238
gen 24239
mp 24199 24200 24240
spec 213 1 4789
mp 207 24242 4789
= 2199 127
imp 24244 89
all 24245
imp 24246 89
imp 24247 206
= 1997 524
imp 2233 2074
imp 24250 89
imp 24251 89
imp 24249 24252
imp 24253 89
imp 24254 89
all 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 15257 24266
imp 24267 89
imp 24248 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 21312 206
= 1286 523
imp 2022 1961
imp 24276 89
imp 24277 89
imp 24275 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
all 24290
imp 24291 89
imp 4525 24292
imp 24293 89
imp 24274 24294
imp 24295 89
imp 24296 89
all 24297
= 364 17
imp 24299 89
all 24300
imp 24301 89
imp 24302 206
= 1286 302
imp 1735 1961
imp 24305 89
imp 24306 89
imp 24304 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 89
all 24319
imp 24320 89
imp 15238 24321
imp 24322 89
imp 24303 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
spec 24328 1 4789
= 1870 142
imp 24330 89
all 24331
imp 24332 89
imp 24333 206
= 143 363
imp 24335 89
all 24336
imp 24337 89
= 1710 623
imp 1911 4257
imp 24340 89
imp 24341 89
imp 24339 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
all 24354
imp 24355 89
imp 24338 24356
imp 24357 89
imp 24334 24358
imp 24359 89
imp 24360 89
all 24361
imp 24362 89
= 364 271
imp 24364 89
all 24365
imp 24366 89
imp 24367 206
= 2138 302
imp 1735 2177
imp 24370 89
imp 24371 89
imp 24369 24372
imp 24373 89
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 24383 89
all 24384
imp 24385 89
imp 3914 24386
imp 24387 89
imp 24368 24388
imp 24389 89
imp 24390 89
all 24391
spec 21679 6 4789
+ 19998 1
= 24394 278
imp 24395 89
all 24396
imp 24397 89
imp 24398 206
= 297 442
imp 24400 89
all 24401
imp 24402 89
= 303 289
= 184 3125
imp 24405 89
all 24406
imp 24407 89
imp 24408 359
all 24409
all 24410
s 1405
* 24412 5
s 24413
= 364 24414
imp 24415 89
all 24416
imp 24417 89
* 1 24414
+ 24419 278
= 17 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24418 24425
imp 24426 89
imp 24427 89
imp 24411 24428
imp 24429 89
imp 24430 89
imp 319 24431
imp 24432 89
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
all 24437
imp 24438 89
imp 24439 8660
imp 24440 89
imp 24441 89
imp 24404 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
all 24454
imp 24455 89
imp 24403 24456
imp 24457 89
imp 24399 24458
imp 24459 89
imp 24460 89
all 24461
imp 24462 89
imp 24333 231
imp 1770 1918
imp 24465 89
imp 24466 89
imp 1911 24467
imp 24468 89
imp 24469 89
imp 24339 24470
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 24338 24484
imp 24485 89
imp 24464 24486
imp 24487 89
spec 24461 8 4789
= 24394 5
imp 24490 89
all 24491
imp 24492 89
= 18 0
imp 24493 24494
= 8 442
imp 24496 89
all 24497
imp 24498 89
= 613 289
* 59 12659
= 24501 17
imp 24502 89
imp 469 24503
imp 24504 89
imp 24505 89
imp 677 24506
imp 24507 89
imp 24508 89
imp 24439 24509
imp 24510 89
imp 24511 89
imp 24500 24512
imp 24513 89
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
all 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
all 24524
imp 24525 89
imp 24499 24526
imp 24527 89
imp 24495 24528
imp 24529 89
subst 4510 127 183 4789 8754
imp 4530 3691
imp 1770 19495
imp 24533 89
imp 24534 89
imp 4560 24535
imp 24536 89
imp 24537 89
imp 4536 24538
imp 24539 89
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 4535 24552
imp 24553 89
imp 24532 24554
imp 24555 89
= 4526 402
imp 24557 89
all 24558
imp 24559 89
imp 24560 206
= 1804 288
imp 4560 1847
imp 24563 89
imp 24564 89
imp 24562 24565
imp 24566 89
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
all 24577
imp 24578 89
imp 8653 24579
imp 24580 89
imp 24561 24581
imp 24582 89
= 24394 402
imp 24584 89
all 24585
imp 24586 89
imp 24587 14048
= 403 442
imp 24589 89
all 24590
imp 24591 89
= 1804 289
* 59 4172
= 24594 17
imp 24595 89
imp 469 24596
imp 24597 89
imp 24598 89
imp 1840 24599
imp 24600 89
imp 24601 89
imp 24439 24602
imp 24603 89
imp 24604 89
imp 24593 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
imp 24613 89
all 24614
imp 24615 89
imp 24616 89
all 24617
imp 24618 89
imp 24592 24619
imp 24620 89
imp 24588 24621
imp 24622 89
imp 24583 24623
imp 24556 24624
= 1348 363
imp 24626 89
all 24627
imp 24628 89
imp 24629 206
+ 623 127
= 24631 615
= 403 1886
imp 24633 89
all 24634
imp 24635 89
+ 1891 142
= 17 24637
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 24636 24642
imp 24643 89
imp 24644 89
imp 1883 24645
imp 24646 89
imp 24647 89
imp 319 24648
imp 24649 89
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
all 24654
imp 24655 89
imp 24656 1844
imp 24657 89
imp 24658 89
imp 1396 24659
imp 24660 89
imp 24661 89
imp 24632 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
imp 24673 89
all 24674
imp 24675 89
imp 12664 24676
imp 24677 89
imp 24630 24678
imp 24679 89
+ 4827 1
= 24681 363
imp 24682 89
all 24683
imp 24684 89
imp 24685 231
= 364 524
imp 24687 89
all 24688
imp 24689 89
= 24631 1743
= 184 366
imp 24692 89
all 24693
imp 24694 89
imp 24695 359
all 24696
all 24697
s 1369
* 24699 5
s 24700
= 364 24701
imp 24702 89
all 24703
imp 24704 89
* 1 24701
+ 24706 278
= 17 24707
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
imp 24705 24712
imp 24713 89
imp 24714 89
imp 24698 24715
imp 24716 89
imp 24717 89
imp 319 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
imp 24723 89
all 24724
imp 24725 89
imp 24656 1918
imp 24727 89
imp 24728 89
imp 24726 24729
imp 24730 89
imp 24731 89
imp 24691 24732
imp 24733 89
imp 24734 89
all 24735
imp 24736 89
imp 24737 89
all 24738
imp 24739 89
imp 24740 89
all 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24690 24746
imp 24747 89
imp 24686 24748
imp 24749 89
imp 24680 24750
imp 2538 24751
all 24752
= 3107 271
imp 24754 89
all 24755
imp 24756 89
imp 24757 206
= 2138 404
imp 3152 2177
imp 24760 89
imp 24761 89
imp 24759 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
all 24768
imp 24769 89
imp 24770 89
all 24771
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
imp 12137 24776
imp 24777 89
imp 24758 24778
imp 24779 89
+ 5568 1
= 24781 271
imp 24782 89
all 24783
imp 24784 89
imp 24785 231
= 2138 405
= 184 3267
imp 24788 89
all 24789
imp 24790 89
imp 24791 359
all 24792
all 24793
s 3125
* 24795 5
s 24796
= 364 24797
imp 24798 89
all 24799
imp 24800 89
* 1 24797
+ 24802 278
= 17 24803
imp 24804 89
all 24805
imp 24806 89
imp 24807 89
imp 24801 24808
imp 24809 89
imp 24810 89
imp 24794 24811
imp 24812 89
imp 24813 89
imp 319 24814
imp 24815 89
imp 24816 89
all 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 2236
imp 24823 89
imp 24824 89
imp 24787 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 24833 89
all 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 21256 24839
imp 24840 89
imp 24786 24841
imp 24842 89
imp 24780 24843
imp 19602 24844
all 24845
all 24846
spec 2262 142 4789
spec 24847 17 24848
spec 24753 5 24849
spec 24625 1 24850
mp 18717 24851 4789
mp 24390 24852 4789
subst 24530 183 127 24531 24853
mp 24488 24489 24854
intro 24855
mp 24463 4789 24856
intro 24857
gen 24858
mp 24392 24393 24859
intro 24860
dne 24861
mp 24363 4789 24862
intro 24863
gen 24864
mp 24298 24329 24865
intro 24866
dne 24867
mp 24273 4789 24868
intro 24869
gen 24870
mp 211 24243 24871
intro 24872
dne 24873
mp 24169 4789 24874
intro 24875
= 18916 5
imp 24877 89
all 24878
imp 24879 89
imp 24880 1475
= 8 183
imp 24882 89
all 24883
imp 24884 89
= 613 363
imp 18953 2106
imp 24887 89
imp 24888 89
imp 24886 24889
imp 24890 89
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
all 24901
imp 24902 89
imp 24885 24903
imp 24904 89
imp 24881 24905
imp 24906 89
spec 24167 51 4789
= 19062 5
imp 24909 89
all 24910
imp 24911 89
imp 24912 1475
= 8 271
imp 24914 89
all 24915
imp 24916 89
= 613 442
imp 19092 2106
imp 24919 89
imp 24920 89
imp 24918 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 24917 24935
imp 24936 89
imp 24913 24937
imp 24938 89
spec 1556 6 4789
subst 24939 0 1 14391 24940
mp 24907 24908 24941
intro 24942
mp 24169 4789 24943
intro 24944
mp 207 24876 24945
intro 24946
dne 24947
gen 24948
intro 24949
gen 24950
mp 24172 24241 24951
mp 2268 24139 24952
intro 24953
imp 1991 89
imp 21033 89
imp 15304 89
imp 15926 16089
imp 1106 24958
spec 225 17 4789
spec 24959 127 24960
imp 9587 89
= 8 278
imp 24963 89
all 24964
imp 24965 89
imp 24962 24966
spec 1560 127 4789
spec 24967 17 24968
mp 24955 24969 4789
mp 1996 24961 24970
subst 3692 17 127 4789 5038
mp 21033 4789 24972
intro 24973
mp 24957 24971 24974
imp 1874 24494
imp 1840 24506
imp 24977 89
imp 24978 89
imp 1911 24979
imp 24980 89
imp 24981 89
imp 1876 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
imp 1038 24996
imp 24997 89
imp 24976 24998
imp 24999 89
imp 1798 295
imp 1840 475
imp 25002 89
imp 25003 89
imp 1735 25004
imp 25005 89
imp 25006 89
imp 1805 25007
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
all 25016
imp 25017 89
imp 25018 89
all 25019
imp 25020 89
imp 1803 25021
imp 25022 89
imp 25001 25023
imp 25024 89
imp 1704 3691
imp 1735 24535
imp 25027 89
imp 25028 89
imp 1711 25029
imp 25030 89
imp 25031 89
all 25032
imp 25033 89
imp 25034 89
all 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
imp 25040 89
all 25041
imp 25042 89
imp 1709 25043
imp 25044 89
imp 25026 25045
imp 25046 89
+ 402 5
= 25048 278
= 4526 278
imp 25050 89
all 25051
imp 25052 89
imp 25053 3964
= 297 441
imp 25055 89
all 25056
imp 25057 89
= 303 288
imp 432 12676
imp 25060 89
imp 25061 89
imp 4560 25062
imp 25063 89
imp 25064 89
imp 25059 25065
imp 25066 89
imp 25067 89
all 25068
imp 25069 89
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
all 25077
imp 25078 89
imp 25058 25079
imp 25080 89
imp 25054 25081
imp 25082 89
= 4526 363
imp 25084 89
all 25085
imp 25086 89
imp 25087 206
= 24631 288
imp 4560 24659
imp 25090 89
imp 25091 89
imp 25089 25092
imp 25093 89
imp 25094 89
all 25095
imp 25096 89
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
all 25101
imp 25102 89
imp 25103 89
all 25104
imp 25105 89
imp 12039 25106
imp 25107 89
imp 25088 25108
imp 25109 89
= 24394 363
imp 25111 89
all 25112
imp 25113 89
imp 25114 17694
= 364 442
imp 25116 89
all 25117
imp 25118 89
= 24631 289
+ 523 142
* 59 25121
= 25122 17
imp 25123 89
imp 469 25124
imp 25125 89
imp 25126 89
imp 24656 25127
imp 25128 89
imp 25129 89
imp 24439 25130
imp 25131 89
imp 25132 89
imp 25120 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
imp 25144 89
all 25145
imp 25146 89
imp 25119 25147
imp 25148 89
imp 25115 25149
imp 25150 89
imp 25110 25151
imp 25083 25152
imp 25049 25153
+ 363 17
= 25155 441
imp 1352 295
imp 1396 3155
imp 25158 89
imp 25159 89
imp 1361 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
all 25172
imp 25173 89
imp 1359 25174
imp 25175 89
imp 25157 25176
imp 25177 89
= 1348 442
imp 25179 89
all 25180
imp 25181 89
imp 25182 206
+ 289 127
= 25184 615
= 403 24414
imp 25186 89
all 25187
imp 25188 89
+ 24419 142
= 17 25190
imp 25191 89
all 25192
imp 25193 89
imp 25194 89
imp 25189 25195
imp 25196 89
imp 25197 89
imp 24411 25198
imp 25199 89
imp 25200 89
imp 319 25201
imp 25202 89
imp 25203 89
all 25204
imp 25205 89
imp 25206 89
all 25207
imp 25208 89
imp 25209 1844
imp 25210 89
imp 25211 89
imp 1396 25212
imp 25213 89
imp 25214 89
imp 25185 25215
imp 25216 89
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
all 25224
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
imp 12081 25229
imp 25230 89
imp 25183 25231
imp 25232 89
= 24681 442
imp 25234 89
all 25235
imp 25236 89
imp 25237 231
= 4526 524
imp 25239 89
all 25240
imp 25241 89
= 25184 1743
imp 25209 1918
imp 25244 89
imp 25245 89
imp 24726 25246
imp 25247 89
imp 25248 89
imp 25243 25249
imp 25250 89
imp 25251 89
all 25252
imp 25253 89
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
all 25261
imp 25262 89
imp 25242 25263
imp 25264 89
imp 25238 25265
imp 25266 89
imp 25233 25267
imp 25178 25268
imp 25156 25269
all 25270
+ 442 17
= 25272 523
= 3107 523
imp 25274 89
all 25275
imp 25276 89
imp 25277 295
= 12086 302
imp 25279 89
all 25280
imp 25281 89
= 12146 404
imp 3152 19851
imp 25284 89
imp 25285 89
imp 25283 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 25282 25300
imp 25301 89
imp 25278 25302
imp 25303 89
= 3107 524
imp 25305 89
all 25306
imp 25307 89
imp 25308 206
+ 1743 127
= 25310 404
= 403 24701
imp 25312 89
all 25313
imp 25314 89
+ 24706 142
= 17 25316
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 25315 25321
imp 25322 89
imp 25323 89
imp 24698 25324
imp 25325 89
imp 25326 89
imp 319 25327
imp 25328 89
imp 25329 89
all 25330
imp 25331 89
imp 25332 89
all 25333
imp 25334 89
imp 25335 1844
imp 25336 89
imp 25337 89
imp 3152 25338
imp 25339 89
imp 25340 89
imp 25311 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
all 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
all 25353
imp 25354 89
imp 12133 25355
imp 25356 89
imp 25309 25357
imp 25358 89
= 24781 524
imp 25360 89
all 25361
imp 25362 89
imp 25363 231
= 1348 623
imp 25365 89
all 25366
imp 25367 89
= 25310 405
imp 25335 1918
imp 25370 89
imp 25371 89
imp 24822 25372
imp 25373 89
imp 25374 89
imp 25369 25375
imp 25376 89
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
all 25387
imp 25388 89
imp 25368 25389
imp 25390 89
imp 25364 25391
imp 25392 89
imp 25359 25393
imp 25304 25394
imp 25273 25395
all 25396
all 25397
= 1699 302
= 290 142
imp 25400 89
all 25401
imp 25402 89
imp 25403 295
= 143 288
imp 25405 89
all 25406
imp 25407 89
= 1710 304
imp 393 1773
imp 25410 89
imp 25411 89
imp 25409 25412
imp 25413 89
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
all 25424
imp 25425 89
imp 25408 25426
imp 25427 89
imp 25404 25428
imp 25429 89
= 290 402
imp 25431 89
all 25432
imp 25433 89
imp 25434 206
= 1804 304
imp 393 1847
imp 25437 89
imp 25438 89
imp 25436 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
imp 12207 25453
imp 25454 89
imp 25435 25455
imp 25456 89
+ 2147 1
= 25458 402
imp 25459 89
all 25460
imp 25461 89
imp 25462 231
= 403 289
imp 25464 89
all 25465
imp 25466 89
= 1804 1405
= 184 2645
imp 25469 89
all 25470
imp 25471 89
imp 25472 359
all 25473
all 25474
s 366
* 25476 5
s 25477
= 364 25478
imp 25479 89
all 25480
imp 25481 89
* 1 25478
+ 25483 278
= 17 25484
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
imp 25482 25489
imp 25490 89
imp 25491 89
imp 25475 25492
imp 25493 89
imp 25494 89
imp 319 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
imp 25503 1921
imp 25504 89
imp 25505 89
imp 25468 25506
imp 25507 89
imp 25508 89
all 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 25517 89
all 25518
imp 25519 89
imp 25467 25520
imp 25521 89
imp 25463 25522
imp 25523 89
imp 25457 25524
imp 25430 25525
imp 25399 25526
all 25527
all 25528
all 25529
spec 1949 142 4789
spec 25530 127 25531
spec 25398 1 25532
spec 25271 17 25533
spec 25154 5 25534
mp 2134 25535 4789
mp 25047 25536 4789
mp 25025 25537 4789
mp 25000 4789 25538
intro 25539
gen 25540
mp 2136 24975 25541
intro 25542
dne 25543
mp 2257 4789 25544
intro 25545
imp 1874 206
imp 1911 1847
imp 25548 89
imp 25549 89
imp 1876 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 1038 25564
imp 25565 89
imp 25547 25566
imp 25567 89
= 1 18
= 13 51
= 440 127
imp 25571 89
all 25572
imp 25573 89
imp 25574 1475
= 1997 441
imp 2046 1532
imp 25577 89
imp 25578 89
imp 1321 25579
imp 25580 89
imp 25581 89
imp 25576 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
all 25594
imp 25595 89
imp 15146 25596
imp 25597 89
imp 25575 25598
imp 25599 89
imp 25574 295
imp 1321 2049
imp 25602 89
imp 25603 89
imp 25576 25604
imp 25605 89
imp 25606 89
all 25607
imp 25608 89
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
imp 15146 25618
imp 25619 89
imp 25601 25620
imp 25621 89
= 403 142
imp 25623 89
all 25624
imp 25625 89
imp 25626 3691
= 143 142
imp 25628 89
all 25629
imp 25630 89
= 1710 523
imp 2022 24535
imp 25633 89
imp 25634 89
imp 25632 25635
imp 25636 89
imp 25637 89
all 25638
imp 25639 89
imp 25640 89
all 25641
imp 25642 89
imp 25643 89
all 25644
imp 25645 89
imp 25646 89
all 25647
imp 25648 89
imp 25631 25649
imp 25650 89
imp 25627 25651
imp 25652 89
imp 25626 206
imp 2022 4257
imp 25655 89
imp 25656 89
imp 25632 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
all 25669
imp 25670 89
imp 25631 25671
imp 25672 89
imp 25654 25673
imp 25674 89
imp 25675 3927
imp 25653 25676
= 364 278
imp 25678 89
all 25679
imp 25680 89
imp 25681 295
= 303 302
imp 1735 478
imp 25684 89
imp 25685 89
imp 25683 25686
imp 25687 89
imp 25688 89
all 25689
imp 25690 89
imp 25691 89
all 25692
imp 25693 89
imp 25694 89
all 25695
imp 25696 89
imp 25697 89
all 25698
imp 25699 89
imp 17888 25700
imp 25701 89
imp 25682 25702
imp 25703 89
imp 25681 206
imp 1735 8660
imp 25706 89
imp 25707 89
imp 25683 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 25713 89
all 25714
imp 25715 89
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
all 25720
imp 25721 89
imp 17888 25722
imp 25723 89
imp 25705 25724
imp 25725 89
imp 25726 119
imp 25704 25727
all 25728
= 4526 127
imp 25730 89
all 25731
imp 25732 89
imp 25733 295
= 128 441
imp 25735 89
all 25736
imp 25737 89
= 1997 288
imp 4560 2049
imp 25740 89
imp 25741 89
imp 25739 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 25750 89
all 25751
imp 25752 89
imp 25753 89
all 25754
imp 25755 89
imp 25738 25756
imp 25757 89
imp 25734 25758
imp 25759 89
imp 25733 206
imp 4560 2074
imp 25762 89
imp 25763 89
imp 25739 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
all 25770
imp 25771 89
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
all 25776
imp 25777 89
imp 25738 25778
imp 25779 89
imp 25761 25780
imp 25781 89
imp 25782 119
imp 25760 25783
all 25784
all 25785
spec 2100 17 4789
spec 25786 17 25787
spec 25729 5 25788
spec 25677 51 25789
imp 3883 3691
= 1710 142
imp 1502 24535
imp 25793 89
imp 25794 89
imp 25792 25795
imp 25796 89
imp 25797 89
all 25798
imp 25799 89
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25806 89
all 25807
imp 25808 89
imp 1106 25809
imp 25810 89
imp 25791 25811
imp 25812 89
subst 25813 127 17 4789 4789
mp 25622 25790 25814
spec 2127 17 4789
mp 25600 25815 25816
subst 3711 5 51 25817 11430
imp 1868 206
imp 1798 25819
imp 21676 206
imp 12280 25821
all 25822
spec 1986 127 4789
spec 25823 183 25824
spec 25820 1 25825
subst 4510 127 17 4789 8754
spec 107 183 4789
subst 15251 17 127 25827 25828
mp 2132 25826 25829
mp 2198 25830 4789
subst 3568 1 0 25831 11205
subst 18828 0 1 25832 6220
subst 25570 51 5 25818 25833
subst 25569 8 51 25834 6454
imp 15251 1475
= 1804 142
imp 1840 1532
imp 25838 89
imp 25839 89
imp 1502 25840
imp 25841 89
imp 25842 89
imp 25837 25843
imp 25844 89
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
all 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
all 25855
imp 25856 89
imp 16089 25857
imp 25858 89
imp 25836 25859
imp 25860 89
= 271 208
refl 183
law 25863
subst 25862 17 127 25827 25864
spec 2127 183 4789
subst 25861 183 271 25865 25866
subst 25568 51 8 25835 25867
mp 2257 4789 25868
intro 25869
mp 24956 25546 25870
intro 25871
dne 25872
mp 2257 4789 25873
intro 25874
= 13 0
imp 1704 206
imp 1735 4257
imp 25878 89
imp 25879 89
imp 1711 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
all 25892
imp 25893 89
imp 1709 25894
imp 25895 89
imp 25877 25896
imp 25897 89
imp 25898 206
imp 1704 25899
spec 25823 17 25824
spec 25900 5 25901
mp 1991 25902 4789
mp 2070 25903 4789
subst 3711 5 0 25904 11430
= 2 0
imp 1106 9587
imp 1704 25907
spec 12287 17 12288
spec 25908 183 25909
mp 1991 25910 4789
mp 4805 25911 4821
mp 2132 25826 25912
mp 2198 25913 4789
subst 3568 1 0 25914 11205
add0 0
law 25916
subst 25906 0 1 25915 25917
subst 25876 0 5 25905 25918
subst 25569 8 0 25919 6454
= 1870 5
imp 25921 89
all 25922
imp 25923 89
imp 25924 611
= 8 363
imp 25926 89
all 25927
imp 25928 89
= 613 623
imp 1911 686
imp 25931 89
imp 25932 89
imp 25930 25933
imp 25934 89
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
all 25945
imp 25946 89
imp 25929 25947
imp 25948 89
imp 25925 25949
imp 25950 89
imp 25924 25951
spec 709 271 4789
spec 25952 183 25953
= 1870 6
imp 25955 89
all 25956
imp 25957 89
imp 9587 25958
spec 190 271 4789
spec 25959 17 25960
mp 1991 25961 4789
mp 2203 25954 25962
subst 25568 0 8 25920 25963
mp 2257 4789 25964
intro 25965
mp 24955 25875 25966
intro 25967
dne 25968
intro 25969
intro 25970
gen 25971
gen 25972
gen 25973
gen 25974
mp 2263 24954 25975
intro 25976
spec 1284 1 4789
imp 24113 1475
= 1286 278
imp 1345 1532
imp 25981 89
imp 25982 89
imp 650 25983
imp 25984 89
imp 25985 89
imp 25980 25986
imp 25987 89
imp 25988 89
all 25989
imp 25990 89
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
all 25998
imp 25999 89
imp 11806 26000
imp 26001 89
imp 25979 26002
imp 26003 89
* 52 51
= 26005 1
= 7307 5
= 7309 17
= 1527 5
imp 26009 25600
imp 1585 26010
imp 1681 26011
imp 1681 26012
imp 26008 26013
= 7514 127
imp 25626 1475
imp 1770 1532
imp 26017 89
imp 26018 89
imp 2022 26019
imp 26020 89
imp 26021 89
imp 25632 26022
imp 26023 89
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
all 26034
imp 26035 89
imp 25631 26036
imp 26037 89
imp 26016 26038
imp 26039 89
imp 1528 26040
imp 1585 26041
imp 4218 26042
imp 13535 26043
imp 26015 26044
all 26045
= 7516 142
imp 25681 1475
imp 432 1532
imp 26049 89
imp 26050 89
imp 1735 26051
imp 26052 89
imp 26053 89
imp 25683 26054
imp 26055 89
imp 26056 89
all 26057
imp 26058 89
imp 26059 89
all 26060
imp 26061 89
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
imp 17888 26068
imp 26069 89
imp 26048 26070
imp 26071 89
imp 1528 26072
imp 1585 26073
imp 677 26074
imp 1502 26075
imp 26047 26076
all 26077
all 26078
= 4526 441
imp 26080 89
all 26081
imp 26082 89
imp 26083 1475
= 1360 288
imp 1432 1532
imp 26086 89
imp 26087 89
imp 4560 26088
imp 26089 89
imp 26090 89
imp 26085 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
imp 17892 26105
imp 26106 89
imp 26084 26107
imp 26108 89
imp 1528 26109
imp 469 26110
imp 1345 26111
imp 650 26112
imp 25980 26113
all 26114
all 26115
all 26116
imp 12382 1353
= 12146 615
imp 12171 1438
imp 26120 89
imp 26121 89
imp 1396 26122
imp 26123 89
imp 26124 89
imp 26119 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
all 26134
imp 26135 89
imp 26136 89
all 26137
imp 26138 89
imp 17902 26139
imp 26140 89
imp 26118 26141
imp 26142 89
imp 1347 26143
imp 469 26144
imp 2046 26145
imp 1321 26146
imp 25576 26147
all 26148
all 26149
all 26150
all 26151
imp 3111 1353
imp 3152 1441
imp 26154 89
imp 26155 89
imp 3117 26156
imp 26157 89
imp 26158 89
all 26159
imp 26160 89
imp 26161 89
all 26162
imp 26163 89
imp 26164 89
all 26165
imp 26166 89
imp 26167 89
all 26168
imp 26169 89
imp 3116 26170
imp 26171 89
imp 26153 26172
imp 26173 89
imp 1347 26174
imp 469 26175
imp 1345 26176
imp 2022 26177
imp 24275 26178
all 26179
all 26180
all 26181
all 26182
all 26183
spec 1473 5 4789
spec 26184 5 26185
spec 26152 51 26186
spec 26117 0 26187
spec 26079 1 26188
spec 26046 1 26189
spec 26014 51 26190
mp 26007 26191 7313
mp 1240 26192 4789
mp 1240 26193 4789
mp 729 26194 4789
* 13858 51
= 26196 1
= 26196 52
refl 26005
law 26199
subst 26198 52 1 13876 26200
subst 26197 52 1 13876 26201
mp 26006 26195 26202
mp 26004 4789 26203
intro 26204
gen 26205
mp 1283 25978 26206
intro 26207
dne 26208
gen 26209
mp 2128 25977 26210
intro 26211
= 142 127
= 278 142
= 69 208
imp 26215 89
all 26216
spec 213 59 4789
= 0 59
spec 8734 59 8735
= 246 163
imp 26221 89
all 26222
imp 26223 89
imp 737 26224
imp 969 26225
spec 744 5 4789
spec 26226 1 26227
imp 12445 737
spec 1952 441 4789
spec 26229 5 26230
mp 2046 26231 4789
mp 733 26228 26232
imp 13226 737
spec 1952 127 4789
spec 26234 1 26235
mp 469 26236 4789
mp 737 26233 26237
mp 741 26220 26238
subst 3647 59 0 4789 11210
mp 26219 26239 26240
intro 26241
mp 100 26218 26242
= 441 278
* 441 208
* 278 208
= 26245 26246
* 523 208
= 26248 26245
= 523 441
imp 26249 26250
* 302 208
= 26252 236
= 302 5
imp 26253 26254
all 26255
spec 244 441 4789
spec 26256 278 26257
spec 26251 1 26258
= 7574 5207
= 17011 1
* 69 278
* 840 441
= 26263 1
* 5 4047
* 441 840
= 1 26266
= 26266 1
* 278 9035
* 441 4057
= 26270 1
* 5 4773
* 17 10187
= 26273 70
= 5207 8297
spec 66 278 4789
spec 26275 17 26276
refl 26272
law 26278
subst 26274 4773 4047 26277 26279
* 2269 17
= 16936 16955
spec 8189 278 8190
spec 26282 17 26283
* 3786 17
* 12360 127
= 26286 2913
spec 26275 5 26276
refl 26285
law 26289
subst 26287 3786 2269 26288 26290
= 1 26286
= 14799 16875
all 8315
spec 86 278 4789
spec 26294 5 26295
spec 26293 17 26296
subst 26292 26285 26269 26297 26290
subst 26271 26285 26281 26291 26298
subst 26271 26281 26272 26284 26299
subst 26271 26272 26265 26280 26300
= 26266 5207
refl 15106
law 26303
subst 26302 69 9035 9048 26304
subst 26268 26269 26265 26301 26305
subst 26267 15106 26265 26306 26304
* 9035 278
spec 9039 278 9040
= 26263 8297
refl 26262
law 26311
subst 26310 69 9035 9048 26312
subst 26264 26308 26265 26309 26313
subst 26264 26265 15106 26307 26314
= 1 26263
= 4526 407
imp 26317 89
all 26318
imp 26319 89
+ 412 441
= 17 26321
imp 26322 89
all 26323
imp 26324 89
imp 26325 89
imp 26320 26326
imp 26327 89
imp 26328 89
imp 401 26329
imp 26330 89
imp 26331 89
imp 319 26332
imp 26333 89
imp 26334 89
all 26335
imp 26336 89
imp 26337 89
all 26338
imp 26339 89
= 25121 302
= 290 302
imp 26342 89
all 26343
imp 26344 89
imp 26345 12791
= 12138 288
imp 26347 89
all 26348
imp 26349 89
= 12710 304
imp 12735 12824
imp 26352 89
imp 26353 89
imp 393 26354
imp 26355 89
imp 26356 89
imp 26351 26357
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
all 26363
imp 26364 89
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
all 26369
imp 26370 89
imp 26350 26371
imp 26372 89
imp 26346 26373
imp 26374 89
= 3249 288
imp 26376 89
all 26377
imp 26378 89
imp 26379 12882
= 12212 615
imp 26381 89
all 26382
imp 26383 89
= 12793 394
imp 12818 12915
imp 26386 89
imp 26387 89
imp 3294 26388
imp 26389 89
imp 26390 89
imp 26385 26391
imp 26392 89
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
all 26403
imp 26404 89
imp 26384 26405
imp 26406 89
imp 26380 26407
imp 26408 89
+ 302 278
= 26410 288
= 1348 1407
imp 26412 89
all 26413
imp 26414 89
+ 1412 523
= 17 26416
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
imp 26415 26421
imp 26422 89
imp 26423 89
imp 1404 26424
imp 26425 89
imp 26426 89
imp 319 26427
imp 26428 89
imp 26429 89
all 26430
imp 26431 89
imp 26432 89
all 26433
imp 26434 89
* 746 441
= 26436 142
imp 12328 26437
imp 26340 26438
imp 26435 26439
imp 26411 26440
imp 26409 26441
= 2626 615
imp 26443 89
all 26444
imp 26445 89
imp 26446 12955
= 12396 404
imp 26448 89
all 26449
imp 26450 89
= 12884 1397
imp 12909 12992
imp 26453 89
imp 26454 89
imp 2672 26455
imp 26456 89
imp 26457 89
imp 26452 26458
imp 26459 89
imp 26460 89
all 26461
imp 26462 89
imp 26463 89
all 26464
imp 26465 89
imp 26466 89
all 26467
imp 26468 89
imp 26469 89
all 26470
imp 26471 89
imp 26451 26472
imp 26473 89
imp 26447 26474
imp 26475 89
+ 288 441
= 26477 615
= 3107 1371
imp 26479 89
all 26480
imp 26481 89
+ 1376 302
= 17 26483
imp 26484 89
all 26485
imp 26486 89
imp 26487 89
imp 26482 26488
imp 26489 89
imp 26490 89
imp 1368 26491
imp 26492 89
imp 26493 89
imp 319 26494
imp 26495 89
imp 26496 89
all 26497
imp 26498 89
imp 26499 89
all 26500
imp 26501 89
= 12671 278
imp 12783 26503
imp 1432 26504
imp 26502 26505
imp 26478 26506
imp 26476 26507
all 26508
= 2373 404
imp 26510 89
all 26511
imp 26512 89
= 302 0
imp 26513 26514
= 12461 304
imp 26516 89
all 26517
imp 26518 89
= 12961 365
* 59 304
= 26521 17
imp 26522 89
imp 469 26523
imp 26524 89
imp 26525 89
imp 12986 26526
imp 26527 89
imp 26528 89
imp 2420 26529
imp 26530 89
imp 26531 89
imp 26520 26532
imp 26533 89
imp 26534 89
all 26535
imp 26536 89
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
all 26544
imp 26545 89
imp 26519 26546
imp 26547 89
imp 26515 26548
imp 26549 89
+ 615 523
= 26551 404
imp 12445 1434
imp 12171 26553
imp 3152 26554
imp 26552 26555
imp 26550 26556
all 26557
all 26558
= 2972 304
imp 26560 89
all 26561
imp 26562 89
= 288 0
imp 26563 26564
= 13030 394
imp 26566 89
all 26567
imp 26568 89
= 13035 2982
* 59 394
= 26571 17
imp 26572 89
imp 469 26573
imp 26574 89
imp 26575 89
imp 13060 26576
imp 26577 89
imp 26578 89
imp 3019 26579
imp 26580 89
imp 26581 89
imp 26570 26582
imp 26583 89
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
all 26594
imp 26595 89
imp 26569 26596
imp 26597 89
imp 26565 26598
imp 26599 89
imp 469 12820
imp 12735 26601
imp 393 26602
imp 26351 26603
imp 26600 26604
all 26605
all 26606
all 26607
= 4880 394
imp 26609 89
all 26610
imp 26611 89
imp 26612 1353
+ 394 1
= 26614 1397
imp 26615 89
all 26616
imp 26617 89
+ 2982 127
= 26619 320
= 403 2994
imp 26621 89
all 26622
imp 26623 89
+ 2999 142
= 17 26625
imp 26626 89
all 26627
imp 26628 89
imp 26629 89
imp 26624 26630
imp 26631 89
imp 26632 89
imp 2991 26633
imp 26634 89
imp 26635 89
imp 319 26636
imp 26637 89
imp 26638 89
all 26639
imp 26640 89
imp 26641 89
all 26642
imp 26643 89
imp 26644 1438
imp 26645 89
imp 26646 89
imp 4926 26647
imp 26648 89
imp 26649 89
imp 26620 26650
imp 26651 89
imp 26652 89
all 26653
imp 26654 89
imp 26655 89
all 26656
imp 26657 89
imp 26658 89
all 26659
imp 26660 89
imp 26661 89
all 26662
imp 26663 89
imp 26618 26664
imp 26665 89
imp 26613 26666
imp 26667 89
imp 12818 1687
imp 3294 26669
imp 26385 26670
imp 26668 26671
all 26672
all 26673
all 26674
all 26675
imp 22288 1353
imp 5262 1441
imp 26678 89
imp 26679 89
imp 22294 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
imp 26685 89
all 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 22293 26694
imp 26695 89
imp 26677 26696
imp 26697 89
= 1286 1397
imp 2672 1688
imp 26699 26700
imp 26698 26701
all 26702
all 26703
all 26704
all 26705
all 26706
spec 1697 302 4789
spec 26707 523 26708
spec 26676 278 26709
spec 26608 142 26710
spec 26559 127 26711
spec 26509 17 26712
spec 26442 5 26713
mp 26375 26714 4789
mp 26341 26715 4789
mp 26340 26716 4789
mp 2022 26717 4789
mp 677 26718 4789
subst 26316 26262 127 26719 26312
subst 9582 26262 15106 26315 26720
imp 26345 12882
imp 12735 12915
imp 26723 89
imp 26724 89
imp 393 26725
imp 26726 89
imp 26727 89
imp 26351 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 26739 89
all 26740
imp 26741 89
imp 26350 26742
imp 26743 89
imp 26722 26744
imp 26745 89
imp 26379 12955
imp 12818 12992
imp 26748 89
imp 26749 89
imp 3294 26750
imp 26751 89
imp 26752 89
imp 26385 26753
imp 26754 89
imp 26755 89
all 26756
imp 26757 89
imp 26758 89
all 26759
imp 26760 89
imp 26761 89
all 26762
imp 26763 89
imp 26764 89
all 26765
imp 26766 89
imp 26384 26767
imp 26768 89
imp 26747 26769
imp 26770 89
* 746 523
= 26772 142
imp 12328 26773
imp 26340 26774
imp 26435 26775
imp 26411 26776
imp 26771 26777
imp 26446 26514
imp 12909 26526
imp 26780 89
imp 26781 89
imp 2672 26782
imp 26783 89
imp 26784 89
imp 26452 26785
imp 26786 89
imp 26787 89
all 26788
imp 26789 89
imp 26790 89
all 26791
imp 26792 89
imp 26793 89
all 26794
imp 26795 89
imp 26796 89
all 26797
imp 26798 89
imp 26451 26799
imp 26800 89
imp 26779 26801
imp 26802 89
= 1433 278
imp 12783 26804
imp 1432 26805
imp 26502 26806
imp 26478 26807
imp 26803 26808
all 26809
imp 26513 26564
imp 12986 26576
imp 26812 89
imp 26813 89
imp 2420 26814
imp 26815 89
imp 26816 89
imp 26520 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
all 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
imp 26828 89
all 26829
imp 26830 89
imp 26519 26831
imp 26832 89
imp 26811 26833
imp 26834 89
imp 12445 12820
imp 12171 26836
imp 3152 26837
imp 26552 26838
imp 26835 26839
all 26840
all 26841
= 615 0
imp 26563 26843
* 59 1397
= 26845 17
imp 26846 89
imp 469 26847
imp 26848 89
imp 26849 89
imp 13060 26850
imp 26851 89
imp 26852 89
imp 3019 26853
imp 26854 89
imp 26855 89
imp 26570 26856
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
imp 26569 26870
imp 26871 89
imp 26844 26872
imp 26873 89
imp 469 12911
imp 12735 26875
imp 393 26876
imp 26351 26877
imp 26874 26878
all 26879
all 26880
all 26881
spec 26676 441 26709
spec 26882 142 26883
spec 26842 127 26884
spec 26810 17 26885
spec 26778 5 26886
mp 26746 26887 4789
mp 26341 26888 4789
mp 26340 26889 4789
mp 2022 26890 4789
mp 677 26891 4789
subst 26261 127 15106 26721 26892
subst 26261 17008 16995 17009 17015
subst 17016 17010 16995 26894 17014
subst 17039 16995 17010 26895 17067
subst 17039 17010 15106 26893 26896
subst 26260 69 208 4789 26897
mp 26247 26259 26898
mp 26244 4789 26899
intro 26900
gen 26901
mp 26217 26243 26902
intro 26903
dne 26904
mp 26214 4789 26905
intro 26906
gen 26907
mp 13202 13203 26908
intro 26909
dne 26910
mp 26213 4789 26911
intro 26912
gen 26913
mp 12330 12331 26914
intro 26915
dne 26916
mp 21033 4789 26917
intro 26918
gen 26919
mp 12330 12331 26920
intro 26921
dne 26922
mp 37 4789 26923
intro 26924
gen 26925
mp 1995 24970 26926
intro 26927
dne 26928
mp 119 4789 26929
intro 26930
spec 25900 1 25901
mp 1991 26932 4789
mp 2095 26933 4789
subst 3568 1 0 26934 11205
subst 3927 0 1 26935 25904
mp 119 4789 26936
intro 26937
mp 24955 26931 26938
intro 26939
dne 26940
intro 26941
intro 26942
gen 26943
gen 26944
gen 26945
gen 26946
mp 2101 26212 26947
intro 26948
mp 1958 4789 4789
intro 26950
intro 26951
mp 1981 4789 26952
intro 26953
dne 26954
mp 1957 26955 4789
intro 26956
intro 26957
gen 26958
gen 26959
gen 26960
mp 1987 26949 26961
intro 26962
imp 1612 737
all 26964
imp 1952 26965
all 26966
imp 1585 737
all 26968
ind 1952
subst 3568 1 51 14063 11205
spec 250 0 4789
subst 737 51 1 26971 26972
intro 26973
gen 26974
mp 26969 26970 26975
subst 3711 5 1647 4789 11430
= 246 1039
imp 26978 89
all 26979
imp 26980 89
imp 737 26981
imp 16085 26982
spec 744 183 4789
spec 26983 1 26984
spec 250 17 4789
mp 16081 26985 26986
imp 469 737
spec 26988 1 4789
mp 1646 26989 4789
mp 737 26987 26990
subst 737 1647 5 26977 26991
intro 26992
mp 1648 26993 14224
intro 26994
mp 1646 26995 14232
intro 26996
mp 1651 26997 4789
mp 733 4789 26998
intro 26999
gen 27000
mp 1653 14096 27001
intro 27002
dne 27003
intro 27004
gen 27005
intro 27006
gen 27007
mp 26967 26976 27008
mp 1953 26963 27009
intro 27010
imp 25114 24494
imp 24656 24506
imp 27013 89
imp 27014 89
imp 24439 27015
imp 27016 89
imp 27017 89
imp 25120 27018
imp 27019 89
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
imp 25119 27032
imp 27033 89
imp 27012 27034
imp 27035 89
= 4247 0
imp 25237 27037
* 59 12760
= 27039 17
imp 27040 89
imp 469 27041
imp 27042 89
imp 27043 89
imp 25209 27044
imp 27045 89
imp 27046 89
imp 24726 27047
imp 27048 89
imp 27049 89
imp 25243 27050
imp 27051 89
imp 27052 89
all 27053
imp 27054 89
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
all 27062
imp 27063 89
imp 25242 27064
imp 27065 89
imp 27038 27066
imp 27067 89
imp 25363 18888
* 59 12849
= 27070 17
imp 27071 89
imp 469 27072
imp 27073 89
imp 27074 89
imp 25335 27075
imp 27076 89
imp 27077 89
imp 24822 27078
imp 27079 89
imp 27080 89
imp 25369 27081
imp 27082 89
imp 27083 89
all 27084
imp 27085 89
imp 27086 89
all 27087
imp 27088 89
imp 27089 89
all 27090
imp 27091 89
imp 27092 89
all 27093
imp 27094 89
imp 25368 27095
imp 27096 89
imp 27069 27097
imp 27098 89
* 363 1
* 443 27100
* 27101 613
* 524 17
= 27102 27103
+ 23733 1
= 27105 5570
imp 27106 89
all 27107
imp 27108 89
+ 5575 23732
= 17 27110
imp 27111 89
all 27112
imp 27113 89
imp 27114 89
imp 27109 27115
imp 27116 89
imp 27117 89
imp 18929 27118
imp 27119 89
imp 27120 89
imp 319 27121
imp 27122 89
imp 27123 89
all 27124
imp 27125 89
imp 27126 89
all 27127
imp 27128 89
+ 23760 1
= 27130 2149
imp 27131 89
all 27132
imp 27133 89
+ 2154 23759
= 17 27135
imp 27136 89
all 27137
imp 27138 89
imp 27139 89
imp 27134 27140
imp 27141 89
imp 27142 89
imp 2146 27143
imp 27144 89
imp 27145 89
imp 319 27146
imp 27147 89
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
+ 23789 1
= 27155 1815
imp 27156 89
all 27157
imp 27158 89
+ 1820 23788
= 17 27160
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
imp 27159 27165
imp 27166 89
imp 27167 89
imp 1812 27168
imp 27169 89
imp 27170 89
imp 319 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
imp 27176 89
all 27177
imp 27178 89
+ 442 363
= 27180 524
+ 524 442
= 27182 623
* 405 441
s 27184
+ 27185 1
= 27186 1886
imp 27187 89
all 27188
imp 27189 89
+ 1891 27184
= 17 27191
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
imp 27190 27196
imp 27197 89
imp 27198 89
imp 1883 27199
imp 27200 89
imp 27201 89
imp 319 27202
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
imp 27207 89
all 27208
imp 27209 89
= 440 2149
imp 27211 89
all 27212
imp 27213 89
+ 2154 127
= 17 27215
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
imp 27214 27220
imp 27221 89
imp 27222 89
imp 2146 27223
imp 27224 89
imp 27225 89
imp 319 27226
imp 27227 89
imp 27228 89
all 27229
imp 27230 89
imp 27231 89
all 27232
imp 27233 89
* 27103 1
* 27235 1912
= 27236 23732
= 25458 623
imp 27238 89
all 27239
imp 27240 89
= 1912 0
imp 27241 27242
= 3107 289
imp 27244 89
all 27245
imp 27246 89
+ 405 127
= 27248 1405
= 403 24797
imp 27250 89
all 27251
imp 27252 89
+ 24802 142
= 17 27254
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 27253 27259
imp 27260 89
imp 27261 89
imp 24794 27262
imp 27263 89
imp 27264 89
imp 319 27265
imp 27266 89
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
all 27271
imp 27272 89
* 59 12940
= 27274 17
imp 27275 89
imp 469 27276
imp 27277 89
imp 27278 89
imp 27273 27279
imp 27280 89
imp 27281 89
imp 25503 27282
imp 27283 89
imp 27284 89
imp 27249 27285
imp 27286 89
imp 27287 89
all 27288
imp 27289 89
imp 27290 89
all 27291
imp 27292 89
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
all 27297
imp 27298 89
imp 27247 27299
imp 27300 89
imp 27243 27301
imp 27302 89
imp 27237 27303
imp 27234 27304
imp 27179 27305
imp 27210 27306
imp 27183 27307
+ 623 524
= 27309 289
* 1405 523
s 27311
+ 27312 1
= 27313 24414
imp 27314 89
all 27315
imp 27316 89
+ 24419 27311
= 17 27318
imp 27319 89
all 27320
imp 27321 89
imp 27322 89
imp 27317 27323
imp 27324 89
imp 27325 89
imp 24411 27326
imp 27327 89
imp 27328 89
imp 319 27329
imp 27330 89
imp 27331 89
all 27332
imp 27333 89
imp 27334 89
all 27335
imp 27336 89
= 440 1815
imp 27338 89
all 27339
imp 27340 89
+ 1820 127
= 17 27342
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 27341 27347
imp 27348 89
imp 27349 89
imp 1812 27350
imp 27351 89
imp 27352 89
imp 319 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
imp 27358 89
all 27359
imp 27360 89
= 24501 23759
+ 1813 1
= 27363 289
imp 27364 89
all 27365
imp 27366 89
= 12659 0
imp 27367 27368
= 290 1743
imp 27370 89
all 27371
imp 27372 89
+ 1405 127
= 27374 1369
= 184 2393
imp 27376 89
all 27377
imp 27378 89
imp 27379 359
all 27380
all 27381
s 3267
* 27383 5
s 27384
= 364 27385
imp 27386 89
all 27387
imp 27388 89
* 1 27385
+ 27390 278
= 17 27391
imp 27392 89
all 27393
imp 27394 89
imp 27395 89
imp 27389 27396
imp 27397 89
imp 27398 89
imp 27382 27399
imp 27400 89
imp 27401 89
imp 319 27402
imp 27403 89
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
all 27408
imp 27409 89
= 403 25478
imp 27411 89
all 27412
imp 27413 89
+ 25483 142
= 17 27415
imp 27416 89
all 27417
imp 27418 89
imp 27419 89
imp 27414 27420
imp 27421 89
imp 27422 89
imp 25475 27423
imp 27424 89
imp 27425 89
imp 319 27426
imp 27427 89
imp 27428 89
all 27429
imp 27430 89
imp 27431 89
all 27432
imp 27433 89
+ 615 288
* 59 27435
= 27436 17
imp 27437 89
imp 469 27438
imp 27439 89
imp 27440 89
imp 27434 27441
imp 27442 89
imp 27443 89
imp 27410 27444
imp 27445 89
imp 27446 89
imp 27375 27447
imp 27448 89
imp 27449 89
all 27450
imp 27451 89
imp 27452 89
all 27453
imp 27454 89
imp 27455 89
all 27456
imp 27457 89
imp 27458 89
all 27459
imp 27460 89
imp 27373 27461
imp 27462 89
imp 27369 27463
imp 27464 89
imp 27362 27465
imp 27361 27466
imp 24656 27467
imp 27337 27468
imp 27310 27469
all 27470
+ 289 623
= 27472 1743
= 440 1886
imp 27474 89
all 27475
imp 27476 89
+ 1891 127
= 17 27478
imp 27479 89
all 27480
imp 27481 89
imp 27482 89
imp 27477 27483
imp 27484 89
imp 27485 89
imp 1883 27486
imp 27487 89
imp 27488 89
imp 319 27489
imp 27490 89
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
all 27495
imp 27496 89
+ 1884 1
= 27498 1743
imp 27499 89
all 27500
imp 27501 89
= 12760 0
imp 27502 27503
= 3249 405
imp 27505 89
all 27506
imp 27507 89
+ 1369 127
= 27509 3125
= 184 2992
imp 27511 89
all 27512
imp 27513 89
imp 27514 359
all 27515
all 27516
s 2645
* 27518 5
s 27519
= 364 27520
imp 27521 89
all 27522
imp 27523 89
* 1 27520
+ 27525 278
= 17 27526
imp 27527 89
all 27528
imp 27529 89
imp 27530 89
imp 27524 27531
imp 27532 89
imp 27533 89
imp 27517 27534
imp 27535 89
imp 27536 89
imp 319 27537
imp 27538 89
imp 27539 89
all 27540
imp 27541 89
imp 27542 89
all 27543
imp 27544 89
= 403 27385
imp 27546 89
all 27547
imp 27548 89
+ 27390 142
= 17 27550
imp 27551 89
all 27552
imp 27553 89
imp 27554 89
imp 27549 27555
imp 27556 89
imp 27557 89
imp 27382 27558
imp 27559 89
imp 27560 89
imp 319 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
imp 27566 89
all 27567
imp 27568 89
+ 404 615
* 59 27570
= 27571 17
imp 27572 89
imp 469 27573
imp 27574 89
imp 27575 89
imp 27569 27576
imp 27577 89
imp 27578 89
imp 27545 27579
imp 27580 89
imp 27581 89
imp 27510 27582
imp 27583 89
imp 27584 89
all 27585
imp 27586 89
imp 27587 89
all 27588
imp 27589 89
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
all 27594
imp 27595 89
imp 27508 27596
imp 27597 89
imp 27504 27598
imp 27599 89
imp 27040 27600
imp 27497 27601
imp 25209 27602
imp 24726 27603
imp 27473 27604
all 27605
all 27606
+ 24412 1
= 27608 405
imp 27609 89
all 27610
imp 27611 89
= 12849 0
imp 27612 27613
= 2626 1405
imp 27615 89
all 27616
imp 27617 89
+ 3125 127
= 27619 366
= 184 4899
imp 27621 89
all 27622
imp 27623 89
imp 27624 359
all 27625
all 27626
s 2393
* 27628 5
s 27629
= 364 27630
imp 27631 89
all 27632
imp 27633 89
* 1 27630
+ 27635 278
= 17 27636
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
imp 27634 27641
imp 27642 89
imp 27643 89
imp 27627 27644
imp 27645 89
imp 27646 89
imp 319 27647
imp 27648 89
imp 27649 89
all 27650
imp 27651 89
imp 27652 89
all 27653
imp 27654 89
= 403 27520
imp 27656 89
all 27657
imp 27658 89
+ 27525 142
= 17 27660
imp 27661 89
all 27662
imp 27663 89
imp 27664 89
imp 27659 27665
imp 27666 89
imp 27667 89
imp 27517 27668
imp 27669 89
imp 27670 89
imp 319 27671
imp 27672 89
imp 27673 89
all 27674
imp 27675 89
imp 27676 89
all 27677
imp 27678 89
+ 304 404
* 59 27680
= 27681 17
imp 27682 89
imp 469 27683
imp 27684 89
imp 27685 89
imp 27679 27686
imp 27687 89
imp 27688 89
imp 27655 27689
imp 27690 89
imp 27691 89
imp 27620 27692
imp 27693 89
imp 27694 89
all 27695
imp 27696 89
imp 27697 89
all 27698
imp 27699 89
imp 27700 89
all 27701
imp 27702 89
imp 27703 89
all 27704
imp 27705 89
imp 27618 27706
imp 27707 89
imp 27614 27708
imp 27709 89
imp 27071 27710
imp 469 27711
imp 25335 27712
imp 24822 27713
imp 25369 27714
all 27715
all 27716
all 27717
+ 24699 1
= 27719 1405
imp 27720 89
all 27721
imp 27722 89
imp 27723 1353
= 2373 1369
imp 27725 89
all 27726
imp 27727 89
+ 366 127
= 27729 3267
= 184 5235
imp 27731 89
all 27732
imp 27733 89
imp 27734 359
all 27735
all 27736
s 2992
* 27738 5
s 27739
= 364 27740
imp 27741 89
all 27742
imp 27743 89
* 1 27740
+ 27745 278
= 17 27746
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
imp 27744 27751
imp 27752 89
imp 27753 89
imp 27737 27754
imp 27755 89
imp 27756 89
imp 319 27757
imp 27758 89
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
all 27763
imp 27764 89
= 403 27630
imp 27766 89
all 27767
imp 27768 89
+ 27635 142
= 17 27770
imp 27771 89
all 27772
imp 27773 89
imp 27774 89
imp 27769 27775
imp 27776 89
imp 27777 89
imp 27627 27778
imp 27779 89
imp 27780 89
imp 319 27781
imp 27782 89
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
all 27787
imp 27788 89
imp 27789 1438
imp 27790 89
imp 27791 89
imp 27765 27792
imp 27793 89
imp 27794 89
imp 27730 27795
imp 27796 89
imp 27797 89
all 27798
imp 27799 89
imp 27800 89
all 27801
imp 27802 89
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
all 27807
imp 27808 89
imp 27728 27809
imp 27810 89
imp 27724 27811
imp 27812 89
imp 1347 27813
imp 469 27814
imp 27273 27815
imp 25503 27816
imp 27249 27817
all 27818
all 27819
all 27820
all 27821
= 1286 1369
+ 24795 1
= 27824 441
imp 27825 89
all 27826
imp 27827 89
imp 27828 1353
= 1355 3125
imp 27830 89
all 27831
imp 27832 89
= 1360 2645
= 184 7062
imp 27835 89
all 27836
imp 27837 89
imp 27838 359
all 27839
all 27840
s 4899
* 27842 5
s 27843
= 364 27844
imp 27845 89
all 27846
imp 27847 89
* 1 27844
+ 27849 278
= 17 27850
imp 27851 89
all 27852
imp 27853 89
imp 27854 89
imp 27848 27855
imp 27856 89
imp 27857 89
imp 27841 27858
imp 27859 89
imp 27860 89
imp 319 27861
imp 27862 89
imp 27863 89
all 27864
imp 27865 89
imp 27866 89
all 27867
imp 27868 89
imp 27869 1441
imp 27870 89
imp 27871 89
imp 27834 27872
imp 27873 89
imp 27874 89
all 27875
imp 27876 89
imp 27877 89
all 27878
imp 27879 89
imp 27880 89
all 27881
imp 27882 89
imp 27883 89
all 27884
imp 27885 89
imp 27833 27886
imp 27887 89
imp 27829 27888
imp 27889 89
imp 1347 27890
imp 469 27891
imp 1345 27892
imp 27410 27893
imp 27823 27894
all 27895
all 27896
all 27897
all 27898
all 27899
spec 1473 524 4789
spec 27900 442 27901
spec 27822 613 27902
spec 27718 363 27903
spec 27607 27103 27904
spec 27471 443 27905
spec 27308 27100 27906
= 27182 1
+ 442 278
s 27909
+ 524 441
s 27911
= 27912 208
refl 27910
law 27914
subst 27913 27909 523 4789 27915
+ 51 17751
+ 51 27917
= 1 27912
= 27912 1
+ 27917 51
+ 441 523
+ 51 27922
+ 27923 51
= 27924 1
+ 17751 51
+ 51 27926
+ 27922 51
+ 51 27928
= 27929 246
= 27928 1
+ 51 441
+ 278 27932
+ 441 246
+ 51 1355
= 27934 27935
+ 523 8
+ 5 12086
= 27937 27938
all 27939
spec 34 278 4789
spec 27940 51 27941
spec 27936 441 27942
+ 441 51
+ 278 27944
+ 523 51
+ 441 27946
= 27947 1355
spec 17450 51 17451
refl 27945
law 27950
subst 27948 27944 27932 27949 27951
+ 27922 1
+ 441 12086
= 27953 27954
+ 523 5
+ 27956 1
= 27957 27937
all 27958
spec 23 278 4789
spec 27959 441 27960
spec 27955 51 27961
subst 27931 27945 27933 27952 27962
subst 27931 27933 27917 27943 27963
refl 27927
law 27965
subst 27930 27926 27917 27964 27966
+ 27923 1
+ 51 27953
= 27968 27969
spec 7251 17751 7252
spec 27970 51 27971
subst 27925 27927 27918 27967 27972
s 27917
= 1 27924
+ 27917 0
s 27976
+ 27923 0
s 27978
= 27979 208
add0 27917
law 27981
refl 27977
law 27983
subst 27980 27976 27917 27982 27984
addS 27917 0
law 27986
subst 27925 27977 27974 27985 27987
refl 27921
law 27989
subst 27975 27921 27974 27988 27990
= 27911 1
+ 27932 278
+ 51 523
+ 27994 441
= 27995 1
+ 51 12659
+ 51 12760
= 27998 246
spec 17450 278 17451
refl 27997
law 28001
subst 27999 12659 17751 28000 28002
+ 27994 1
+ 51 12086
= 28004 28005
spec 7251 441 7252
spec 28006 278 28007
subst 27996 27997 27917 28003 28008
= 27911 17322
= 524 1
= 1 27946
= 27946 1
s 11108
= 28014 208
add0 441
law 28016
refl 11157
law 28018
subst 28015 11156 441 28017 28019
addS 441 0
law 28021
subst 28013 11157 442 28020 28022
refl 27944
law 28024
subst 28012 27944 442 28023 28025
subst 28011 27944 27932 27949 28026
refl 27909
law 28028
subst 28010 442 27932 28027 28029
subst 27992 27993 27917 28009 28030
subst 27913 27909 27917 28031 27915
subst 27920 27974 27921 27991 28032
subst 27920 27921 27918 27973 28033
subst 27919 27910 27918 28034 27915
+ 27932 7970
+ 27994 27932
= 28037 1
+ 441 7970
+ 51 28039
+ 523 27932
+ 51 28041
= 28042 246
= 28041 1
+ 523 246
= 28045 28005
spec 17504 51 17505
spec 28046 278 28047
subst 28044 27997 27917 28003 28048
refl 28040
law 28050
subst 28043 28039 27917 28049 28051
spec 28006 7970 28007
subst 28038 28040 27918 28052 28053
+ 27932 363
+ 27994 442
= 28056 28004
= 442 1
spec 17323 51 17324
= 1 27944
= 27944 1
= 11157 208
add0 278
law 28063
refl 8040
law 28065
subst 28062 8039 278 28064 28066
addS 278 0
law 28068
subst 28061 8040 363 28067 28069
refl 7978
law 28071
subst 28060 7978 363 28070 28072
subst 28058 7978 7970 28059 28073
refl 28055
law 28075
subst 28057 363 7970 28074 28076
+ 1 442
= 27182 28078
refl 27180
law 28080
subst 28079 442 27932 28027 28081
subst 27908 28055 28036 28077 28082
subst 27908 28036 27918 28054 28083
subst 27908 27918 27910 28035 28084
subst 27908 27910 524 27916 28085
mp 27181 27907 28086
* 405 127
s 28088
+ 28089 1
= 28090 1886
imp 28091 89
all 28092
imp 28093 89
+ 1891 28088
= 17 28095
imp 28096 89
all 28097
imp 28098 89
imp 28099 89
imp 28094 28100
imp 28101 89
imp 28102 89
imp 1883 28103
imp 28104 89
imp 28105 89
imp 319 28106
imp 28107 89
imp 28108 89
all 28109
imp 28110 89
imp 28111 89
all 28112
imp 28113 89
imp 12603 28114
spec 1280 523 4789
spec 28115 17 28116
mp 2022 28117 4789
mp 27179 28087 28118
* 1743 127
s 28120
+ 28121 1
= 28122 1815
imp 28123 89
all 28124
imp 28125 89
+ 1820 28120
= 17 28127
imp 28128 89
all 28129
imp 28130 89
imp 28131 89
imp 28126 28132
imp 28133 89
imp 28134 89
imp 1812 28135
imp 28136 89
imp 28137 89
imp 319 28138
imp 28139 89
imp 28140 89
all 28141
imp 28142 89
imp 28143 89
all 28144
imp 28145 89
imp 12445 28146
spec 1280 441 4789
spec 28147 5 28148
mp 2046 28149 4789
mp 27154 28119 28150
+ 22693 1
= 28152 2149
imp 28153 89
all 28154
imp 28155 89
+ 2154 22692
= 17 28157
imp 28158 89
all 28159
imp 28160 89
imp 28161 89
imp 28156 28162
imp 28163 89
imp 28164 89
imp 2146 28165
imp 28166 89
imp 28167 89
imp 319 28168
imp 28169 89
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
all 28174
imp 28175 89
imp 12783 28176
spec 1280 278 4789
spec 28177 1 28178
mp 12328 28179 4789
mp 27129 28151 28180
* 27103 443
* 28182 1912
= 28183 1
* 5 27100
* 28185 142
* 442 28186
* 443 1
* 28188 127
* 363 28189
+ 28187 28190
* 17 443
* 28192 278
* 524 28193
* 27103 5
* 28195 142
* 442 28196
+ 28194 28197
= 28198 1
* 442 17
+ 28200 14154
* 524 127
+ 28202 19983
* 208 127
= 28203 28204
= 1 27911
subst 28206 27909 523 4789 28029
refl 523
law 28208
subst 7606 523 27909 28207 28209
= 28203 1
+ 4047 16892
+ 17 28212
+ 17 28213
* 27910 17
* 27912 127
= 1 28216
= 28216 1
* 27918 17
+ 51 27923
* 28220 127
= 28221 1
* 27917 17
+ 19688 28223
* 27923 127
+ 19717 28225
= 28226 1
+ 17 28223
+ 127 28225
= 28229 128
= 28225 1
* 17751 17
+ 19688 28232
* 27922 127
+ 19717 28234
= 28235 1
+ 17 28232
+ 127 28234
= 28238 128
= 28234 1
+ 4773 12360
+ 10187 10300
= 28242 1
+ 4047 12360
+ 10179 10300
+ 10179 1
= 28245 28246
refl 28244
law 28248
subst 28247 12360 16892 16907 28249
+ 1 10300
= 28242 28251
refl 28241
law 28253
subst 28252 4773 4047 26277 28254
subst 28243 28244 28212 28250 28255
* 27922 1
+ 5207 7574
= 28257 28258
* 27956 1
+ 7574 59
= 28260 28261
all 28262
spec 80 278 4789
spec 28263 441 28264
spec 28259 17 28265
subst 28240 28241 28212 28256 28266
refl 28237
law 28268
subst 28239 28232 28212 28267 28269
+ 1 28234
= 28235 28271
spec 56 17 4789
refl 28233
law 28274
subst 28272 19688 17 28273 28275
subst 28236 28237 28213 28270 28276
* 27923 1
+ 55 28257
= 28278 28279
spec 13842 17751 13843
spec 28280 17 28281
subst 28231 28233 28213 28277 28282
refl 28228
law 28284
subst 28230 28223 28213 28283 28285
+ 1 28225
= 28226 28287
refl 28224
law 28289
subst 28288 19688 17 28273 28290
subst 28227 28228 28214 28286 28291
* 28220 1
+ 55 28278
= 28293 28294
spec 13842 27917 13843
spec 28295 17 28296
subst 28222 28224 28214 28292 28297
= 28216 2913
refl 28215
law 28300
subst 28299 27910 27918 28034 28301
subst 28218 28219 28214 28298 28302
subst 28217 28215 28214 28303 28301
+ 17 16892
+ 17 4047
+ 28305 28306
+ 127 10265
+ 127 10179
+ 28308 28309
= 28310 1
+ 16892 28306
+ 17 28312
+ 10265 28309
+ 127 28314
= 28315 128
= 28314 1
+ 16892 4047
+ 17 28318
+ 10265 10179
+ 127 28320
= 28321 128
+ 10265 1
+ 1 10265
= 28323 28324
spec 15 16892 4789
spec 28325 4047 28326
refl 28319
law 28328
subst 28322 28318 28212 28327 28329
+ 10265 128
+ 127 28323
= 28331 28332
+ 10270 8
+ 5 17432
= 28334 28335
all 28336
spec 34 16892 4789
spec 28337 17 28338
spec 28333 4047 28339
subst 28317 28319 28213 28330 28340
refl 28313
law 28342
subst 28316 28312 28213 28341 28343
+ 28308 1
= 28345 28332
spec 11562 16892 11563
spec 28346 28306 28347
subst 28311 28313 28214 28344 28348
+ 28305 14154
+ 28308 19983
= 28351 28345
= 19983 1
* 7970 17
* 27932 127
= 28355 1
+ 19688 4773
+ 19717 10187
= 28358 1
+ 17 4773
+ 127 10187
= 28361 128
refl 28360
law 28363
subst 28362 4773 4047 26277 28364
+ 1 10187
= 28358 28366
refl 28357
law 28368
subst 28367 19688 17 28273 28369
subst 28359 28360 28306 28365 28370
* 27932 1
+ 55 5207
= 28372 28373
spec 13842 278 13843
spec 28374 17 28375
subst 28356 28357 28306 28371 28376
= 19983 2913
refl 14154
law 28379
subst 28378 363 7970 28074 28380
subst 28353 28354 28306 28377 28381
refl 28350
law 28383
subst 28352 14154 28306 28382 28384
+ 1 19983
= 28203 28386
= 28202 1
* 27932 17
* 27994 127
= 28390 1
+ 19688 12360
+ 19717 10300
= 28393 1
+ 17 12360
+ 127 10300
= 28396 128
refl 28395
law 28398
subst 28397 12360 16892 16907 28399
= 28393 28251
refl 28392
law 28402
subst 28401 19688 17 28273 28403
subst 28394 28395 28305 28400 28404
* 27994 1
+ 55 7574
= 28406 28407
spec 13842 441 13843
spec 28408 17 28409
subst 28391 28392 28305 28405 28410
= 28202 2913
refl 28200
law 28413
subst 28412 442 27932 28027 28414
subst 28388 28389 28305 28411 28415
refl 28201
law 28417
subst 28387 28200 28305 28416 28418
subst 28211 28350 28307 28385 28419
subst 28211 28307 28214 28349 28420
subst 28211 28214 28215 28304 28421
subst 28205 27909 523 28210 28422
* 524 1
+ 28424 28197
= 28425 28203
= 1 28193
+ 441 363
= 28428 523
imp 25277 1353
imp 3152 26122
imp 28431 89
imp 28432 89
imp 25283 28433
imp 28434 89
imp 28435 89
all 28436
imp 28437 89
imp 28438 89
all 28439
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
imp 28444 89
all 28445
imp 28446 89
imp 25282 28447
imp 28448 89
imp 28430 28449
imp 28450 89
+ 523 442
= 28452 302
* 70 278
= 28454 127
imp 27234 28455
imp 2022 28456
imp 26340 28457
imp 28453 28458
imp 26375 28459
+ 302 524
= 28461 288
= 12942 142
imp 27361 28463
imp 432 28464
imp 26435 28465
imp 28462 28466
imp 26409 28467
all 28468
+ 288 623
= 28470 615
imp 27497 12672
imp 1432 28472
imp 1396 28473
imp 28471 28474
imp 26476 28475
all 28476
all 28477
imp 469 1434
imp 12171 28479
imp 3152 28480
imp 25283 28481
imp 26550 28482
all 28483
all 28484
all 28485
imp 26563 1353
imp 3019 13063
imp 28488 89
imp 28489 89
imp 26570 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
imp 28498 89
all 28499
imp 28500 89
imp 28501 89
all 28502
imp 28503 89
imp 26569 28504
imp 28505 89
imp 28487 28506
imp 28507 89
imp 393 13085
imp 26351 28509
imp 28508 28510
all 28511
all 28512
all 28513
all 28514
= 4880 441
imp 28516 89
all 28517
imp 28518 89
imp 28519 1353
= 1355 1397
imp 28521 89
all 28522
imp 28523 89
= 1360 320
imp 4926 1441
imp 28526 89
imp 28527 89
imp 28525 28528
imp 28529 89
imp 28530 89
all 28531
imp 28532 89
imp 28533 89
all 28534
imp 28535 89
imp 28536 89
all 28537
imp 28538 89
imp 28539 89
all 28540
imp 28541 89
imp 28524 28542
imp 28543 89
imp 28520 28544
imp 28545 89
= 1286 394
imp 3294 1688
imp 28547 28548
imp 28546 28549
all 28550
all 28551
all 28552
all 28553
all 28554
spec 1697 523 4789
spec 28555 441 28556
spec 28515 142 28557
spec 28486 363 28558
spec 28478 17 28559
spec 28469 5 28560
spec 28460 27100 28561
mp 28451 28562 4789
= 28452 1
subst 28206 27909 27917 28031 28029
= 28452 12086
refl 28428
law 28567
subst 28566 363 7970 28074 28568
subst 28564 28039 27917 28049 28569
subst 28564 27917 27909 28565 28570
subst 28564 27909 523 4789 28571
mp 28429 28563 28572
mp 2022 28573 4789
mp 2046 28574 4789
mp 27129 28575 28180
refl 28186
law 28577
subst 28427 28186 17 28576 28578
* 442 1
+ 28202 28580
= 28581 28203
= 1 28196
= 27909 523
imp 25308 3964
imp 25335 12676
imp 28586 89
imp 28587 89
imp 3152 28588
imp 28589 89
imp 28590 89
imp 25311 28591
imp 28592 89
imp 28593 89
all 28594
imp 28595 89
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
imp 28602 89
all 28603
imp 28604 89
imp 12133 28605
imp 28606 89
imp 28585 28607
imp 28608 89
= 290 623
imp 28610 89
all 28611
imp 28612 89
imp 28613 1353
= 27248 304
imp 27273 1438
imp 28616 89
imp 28617 89
imp 393 28618
imp 28619 89
imp 28620 89
imp 28615 28621
imp 28622 89
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
all 28633
imp 28634 89
imp 12558 28635
imp 28636 89
imp 28614 28637
imp 28638 89
= 27911 302
* 27235 142
= 28641 127
imp 12783 28642
imp 27179 28643
imp 26340 28644
imp 28640 28645
imp 28639 28646
= 3249 289
imp 28648 89
all 28649
imp 28650 89
imp 28651 12791
= 27374 394
imp 27434 12824
imp 28654 89
imp 28655 89
imp 3294 28656
imp 28657 89
imp 28658 89
imp 28653 28659
imp 28660 89
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
all 28665
imp 28666 89
imp 28667 89
all 28668
imp 28669 89
imp 28670 89
all 28671
imp 28672 89
imp 12562 28673
imp 28674 89
imp 28652 28675
imp 28676 89
+ 623 523
= 28678 288
imp 24656 12876
imp 26435 28680
imp 28679 28681
imp 28677 28682
all 28683
= 2626 1743
imp 28685 89
all 28686
imp 28687 89
imp 28688 12882
= 3249 404
imp 28690 89
all 28691
imp 28692 89
= 27509 1397
imp 27569 12915
imp 28695 89
imp 28696 89
imp 2672 28697
imp 28698 89
imp 28699 89
imp 28694 28700
imp 28701 89
imp 28702 89
all 28703
imp 28704 89
imp 28705 89
all 28706
imp 28707 89
imp 28708 89
all 28709
imp 28710 89
imp 28711 89
all 28712
imp 28713 89
imp 28693 28714
imp 28715 89
imp 28689 28716
imp 28717 89
+ 289 302
= 28719 615
imp 25209 12944
imp 1396 28721
imp 28720 28722
imp 28718 28723
all 28724
all 28725
= 2373 405
imp 28727 89
all 28728
imp 28729 89
imp 28730 12955
= 2626 304
imp 28732 89
all 28733
imp 28734 89
= 27619 365
imp 27679 12992
imp 28737 89
imp 28738 89
imp 2420 28739
imp 28740 89
imp 28741 89
imp 28736 28742
imp 28743 89
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
all 28748
imp 28749 89
imp 28750 89
all 28751
imp 28752 89
imp 28753 89
all 28754
imp 28755 89
imp 28735 28756
imp 28757 89
imp 28731 28758
imp 28759 89
imp 25335 13017
imp 3152 28761
imp 25311 28762
imp 28760 28763
all 28764
all 28765
all 28766
= 2972 1405
imp 28768 89
all 28769
imp 28770 89
imp 28771 1353
= 2373 394
imp 28773 89
all 28774
imp 28775 89
= 27729 2982
imp 3019 27792
imp 28778 89
imp 28779 89
imp 28777 28780
imp 28781 89
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
imp 28788 89
all 28789
imp 28790 89
imp 28791 89
all 28792
imp 28793 89
imp 28776 28794
imp 28795 89
imp 28772 28796
imp 28797 89
imp 27273 1687
imp 393 28799
imp 28615 28800
imp 28798 28801
all 28802
all 28803
all 28804
all 28805
spec 28555 442 28556
spec 28806 127 28807
spec 28767 278 28808
spec 28726 17 28809
spec 28684 443 28810
spec 28647 1 28811
mp 28609 28812 4789
mp 28584 28813 4789
mp 2022 28814 4789
mp 27154 28815 28150
mp 12328 28816 4789
refl 28189
law 28818
subst 28583 28189 17 28817 28819
subst 28582 17 28189 28820 28418
subst 28426 17 28186 28579 28821
subst 28199 28201 27103 28423 28822
* 5 2333
* 1 28824
* 127 14788
* 5 28826
* 1 28827
* 5 10179
* 1 28829
* 1 10001
* 5 6263
* 1 28832
* 142 14788
* 5 28834
* 1 28835
* 5 14656
* 1 28837
+ 28836 28838
+ 28833 28839
+ 28831 28840
+ 28830 28841
+ 28828 28842
+ 28825 28843
+ 10143 28844
= 1 28198
+ 28828 28830
+ 28825 28847
+ 10143 28848
+ 28841 28849
* 17 14788
* 5 28851
* 278 8096
* 17 28853
* 5 28854
* 17 14751
* 5 28856
+ 28855 28857
+ 28852 28858
+ 26265 28859
* 17 14656
* 5 28861
* 142 8096
* 17 28863
* 5 28864
* 17 10181
* 5 28866
+ 28865 28867
+ 28862 28868
+ 10146 28869
+ 28860 28870
= 28871 1
+ 28830 28840
+ 28828 28873
+ 28825 28874
+ 10143 28875
+ 28831 28876
+ 28867 28859
+ 28865 28878
+ 28862 28879
+ 10146 28880
+ 26265 28881
= 28882 1
+ 28831 28875
+ 10143 28884
+ 26265 28880
+ 10146 28886
+ 10146 1
= 28887 28888
= 28886 1
+ 28831 28874
+ 28825 28891
+ 26265 28879
+ 28862 28893
+ 28862 1
= 28894 28895
= 28893 1
+ 28831 28873
+ 28828 28898
+ 26265 28878
+ 28865 28900
+ 28865 1
= 28901 28902
+ 28867 1
+ 26265 28904
+ 26265 1
+ 28867 28906
= 28905 28907
* 17 10179
+ 28909 8
+ 28909 1
+ 5 28911
= 28910 28912
all 28913
spec 34 28831 4789
spec 28914 28830 28915
spec 28908 28840 28916
refl 28899
law 28918
subst 28903 28898 28842 28917 28919
+ 26265 28902
+ 28865 28906
= 28921 28922
spec 28914 28828 28915
spec 28923 28873 28924
subst 28897 28899 28843 28920 28925
refl 28892
law 28927
subst 28896 28891 28843 28926 28928
+ 26265 28895
+ 28862 28906
= 28930 28931
spec 28914 28825 28915
spec 28932 28874 28933
subst 28890 28892 28844 28929 28934
refl 28885
law 28936
subst 28889 28884 28844 28935 28937
+ 26265 28888
+ 10146 28906
= 28939 28940
spec 28914 10143 28915
spec 28941 28875 28942
subst 28883 28885 28845 28938 28943
+ 28840 28849
+ 28831 28945
+ 28859 28870
+ 26265 28947
= 28948 28906
= 28947 1
+ 28830 28839
+ 28828 28951
+ 28825 28952
+ 10143 28953
+ 28833 28954
+ 28867 28858
+ 28865 28956
+ 28862 28957
+ 10146 28958
+ 28852 28959
= 28960 1
+ 28833 28953
+ 10143 28962
+ 28852 28958
+ 10146 28964
= 28965 28888
= 28964 1
+ 28833 28952
+ 28825 28968
+ 28852 28957
+ 28862 28970
= 28971 28895
= 28970 1
+ 28833 28951
+ 28828 28974
+ 28852 28956
+ 28865 28976
= 28977 28902
+ 28852 28904
+ 28852 1
+ 28867 28980
= 28979 28981
* 127 8096
* 17 28983
+ 28984 8
+ 28984 1
+ 5 28986
= 28985 28987
all 28988
spec 34 28833 4789
spec 28989 28830 28990
spec 28982 28839 28991
refl 28975
law 28993
subst 28978 28974 28873 28992 28994
+ 28852 28902
+ 28865 28980
= 28996 28997
spec 28989 28828 28990
spec 28998 28951 28999
subst 28973 28975 28874 28995 29000
refl 28969
law 29002
subst 28972 28968 28874 29001 29003
+ 28852 28895
+ 28862 28980
= 29005 29006
spec 28989 28825 28990
spec 29007 28952 29008
subst 28967 28969 28875 29004 29009
refl 28963
law 29011
subst 28966 28962 28875 29010 29012
+ 28852 28888
+ 10146 28980
= 29014 29015
spec 28989 10143 28990
spec 29016 28953 29017
subst 28961 28963 28876 29013 29018
+ 28839 28849
+ 28833 29020
+ 28858 28870
+ 28852 29022
= 29023 28980
= 29022 1
+ 28830 28838
+ 28828 29026
+ 28825 29027
+ 10143 29028
+ 28836 29029
+ 28867 28857
+ 28865 29031
+ 28862 29032
+ 10146 29033
+ 28855 29034
= 29035 1
+ 28836 29028
+ 10143 29037
+ 28855 29033
+ 10146 29039
= 29040 28888
= 29039 1
+ 28836 29027
+ 28825 29043
+ 28855 29032
+ 28862 29045
= 29046 28895
= 29045 1
+ 28836 29026
+ 28828 29049
+ 28855 29031
+ 28865 29051
= 29052 28902
+ 28855 28904
+ 28855 1
+ 28867 29055
= 29054 29056
* 441 8107
* 127 29058
* 17 29059
+ 29060 8
+ 29060 1
+ 5 29062
= 29061 29063
all 29064
spec 34 28836 4789
spec 29065 28830 29066
spec 29057 28838 29067
refl 29050
law 29069
subst 29053 29049 28951 29068 29070
+ 28855 28902
+ 28865 29055
= 29072 29073
spec 29065 28828 29066
spec 29074 29026 29075
subst 29048 29050 28952 29071 29076
refl 29044
law 29078
subst 29047 29043 28952 29077 29079
+ 28855 28895
+ 28862 29055
= 29081 29082
spec 29065 28825 29066
spec 29083 29027 29084
subst 29042 29044 28953 29080 29085
refl 29038
law 29087
subst 29041 29037 28953 29086 29088
+ 28855 28888
+ 10146 29055
= 29090 29091
spec 29065 10143 29066
spec 29092 29028 29093
subst 29036 29038 28954 29089 29094
+ 28838 28849
+ 28836 29096
+ 28857 28870
+ 28855 29098
= 29099 29055
= 29098 1
+ 28838 28848
+ 10143 29102
+ 28857 28869
+ 10146 29104
= 29105 28888
= 29104 1
+ 28838 28847
+ 28825 29108
+ 28857 28868
+ 28862 29110
= 29111 28895
= 29110 1
+ 28838 28830
+ 28828 29114
+ 28857 28867
+ 28865 29116
= 29117 28902
+ 28857 1
+ 1 28857
= 29119 29120
spec 15 28838 4789
spec 29121 28830 29122
refl 29115
law 29124
subst 29118 29114 29026 29123 29125
+ 28857 28902
+ 28865 29119
= 29127 29128
* 127 23303
* 17 29130
+ 29131 8
+ 29131 1
+ 5 29133
= 29132 29134
all 29135
spec 34 28838 4789
spec 29136 28828 29137
spec 29129 28830 29138
subst 29113 29115 29027 29126 29139
refl 29109
law 29141
subst 29112 29108 29027 29140 29142
+ 28857 28895
+ 28862 29119
= 29144 29145
spec 29136 28825 29137
spec 29146 28847 29147
subst 29107 29109 29028 29143 29148
refl 29103
law 29150
subst 29106 29102 29028 29149 29151
+ 28857 28888
+ 10146 29119
= 29153 29154
spec 29136 10143 29137
spec 29155 28848 29156
subst 29101 29103 29029 29152 29157
refl 29097
law 29159
subst 29100 29096 29029 29158 29160
+ 28858 1
+ 28855 29119
= 29162 29163
+ 29060 5
+ 29165 1
= 29166 29061
all 29167
spec 23 28836 4789
spec 29168 28838 29169
spec 29164 28849 29170
subst 29025 29097 29030 29161 29171
subst 29025 29030 28954 29095 29172
refl 29021
law 29174
subst 29024 29020 28954 29173 29175
+ 28859 1
+ 28852 29162
= 29177 29178
+ 28984 5
+ 29180 1
= 29181 28985
all 29182
spec 23 28833 4789
spec 29183 28839 29184
spec 29179 28849 29185
subst 28950 29021 28955 29176 29186
subst 28950 28955 28876 29019 29187
refl 28946
law 29189
subst 28949 28945 28876 29188 29190
+ 28860 1
+ 26265 29177
= 29192 29193
+ 28909 5
+ 29195 1
= 29196 28910
all 29197
spec 23 28831 4789
spec 29198 28840 29199
spec 29194 28849 29200
subst 28872 28946 28877 29191 29201
subst 28872 28877 28845 28944 29202
+ 28841 28190
+ 28860 28197
= 29205 29192
= 28197 1
+ 10143 28830
* 7970 29208
+ 10146 28867
* 27932 29210
= 29211 1
+ 28825 28828
+ 29208 29213
+ 28862 28865
+ 29210 29215
= 29216 1
+ 28830 29213
+ 10143 29218
+ 28867 29215
+ 10146 29220
= 29221 28888
= 29220 1
+ 28830 28828
+ 28825 29224
+ 28867 28865
+ 28862 29226
= 29227 28895
+ 1 28867
= 28904 29229
spec 15 28830 4789
spec 29230 28828 29231
refl 29225
law 29233
subst 29228 29224 28847 29232 29234
+ 28867 28895
+ 28862 28904
= 29236 29237
* 127 14672
* 17 29239
+ 29240 8
+ 29240 1
+ 5 29242
= 29241 29243
all 29244
spec 34 28830 4789
spec 29245 28825 29246
spec 29238 28828 29247
subst 29223 29225 28848 29235 29248
refl 29219
law 29250
subst 29222 29218 28848 29249 29251
+ 29210 1
+ 10146 28904
= 29253 29254
* 17 2333
+ 29256 5
+ 29257 1
+ 29256 8
= 29258 29259
all 29260
spec 23 10143 4789
spec 29261 28830 29262
spec 29255 29213 29263
subst 29217 29219 28849 29252 29264
* 51 29208
* 278 29208
+ 29266 29267
* 51 29210
* 441 29210
+ 29269 29270
= 29271 1
+ 29208 29267
+ 29210 29270
= 29274 29253
= 29270 1
* 278 10143
* 278 28830
+ 29277 29278
* 441 10146
* 441 28867
+ 29280 29281
= 29282 1
+ 28825 29278
+ 28862 29281
= 29285 28895
= 29281 1
* 278 28829
* 1 29288
* 441 28866
* 5 29290
= 29291 59
= 29290 1
* 278 10179
* 5 29294
* 441 10181
* 17 29296
= 29297 70
= 29296 1
* 2333 441
* 14656 1
* 142 5207
= 29301 29302
spec 6286 278 6287
spec 29303 441 29304
* 4397 441
* 11355 523
= 29307 8198
spec 26275 127 26276
refl 29306
law 29310
subst 29308 4397 2333 29309 29311
= 1 29307
* 11355 1
* 441 3821
= 29314 29315
spec 26294 127 26295
spec 29316 441 29317
subst 29313 29306 29294 29318 29311
subst 29299 29306 29300 29312 29319
subst 29299 29300 28826 29305 29320
refl 29295
law 29322
subst 29298 29294 28826 29321 29323
* 2269 10179
spec 26282 10179 26283
* 3786 10179
* 12360 10181
* 1 10181
= 29328 29329
refl 29327
law 29331
subst 29330 3786 2269 26288 29332
= 1 29328
spec 26293 10179 26296
subst 29334 29327 29288 29335 29332
subst 29293 29327 29325 29333 29336
subst 29293 29325 29295 29326 29337
subst 29293 29295 28827 29324 29338
refl 29289
law 29340
subst 29292 29288 28827 29339 29341
* 6292 28829
* 2839 1
* 5 5207
= 29344 29345
spec 85 278 8302
spec 29346 28829 29347
* 3788 28829
* 6304 28866
* 1 28866
= 29350 29351
spec 26275 1 26276
refl 29349
law 29354
subst 29352 3788 6292 29353 29355
= 1 29350
spec 26294 1 26295
spec 6307 28829 29358
subst 29357 29349 29278 29359 29355
subst 29287 29349 29343 29356 29360
subst 29287 29343 29289 29348 29361
subst 29287 29289 28828 29342 29362
refl 29284
law 29364
subst 29286 29278 28828 29363 29365
+ 1 29281
= 29282 29367
= 29280 1
* 278 9069
* 1 29370
* 441 4052
* 5 29372
= 29373 59
= 29372 1
* 5 4397
* 17 11355
= 29377 70
refl 29376
law 29379
subst 29378 4397 2333 29309 29380
* 2269 127
spec 26282 127 26283
* 3786 127
* 12360 142
= 29385 9981
refl 29384
law 29387
subst 29386 3786 2269 26288 29388
= 1 29385
spec 26293 127 26296
subst 29390 29384 29370 29391 29388
subst 29375 29384 29382 29389 29392
subst 29375 29382 29376 29383 29393
subst 29375 29376 28824 29381 29394
refl 29371
law 29396
subst 29374 29370 28824 29395 29397
* 6292 9069
spec 29346 9069 29347
* 3788 9069
* 6304 4052
= 29402 10417
refl 29401
law 29404
subst 29403 3788 6292 29353 29405
= 1 29402
spec 6307 9069 29358
subst 29407 29401 29277 29408 29405
subst 29369 29401 29399 29406 29409
subst 29369 29399 29371 29400 29410
subst 29369 29371 28825 29398 29411
refl 29279
law 29413
subst 29368 29277 28825 29412 29414
subst 29283 29284 29213 29366 29415
* 441 28888
+ 29280 5207
= 29417 29418
spec 17984 10143 17985
spec 29419 28830 29420
subst 29276 29279 29213 29416 29421
refl 29273
law 29423
subst 29275 29267 29213 29422 29424
+ 1 29270
= 29271 29426
= 29269 1
* 51 10143
* 51 28830
+ 29429 29430
* 51 10146
* 51 28867
+ 29432 29433
= 29434 1
+ 10143 29430
+ 10146 29433
= 29437 28888
spec 56 28830 4789
refl 29436
law 29440
subst 29438 29430 28830 29439 29441
+ 1 29433
= 29434 29443
spec 56 10143 4789
refl 29431
law 29446
subst 29444 29429 10143 29445 29447
subst 29435 29436 29208 29442 29448
* 51 28888
+ 29432 55
= 29450 29451
* 51 8
+ 252 55
= 29453 29454
all 29455
spec 74 51 4789
spec 29456 10143 29457
spec 29452 28830 29458
subst 29428 29431 29208 29449 29459
refl 29268
law 29461
subst 29427 29266 29208 29460 29462
subst 29272 29273 29214 29425 29463
spec 28374 29208 28375
subst 29212 29268 29214 29464 29465
subst 29212 29214 28849 29265 29466
* 7970 28189
* 27932 28196
= 29469 28372
= 28196 1
* 1 2839
+ 64 29472
* 29473 127
* 5 8182
+ 9035 29475
* 29476 142
= 29477 1
* 29472 127
+ 12643 29479
* 9035 142
* 29475 142
+ 29481 29482
= 29483 1
+ 10143 29479
+ 10146 29482
= 29486 28888
= 29482 1
* 2839 127
* 1 29489
* 8182 142
* 5 29491
= 29492 59
= 29491 1
* 5 10187
* 17 10189
= 29496 70
refl 29495
law 29498
subst 29497 10187 10179 10192 29499
spec 8185 127 8191
subst 29494 29495 28829 29500 29501
refl 29490
law 29503
subst 29493 29489 28829 29502 29504
* 29475 1
* 5 8183
= 29506 29507
spec 85 2839 8302
spec 29508 127 29509
subst 29488 29490 28830 29505 29510
refl 29485
law 29512
subst 29487 29479 28830 29511 29513
+ 1 29482
= 29483 29515
refl 29480
law 29517
subst 29516 12643 10143 12648 29518
subst 29484 29485 29208 29514 29519
* 29476 1
+ 12644 29506
= 29521 29522
+ 4057 5
* 29524 1
+ 9037 59
= 29525 29526
all 29527
spec 80 64 4789
spec 29528 29472 29529
spec 29523 127 29530
subst 29478 29480 29208 29520 29531
= 28196 9981
= 28195 1
+ 5 2839
* 29535 1
+ 17 8182
* 29537 5
= 29538 1
+ 59 29344
* 8182 5
+ 69 29541
= 29542 1
+ 64 29344
+ 9035 29541
+ 9035 1
= 29545 29546
= 29541 1
* 5 8297
* 17 2300
= 29550 1
* 64 441
spec 12646 441 12647
* 69 523
= 29554 8198
refl 12942
law 29556
subst 29555 59 64 12652 29557
= 1 29554
spec 8189 1 8190
spec 84 441 29560
subst 29559 12942 29549 29561 29557
subst 29551 12942 29552 29558 29562
subst 29551 29552 29472 29553 29563
* 17 8236
= 29565 70
refl 29345
law 29567
subst 29566 5207 8297 8308 29568
spec 8185 1 8191
subst 29548 29345 29549 29569 29570
subst 29548 29549 29472 29564 29571
refl 29544
law 29573
subst 29547 29344 29472 29572 29574
+ 1 29541
= 29542 29576
refl 29540
law 29578
subst 29577 59 64 12652 29579
subst 29543 29544 29473 29575 29580
* 29537 1
+ 70 8183
= 29582 29583
* 150 1
+ 746 59
= 29585 29586
all 29587
spec 80 5 4789
spec 29588 2839 29589
spec 29584 1 29590
subst 29539 29540 29473 29581 29591
= 28195 64
= 27103 1
* 27932 5
* 27994 17
= 29596 1
+ 252 6304
+ 19688 8194
= 29599 1
+ 5 6304
+ 17 8194
= 29602 25
refl 29601
law 29604
subst 29603 6304 2839 8201 29605
= 29599 17957
spec 56 5 4789
refl 29598
law 29609
subst 29607 252 5 29608 29610
subst 29600 29601 29535 29606 29611
spec 28408 5 28409
subst 29597 29598 29535 29612 29613
= 27103 8533
refl 443
law 29616
subst 29615 442 27932 28027 29617
subst 29594 29595 29535 29614 29618
refl 28188
law 29620
subst 29593 443 29535 29619 29621
subst 29534 29536 29473 29592 29622
subst 29533 28188 29473 29623 28819
subst 29471 29474 29208 29532 29624
refl 29468
law 29626
subst 29470 28189 29208 29625 29627
* 1 28196
= 28197 29629
refl 28190
law 29631
subst 29630 363 7970 28074 29632
subst 29207 29468 29209 29628 29633
subst 29207 29209 28849 29467 29634
refl 29204
law 29636
subst 29206 28190 28849 29635 29637
+ 1 28197
= 28198 29639
= 28194 1
+ 28831 28833
* 27932 29642
+ 26265 28852
* 27994 29644
= 29645 1
+ 29642 28839
+ 29644 1
+ 26265 28980
= 29648 29649
spec 29198 28833 29199
spec 29650 28839 29651
* 51 29642
* 441 29642
+ 29653 29654
* 51 29644
* 523 29644
+ 29656 29657
= 29658 1
+ 29642 29654
+ 29644 29657
= 29661 29648
= 29657 1
+ 28838 28836
spec 29121 28836 29122
* 441 28831
* 441 28833
+ 29666 29667
* 523 26265
* 523 28852
+ 29669 29670
= 29671 1
+ 28838 29667
+ 28857 29670
= 29674 29119
= 29670 1
* 441 28832
* 1 29677
* 523 28851
* 5 29679
= 29680 59
= 29679 1
* 441 6263
* 5 29683
* 523 14788
* 17 29685
= 29686 70
= 29685 1
* 142 5027
* 278 5171
= 29690 3788
spec 8199 278 8200
refl 29689
law 29693
subst 29691 5027 14788 29692 29694
* 14656 278
* 14751 1
* 278 7574
= 29697 29698
spec 6308 441 6309
spec 29699 278 29700
* 11355 278
* 523 278
* 29703 441
= 29704 8297
spec 8199 142 8200
refl 29702
law 29707
subst 29705 11355 14656 29706 29708
= 1 29704
* 29703 1
* 523 3788
= 29711 29712
spec 8213 142 8214
spec 29713 278 29714
subst 29710 29702 29683 29715 29708
subst 29688 29702 29696 29709 29716
subst 29688 29696 29689 29701 29717
subst 29688 29689 28834 29695 29718
refl 29684
law 29720
subst 29687 29683 28834 29719 29721
* 2839 6263
spec 8185 6263 8191
* 6304 6263
* 8194 14788
* 1 14788
= 29726 29727
refl 29725
law 29729
subst 29728 6304 2839 8201 29730
= 1 29726
spec 8208 6263 8215
subst 29732 29725 29677 29733 29730
subst 29682 29725 29723 29731 29734
subst 29682 29723 29684 29724 29735
subst 29682 29684 28835 29722 29736
refl 29678
law 29738
subst 29681 29677 28835 29737 29739
* 8297 28832
spec 8301 28832 8303
* 5207 28832
* 8236 28851
* 1 28851
= 29744 29745
refl 29743
law 29747
subst 29746 5207 8297 8308 29748
= 1 29744
spec 8315 28832 8316
subst 29750 29743 29667 29751 29748
subst 29676 29743 29741 29749 29752
subst 29676 29741 29678 29742 29753
subst 29676 29678 28836 29740 29754
refl 29673
law 29756
subst 29675 29667 28836 29755 29757
+ 1 29670
= 29671 29759
= 29669 1
* 441 10001
* 1 29762
* 523 4047
* 5 29764
= 29765 59
= 29764 1
* 5 11355
* 17 29703
= 29769 70
refl 29768
law 29771
subst 29770 11355 14656 29706 29772
* 2839 142
spec 8185 142 8191
* 6304 142
* 8194 278
= 29777 6292
refl 29776
law 29779
subst 29778 6304 2839 8201 29780
= 1 29777
spec 8208 142 8215
subst 29782 29776 29762 29783 29780
subst 29767 29776 29774 29781 29784
subst 29767 29774 29768 29775 29785
subst 29767 29768 28837 29773 29786
refl 29763
law 29788
subst 29766 29762 28837 29787 29789
* 8297 10001
spec 8301 10001 8303
* 5207 10001
* 8236 4047
* 1 4047
= 29794 29795
refl 29793
law 29797
subst 29796 5207 8297 8308 29798
= 1 29794
spec 8315 10001 8316
subst 29800 29793 29666 29801 29798
subst 29761 29793 29791 29799 29802
subst 29761 29791 29763 29792 29803
subst 29761 29763 28838 29790 29804
refl 29668
law 29806
subst 29760 29666 28838 29805 29807
subst 29672 29673 29664 29758 29808
* 523 28906
+ 29669 7574
= 29810 29811
all 17246
spec 74 441 4789
spec 29813 28831 29814
spec 29812 28833 29815
subst 29663 29668 29664 29809 29816
subst 29663 29664 28839 29665 29817
refl 29660
law 29819
subst 29662 29654 28839 29818 29820
+ 1 29657
= 29658 29822
= 29656 1
* 51 28831
* 51 28833
+ 29825 29826
* 51 26265
* 51 28852
+ 29828 29829
= 29830 1
+ 28831 29826
+ 26265 29829
= 29833 28906
spec 56 28833 4789
refl 29832
law 29836
subst 29834 29826 28833 29835 29837
+ 1 29829
= 29830 29839
spec 56 28831 4789
refl 29827
law 29842
subst 29840 29825 28831 29841 29843
subst 29831 29832 29642 29838 29844
* 51 28906
+ 29828 55
= 29846 29847
spec 29456 28831 29457
spec 29848 28833 29849
subst 29824 29827 29642 29845 29850
refl 29655
law 29852
subst 29823 29653 29642 29851 29853
subst 29659 29660 29647 29821 29854
spec 28408 29642 28409
subst 29646 29655 29647 29855 29856
subst 29646 29647 28841 29652 29857
* 27932 28186
* 27994 28193
= 29860 28406
= 28193 1
* 1 2269
+ 64 29863
* 29864 142
+ 9035 16995
* 29866 278
= 29867 1
* 64 142
* 29863 142
+ 29869 29870
* 16995 278
+ 26308 29872
= 29873 1
+ 28831 29870
+ 26265 29872
= 29876 28906
= 29872 1
* 2269 142
* 1 29879
* 16892 278
* 5 29881
= 29882 59
= 29881 1
* 5 4988
* 17 5027
= 29886 70
spec 26275 142 26276
refl 29885
law 29889
subst 29887 4988 6263 29888 29890
spec 26282 142 26283
subst 29884 29885 28832 29891 29892
refl 29880
law 29894
subst 29883 29879 28832 29893 29895
* 16995 1
* 5 16936
= 29897 29898
spec 85 2269 8302
spec 29899 142 29900
subst 29878 29880 28833 29896 29901
refl 29875
law 29903
subst 29877 29870 28833 29902 29904
+ 1 29872
= 29873 29906
spec 12646 142 12647
refl 29871
law 29909
subst 29907 29869 28831 29908 29910
subst 29874 29875 29642 29905 29911
* 29866 1
+ 12644 29897
= 29913 29914
spec 29528 29863 29529
spec 29915 142 29916
subst 29868 29871 29642 29912 29917
= 28193 6292
= 28192 1
+ 1 6292
* 5 29921
* 17 29535
= 29923 1
* 5 6292
+ 59 29925
+ 69 17005
= 29927 1
+ 64 29925
+ 9035 17005
= 29930 29546
= 17005 1
* 64 278
spec 12646 278 12647
= 17010 8297
refl 470
law 29936
subst 29935 59 64 12652 29937
= 1 17010
spec 84 278 29560
subst 29939 470 29925 29940 29937
subst 29932 470 29933 29938 29941
subst 29932 29933 29863 29934 29942
refl 29929
law 29944
subst 29931 29925 29863 29943 29945
+ 1 17005
= 29927 29947
refl 29926
law 29949
subst 29948 59 64 12652 29950
subst 29928 29929 29864 29946 29951
* 127 8
+ 163 746
= 29953 29954
all 29955
spec 74 5 4789
spec 29956 1 29957
spec 72 6292 29958
subst 29924 29926 29864 29952 29959
= 28192 70
= 443 1
* 7970 1
= 29595 1
+ 55 3788
= 29598 1
+ 1 3788
= 29601 8
refl 29967
law 29969
subst 29968 3788 6292 29353 29970
= 29598 17953
refl 29965
law 29973
subst 29972 55 1 13831 29974
subst 29966 29967 29921 29971 29975
spec 28374 1 28375
subst 29964 29965 29921 29976 29977
= 443 64
refl 27100
law 29980
subst 29979 363 7970 28074 29981
subst 29962 29963 29921 29978 29982
refl 28185
law 29984
subst 29961 27100 29921 29983 29985
subst 29920 29922 29864 29960 29986
subst 29919 28185 29864 29987 28578
subst 29862 29865 29642 29918 29988
refl 29859
law 29990
subst 29861 28186 29642 29989 29991
* 1 28193
= 28194 29993
refl 28187
law 29995
subst 29994 442 27932 28027 29996
subst 29641 29859 29643 29992 29997
subst 29641 29643 28841 29858 29998
refl 28191
law 30000
subst 29640 28187 28841 29999 30001
subst 28199 29204 28850 29638 30002
subst 28199 28850 28845 29203 30003
subst 28846 28191 28845 30004 30001
* 5 14788
* 1 30006
+ 30007 29472
+ 29863 30008
+ 64 30009
* 30010 17699
* 17 8096
* 5 30012
+ 30013 29475
+ 16995 30014
+ 9035 30015
* 30016 17734
= 30017 1
+ 10143 28831
+ 30019 28875
+ 10146 26265
+ 30021 28880
= 30022 1
+ 30021 1
= 30024 28940
spec 29261 28831 29262
spec 30025 28875 30026
subst 30023 28885 28845 28938 30027
* 64 17699
* 30009 17699
+ 30029 30030
* 9035 17734
* 30015 17734
+ 30032 30033
= 30034 1
+ 30019 30030
+ 30021 30033
= 30037 30024
= 30033 1
+ 28825 28833
+ 30040 28952
+ 28862 28852
+ 30042 28957
= 30043 1
+ 30042 1
= 30045 29006
* 127 14751
* 17 30047
+ 30048 5
+ 30049 1
+ 30048 8
= 30050 30051
all 30052
spec 23 28825 4789
spec 30053 28833 30054
spec 30046 28952 30055
subst 30044 28969 28875 29004 30056
* 29863 17699
* 30008 17699
+ 30058 30059
* 16995 17734
* 30014 17734
+ 30061 30062
= 30063 1
+ 30040 30059
+ 30042 30062
= 30066 30045
= 30062 1
+ 28828 28836
+ 30069 29026
+ 28865 28855
+ 30071 29031
= 30072 1
+ 30071 1
= 30074 29073
* 278 8107
* 127 30076
* 17 30077
+ 30078 5
+ 30079 1
+ 30078 8
= 30080 30081
all 30082
spec 23 28828 4789
spec 30083 28836 30084
spec 30075 29026 30085
subst 30073 29050 28952 29071 30086
* 30007 17699
* 29472 17699
+ 30088 30089
* 30013 17734
* 29475 17734
+ 30091 30092
= 30093 1
+ 30069 30089
+ 30071 30092
= 30096 30074
= 30092 1
* 29472 142
+ 29479 30099
* 29475 278
+ 29482 30101
= 30102 1
+ 28830 30099
+ 28867 30101
= 30105 28904
= 30101 1
* 1 29774
* 8182 278
* 5 30109
= 30110 59
= 30109 1
subst 30112 29768 28837 29773 29775
refl 30108
law 30114
subst 30111 29774 28837 30113 30115
spec 29508 142 29509
subst 30107 30108 28838 30116 30117
refl 30104
law 30119
subst 30106 30099 28838 30118 30120
+ 1 30101
= 30102 30122
refl 30100
law 30124
subst 30123 29479 28830 29511 30125
subst 30103 30104 29026 30121 30126
* 29475 143
+ 29482 29506
= 30128 30129
* 17 9312
* 30131 8
* 30131 5
* 30131 1
+ 30133 30134
= 30132 30135
all 30136
spec 74 29472 4789
spec 30137 127 30138
spec 30130 142 30139
subst 30098 30100 29026 30127 30140
refl 30095
law 30142
subst 30097 30089 29026 30141 30143
+ 1 30092
= 30093 30145
= 30091 1
* 30007 127
* 30007 142
+ 30148 30149
* 30013 142
* 30013 278
+ 30151 30152
= 30153 1
+ 28828 30149
+ 28865 30152
= 30156 28902
= 30152 1
* 30006 142
* 1 30159
* 30012 278
* 5 30161
= 30162 59
= 30161 1
* 14788 142
* 5 30165
* 8096 278
* 17 30167
= 30168 70
= 30167 1
* 278 14656
* 441 14751
= 30172 1
* 6263 441
* 14788 1
* 278 5207
= 30175 30176
spec 6308 278 6309
spec 30177 441 30178
* 4988 441
* 5027 523
= 30181 8198
refl 30180
law 30183
subst 30182 4988 6263 29888 30184
= 1 30181
* 5027 1
* 441 3788
= 30187 30188
spec 26294 142 26295
spec 30189 441 30190
subst 30186 30180 30171 30191 30184
subst 30173 30180 30174 30185 30192
subst 30173 30174 28834 30179 30193
* 278 11355
* 441 29703
= 30196 5207
refl 30195
law 30198
subst 30197 11355 14656 29706 30199
* 8096 1
= 30201 9926
spec 26294 441 26295
spec 30202 142 30203
subst 30170 30195 30171 30200 30204
subst 30170 30171 28834 30194 30205
refl 30166
law 30207
subst 30169 30165 28834 30206 30208
* 30012 1
* 17 30201
= 30210 30211
spec 8189 14788 8190
spec 30212 142 30213
subst 30164 30166 28835 30209 30214
refl 30160
law 30216
subst 30163 30159 28835 30215 30217
* 30013 1
* 5 30210
= 30219 30220
spec 85 30006 8302
spec 30221 142 30222
subst 30158 30160 28836 30218 30223
refl 30155
law 30225
subst 30157 30149 28836 30224 30226
+ 1 30152
= 30153 30228
= 30151 1
* 30006 127
* 1 30231
* 30012 142
* 5 30233
= 30234 59
= 30233 1
* 14788 127
* 5 30237
* 8096 142
* 17 30239
= 30240 70
= 30239 1
* 278 10187
* 441 10189
= 30244 5207
refl 30243
law 30246
subst 30245 10187 10179 10192 30247
spec 30202 127 30203
subst 30242 30243 29294 30248 30249
subst 30242 29294 28826 29321 30250
refl 30238
law 30252
subst 30241 30237 28826 30251 30253
spec 30212 127 30213
subst 30236 30238 28827 30254 30255
refl 30232
law 30257
subst 30235 30231 28827 30256 30258
spec 30221 127 30222
subst 30230 30232 28828 30259 30260
refl 30150
law 30262
subst 30229 30148 28828 30261 30263
subst 30154 30155 30069 30227 30264
* 30013 143
+ 30151 30219
= 30266 30267
* 127 8107
* 17 30269
* 30270 8
* 30270 5
* 30270 1
+ 30272 30273
= 30271 30274
all 30275
spec 74 30007 4789
spec 30276 127 30277
spec 30268 142 30278
subst 30147 30150 30069 30265 30279
refl 30090
law 30281
subst 30146 30088 30069 30280 30282
subst 30094 30095 30070 30144 30283
* 30014 1
+ 30219 29506
= 30285 30286
+ 30270 5
* 30288 1
+ 30273 59
= 30289 30290
all 30291
spec 80 30007 4789
spec 30292 29472 30293
spec 30287 17699 30294
subst 30068 30090 30070 30284 30295
subst 30068 30070 28952 30087 30296
refl 30065
law 30298
subst 30067 30059 28952 30297 30299
+ 1 30062
= 30063 30301
= 30061 1
* 29863 127
+ 30304 29870
* 16995 142
+ 30306 29872
= 30307 1
+ 28825 29870
+ 28862 29872
= 30310 28895
refl 30309
law 30312
subst 30311 29870 28833 29902 30313
= 30307 29906
= 30306 1
* 1 29382
* 16892 142
* 5 30318
= 30319 59
= 30318 1
subst 30321 29376 28824 29381 29383
refl 30317
law 30323
subst 30320 29382 28824 30322 30324
spec 29899 127 29900
subst 30316 30317 28825 30325 30326
refl 30305
law 30328
subst 30315 30304 28825 30327 30329
subst 30308 30309 30040 30314 30330
* 16995 143
+ 30306 29897
= 30332 30333
* 17 10265
* 30335 8
* 30335 5
* 30335 1
+ 30337 30338
= 30336 30339
all 30340
spec 74 29863 4789
spec 30341 127 30342
spec 30334 142 30343
subst 30303 30305 30040 30331 30344
refl 30060
law 30346
subst 30302 30058 30040 30345 30347
subst 30064 30065 30041 30300 30348
* 30015 1
+ 29897 30285
= 30350 30351
+ 30335 5
* 30353 1
+ 30338 59
= 30354 30355
all 30356
spec 80 29863 4789
spec 30357 30008 30358
spec 30352 17699 30359
subst 30039 30060 30041 30349 30360
subst 30039 30041 28875 30057 30361
refl 30036
law 30363
subst 30038 30030 28875 30362 30364
+ 1 30033
= 30034 30366
= 30032 1
+ 12643 29869
+ 29481 26308
= 30370 1
+ 10143 29869
+ 10146 26308
= 30373 28888
refl 30372
law 30375
subst 30374 29869 28831 29908 30376
+ 1 26308
= 30370 30378
refl 30369
law 30380
subst 30379 12643 10143 12648 30381
subst 30371 30372 30019 30377 30382
* 9035 143
+ 29481 12644
= 30384 30385
* 4057 8
* 4057 5
+ 30388 9037
= 30387 30389
all 30390
spec 74 64 4789
spec 30391 127 30392
spec 30386 142 30393
subst 30368 30369 30019 30383 30394
refl 30031
law 30396
subst 30367 30029 30019 30395 30397
subst 30035 30036 30020 30365 30398
* 30016 1
+ 12644 30350
= 30400 30401
spec 29528 30009 29529
spec 30402 17699 30403
subst 30018 30031 30020 30399 30404
subst 30018 30020 28845 30028 30405
* 30010 613
* 30016 1912
= 30408 30400
spec 7982 127 7983
refl 30407
law 30411
subst 30409 613 17699 30410 30412
* 1 1912
= 28183 30414
= 28182 1
* 29535 29921
* 29537 29535
= 30418 1
+ 29864 30008
+ 29866 1
+ 16995 1
+ 9035 30422
= 30421 30423
+ 29524 1
+ 4057 8
= 30425 30426
all 30427
spec 23 64 4789
spec 30428 29863 30429
spec 30424 30008 30430
* 2839 29921
+ 29922 30432
* 8182 29535
+ 29923 30434
= 30435 1
+ 29864 30432
+ 29866 30434
= 30438 30421
= 30434 1
+ 29472 30007
+ 29475 1
+ 1 29475
= 30442 30443
spec 15 29472 4789
spec 30444 30007 30445
* 2839 6292
+ 29344 30447
* 8182 2839
+ 29541 30449
= 30450 1
+ 29472 30447
+ 29475 30449
= 30453 30442
= 30449 1
* 5 29727
* 5 8096
* 17 30457
= 30458 1
* 64 14788
spec 12646 14788 12647
* 59 14788
* 69 8096
* 1 8096
= 30463 30464
refl 30462
law 30466
subst 30465 59 64 12652 30467
= 1 30463
spec 84 14788 29560
subst 30469 30462 30456 30470 30467
subst 30459 30462 30460 30468 30471
subst 30459 30460 30007 30461 30472
* 441 6292
* 5 30474
* 523 2839
* 17 30476
= 30477 70
= 30476 1
* 1 5027
* 5 5171
= 30481 59
refl 30480
law 30483
subst 30482 5027 14788 29692 30484
* 8297 278
spec 8301 278 8303
* 5207 278
* 8236 441
= 30489 8297
refl 30488
law 30491
subst 30490 5207 8297 8308 30492
= 1 30489
spec 8315 278 8316
subst 30494 30488 30474 30495 30492
subst 30479 30488 30486 30493 30496
subst 30479 30486 30480 30487 30497
subst 30479 30480 29727 30485 30498
refl 30475
law 30500
subst 30478 30474 29727 30499 30501
spec 8185 6292 8191
subst 30455 30475 30456 30502 30503
subst 30455 30456 30007 30473 30504
refl 30452
law 30506
subst 30454 30447 30007 30505 30507
+ 1 30449
= 30450 30509
refl 30448
law 30511
subst 30510 29344 29472 29572 30512
subst 30451 30452 30441 30508 30513
* 8182 8
+ 29541 8183
= 30515 30516
* 9312 8
* 9312 5
+ 30519 9313
= 30518 30520
all 30521
spec 74 2839 4789
spec 30522 1 30523
spec 30517 6292 30524
subst 30440 30448 30441 30514 30525
subst 30440 30441 30008 30446 30526
refl 30437
law 30528
subst 30439 30432 30008 30527 30529
+ 1 30434
= 30435 30531
refl 30433
law 30533
subst 30532 29922 29864 29960 30534
subst 30436 30437 30420 30530 30535
spec 29584 29921 29590
subst 30419 30433 30420 30536 30537
subst 30419 30420 30010 30431 30538
* 29535 27100
* 29537 443
= 30541 29582
refl 30540
law 30543
subst 30542 27100 29921 29983 30544
* 1 443
= 28182 30546
refl 27101
law 30548
subst 30547 443 29535 29619 30549
subst 30416 30540 30417 30545 30550
subst 30416 30417 30010 30539 30551
refl 27102
law 30553
subst 30415 27101 30010 30552 30554
subst 28184 30407 30011 30413 30555
subst 28184 30011 28845 30406 30556
subst 28184 28845 28191 30005 30557
subst 28184 28191 27103 28823 30558
mp 27104 28181 30559
mp 27099 4789 30560
intro 30561
gen 30562
mp 12330 12331 30563
intro 30564
dne 30565
mp 27068 4789 30566
intro 30567
gen 30568
mp 12330 12331 30569
intro 30570
dne 30571
mp 27036 4789 30572
intro 30573
gen 30574
mp 12330 12331 30575
intro 30576
dne 30577
intro 30578
intro 30579
intro 30580
gen 30581
gen 30582
gen 30583
gen 30584
gen 30585
mp 1950 27011 30586
intro 30587
mp 1459 4789 4789
intro 30589
intro 30590
mp 1461 4789 30591
intro 30592
dne 30593
spec 1357 127 4789
mp 1287 30595 4789
intro 30596
mp 1359 30594 30597
= 26262 127
= 26263 142
* 3915 523
= 30601 278
* 4988 302
= 30603 441
* 5027 288
= 30605 1
= 290 1371
imp 30607 89
all 30608
imp 30609 89
+ 1376 288
= 17 30611
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
imp 30610 30616
imp 30617 89
imp 30618 89
imp 1368 30619
imp 30620 89
imp 30621 89
imp 319 30622
imp 30623 89
imp 30624 89
all 30625
imp 30626 89
imp 30627 89
all 30628
imp 30629 89
= 3249 3127
imp 30631 89
all 30632
imp 30633 89
+ 3132 615
= 17 30635
imp 30636 89
all 30637
imp 30638 89
imp 30639 89
imp 30634 30640
imp 30641 89
imp 30642 89
imp 3124 30643
imp 30644 89
imp 30645 89
imp 319 30646
imp 30647 89
imp 30648 89
all 30649
imp 30650 89
imp 30651 89
all 30652
imp 30653 89
imp 3124 22870
imp 30655 89
imp 30656 89
imp 319 30657
imp 30658 89
imp 30659 89
all 30660
imp 30661 89
imp 30662 89
all 30663
imp 30664 89
imp 30665 16247
imp 30654 30666
= 440 368
imp 30668 89
all 30669
imp 30670 89
+ 373 127
= 17 30672
imp 30673 89
all 30674
imp 30675 89
imp 30676 89
imp 30671 30677
imp 30678 89
imp 30679 89
imp 362 30680
imp 30681 89
imp 30682 89
imp 319 30683
imp 30684 89
imp 30685 89
all 30686
imp 30687 89
imp 30688 89
all 30689
imp 30690 89
imp 30691 119
imp 12818 30692
all 30693
spec 1685 615 4789
spec 30694 441 30695
spec 30667 17 30696
mp 30630 30697 4789
mp 1396 30698 4789
refl 441
law 30700
subst 7591 441 17 30699 30701
* 6292 288
= 30703 127
= 3107 1407
imp 30705 89
all 30706
imp 30707 89
+ 1412 302
= 17 30709
imp 30710 89
all 30711
imp 30712 89
imp 30713 89
imp 30708 30714
imp 30715 89
imp 30716 89
imp 1404 30717
imp 30718 89
imp 30719 89
imp 319 30720
imp 30721 89
imp 30722 89
all 30723
imp 30724 89
imp 30725 89
all 30726
imp 30727 89
imp 1368 22756
imp 30729 89
imp 30730 89
imp 319 30731
imp 30732 89
imp 30733 89
all 30734
imp 30735 89
imp 30736 89
all 30737
imp 30738 89
= 441 1
imp 30739 30740
imp 30630 30741
imp 30665 119
imp 12735 30743
all 30744
spec 1685 288 4789
spec 30745 278 30746
spec 30742 5 30747
mp 30728 30748 4789
mp 1432 30749 4789
subst 5196 278 5 30750 8987
* 70 288
= 30752 127
= 1348 1745
imp 30754 89
all 30755
imp 30756 89
+ 1750 523
= 17 30758
imp 30759 89
all 30760
imp 30761 89
imp 30762 89
imp 30757 30763
imp 30764 89
imp 30765 89
imp 1742 30766
imp 30767 89
imp 30768 89
imp 319 30769
imp 30770 89
imp 30771 89
all 30772
imp 30773 89
imp 30774 89
all 30775
imp 30776 89
= 3107 407
imp 30778 89
all 30779
imp 30780 89
+ 412 302
= 17 30782
imp 30783 89
all 30784
imp 30785 89
imp 30786 89
imp 30781 30787
imp 30788 89
imp 30789 89
imp 401 30790
imp 30791 89
imp 30792 89
imp 319 30793
imp 30794 89
imp 30795 89
all 30796
imp 30797 89
imp 30798 89
all 30799
imp 30800 89
imp 12603 8080
imp 30801 30802
imp 1404 20361
imp 30804 89
imp 30805 89
imp 319 30806
imp 30807 89
imp 30808 89
all 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
imp 30814 119
imp 1432 30815
all 30816
spec 1685 523 4789
spec 30817 142 30818
spec 30803 1 30819
mp 30777 30820 4789
= 1360 11593
+ 1 302
= 7451 30823
= 142 302
imp 30824 30825
spec 16242 523 16243
spec 30826 288 30827
= 10882 1
= 1 11630
refl 11593
law 30831
subst 30830 11593 615 4789 30832
subst 30829 615 11593 30833 4789
mp 30822 30828 30834
subst 13556 127 523 30835 4789
mp 12445 30821 30836
subst 4236 142 1 30837 9910
subst 30753 1 142 30838 4789
subst 30704 5 278 30751 30839
subst 30606 17 441 30702 30840
intro 30841
mp 1434 4789 4789
intro 30843
intro 30844
mp 1436 4789 30845
intro 30846
dne 30847
mp 1434 30842 30848
intro 30849
mp 469 4789 4789
intro 30851
intro 30852
mp 1436 4789 30853
intro 30854
dne 30855
mp 469 30850 30856
intro 30857
mp 1437 4789 4789
intro 30859
intro 30860
mp 1439 4789 30861
intro 30862
dne 30863
mp 1437 30858 30864
intro 30865
mp 1432 4789 4789
intro 30867
intro 30868
mp 1439 4789 30869
intro 30870
dne 30871
mp 1432 30866 30872
intro 30873
mp 1440 4789 4789
intro 30875
intro 30876
mp 1442 4789 30877
intro 30878
dne 30879
mp 1440 30874 30880
intro 30881
mp 1396 4789 4789
intro 30883
intro 30884
mp 1442 4789 30885
intro 30886
dne 30887
mp 1396 30882 30888
intro 30889
mp 1443 4789 4789
intro 30891
intro 30892
mp 1445 4789 30893
intro 30894
dne 30895
mp 1443 30890 30896
intro 30897
mp 1361 4789 4789
intro 30899
intro 30900
mp 1445 4789 30901
intro 30902
dne 30903
mp 1361 30898 30904
intro 30905
mp 1446 30906 4789
mp 30604 4789 30907
intro 30908
gen 30909
mp 1448 4789 30910
intro 30911
dne 30912
mp 30602 4789 30913
intro 30914
gen 30915
mp 1451 4789 30916
intro 30917
dne 30918
mp 30600 4789 30919
intro 30920
gen 30921
mp 1454 4789 30922
intro 30923
dne 30924
mp 30599 4789 30925
intro 30926
gen 30927
mp 1457 30598 30928
intro 30929
dne 30930
intro 30931
intro 30932
intro 30933
intro 30934
intro 30935
gen 30936
gen 30937
gen 30938
gen 30939
gen 30940
gen 30941
gen 30942
mp 1698 30588 30943
intro 30944
imp 14074 20836
imp 30946 89
imp 30947 89
imp 319 30948
imp 30949 89
imp 30950 89
all 30951
imp 30952 89
imp 30953 89
all 30954
imp 30955 89
imp 14085 119
imp 30956 30957
all 30958
all 30959
imp 1685 30960
all 30961
imp 1585 119
imp 1526 30963
all 30964
all 30965
ind 1685
spec 1587 5 4789
mp 1526 30968 4789
subst 3927 51 1 26971 30969
intro 30970
intro 30971
gen 30972
gen 30973
mp 30966 30967 30974
= 17 795
imp 30976 89
imp 469 30977
imp 30978 89
imp 30979 89
all 30980
imp 20917 359
all 30982
all 30983
imp 30984 20936
imp 30985 89
imp 30986 89
imp 319 30987
imp 30988 89
imp 30989 89
all 30990
imp 30991 89
imp 30992 89
all 30993
imp 30994 89
= 5 1042
imp 30996 89
imp 13226 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 30995 31002
spec 1656 17 4789
spec 31003 5 31004
mp 30956 31005 4789
= 17 1042
imp 31007 89
imp 13226 31008
imp 31009 89
imp 31010 89
all 31011
imp 30984 20997
imp 31013 89
imp 31014 89
imp 319 31015
imp 31016 89
imp 31017 89
all 31018
imp 31019 89
imp 31020 89
all 31021
imp 31022 89
imp 18771 21012
imp 31024 89
imp 31025 89
imp 319 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
all 31032
imp 31033 89
= 5 27100
imp 31035 89
imp 12328 31036
imp 31037 89
imp 31038 89
all 31039
imp 31040 89
imp 31034 31041
spec 1656 127 4789
spec 31042 5 31043
mp 31023 31044 4789
= 14154 1
mp 31007 4789 4789
intro 31047
intro 31048
mp 31009 4789 31049
intro 31050
dne 31051
subst 3692 17 1042 31052 5038
= 14154 27100
imp 12328 3927
imp 650 31055
imp 12783 119
imp 2046 31057
all 31058
spec 31059 5 4789
spec 31056 1 31060
= 127 1039
imp 31062 89
imp 677 31063
mp 677 4789 4789
intro 31065
intro 31066
mp 31064 4789 31067
intro 31068
dne 31069
mp 677 31061 31070
mp 13226 4789 4789
intro 31072
intro 31073
mp 31009 4789 31074
intro 31075
dne 31076
mp 13226 31071 31077
refl 1039
law 31079
subst 31054 5 1 31078 31080
subst 31046 1042 17 31053 31081
mp 31062 4789 4789
intro 31083
intro 31084
mp 31064 4789 31085
intro 31086
dne 31087
subst 9582 1039 17 31082 31088
mp 21033 4789 31089
intro 31090
gen 31091
mp 31012 31045 31092
intro 31093
dne 31094
mp 37 4789 31095
intro 31096
gen 31097
mp 30981 31006 31098
intro 31099
dne 31100
intro 31101
intro 31102
gen 31103
gen 31104
intro 31105
gen 31106
mp 30962 30975 31107
mp 1686 30945 31108
intro 31109
imp 30981 89
= 127 1042
imp 31112 89
imp 13226 31113
imp 31114 89
imp 31115 89
all 31116
imp 31117 89
= 142 27100
imp 31119 89
imp 12328 31120
imp 31121 89
imp 31122 89
all 31123
imp 31124 89
spec 31123 1 4789
= 441 351
imp 31127 89
all 31128
imp 31129 89
imp 31130 89
imp 349 31131
imp 31132 89
imp 21181 31133
imp 436 31134
all 31135
all 31136
imp 31137 21205
imp 31138 89
imp 31139 89
imp 21174 31140
imp 31141 89
imp 31142 89
all 31143
imp 31144 89
spec 13224 17 4789
= 342 21228
imp 31147 89
all 31148
imp 31149 89
+ 21233 340
= 278 31151
imp 31152 89
all 31153
imp 31154 89
imp 31155 89
imp 31150 31156
imp 31157 89
imp 1215 31158
imp 1616 31159
all 31160
all 31161
imp 31162 21144
imp 31163 89
imp 31164 89
imp 21226 31165
imp 31166 89
spec 31143 5 4789
+ 5354 1
= 31169 21271
imp 31170 89
all 31171
imp 31172 89
+ 21276 5353
= 441 31174
imp 31175 89
all 31176
imp 31177 89
imp 31178 89
imp 31173 31179
imp 31180 89
imp 21269 31181
imp 21256 31182
= 342 21288
imp 31184 89
all 31185
imp 31186 89
+ 21293 340
= 523 31188
imp 31189 89
all 31190
imp 31191 89
imp 31192 89
imp 31187 31193
imp 31194 89
imp 1002 31195
imp 18768 31196
all 31197
spec 31198 5 4789
spec 31183 1 31199
mp 11273 31200 21320
mp 1215 31201 4789
intro 31202
intro 31203
gen 31204
gen 31205
mp 31162 4789 31206
mp 21143 31207 4789
intro 31208
mp 31164 21252 31209
intro 31210
mp 31167 31168 31211
intro 31212
mp 31145 31146 31213
intro 31214
mp 13226 4789 31215
+ 1621 1
= 31217 21338
imp 31218 89
all 31219
imp 31220 89
+ 21343 1620
= 127 31222
imp 31223 89
all 31224
imp 31225 89
imp 31226 89
imp 31221 31227
imp 31228 89
spec 21377 1042 21431
mp 21363 31230 4789
+ 444 1
= 31232 20000
imp 31233 89
all 31234
imp 31235 89
+ 20005 443
= 142 31237
imp 31238 89
all 31239
imp 31240 89
imp 31241 89
imp 31236 31242
imp 31243 89
imp 21453 31244
imp 21441 31245
imp 11273 31159
all 31247
spec 31248 142 4789
spec 31246 1 31249
mp 21437 31250 21472
mp 21143 31251 4789
mp 31229 31231 31252
mp 31112 31216 31253
intro 31254
mp 31115 31126 31255
intro 31256
mp 31125 4789 31257
intro 31258
gen 31259
mp 21145 21159 31260
intro 31261
dne 31262
intro 31263
mp 1602 4789 20782
intro 31265
dne 31266
mp 1600 31264 31267
intro 31268
mp 1247 4789 4789
intro 31270
intro 31271
mp 1602 4789 31272
intro 31273
dne 31274
mp 1247 31269 31275
intro 31276
mp 1603 4789 4789
intro 31278
intro 31279
mp 1605 4789 31280
intro 31281
dne 31282
mp 1603 31277 31283
intro 31284
mp 1605 4789 21510
intro 31286
dne 31287
mp 319 31285 31288
intro 31289
mp 1606 31290 4789
mp 31118 4789 31291
intro 31292
gen 31293
mp 1608 4789 31294
intro 31295
dne 31296
mp 31111 4789 31297
intro 31298
gen 31299
mp 1611 4789 31300
intro 31301
dne 31302
intro 31303
gen 31304
gen 31305
mp 1657 31110 31306
intro 31307
mp 1575 4789 19784
intro 31309
dne 31310
mp 1573 21538 31311
intro 31312
mp 717 4789 4789
intro 31314
intro 31315
mp 1575 4789 31316
intro 31317
dne 31318
mp 717 31313 31319
intro 31320
mp 1576 4789 4789
intro 31322
intro 31323
mp 1578 4789 31324
intro 31325
dne 31326
mp 1576 31321 31327
intro 31328
mp 1578 4789 21510
intro 31330
dne 31331
mp 319 31329 31332
intro 31333
mp 1579 31334 4789
mp 19313 4789 31335
intro 31336
gen 31337
mp 1581 4789 31338
intro 31339
dne 31340
mp 19312 4789 31341
intro 31342
gen 31343
mp 1584 4789 31344
intro 31345
dne 31346
intro 31347
gen 31348
mp 1588 31308 31349
intro 31350
imp 219 89
spec 1033 1 4789
spec 1032 5 31353
mp 31352 31354 4789
mp 201 4789 31355
intro 31356
dne 31357
intro 31358
gen 31359
gen 31360
mp 1561 31351 31361
intro 31362
* 55 51
= 31364 1
= 17706 5
+ 0 17
= 31367 17
= 31364 5
imp 19038 1475
imp 1321 1535
imp 31371 89
imp 31372 89
imp 19040 31373
imp 31374 89
imp 31375 89
all 31376
imp 31377 89
imp 31378 89
all 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
imp 15273 31387
imp 31388 89
imp 31370 31389
imp 31390 89
imp 31369 31391
imp 1646 31392
imp 729 31393
imp 1681 31394
imp 31368 31395
= 1477 127
= 403 0
imp 31398 89
all 31399
imp 31400 89
imp 31401 1475
= 2 142
imp 31403 89
all 31404
imp 31405 89
= 1477 523
imp 2022 1535
imp 31408 89
imp 31409 89
imp 31407 31410
imp 31411 89
imp 31412 89
all 31413
imp 31414 89
imp 31415 89
all 31416
imp 31417 89
imp 31418 89
all 31419
imp 31420 89
imp 31421 89
all 31422
imp 31423 89
imp 31406 31424
imp 31425 89
imp 31402 31426
imp 31427 89
imp 1528 31428
imp 469 31429
imp 1526 31430
imp 13535 31431
imp 31397 31432
all 31433
= 17701 142
imp 1528 19481
imp 13226 31436
imp 1526 31437
imp 1502 31438
imp 31435 31439
all 31440
all 31441
imp 19485 1475
imp 4560 1535
imp 31444 89
imp 31445 89
imp 19491 31446
imp 31447 89
imp 31448 89
all 31449
imp 31450 89
imp 31451 89
all 31452
imp 31453 89
imp 31454 89
all 31455
imp 31456 89
imp 31457 89
all 31458
imp 31459 89
imp 19490 31460
imp 31461 89
imp 31443 31462
imp 31463 89
imp 1528 31464
imp 469 31465
imp 1526 31466
imp 650 31467
imp 18980 31468
all 31469
all 31470
all 31471
imp 19150 1353
imp 1526 1438
imp 31474 89
imp 31475 89
imp 1396 31476
imp 31477 89
imp 31478 89
imp 19156 31479
imp 31480 89
imp 31481 89
all 31482
imp 31483 89
imp 31484 89
all 31485
imp 31486 89
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
all 31491
imp 31492 89
imp 19155 31493
imp 31494 89
imp 31473 31495
imp 31496 89
imp 1347 31497
imp 469 31498
imp 1526 31499
imp 1321 31500
imp 19040 31501
all 31502
all 31503
all 31504
all 31505
spec 26184 0 26185
spec 31506 51 31507
spec 31472 5 31508
spec 31442 1 31509
spec 31434 51 31510
spec 31396 1 31511
spec 3 5 4789
mp 31366 31512 31513
mp 1240 31514 4789
mp 729 31515 4789
mp 1240 31516 4789
* 252 51
= 31518 1
= 31518 52
refl 31364
law 31521
subst 31520 55 1 13831 31522
subst 31519 52 1 13876 31523
mp 31365 31517 31524
mp 19001 4789 31525
intro 31526
gen 31527
mp 1283 25978 31528
intro 31529
dne 31530
gen 31531
mp 1557 31363 31532
intro 31533
= 12086 5
imp 31535 89
all 31536
imp 31537 89
imp 31538 12404
imp 25277 31539
spec 12417 278 12418
spec 31540 441 31541
mp 1352 31542 4789
mp 1359 31543 30597
mp 12382 12383 31544
intro 31545
dne 31546
intro 31547
mp 1354 4789 31548
= 4164 288
imp 12783 12673
imp 31551 89
imp 31552 89
imp 432 31553
imp 31554 89
imp 31555 89
imp 4560 31556
imp 31557 89
imp 31558 89
imp 31550 31559
imp 31560 89
imp 31561 89
all 31562
imp 31563 89
imp 31564 89
all 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
spec 1456 127 4789
= 11601 302
= 1348 407
imp 31573 89
all 31574
imp 31575 89
+ 412 523
= 17 31577
imp 31578 89
all 31579
imp 31580 89
imp 31581 89
imp 31576 31582
imp 31583 89
imp 31584 89
imp 401 31585
imp 31586 89
imp 31587 89
imp 319 31588
imp 31589 89
imp 31590 89
all 31591
imp 31592 89
imp 31593 89
all 31594
imp 31595 89
imp 28463 89
imp 12328 31597
imp 31598 89
imp 31599 89
imp 1770 31600
imp 31601 89
imp 31602 89
imp 31596 31603
imp 31604 89
imp 31605 89
imp 31572 31606
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
imp 31611 89
all 31612
imp 31613 89
spec 31568 17 4789
= 4172 523
= 4526 1745
imp 31617 89
all 31618
imp 31619 89
+ 1750 441
= 17 31621
imp 31622 89
all 31623
imp 31624 89
imp 31625 89
imp 31620 31626
imp 31627 89
imp 31628 89
imp 1742 31629
imp 31630 89
imp 31631 89
imp 319 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
imp 31637 89
all 31638
imp 31639 89
imp 28455 89
imp 13226 31641
imp 31642 89
imp 31643 89
imp 1321 31644
imp 31645 89
imp 31646 89
imp 31640 31647
imp 31648 89
imp 31649 89
imp 31616 31650
imp 31651 89
imp 31652 89
all 31653
imp 31654 89
spec 31612 5 4789
spec 31653 1 4789
mp 1287 4789 4789
mp 1321 4789 4789
mp 1345 4789 4789
mp 1347 30851 4789
intro 31661
mp 1843 31660 31662
intro 31663
mp 1960 31659 31664
intro 31665
mp 1963 31658 31666
intro 31667
mp 1966 31657 31668
intro 31669
mp 31655 31656 31670
intro 31671
mp 31614 31615 31672
intro 31673
mp 31570 31571 31674
intro 31675
intro 31676
mp 1459 31549 31677
intro 31678
intro 31679
intro 31680
intro 31681
intro 31682
intro 31683
gen 31684
gen 31685
gen 31686
gen 31687
gen 31688
gen 31689
gen 31690
mp 1474 31534 31691
intro 31692
imp 1612 89
all 31694
imp 31695 89
imp 1284 31696
all 31697
imp 1585 89
all 31699
imp 31700 89
ind 1284
spec 31699 51 4789
mp 729 31703 4789
intro 31704
mp 31701 31702 31705
imp 14085 89
all 31707
imp 31708 89
spec 31707 58 4789
* 363 127
s 31711
+ 31712 1
= 31713 2583
imp 31714 89
all 31715
imp 31716 89
+ 2588 31711
= 17 31718
imp 31719 89
all 31720
imp 31721 89
imp 31722 89
imp 31717 31723
imp 31724 89
imp 31725 89
imp 14074 31726
imp 31727 89
imp 31728 89
imp 319 31729
imp 31730 89
imp 31731 89
all 31732
imp 31733 89
imp 31734 89
all 31735
imp 31736 89
imp 1646 31737
spec 1280 5 4789
spec 31738 1 31739
mp 1240 31740 4789
mp 1278 31710 31741
intro 31742
mp 31709 4789 31743
intro 31744
gen 31745
mp 1283 4789 31746
intro 31747
dne 31748
intro 31749
gen 31750
mp 31698 31706 31751
mp 1285 31693 31752
intro 31753
* 363 142
s 31755
+ 31756 1
= 31757 2583
imp 31758 89
all 31759
imp 31760 89
+ 2588 31755
= 17 31762
imp 31763 89
all 31764
imp 31765 89
imp 31766 89
imp 31761 31767
imp 31768 89
imp 31769 89
imp 14074 31770
imp 31771 89
imp 31772 89
imp 319 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
imp 31778 89
all 31779
imp 31780 89
* 442 278
s 31782
+ 31783 1
= 31784 20922
imp 31785 89
all 31786
imp 31787 89
+ 20927 31782
= 17 31789
imp 31790 89
all 31791
imp 31792 89
imp 31793 89
imp 31788 31794
imp 31795 89
imp 31796 89
imp 30984 31797
imp 31798 89
imp 31799 89
imp 319 31800
imp 31801 89
imp 31802 89
all 31803
imp 31804 89
imp 31805 89
all 31806
imp 31807 89
imp 31796 23281
imp 31809 89
imp 31810 89
all 31811
imp 31812 89
imp 31813 89
all 31814
* 271 17
spec 23300 31816 23301
* 524 441
s 31818
+ 31819 1
= 31820 4829
imp 31821 89
all 31822
imp 31823 89
+ 4834 31818
= 17 31825
imp 31826 89
all 31827
imp 31828 89
imp 31829 89
imp 31824 31830
imp 31831 89
imp 31832 89
imp 18771 31833
imp 31834 89
imp 31835 89
imp 319 31836
imp 31837 89
imp 31838 89
all 31839
imp 31840 89
imp 31841 89
all 31842
imp 31843 89
* 623 523
s 31845
+ 31846 1
= 31847 5570
imp 31848 89
all 31849
imp 31850 89
+ 5575 31845
= 17 31852
imp 31853 89
all 31854
imp 31855 89
imp 31856 89
imp 31851 31857
imp 31858 89
imp 31859 89
imp 18929 31860
imp 31861 89
imp 31862 89
imp 319 31863
imp 31864 89
imp 31865 89
all 31866
imp 31867 89
imp 31868 89
all 31869
imp 31870 89
= 278 351
imp 31872 89
all 31873
imp 31874 89
imp 31875 89
imp 349 31876
imp 31877 89
imp 21152 31878
imp 18768 31879
all 31880
all 31881
= 127 31825
imp 31883 89
all 31884
imp 31885 89
imp 31886 89
imp 31824 31887
imp 31888 89
imp 31889 89
imp 31882 31890
imp 31891 89
imp 31892 89
imp 23366 31893
imp 31894 89
imp 31895 89
all 31896
imp 31897 89
spec 31869 5 4789
spec 31896 1 4789
= 342 23422
imp 31901 89
all 31902
imp 31903 89
+ 23427 340
= 441 31905
imp 31906 89
all 31907
imp 31908 89
imp 31909 89
imp 31904 31910
imp 31911 89
spec 23469 58 23473
mp 23439 31913 23482
= 31169 20500
imp 31915 89
all 31916
imp 31917 89
+ 20505 5353
= 523 31919
imp 31920 89
all 31921
imp 31922 89
imp 31923 89
imp 31918 31924
imp 31925 89
imp 20695 31926
imp 12211 31927
= 342 23499
imp 31929 89
all 31930
imp 31931 89
+ 23504 340
= 302 31933
imp 31934 89
all 31935
imp 31936 89
imp 31937 89
imp 31932 31938
imp 31939 89
imp 1168 31940
imp 619 31941
all 31942
spec 31943 5 4789
spec 31928 1 31944
mp 436 31945 4789
mp 22055 31946 23677
mp 31912 31914 31947
intro 31948
mp 436 31949 23694
mp 358 4789 31950
intro 31951
* 6 17
s 31953
+ 31954 1
= 31955 23702
imp 31956 89
all 31957
imp 31958 89
+ 23707 31953
= 278 31960
imp 31961 89
all 31962
imp 31963 89
imp 31964 89
imp 31959 31965
imp 31966 89
+ 1296 1
= 31968 23718
imp 31969 89
all 31970
imp 31971 89
+ 23723 1295
= 278 31973
imp 31974 89
all 31975
imp 31976 89
imp 31977 89
imp 31972 31978
imp 31979 89
subst 31980 441 1 23872 4789
subst 31967 523 5 23716 31981
mp 358 4789 31982
intro 31983
mp 23420 31952 31984
intro 31985
dne 31986
intro 31987
intro 31988
gen 31989
gen 31990
mp 30984 4789 31991
mp 31796 31992 4789
intro 31993
mp 31799 23418 31994
intro 31995
mp 31802 31900 31996
intro 31997
mp 31898 31899 31998
intro 31999
intro 32000
mp 31809 4789 23896
intro 32002
dne 32003
mp 23280 32001 32004
intro 32005
mp 31796 4789 4789
intro 32007
intro 32008
mp 31809 4789 32009
intro 32010
dne 32011
mp 31796 32006 32012
intro 32013
mp 31810 32014 4789
mp 31871 4789 32015
intro 32016
gen 32017
mp 31812 4789 32018
intro 32019
dne 32020
mp 31844 4789 32021
intro 32022
gen 32023
mp 31815 31817 32024
intro 32025
dne 32026
intro 32027
mp 1230 4789 23926
intro 32029
dne 32030
mp 1149 32028 32031
intro 32032
mp 1228 4789 4789
intro 32034
intro 32035
mp 1230 4789 32036
intro 32037
dne 32038
mp 1228 32033 32039
intro 32040
mp 1231 4789 4789
intro 32042
intro 32043
mp 1233 4789 32044
intro 32045
dne 32046
mp 1231 32041 32047
intro 32048
mp 1233 4789 21510
intro 32050
dne 32051
mp 319 32049 32052
intro 32053
mp 1234 32054 4789
mp 31808 4789 32055
intro 32056
gen 32057
mp 1236 4789 32058
intro 32059
dne 32060
mp 31781 4789 32061
intro 32062
gen 32063
mp 1239 4789 32064
intro 32065
dne 32066
intro 32067
gen 32068
gen 32069
mp 1281 31754 32070
intro 32071
= 7 20542
imp 32073 89
all 32074
imp 32075 89
+ 20547 5
= 302 32077
imp 32078 89
all 32079
imp 32080 89
imp 32081 89
imp 32076 32082
imp 32083 89
imp 32084 89
all 32085
imp 1200 89
all 32087
imp 32088 89
= 615 332
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
imp 330 32094
imp 32095 89
imp 32096 89
all 32097
imp 32098 89
all 32099
spec 827 441 4789
spec 32100 278 32101
spec 32089 5 32102
* 402 302
s 32104
= 7 32105
imp 32106 89
all 32107
imp 32108 89
* 1 32105
+ 32110 5
= 288 32111
imp 32112 89
all 32113
imp 32114 89
imp 32115 89
imp 32109 32116
imp 32117 89
* 402 441
s 32119
= 184 32120
imp 32121 89
all 32122
imp 32123 89
* 1 32120
+ 32125 17
= 523 32126
imp 32127 89
all 32128
imp 32129 89
imp 32130 89
imp 32124 32131
imp 32132 89
= 7 32120
imp 32134 89
all 32135
imp 32136 89
+ 32125 5
= 523 32138
imp 32139 89
all 32140
imp 32141 89
imp 32142 89
imp 32137 32143
imp 32144 89
imp 32145 119
imp 32133 32146
* 363 523
s 32148
= 184 32149
imp 32150 89
all 32151
imp 32152 89
* 1 32149
+ 32154 17
= 302 32155
imp 32156 89
all 32157
imp 32158 89
imp 32159 89
imp 32153 32160
imp 32161 89
= 7 32149
imp 32163 89
all 32164
imp 32165 89
+ 32154 5
= 302 32167
imp 32168 89
all 32169
imp 32170 89
imp 32171 89
imp 32166 32172
imp 32173 89
imp 32174 119
imp 32162 32175
all 32176
* 271 302
s 32178
= 184 32179
imp 32180 89
all 32181
imp 32182 89
* 1 32179
+ 32184 17
= 288 32185
imp 32186 89
all 32187
imp 32188 89
imp 32189 89
imp 32183 32190
imp 32191 89
= 7 32179
imp 32193 89
all 32194
imp 32195 89
+ 32184 5
= 288 32197
imp 32198 89
all 32199
imp 32200 89
imp 32201 89
imp 32196 32202
imp 32203 89
imp 32204 119
imp 32192 32205
all 32206
all 32207
= 615 280
imp 32209 89
all 32210
imp 32211 89
imp 32212 89
imp 277 32213
imp 32214 89
= 615 1088
imp 32216 89
all 32217
imp 32218 89
imp 32219 89
imp 1087 32220
imp 32221 89
imp 32222 119
imp 32215 32223
all 32224
all 32225
all 32226
spec 1101 278 4789
spec 32227 142 32228
spec 32208 17 32229
spec 32177 1 32230
spec 32147 5 32231
imp 32118 32145
imp 1803 32233
imp 1153 23545
all 32235
spec 32236 17 4789
spec 32234 1 32237
mp 2137 32238 4789
mp 32084 32239 4789
mp 21269 32232 32240
mp 21404 32241 4789
subst 32118 1 5 32242 4789
mp 20555 4789 32243
intro 32244
gen 32245
mp 32086 32103 32246
intro 32247
dne 32248
intro 32249
intro 32250
intro 32251
gen 32252
gen 32253
gen 32254
gen 32255
gen 32256
gen 32257
gen 32258
mp 1225 32072 32259
intro 32260
imp 855 776
imp 737 32262
all 32263
+ 12091 1
= 32265 5
imp 32266 89
all 32267
imp 32268 89
imp 32269 89
imp 32264 32270
imp 32271 89
imp 32272 89
imp 737 32273
imp 32274 89
imp 32275 89
all 32276
+ 1997 1
= 32278 5
imp 32279 89
all 32280
imp 32281 89
imp 32282 89
imp 779 32283
imp 32284 89
imp 32285 89
imp 737 32286
imp 32287 89
imp 32288 89
all 32289
imp 32290 89
spec 789 128 4789
spec 32291 5 32292
imp 1200 339
imp 1616 32294
all 32295
all 32296
imp 32297 89
imp 1669 32298
imp 32299 89
imp 32300 89
all 32301
imp 32302 89
imp 32303 89
all 32304
imp 32305 89
imp 1168 1121
imp 1153 32307
all 32308
all 32309
imp 32310 89
all 32311
imp 24966 776
imp 737 32313
all 32314
imp 1200 1121
imp 1616 32316
all 32317
all 32318
imp 32319 89
all 32320
imp 32321 89
imp 12266 32322
imp 32315 32323
imp 737 32324
imp 23544 1121
imp 987 32326
all 32327
all 32328
imp 32329 89
all 32330
imp 32331 89
imp 31538 32332
imp 779 32333
imp 737 32334
all 32335
= 404 995
imp 32337 89
all 32338
imp 32339 89
imp 32340 89
imp 993 32341
imp 32342 89
imp 32343 1121
imp 987 32344
all 32345
all 32346
imp 32347 89
all 32348
imp 32349 89
imp 20592 32350
imp 779 32351
imp 737 32352
all 32353
all 32354
spec 1134 142 4789
spec 32355 127 32356
spec 32336 17 32357
spec 32325 1 32358
mp 737 32359 4789
mp 32264 32360 4789
= 297 12091
imp 32362 89
all 32363
imp 32364 89
= 1355 1997
imp 32366 89
all 32367
imp 32368 89
imp 32282 12266
imp 32369 32370
imp 123 31538
imp 12090 32372
all 32373
spec 140 142 4789
spec 32374 11559 32375
spec 32371 1 32376
= 11559 11559
spec 32363 5 4789
refl 11559
law 32380
mp 32378 32379 32381
intro 32382
mp 32365 32377 32383
mp 32269 32384 4789
mp 9581 32361 32385
imp 23544 339
imp 436 32387
all 32388
all 32389
imp 32390 89
imp 13523 32391
imp 32392 89
imp 32393 89
all 32394
imp 32395 89
imp 32396 89
all 32397
imp 32398 89
= 403 31712
imp 32400 89
all 32401
imp 32402 89
* 1 31712
+ 32404 142
= 5 32405
imp 32406 89
all 32407
imp 32408 89
imp 32409 89
imp 32403 32410
imp 32411 89
= 142 22048
imp 32413 89
all 32414
imp 32415 89
imp 32416 89
imp 22046 32417
imp 32418 89
= 127 22048
imp 32420 89
all 32421
imp 32422 89
imp 32423 89
imp 22046 32424
imp 32425 89
imp 32419 32426
imp 1616 32427
all 32428
all 32429
imp 32430 89
imp 32412 32431
imp 32432 89
imp 32433 89
all 32434
imp 24966 907
imp 737 32436
all 32437
imp 16133 973
imp 737 32439
all 32440
* 442 142
s 32442
= 184 32443
imp 32444 89
all 32445
imp 32446 89
* 1 32443
+ 32448 17
= 5 32449
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
imp 32447 32454
imp 32455 89
= 278 995
imp 32457 89
all 32458
imp 32459 89
imp 32460 89
imp 993 32461
imp 32462 89
imp 32463 1009
imp 436 32464
all 32465
all 32466
imp 32467 89
imp 32456 32468
imp 32469 89
imp 32470 89
all 32471
imp 32472 89
imp 772 32473
imp 32441 32474
imp 969 32475
imp 772 859
imp 737 32477
all 32478
= 5 21397
imp 32480 89
all 32481
imp 32482 89
imp 32483 89
imp 21396 32484
imp 32485 89
= 441 1161
imp 32487 89
all 32488
imp 32489 89
imp 32490 89
imp 1159 32491
imp 32492 89
= 127 1161
imp 32494 89
all 32495
imp 32496 89
imp 32497 89
imp 1159 32498
imp 32499 89
imp 32493 32500
imp 987 32501
all 32502
all 32503
imp 32504 89
imp 32486 32505
imp 32506 89
imp 32507 89
all 32508
imp 32509 89
imp 855 32510
imp 32479 32511
imp 851 32512
all 32513
spec 1025 1 4789
spec 1024 5 32515
spec 32514 127 32516
spec 32476 17 32517
mp 733 32518 4789
mp 32438 32519 4789
= 32278 17
imp 32521 89
all 32522
imp 32523 89
= 128 1997
imp 32525 89
all 32526
imp 32527 89
= 143 25121
imp 32529 89
all 32530
imp 32531 89
+ 25121 1
= 32533 5
imp 32534 89
all 32535
imp 32536 89
imp 32537 1106
imp 32532 32538
spec 14447 12091 14448
spec 32539 5 32540
+ 17 278
= 32542 12091
spec 32526 278 4789
spec 11514 278 11515
mp 32543 32544 32545
intro 32546
mp 32528 32541 32547
mp 32524 32548 4789
mp 132 32520 32549
= 4526 526
imp 32551 89
all 32552
imp 32553 89
+ 531 441
= 17 32555
imp 32556 89
all 32557
imp 32558 89
imp 32559 89
imp 32554 32560
imp 32561 89
imp 23567 339
imp 503 32563
all 32564
all 32565
imp 32566 89
imp 32562 32567
imp 32568 89
imp 32569 89
all 32570
imp 32571 89
imp 32572 89
all 32573
imp 32574 89
spec 32573 1 4789
imp 1200 32426
imp 1616 32577
all 32578
all 32579
imp 32580 89
imp 32412 32581
imp 32582 89
spec 32394 17 4789
mp 32412 4789 4789
= 278 20688
imp 32586 89
all 32587
imp 32588 89
imp 32589 89
imp 20687 32590
imp 32591 89
= 142 20688
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
imp 20687 32597
imp 32598 89
imp 32592 32599
imp 12137 32600
= 278 1161
imp 32602 89
all 32603
imp 32604 89
imp 32605 89
imp 1159 32606
imp 32607 89
imp 32493 32608
imp 503 32609
all 32610
spec 32611 5 4789
spec 32601 1 32612
mp 1616 32613 4789
* 271 288
s 32615
= 7 32616
imp 32617 89
all 32618
imp 32619 89
* 1 32616
+ 32621 5
= 615 32622
imp 32623 89
all 32624
imp 32625 89
imp 32626 89
imp 32620 32627
imp 32628 89
imp 32629 32592
imp 12137 32630
imp 23567 32493
imp 503 32632
all 32633
spec 32634 5 4789
spec 32631 1 32635
mp 1616 32636 4789
mp 1200 32637 4789
mp 32419 32614 32638
intro 32639
intro 32640
gen 32641
gen 32642
mp 32580 32585 32643
intro 32644
mp 32583 32584 32645
intro 32646
mp 32396 32576 32647
intro 32648
intro 32649
mp 32430 4789 4789
intro 32651
intro 32652
mp 32432 4789 32653
intro 32654
dne 32655
mp 32430 32650 32656
intro 32657
intro 32585
intro 32659
mp 32432 4789 32660
intro 32661
dne 32662
mp 32412 32658 32663
intro 32664
mp 32433 32665 4789
mp 32575 4789 32666
intro 32667
gen 32668
mp 32435 32550 32669
intro 32670
dne 32671
mp 32399 4789 32672
intro 32673
gen 32674
mp 32312 32386 32675
intro 32676
dne 32677
intro 32678
mp 32269 4789 4789
intro 32680
intro 32681
mp 32271 4789 32682
intro 32683
dne 32684
mp 32269 32679 32685
intro 32686
mp 32264 4789 4789
intro 32688
intro 32689
mp 32271 4789 32690
intro 32691
dne 32692
mp 32264 32687 32693
intro 32694
mp 32272 4789 4789
intro 32696
intro 32697
mp 32274 4789 32698
intro 32699
dne 32700
mp 32272 32695 32701
intro 32702
mp 737 4789 4789
intro 32704
intro 32705
mp 32274 4789 32706
intro 32707
dne 32708
mp 737 32703 32709
intro 32710
mp 32275 32711 4789
mp 32306 4789 32712
intro 32713
gen 32714
mp 32277 32293 32715
intro 32716
dne 32717
gen 32718
gen 32719
gen 32720
gen 32721
mp 1185 32261 32722
intro 32723
imp 1168 32426
imp 3970 32725
all 32726
all 32727
imp 32728 89
all 32729
imp 32730 89
imp 772 32731
all 32732
spec 32732 5 4789
mp 11806 32734 11983
intro 32735
= 184 402
imp 32737 89
all 32738
imp 32739 89
imp 32740 32725
all 32741
all 32742
imp 32743 89
all 32744
imp 32745 89
imp 914 32746
imp 32732 32747
all 32748
imp 714 1122
all 32750
all 32751
imp 32752 89
all 32753
imp 32754 89
imp 11935 32755
ind 32732
= 0 332
imp 32758 89
all 32759
imp 32760 89
imp 32761 89
imp 330 32762
imp 32763 89
imp 22055 32764
imp 714 32765
all 32766
all 32767
spec 32753 0 4789
mp 32768 32769 24127
intro 32770
intro 32771
mp 32756 32757 32772
mp 772 4789 4789
imp 1200 1009
imp 13961 32775
all 32776
all 32777
imp 32778 89
all 32779
imp 32780 89
imp 20695 89
all 32782
imp 1168 89
all 32784
imp 32785 89
= 288 332
imp 32787 89
all 32788
imp 32789 89
imp 32790 89
imp 330 32791
imp 32792 89
imp 32793 89
all 32794
imp 32795 89
all 32796
spec 827 278 4789
spec 32797 142 32798
spec 32786 5 32799
imp 23544 32500
imp 1244 32801
all 32802
all 32803
imp 32804 89
all 32805
imp 32806 89
= 5 22277
imp 32808 89
all 32809
imp 32810 89
imp 32811 89
imp 22275 32812
imp 32813 89
imp 32608 32500
imp 1153 32815
all 32816
all 32817
imp 32818 89
imp 32814 32819
imp 32820 89
imp 32821 89
all 32822
imp 24966 4037
imp 737 32824
all 32825
= 5 22375
imp 32827 89
all 32828
imp 32829 89
imp 32830 89
imp 22373 32831
imp 32832 89
= 441 1193
imp 32834 89
all 32835
imp 32836 89
imp 32837 89
imp 1191 32838
imp 32839 89
= 127 1193
imp 32841 89
all 32842
imp 32843 89
imp 32844 89
imp 1191 32845
imp 32846 89
imp 32840 32847
imp 1616 32848
all 32849
all 32850
imp 32851 89
imp 32833 32852
imp 32853 89
imp 32854 89
all 32855
imp 32856 89
imp 24966 32857
imp 32826 32858
imp 3596 32859
imp 772 5195
imp 737 32861
all 32862
= 5 20548
imp 32864 89
all 32865
imp 32866 89
imp 32867 89
imp 20546 32868
imp 32869 89
= 523 23537
imp 32871 89
all 32872
imp 32873 89
imp 32874 89
imp 23535 32875
imp 32876 89
= 127 23537
imp 32878 89
all 32879
imp 32880 89
imp 32881 89
imp 23535 32882
imp 32883 89
imp 32877 32884
imp 987 32885
all 32886
all 32887
imp 32888 89
imp 32870 32889
imp 32890 89
imp 32891 89
all 32892
imp 32893 89
imp 16133 32894
imp 32863 32895
imp 15334 32896
all 32897
= 302 995
imp 32899 89
all 32900
imp 32901 89
imp 32902 89
imp 993 32903
imp 32904 89
imp 32905 1009
imp 987 32906
all 32907
all 32908
imp 32909 89
imp 983 32910
imp 32911 89
imp 32912 89
all 32913
imp 32914 89
imp 772 32915
imp 976 32916
imp 969 32917
all 32918
all 32919
spec 1025 5 4789
spec 32920 127 32921
spec 32898 17 32922
spec 32860 1 32923
mp 851 32924 4789
= 8 523
imp 32926 89
all 32927
imp 32928 89
imp 32929 4037
imp 737 32930
spec 32931 1 4789
mp 737 32932 4789
imp 9581 123
imp 15238 32934
spec 140 1 4789
spec 139 127 32936
spec 32935 278 32937
mp 855 32938 4789
mp 4535 32939 4789
mp 16133 32933 32940
intro 32941
intro 32942
gen 32943
mp 862 32925 32944
= 12086 142
imp 32946 89
all 32947
imp 32948 89
imp 20592 123
imp 8696 32950
spec 139 441 32936
spec 32951 127 32952
imp 22524 22657
= 8 288
imp 32955 89
all 32956
imp 32957 89
imp 1200 32958
all 32959
= 8 615
imp 32961 89
all 32962
imp 32963 89
imp 32096 32964
all 32965
all 32966
spec 1030 441 4789
spec 32967 278 32968
spec 32960 17 32969
spec 32954 1 32970
mp 20695 32971 4789
mp 32929 32953 32972
mp 32949 32973 4789
mp 855 32945 32974
imp 23567 32847
imp 11273 32976
all 32977
all 32978
imp 32979 89
all 32980
imp 32981 89
spec 32980 1 4789
= 5 278
imp 32984 89
= 441 32197
imp 32986 89
all 32987
imp 32988 89
imp 32989 89
imp 32196 32990
imp 32991 89
= 142 32197
imp 32993 89
all 32994
imp 32995 89
imp 32996 89
imp 32196 32997
imp 32998 89
imp 32992 32999
imp 12085 33000
= 278 23537
imp 33002 89
all 33003
imp 33004 89
imp 33005 89
imp 23535 33006
imp 33007 89
imp 32877 33008
imp 436 33009
all 33010
spec 33011 5 4789
spec 33001 1 33012
mp 1153 33013 4789
* 271 615
s 33015
= 7 33016
imp 33017 89
all 33018
imp 33019 89
* 1 33016
+ 33021 5
= 404 33022
imp 33023 89
all 33024
imp 33025 89
imp 33026 89
imp 33020 33027
imp 33028 89
imp 33029 32992
imp 12085 33030
imp 23591 32877
imp 436 33032
all 33033
spec 33034 5 4789
spec 33031 1 33035
mp 1153 33036 4789
mp 23544 33037 4789
mp 32608 33014 33038
intro 33039
spec 23682 278 23683
spec 23689 278 23690
mp 1244 33042 4789
mp 15243 33041 33043
mp 32985 33044 4789
mp 1153 33040 33045
mp 32500 4789 33046
intro 33047
* 6 302
s 33049
= 184 33050
imp 33051 89
all 33052
imp 33053 89
* 1 33050
+ 33055 17
= 142 33056
imp 33057 89
all 33058
imp 33059 89
imp 33060 89
imp 33054 33061
imp 33062 89
subst 3711 5 278 4789 11430
* 442 288
s 33065
= 7 33066
imp 33067 89
all 33068
imp 33069 89
* 1 33066
+ 33071 5
= 615 33072
imp 33073 89
all 33074
imp 33075 89
imp 33076 89
imp 33070 33077
imp 33078 89
* 524 302
s 33080
= 7 33081
imp 33082 89
all 33083
imp 33084 89
* 1 33081
+ 33086 5
= 142 33087
imp 33088 89
all 33089
imp 33090 89
imp 33091 89
imp 33085 33092
imp 33093 89
= 403 33066
imp 33095 89
all 33096
imp 33097 89
+ 33071 142
= 615 33099
imp 33100 89
all 33101
imp 33102 89
imp 33103 89
imp 33098 33104
imp 33105 89
* 524 615
s 33107
= 364 33108
imp 33109 89
all 33110
imp 33111 89
* 1 33108
+ 33113 278
= 404 33114
imp 33115 89
all 33116
imp 33117 89
imp 33118 89
imp 33112 33119
imp 33120 89
= 7 33108
imp 33122 89
all 33123
imp 33124 89
+ 33113 5
= 404 33126
imp 33127 89
all 33128
imp 33129 89
imp 33130 89
imp 33125 33131
imp 33132 89
imp 33133 9582
imp 33121 33134
* 623 404
s 33136
= 184 33137
imp 33138 89
all 33139
imp 33140 89
* 1 33137
+ 33142 17
= 304 33143
imp 33144 89
all 33145
imp 33146 89
imp 33147 89
imp 33141 33148
imp 33149 89
= 7 33137
imp 33151 89
all 33152
imp 33153 89
+ 33142 5
= 304 33155
imp 33156 89
all 33157
imp 33158 89
imp 33159 89
imp 33154 33160
imp 33161 89
imp 33162 119
imp 33150 33163
all 33164
* 271 304
s 33166
= 184 33167
imp 33168 89
all 33169
imp 33170 89
* 1 33167
+ 33172 17
= 394 33173
imp 33174 89
all 33175
imp 33176 89
imp 33177 89
imp 33171 33178
imp 33179 89
= 7 33167
imp 33181 89
all 33182
imp 33183 89
+ 33172 5
= 394 33185
imp 33186 89
all 33187
imp 33188 89
imp 33189 89
imp 33184 33190
imp 33191 89
imp 33192 119
imp 33180 33193
all 33194
all 33195
= 1397 280
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
imp 277 33201
imp 33202 89
= 1397 1088
imp 33204 89
all 33205
imp 33206 89
imp 33207 89
imp 1087 33208
imp 33209 89
imp 33210 119
imp 33203 33211
all 33212
all 33213
all 33214
spec 1101 288 4789
spec 33215 302 33216
spec 33196 278 33217
spec 33165 127 33218
spec 33135 1 33219
mp 33106 33220 4789
mp 33079 33221 4789
subst 33094 127 1 33222 4789
intro 33223
* 6 615
s 33225
= 184 33226
imp 33227 89
all 33228
imp 33229 89
* 1 33226
+ 33231 17
= 404 33232
imp 33233 89
all 33234
imp 33235 89
imp 33236 89
imp 33230 33237
imp 33238 89
subst 5196 278 5 33064 8987
subst 33239 5 278 33240 4789
mp 33079 33224 33241
subst 33063 278 5 33064 33242
mp 32500 4789 33243
intro 33244
mp 32985 33048 33245
intro 33246
dne 33247
intro 33248
intro 33249
gen 33250
gen 33251
mp 32804 32983 33252
intro 33253
intro 33254
mp 32818 4789 4789
intro 33256
intro 33257
mp 32820 4789 33258
intro 33259
dne 33260
mp 32818 33255 33261
intro 33262
mp 32814 4789 4789
intro 33264
intro 33265
mp 32820 4789 33266
intro 33267
dne 33268
mp 32814 33263 33269
intro 33270
mp 32821 33271 4789
mp 32982 4789 33272
intro 33273
gen 33274
mp 32823 32975 33275
intro 33276
dne 33277
mp 32807 4789 33278
intro 33279
gen 33280
mp 32783 32800 33281
intro 33282
dne 33283
mp 32781 4789 33284
intro 33285
gen 33286
mp 32730 32774 33287
intro 33288
dne 33289
intro 33290
imp 201 123
imp 11964 33292
spec 139 208 32936
spec 33293 17 33294
spec 117 1 4789
mp 117 33295 33296
mp 914 33297 4789
mp 772 33291 33298
intro 33299
intro 33300
gen 33301
mp 32749 32773 33302
mp 32733 32736 33303
intro 33304
intro 33305
intro 33306
gen 33307
gen 33308
gen 33309
gen 33310
mp 1135 32724 33311
intro 33312
+ 946 5
= 33314 278
imp 33315 89
all 33316
imp 33317 89
imp 33318 89
imp 1087 33319
imp 33320 89
+ 946 17
= 33322 278
imp 33323 89
all 33324
imp 33325 89
imp 33326 89
imp 277 33327
imp 33328 89
* 22271 1
+ 33330 127
= 33331 441
imp 33332 89
all 33333
imp 33334 89
imp 33335 89
imp 22469 33336
imp 33337 89
+ 33330 5
= 33339 441
imp 33340 89
all 33341
imp 33342 89
imp 33343 89
imp 22528 33344
imp 33345 89
imp 33346 3927
imp 33338 33347
* 22369 1
+ 33349 17
= 33350 523
imp 33351 89
all 33352
imp 33353 89
imp 33354 89
imp 22373 33355
imp 33356 89
= 7 22369
imp 33358 89
all 33359
imp 33360 89
+ 33349 5
= 33362 523
imp 33363 89
all 33364
imp 33365 89
imp 33366 89
imp 33361 33367
imp 33368 89
imp 33369 119
imp 33357 33370
all 33371
= 1058 302
imp 33373 89
all 33374
imp 33375 89
imp 33376 89
imp 1057 33377
imp 33378 89
= 796 302
imp 33380 89
all 33381
imp 33382 89
imp 33383 89
imp 794 33384
imp 33385 89
imp 33386 119
imp 33379 33387
all 33388
all 33389
spec 1077 142 4789
spec 33390 325 33391
spec 33372 5 33392
spec 33348 1 33393
imp 22536 33346
* 989 1
+ 33396 5
= 33397 523
imp 33398 89
all 33399
imp 33400 89
imp 33401 89
imp 993 33402
imp 33403 89
imp 1002 33404
all 33405
= 302 332
imp 33407 89
all 33408
imp 33409 89
imp 33410 89
imp 330 33411
imp 33412 89
= 810 302
imp 33414 89
all 33415
imp 33416 89
imp 33417 89
imp 330 33418
imp 33419 89
imp 33413 33420
all 33421
all 33422
spec 1082 142 4789
spec 33423 127 33424
spec 33406 17 33425
spec 33395 5 33426
mp 287 33427 4789
mp 33329 33394 33428
spec 33395 1 33426
mp 1095 33430 4789
mp 33321 33429 33431
intro 33432
intro 33433
gen 33434
gen 33435
gen 33436
gen 33437
gen 33438
mp 1102 33313 33439
intro 33440
mp 330 4789 4789
intro 33442
intro 33443
mp 338 4789 33444
intro 33445
dne 33446
mp 330 4789 33447
mp 336 4789 4789
intro 33449
intro 33450
mp 338 4789 33451
intro 33452
dne 33453
spec 33324 1 4789
* 273 5
+ 33456 17
= 33457 1
subst 4236 142 332 4789 9910
= 33457 42
= 946 279
spec 66 326 4789
spec 33461 1 33462
refl 810
law 33464
subst 33460 809 331 33463 33465
subst 33458 332 142 33459 33466
mp 811 33455 33467
intro 33468
mp 33326 4789 33469
intro 33470
gen 33471
mp 335 33454 33472
intro 33473
dne 33474
mp 814 33448 33475
intro 33476
intro 33477
gen 33478
gen 33479
gen 33480
gen 33481
mp 1083 33441 33482
intro 33483
imp 1044 89
all 33485
+ 1039 17
= 1040 33487
= 7451 8563
imp 33489 26213
spec 16242 17 16243
spec 33490 1039 33491
+ 14154 142
= 33493 1
+ 27100 127
+ 14154 127
= 33495 33496
= 440 363
imp 33498 89
all 33499
imp 33500 89
+ 1620 127
= 33502 441
+ 27100 142
= 33504 441
imp 33505 219
imp 33503 33506
imp 24592 33507
+ 443 142
= 33509 523
+ 28580 278
= 33511 523
imp 33512 219
imp 33510 33513
imp 24690 33514
all 33515
= 4526 623
imp 33517 89
all 33518
imp 33519 89
+ 525 278
= 33521 302
+ 28424 17
= 33523 302
imp 33524 219
imp 33522 33525
imp 33520 33526
all 33527
all 33528
+ 624 127
= 33530 288
* 623 1
+ 33532 17
= 33533 288
imp 33534 219
imp 33531 33535
imp 25467 33536
all 33537
all 33538
all 33539
all 16173
spec 1052 278 4789
spec 33541 142 33542
spec 33540 17 33543
spec 33529 127 33544
spec 33516 1 33545
spec 33508 5 33546
mp 33501 33547 4789
mp 1044 33548 4789
mp 1041 33549 4789
mp 123 14357 33550
= 33493 441
= 33495 441
imp 33553 772
imp 33552 33554
imp 25119 33555
+ 443 278
= 33557 523
+ 28580 142
= 33559 523
imp 33560 219
imp 33558 33561
imp 25242 33562
all 33563
+ 525 441
= 33565 302
imp 33566 33525
imp 25368 33567
all 33568
all 33569
spec 33540 127 33543
spec 33570 17 33571
spec 33564 5 33572
spec 33556 1 33573
mp 1038 33574 4789
mp 1041 33575 4789
mp 1044 33576 4789
mp 219 33551 33577
subst 3711 5 1 33578 11430
subst 3568 1 5 33579 11205
refl 33487
law 33581
subst 33497 5 1 33580 33582
= 1 33502
refl 1043
law 33585
subst 33584 1043 278 4789 33586
subst 30740 1043 33487 33583 33587
subst 33494 278 33487 33588 4789
mp 33488 33492 33589
mp 21033 4789 33590
intro 33591
gen 33592
mp 33486 4789 33593
intro 33594
dne 33595
mp 37 4789 33596
intro 33597
gen 33598
mp 1061 4789 33599
intro 33600
dne 33601
intro 33602
mp 1069 4789 4789
intro 33604
intro 33605
mp 1071 4789 33606
intro 33607
dne 33608
mp 1069 33603 33609
intro 33610
mp 794 4789 4789
intro 33612
intro 33613
mp 1071 4789 33614
intro 33615
dne 33616
mp 794 33611 33617
intro 33618
mp 1072 33619 4789
intro 33620
mp 1062 4789 4789
intro 33622
intro 33623
mp 1064 4789 33624
intro 33625
dne 33626
mp 1062 33621 33627
intro 33628
intro 18220
intro 33630
mp 1064 4789 33631
intro 33632
dne 33633
mp 1057 33629 33634
intro 33635
mp 1065 33636 4789
intro 33637
intro 33638
gen 33639
gen 33640
gen 33641
gen 33642
mp 1078 33484 33643
intro 33644
s 33493
+ 33646 1
= 33647 33493
imp 33648 89
all 33649
imp 33650 89
spec 196 1040 4789
+ 33502 1
= 33653 33493
imp 33654 89
all 33655
imp 33656 89
= 33647 33502
imp 33658 89
all 33659
imp 33660 89
+ 19983 278
s 33662
+ 33663 1
+ 28200 142
= 33664 33665
imp 33666 89
all 33667
imp 33668 89
+ 33665 1
= 33670 5
imp 33671 89
all 33672
imp 33673 89
= 33664 5
imp 33675 89
all 33676
imp 33677 89
imp 33674 33678
imp 33669 33679
* 524 142
+ 33681 441
s 33682
+ 33683 1
= 33684 17
imp 33685 89
all 33686
imp 33687 89
= 33684 5
imp 33689 89
all 33690
imp 33691 89
imp 123 33692
imp 33688 33693
all 33694
s 1040
spec 140 33696 4789
spec 33695 1043 33697
spec 33680 1040 33698
+ 14154 363
+ 33700 1
= 33701 33502
imp 33702 89
all 33703
imp 33704 89
= 33647 33700
imp 33706 89
all 33707
imp 33708 89
+ 19983 442
= 33664 33710
imp 33711 89
all 33712
imp 33713 89
+ 33710 1
= 33715 5
imp 33716 89
all 33717
imp 33718 89
imp 33719 33678
imp 33714 33720
+ 1039 402
spec 33695 33722 33697
spec 33721 1043 33723
+ 14154 402
+ 33725 1
= 33726 33700
imp 33727 89
all 33728
imp 33729 89
= 33647 33725
imp 33731 89
all 33732
imp 33733 89
+ 19983 363
= 33664 33735
imp 33736 89
all 33737
imp 33738 89
+ 33735 1
= 33740 5
imp 33741 89
all 33742
imp 33743 89
imp 33744 33678
imp 33739 33745
+ 1039 271
spec 33695 33747 33697
spec 33746 33722 33748
= 33696 33747
= 33646 1
imp 33751 33678
spec 125 33696 4789
spec 33752 33747 33753
= 1 33725
addS 1039 127
law 33756
refl 33747
law 33758
subst 33755 33747 33696 33757 33759
mp 33750 33754 33760
mp 33734 33749 33761
+ 14154 1
= 33763 14154
imp 33764 89
all 33765
imp 33766 89
+ 19983 1
= 33768 19983
imp 33769 89
all 33770
imp 33771 89
+ 19983 5
= 33740 33773
imp 33774 89
all 33775
imp 33776 89
imp 9587 33777
imp 33772 33778
+ 33681 1
= 33780 33681
imp 33781 89
all 33782
imp 33783 89
+ 33681 17
+ 33785 1
+ 33681 5
= 33786 33787
imp 33788 89
all 33789
imp 33790 89
imp 123 33791
imp 33784 33792
all 33793
+ 23821 1
= 33795 127
imp 33796 89
all 33797
imp 33798 89
+ 23821 17
+ 33800 1
= 33801 150
imp 33802 89
all 33803
imp 33804 89
imp 123 33805
imp 33799 33806
all 33807
all 33808
spec 159 1039 4789
spec 33809 1039 33810
spec 33794 271 33811
spec 33779 402 33812
spec 107 1039 4789
mp 33767 33813 33814
mp 1038 33815 4789
mp 33730 33762 33816
mp 33709 33724 33817
+ 1620 1
= 33819 33502
imp 33820 89
all 33821
imp 33822 89
= 33701 1620
imp 33824 89
all 33825
imp 33826 89
= 33715 28200
imp 33828 89
all 33829
imp 33830 89
+ 28200 1
= 33832 5
imp 33833 89
all 33834
imp 33835 89
imp 33836 33719
imp 33831 33837
+ 33681 524
+ 33839 1
= 33840 17
imp 33841 89
all 33842
imp 33843 89
= 33840 5
imp 33845 89
all 33846
imp 33847 89
imp 123 33848
imp 33844 33849
all 33850
spec 140 33722 4789
spec 33851 1042 33852
spec 33838 1043 33853
* 363 183
+ 33855 1
= 33856 1620
imp 33857 89
all 33858
imp 33859 89
= 33701 33855
imp 33861 89
all 33862
imp 33863 89
* 442 271
= 33715 33865
imp 33866 89
all 33867
imp 33868 89
+ 33865 1
= 33870 5
imp 33871 89
all 33872
imp 33873 89
imp 33874 33719
imp 33869 33875
* 402 6
spec 33851 33877 33852
spec 33876 1042 33878
= 33722 33877
= 33700 1
imp 33881 33719
spec 125 33722 4789
spec 33882 33877 33883
= 1 33855
mulS 402 5
law 33886
refl 33877
law 33888
subst 33885 33877 33722 33887 33889
mp 33880 33884 33890
mp 33864 33879 33891
= 33870 443
imp 33893 89
all 33894
imp 33895 89
imp 11844 33896
imp 21441 33897
= 1348 524
imp 33899 89
all 33900
imp 33901 89
+ 27103 1
= 33903 525
imp 33904 89
all 33905
imp 33906 89
imp 123 33907
imp 33902 33908
all 33909
+ 22919 1
= 33911 163
imp 33912 89
all 33913
imp 33914 89
imp 123 33915
imp 19575 33916
all 33917
all 33918
spec 172 402 4789
spec 33919 402 33920
spec 33910 6 33921
spec 33898 1 33922
mp 21437 33923 21472
mp 201 33924 4789
mp 33860 33892 33925
mp 33827 33854 33926
= 1043 1043
spec 33821 17 4789
mp 33928 33929 33586
intro 33930
mp 33823 33927 33931
mp 33705 33818 33932
mp 33661 33699 33933
= 1043 1040
= 33502 1
imp 33936 33674
spec 125 1043 4789
spec 33937 1040 33938
= 1 33493
refl 1040
law 33941
subst 33940 1040 278 4789 33942
subst 33936 278 1040 33943 4789
mp 33935 33939 33944
mp 33657 33934 33945
mp 33651 33652 33946
intro 33947
mp 201 33948 31355
intro 33949
dne 33950
intro 33951
intro 33952
intro 33953
gen 33954
gen 33955
gen 33956
gen 33957
gen 33958
gen 33959
mp 1053 33645 33960
intro 33961
imp 3568 89
spec 224 5 22658
mp 219 33964 17933
imp 3927 136
spec 125 5 4789
spec 33966 1 33967
subst 3568 1 5 4789 11205
mp 119 33968 33969
mp 123 4789 33970
intro 33971
mp 33963 33965 33972
intro 33973
gen 33974
gen 33975
mp 1034 33962 33976
intro 33977
+ 5 331
= 33979 142
spec 15236 331 4789
* 5 273
+ 17 33982
= 33983 1
spec 7239 331 7240
subst 33984 332 142 33459 33985
mp 33980 33981 33986
intro 33987
mp 15238 4789 33988
intro 33989
gen 33990
mp 335 33454 33991
intro 33992
dne 33993
intro 33994
gen 33995
gen 33996
gen 33997
gen 33998
mp 1031 33978 33999
intro 34000
s 16197
* 34002 1
* 22271 17
s 34004
= 34003 34005
imp 34006 89
all 34007
imp 34008 89
imp 3883 34009
all 34010
imp 34011 89
all 34012
imp 219 859
imp 737 34014
all 34015
* 6 441
s 34017
* 34018 1
* 20485 17
s 34020
= 34019 34021
imp 34022 89
all 34023
imp 34024 89
imp 914 34025
all 34026
imp 34027 89
all 34028
imp 34029 89
imp 34016 34030
imp 851 34031
spec 931 17 4789
spec 34032 5 34033
mp 969 34034 4789
mp 976 34035 4789
= 5 22470
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
imp 22469 34041
imp 34042 89
imp 1168 32500
imp 1153 34044
all 34045
all 34046
imp 34047 89
imp 34043 34048
imp 34049 89
imp 34050 89
all 34051
imp 34052 89
s 33456
* 272 278
+ 34055 17
* 34054 34056
+ 278 34057
= 34058 280
imp 34059 89
all 34060
imp 34061 89
imp 34062 89
imp 277 34063
imp 34064 89
* 22369 127
s 34066
* 22368 523
+ 34068 142
* 34067 34069
+ 523 34070
= 34071 995
imp 34072 89
all 34073
imp 34074 89
imp 34075 89
imp 993 34076
imp 34077 89
imp 1002 34078
imp 987 34079
all 34080
all 34081
imp 34082 89
imp 34065 34083
imp 34084 89
s 809
* 325 142
+ 34087 5
* 34086 34088
+ 142 34089
spec 34051 34090 4789
= 25 272
imp 34092 89
all 34093
imp 34094 89
imp 136 23688
spec 190 5 4789
spec 34096 325 34097
= 143 272
imp 34099 89
all 34100
imp 34101 89
imp 9581 136
imp 16129 34103
spec 11969 127 11970
spec 34104 325 34105
mp 4525 34106 4789
+ 22221 1
= 34108 272
imp 34109 89
all 34110
imp 34111 89
= 143 22221
imp 34113 89
all 34114
imp 34115 89
* 51 278
= 297 34117
imp 34118 89
all 34119
imp 34120 89
+ 34117 1
= 34122 5
imp 34123 89
all 34124
imp 34125 89
imp 34126 9581
imp 34121 34127
spec 12269 19717 12270
spec 34128 325 34129
= 127 19717
spec 17805 19717 17806
= 1 22221
spec 56 127 4789
refl 19717
law 34135
subst 34133 19717 127 34134 34136
mp 34131 34132 34137
mp 34116 34130 34138
= 34122 1039
imp 34140 89
all 34141
imp 34142 89
imp 9581 34143
imp 16085 34144
= 246 363
imp 34146 89
all 34147
imp 34148 89
+ 19688 1
= 34150 1620
imp 34151 89
all 34152
imp 34153 89
imp 123 34154
imp 34149 34155
all 34156
= 34150 163
imp 34158 89
all 34159
imp 34160 89
imp 123 34161
imp 969 34162
all 34163
all 34164
spec 172 51 4789
spec 34165 183 34166
spec 34157 127 34167
spec 34145 127 34168
mp 16081 34169 26986
spec 107 127 4789
mp 25631 34170 34171
mp 34112 34139 34172
mp 34102 34107 34173
mp 34095 34098 34174
mp 277 4789 34175
* 1 34088
+ 34177 142
* 34178 326
+ 34179 5
= 34090 34180
spec 34060 34178 4789
s 946
* 34183 34056
+ 278 34184
* 1 34056
+ 34186 278
* 34187 273
+ 34188 17
= 34185 34189
s 33330
* 22270 441
+ 34192 5
* 34191 34193
+ 441 34194
* 1 34193
+ 34196 441
* 34197 22271
+ 34198 5
= 34195 34199
all 34200
s 33349
* 22368 17
+ 34203 5
* 34202 34204
+ 17 34205
* 1 34204
+ 34207 17
* 34208 22369
+ 34209 5
= 34206 34210
all 34211
all 34212
spec 944 325 4789
spec 34213 142 34214
spec 34201 5 34215
spec 34190 1 34216
mp 34181 34182 34217
intro 34218
mp 34062 34176 34219
intro 34220
mp 34065 4789 34221
= 33396 34070
imp 34223 89
all 34224
imp 34225 89
* 20542 1
= 34227 5
imp 34228 89
all 34229
imp 34230 89
= 22779 20548
imp 34232 89
all 34233
imp 34234 89
imp 34235 89
imp 20546 34236
imp 34237 89
imp 34231 34238
imp 20555 34239
+ 34192 127
* 34005 34241
= 184 32105
imp 34243 89
all 34244
imp 34245 89
+ 32110 17
= 288 34247
imp 34248 89
all 34249
imp 34250 89
imp 34251 89
imp 34246 34252
imp 34253 89
* 32105 1
= 34255 5
imp 34256 89
all 34257
imp 34258 89
+ 288 5
= 34260 34247
imp 34261 89
all 34262
imp 34263 89
imp 34264 89
imp 34246 34265
imp 34266 89
imp 34259 34267
imp 34254 34268
all 34269
= 184 32616
imp 34271 89
all 34272
imp 34273 89
+ 32621 17
= 615 34275
imp 34276 89
all 34277
imp 34278 89
imp 34279 89
imp 34274 34280
imp 34281 89
* 32616 1
= 34283 5
imp 34284 89
all 34285
imp 34286 89
+ 615 5
= 34288 34275
imp 34289 89
all 34290
imp 34291 89
imp 34292 89
imp 34274 34293
imp 34294 89
imp 34287 34295
imp 34282 34296
all 34297
all 34298
= 404 280
imp 34300 89
all 34301
imp 34302 89
imp 34303 89
imp 277 34304
imp 34305 89
+ 404 5
= 34307 280
imp 34308 89
all 34309
imp 34310 89
imp 34311 89
imp 277 34312
imp 34313 89
imp 950 34314
imp 34306 34315
all 34316
all 34317
all 34318
spec 964 441 4789
spec 34319 278 34320
spec 34299 5 34321
spec 34270 1 34322
spec 34240 34242 34323
mp 1002 34324 4789
= 33396 34067
imp 34326 89
all 34327
imp 34328 89
* 442 523
s 34330
* 34331 142
s 34332
= 34227 34333
imp 34334 89
all 34335
imp 34336 89
* 34333 5
= 34227 34338
imp 34339 89
all 34340
imp 34341 89
imp 34337 34342
= 34255 17
imp 34344 89
all 34345
imp 34346 89
= 34255 69
imp 34348 89
all 34349
imp 34350 89
imp 34347 34351
all 34352
spec 757 34002 4789
spec 34353 34005 34354
spec 34343 34241 34355
* 6 523
s 34357
* 34358 1
= 34359 34333
imp 34360 89
all 34361
imp 34362 89
imp 2372 34363
spec 34364 5 4789
mp 987 34365 4789
mp 34329 34356 34366
mp 34226 34325 34367
intro 34368
intro 34369
gen 34370
gen 34371
mp 34082 34222 34372
intro 34373
mp 34085 34091 34374
intro 34375
mp 34053 4789 34376
intro 34377
gen 34378
mp 34013 34036 34379
intro 34380
dne 34381
intro 34382
intro 34383
intro 34384
gen 34385
gen 34386
gen 34387
gen 34388
mp 1026 34001 34389
intro 34390
mp 277 4789 4789
intro 34392
intro 34393
mp 286 4789 34394
intro 34395
dne 34396
mp 277 4789 34397
mp 284 4789 4789
intro 34399
intro 34400
mp 286 4789 34401
intro 34402
dne 34403
= 12143 22470
imp 34405 89
all 34406
imp 34407 89
= 33330 17
imp 34409 89
all 34410
+ 22374 142
= 1710 34412
imp 34413 89
all 34414
imp 34415 89
* 8 22271
+ 34417 127
= 12143 34418
spec 34414 8 4789
* 18 22369
+ 34421 142
= 8563 34422
* 5 22271
+ 34424 127
subst 7591 441 34425 4789 30701
* 17 22369
+ 34427 142
+ 34428 1
= 34429 34422
* 22369 5
= 1 34431
refl 33330
law 34433
subst 34432 33330 17 4789 34434
subst 3692 17 33330 34435 5038
+ 34428 34431
= 34437 1
* 1 6263
+ 2269 127
+ 28832 34440
+ 5 34441
+ 6292 34442
+ 34439 34443
+ 1 34444
= 1 34422
= 34422 1
+ 28832 2269
+ 5 34448
+ 6292 34449
+ 34439 34450
+ 1 34451
+ 34452 127
+ 28851 16892
+ 17 34454
+ 2839 34455
+ 30006 34456
+ 5 34457
+ 34458 142
= 34459 1
+ 34451 127
+ 1 34461
+ 34457 142
+ 5 34463
= 34464 8
= 34463 1
+ 34450 127
+ 34439 34467
+ 34456 142
+ 30006 34469
+ 30006 1
= 34470 34471
= 34469 1
+ 34449 127
+ 6292 34474
+ 34455 142
+ 2839 34476
+ 2839 1
= 34477 34478
= 34476 1
+ 34448 127
+ 5 34481
+ 34454 142
+ 17 34483
= 34484 25
+ 34454 1
+ 16892 1
+ 28851 34487
= 34486 34488
+ 28983 5
+ 34490 1
+ 28983 8
= 34491 34492
all 34493
spec 23 28832 4789
spec 34494 2269 34495
spec 34489 127 34496
refl 34482
law 34498
subst 34485 34481 34441 34497 34499
+ 34455 1
+ 17 34486
= 34501 34502
spec 13721 34448 13722
spec 34503 127 34504
subst 34480 34482 34442 34500 34505
refl 34475
law 34507
subst 34479 34474 34442 34506 34508
+ 34456 1
+ 2839 34501
= 34510 34511
+ 8182 5
+ 34513 1
+ 8182 8
= 34514 34515
all 34516
spec 23 6292 4789
spec 34517 34449 34518
spec 34512 127 34519
subst 34473 34475 34443 34509 34520
refl 34468
law 34522
subst 34472 34467 34443 34521 34523
+ 34457 1
+ 30006 34510
= 34525 34526
+ 30012 5
+ 34528 1
+ 30012 8
= 34529 34530
all 34531
spec 23 34439 4789
spec 34532 34450 34533
spec 34527 127 34534
subst 34466 34468 34444 34524 34535
refl 34462
law 34537
subst 34465 34461 34444 34536 34538
+ 34458 1
+ 5 34525
= 34540 34541
spec 23 1 4789
spec 22 34451 34543
spec 34542 127 34544
subst 34460 34462 34445 34539 34545
= 34422 7451
= 34421 1
+ 6263 278
+ 51 34549
* 13 34550
+ 14788 441
+ 51 34552
* 8162 34553
= 34554 1
+ 34439 6292
+ 1 34556
+ 34557 34449
+ 30006 2839
+ 5 34559
+ 34560 34455
= 34561 1
+ 34556 34449
+ 1 34563
+ 34559 34455
+ 5 34565
= 34566 8
+ 34559 1
+ 30006 34478
= 34568 34569
spec 34532 6292 34533
spec 34570 34449 34571
refl 34564
law 34573
subst 34567 34563 34451 34572 34574
+ 34560 1
+ 5 34568
= 34576 34577
spec 22 34556 34543
spec 34578 34449 34579
subst 34562 34564 34452 34575 34580
* 1 34550
* 5 34550
+ 34582 34583
* 5 34553
* 17 34553
+ 34585 34586
= 34587 1
+ 34557 34583
+ 34560 34586
= 34590 34576
= 34586 1
* 5 34549
+ 13858 34593
* 17 34552
+ 14500 34595
= 34596 1
+ 5 34593
+ 17 34595
= 34599 25
+ 14788 1
* 17 34601
+ 28851 70
= 34602 34603
spec 29956 6263 29957
spec 34604 278 34605
refl 34598
law 34607
subst 34600 34593 34448 34606 34608
+ 1 34595
= 34596 34610
refl 34594
law 34612
subst 34611 13858 5 11207 34613
subst 34597 34598 34449 34609 34614
* 17 246
+ 14500 70
= 34616 34617
spec 29956 51 29957
spec 34618 34549 34619
subst 34592 34594 34449 34615 34620
refl 34589
law 34622
subst 34591 34583 34449 34621 34623
+ 1 34586
= 34587 34625
= 34585 1
* 1 34549
+ 52 34628
* 5 34552
+ 13858 34630
= 34631 1
+ 1 34628
+ 5 34630
= 34634 8
* 5 34601
+ 30006 59
= 34636 34637
spec 73 6263 13868
spec 34638 278 34639
refl 34633
law 34641
subst 34635 34628 34556 34640 34642
+ 1 34630
= 34631 34644
refl 34629
law 34646
subst 34645 52 1 13876 34647
subst 34632 34633 34557 34643 34648
spec 13883 34549 13884
subst 34627 34629 34557 34649 34650
refl 34584
law 34652
subst 34626 34582 34557 34651 34653
subst 34588 34589 34558 34624 34654
* 8162 1
+ 59 70
= 34656 34657
spec 80 1 4789
spec 79 5 34659
spec 34658 34550 34660
subst 34555 34584 34558 34655 34661
subst 34555 34558 34452 34581 34662
* 13 22271
* 8162 22369
= 34665 34656
= 22369 1
+ 34549 51
+ 34552 51
= 34669 1
+ 6263 7970
+ 14788 246
+ 51 34601
= 34672 34673
+ 8096 8
+ 8096 1
+ 5 34676
= 34675 34677
all 34678
spec 34 6263 4789
spec 34679 51 34680
spec 34674 278 34681
+ 6263 7978
+ 14788 27944
= 34684 34601
refl 34683
law 34686
subst 34685 7978 7970 28059 34687
+ 34552 1
+ 14788 1355
= 34689 34690
+ 8096 5
+ 34692 1
= 34693 34675
all 34694
spec 23 6263 4789
spec 34695 278 34696
spec 34691 51 34697
subst 34670 34683 34671 34688 34698
subst 34670 34671 34550 34682 34699
s 34549
= 1 34669
+ 34549 0
s 34703
+ 34552 0
s 34705
= 34706 208
add0 34549
law 34708
refl 34704
law 34710
subst 34707 34703 34549 34709 34711
addS 34549 0
law 34713
subst 34670 34704 34701 34712 34714
refl 34668
law 34716
subst 34702 34668 34701 34715 34717
= 22369 208
= 22368 1
* 7436 278
* 7970 441
= 34722 1
+ 278 6263
spec 17323 6263 17324
+ 34117 6263
* 51 441
+ 34727 14788
+ 1 14788
= 34728 34729
spec 56 278 4789
refl 34726
law 34732
subst 34730 34117 278 34731 34733
= 29963 29965
spec 13842 142 13843
spec 34735 278 34736
subst 34723 34726 34724 34734 34737
subst 34723 34724 34549 34725 34738
= 22368 8297
refl 22270
law 34741
subst 34740 402 7436 8053 34742
subst 34720 34721 34549 34739 34743
refl 22271
law 34745
subst 34719 22270 34549 34744 34746
subst 34667 34701 34668 34718 34747
subst 34667 34668 34550 34700 34748
refl 34664
law 34750
subst 34666 22271 34550 34749 34751
= 34421 22374
refl 34417
law 34754
subst 34753 8 13 8385 34755
subst 34548 34664 34551 34752 34756
subst 34548 34551 34452 34663 34757
refl 34418
law 34759
subst 34547 34417 34452 34758 34760
subst 34447 34453 34445 34546 34761
subst 34446 34418 34445 34762 34760
+ 34442 34557
+ 16892 142
+ 28851 34765
+ 17 34766
+ 34767 34560
= 34768 1
+ 6292 34441
+ 34439 34770
+ 1 34771
+ 5 34772
+ 2839 34766
+ 30006 34774
+ 5 34775
+ 17 34776
= 34777 1
+ 5 34771
+ 1 34779
+ 17 34775
+ 5 34781
= 34782 8
= 34781 1
+ 5 34770
+ 34439 34785
+ 17 34774
+ 30006 34787
= 34788 34471
+ 17 34478
+ 2839 25
= 34790 34791
spec 13708 6292 13709
spec 34792 34441 34793
refl 34786
law 34795
subst 34789 34785 34443 34794 34796
+ 17 34471
+ 30006 25
= 34798 34799
spec 13708 34439 13709
spec 34800 34770 34801
subst 34784 34786 34444 34797 34802
refl 34780
law 34804
subst 34783 34779 34444 34803 34805
spec 13708 1 13709
spec 32 34771 34807
subst 34778 34780 34445 34806 34808
+ 34441 34557
+ 5 34810
+ 34766 34560
+ 17 34812
= 34813 25
= 34812 1
+ 6292 34440
+ 34439 34816
+ 1 34817
+ 28832 34818
+ 2839 34765
+ 30006 34820
+ 5 34821
+ 28851 34822
= 34823 1
+ 28832 34817
+ 1 34825
+ 28851 34821
+ 5 34827
= 34828 8
= 34827 1
+ 28832 34816
+ 34439 34831
+ 28851 34820
+ 30006 34833
= 34834 34471
+ 28851 34478
+ 28851 1
+ 2839 34837
= 34836 34838
+ 28983 1
+ 5 34840
= 34492 34841
all 34842
spec 34 28832 4789
spec 34843 6292 34844
spec 34839 34440 34845
refl 34832
law 34847
subst 34835 34831 34770 34846 34848
+ 28851 34471
+ 30006 34837
= 34850 34851
spec 34843 34439 34844
spec 34852 34816 34853
subst 34830 34832 34771 34849 34854
refl 34826
law 34856
subst 34829 34825 34771 34855 34857
+ 28851 8
+ 5 34837
= 34859 34860
spec 34843 1 34844
spec 34861 34817 34862
subst 34824 34826 34772 34858 34863
+ 34440 34557
+ 28832 34865
+ 34765 34560
+ 28851 34867
= 34868 34837
= 34867 1
+ 6292 127
+ 34439 34871
+ 1 34872
+ 2269 34873
+ 2839 142
+ 30006 34875
+ 5 34876
+ 16892 34877
= 34878 1
+ 2269 34872
+ 1 34880
+ 16892 34876
+ 5 34882
= 34883 8
= 34882 1
+ 2269 34871
+ 34439 34886
+ 16892 34875
+ 30006 34888
= 34889 34471
+ 16892 34478
+ 2839 34487
= 34891 34892
+ 10265 8
+ 5 28323
= 34894 34895
all 34896
spec 34 2269 4789
spec 34897 6292 34898
spec 34893 127 34899
refl 34887
law 34901
subst 34890 34886 34816 34900 34902
+ 16892 34471
+ 30006 34487
= 34904 34905
spec 34897 34439 34898
spec 34906 34871 34907
subst 34885 34887 34817 34903 34908
refl 34881
law 34910
subst 34884 34880 34817 34909 34911
+ 16892 8
+ 5 34487
= 34913 34914
spec 34897 1 34898
spec 34915 34872 34916
subst 34879 34881 34818 34912 34917
+ 127 34557
+ 2269 34919
+ 142 34560
+ 16892 34921
= 34922 34487
= 34921 1
+ 127 34556
+ 1 34925
+ 142 34559
+ 5 34927
= 34928 8
= 34927 1
+ 127 6292
+ 34439 34931
+ 142 2839
+ 30006 34933
= 34934 34471
spec 7452 6292 7453
refl 34932
law 34937
subst 34935 34931 34871 34936 34938
+ 142 34471
+ 30006 143
= 34940 34941
spec 13763 34439 13764
spec 34942 6292 34943
subst 34930 34932 34872 34939 34944
refl 34926
law 34946
subst 34929 34925 34872 34945 34947
spec 13763 1 13764
spec 11545 34556 34949
subst 34924 34926 34873 34948 34950
refl 34920
law 34952
subst 34923 34919 34873 34951 34953
+ 34765 1
+ 16892 143
= 34955 34956
+ 10265 5
+ 34958 1
= 34959 34894
all 34960
spec 23 2269 4789
spec 34961 127 34962
spec 34957 34557 34963
subst 34870 34920 34874 34954 34964
subst 34870 34874 34818 34918 34965
refl 34866
law 34967
subst 34869 34865 34818 34966 34968
+ 34766 1
+ 28851 34955
= 34970 34971
spec 34494 34440 34495
spec 34972 34557 34973
subst 34815 34866 34819 34969 34974
subst 34815 34819 34772 34864 34975
refl 34811
law 34977
subst 34814 34810 34772 34976 34978
+ 34767 1
+ 17 34970
= 34980 34981
spec 13721 34441 13722
spec 34982 34557 34983
subst 34769 34811 34773 34979 34984
subst 34769 34773 34445 34809 34985
+ 34442 33330
+ 34767 34431
= 34988 34980
= 34431 1
* 34550 1
* 34553 5
= 34992 1
* 34549 1
+ 55 34994
* 34552 5
+ 252 34996
= 34997 1
+ 1 34994
+ 5 34996
= 35000 8
= 34996 1
+ 6280 3788
* 14788 5
+ 35004 6304
= 35005 1
+ 34439 3788
+ 30006 6304
= 35008 34471
refl 35007
law 35010
subst 35009 3788 6292 29353 35011
= 35005 17953
= 35004 1
* 142 6292
* 278 2839
= 35016 1
* 9981 278
* 2269 1
* 5 3788
= 35019 35020
spec 85 142 8302
spec 35021 278 35022
* 3821 278
* 3786 441
= 35025 8297
refl 35024
law 35027
subst 35026 3821 9981 13805 35028
= 1 35025
spec 6308 1 6309
spec 6285 278 35031
subst 35030 35024 35015 35032 35028
subst 35017 35024 35018 35029 35033
subst 35017 35018 34439 35023 35034
* 278 6304
= 35036 3788
refl 6281
law 35038
subst 35037 3788 6292 29353 35039
spec 30177 1 30178
subst 35014 6281 35015 35040 35041
subst 35014 35015 34439 35035 35042
refl 35003
law 35044
subst 35013 6280 34439 35043 35045
subst 35006 35007 34556 35012 35046
* 34552 1
+ 30175 5207
= 35048 35049
* 34692 1
+ 30201 59
= 35051 35052
all 35053
spec 80 6263 4789
spec 35054 278 35055
spec 35050 1 35056
subst 35002 35003 34556 35047 35057
refl 34999
law 35059
subst 35001 34994 34556 35058 35060
+ 1 34996
= 34997 35062
refl 34995
law 35064
subst 35063 55 1 13831 35065
subst 34998 34999 34557 35061 35066
* 34553 1
+ 55 35048
= 35068 35069
spec 13842 34549 13843
spec 35070 1 35071
subst 34993 34995 34557 35067 35072
= 34431 64
subst 35074 22271 34550 34749 34434
subst 34990 34991 34557 35073 35075
refl 34987
law 35077
subst 34989 33330 34557 35076 35078
+ 1 34431
= 34437 35080
= 34428 1
= 34428 7451
= 34427 1
= 34427 70
refl 34424
law 35086
subst 35085 22271 34550 34749 35087
subst 35084 34583 34449 34621 35088
refl 34425
law 35090
subst 35083 34424 34449 35089 35091
subst 35082 34474 34442 34506 35092
+ 34425 33330
refl 35094
law 35095
subst 35081 34425 34442 35093 35096
subst 34438 34987 34764 35079 35097
subst 34438 34764 34445 34986 35098
subst 34438 34445 34418 34763 35099
subst 34430 33330 17 34436 35100
subst 34423 34425 441 34426 35101
mp 34419 34420 35102
intro 35103
mp 34416 4789 35104
intro 35105
gen 35106
mp 34411 4789 35107
intro 35108
dne 35109
mp 34408 4789 35110
intro 35111
gen 35112
mp 283 34404 35113
intro 35114
dne 35115
mp 955 34398 35116
intro 35117
intro 35118
intro 35119
gen 35120
gen 35121
gen 35122
gen 35123
gen 35124
mp 965 34391 35125
intro 35126
* 1136 3916
+ 127 35128
= 35129 1
* 17 4474
* 1 35131
+ 17 4057
+ 5 35133
+ 35132 35134
+ 9485 35135
+ 10143 35136
+ 64 35137
* 5 3916
+ 35139 127
* 35140 402
+ 35141 17
= 1 35142
= 35142 1
+ 35132 35133
+ 9485 35145
+ 10143 35146
+ 64 35147
+ 35148 5
* 5 6269
+ 127 6253
+ 35150 35151
+ 14950 35152
+ 10146 35153
+ 9035 35154
+ 35155 17
= 35156 1
+ 35147 5
+ 64 35158
+ 35154 17
+ 9035 35160
= 35161 29546
= 35160 1
+ 35146 5
+ 10143 35164
+ 35153 17
+ 10146 35166
= 35167 28888
= 35166 1
+ 35145 5
+ 9485 35170
+ 35152 17
+ 14950 35172
+ 14950 1
= 35173 35174
= 35172 1
+ 35133 5
+ 35132 35177
+ 35151 17
+ 35150 35179
+ 35150 1
= 35180 35181
= 35179 1
+ 5 4057
+ 17 35184
+ 127 25
+ 17 128
= 35186 35187
spec 11546 5 11547
spec 35188 4057 35189
+ 17 29524
+ 6253 17
+ 127 35192
= 35193 128
+ 6253 1
+ 1 6253
= 35195 35196
spec 15 4057 4789
spec 35197 5 35198
refl 35191
law 35200
subst 35194 29524 35184 35199 35201
+ 35151 1
+ 127 35195
= 35203 35204
spec 11562 4057 11563
spec 35205 5 35206
subst 35183 35191 35185 35202 35207
subst 35183 35185 35134 35190 35208
refl 35178
law 35210
subst 35182 35177 35134 35209 35211
+ 35152 1
+ 35150 35203
= 35213 35214
* 142 4775
* 17 35216
+ 35217 5
+ 35218 1
+ 35217 8
= 35219 35220
all 35221
spec 23 35132 4789
spec 35222 35133 35223
spec 35215 5 35224
subst 35176 35178 35135 35212 35225
refl 35171
law 35227
subst 35175 35170 35135 35226 35228
+ 35153 1
+ 14950 35213
= 35230 35231
* 17 6263
+ 35233 5
+ 35234 1
+ 35233 8
= 35235 35236
all 35237
spec 23 9485 4789
spec 35238 35145 35239
spec 35232 5 35240
subst 35169 35171 35136 35229 35241
refl 35165
law 35243
subst 35168 35164 35136 35242 35244
+ 35154 1
+ 10146 35230
= 35246 35247
spec 29261 35146 29262
spec 35248 5 35249
subst 35163 35165 35137 35245 35250
refl 35159
law 35252
subst 35162 35158 35137 35251 35253
+ 35155 1
+ 9035 35246
= 35255 35256
spec 30428 35147 30429
spec 35257 5 35258
subst 35157 35159 35138 35254 35259
= 35142 42
= 35141 1
+ 9485 17
+ 64 35263
* 35264 3487
+ 14950 127
+ 9035 35266
* 35267 7436
= 35268 1
+ 64 10143
+ 35270 35146
+ 9035 10146
+ 35272 1
+ 9035 28888
= 35273 35274
spec 30428 10143 30429
spec 35275 35146 35276
* 64 3487
* 35263 3487
+ 35278 35279
* 9035 7436
* 35266 7436
+ 35281 35282
= 35283 1
+ 35270 35279
+ 35272 35282
= 35286 35273
= 35282 1
+ 9485 35132
+ 35289 35133
+ 14950 35150
+ 35291 1
+ 14950 35181
= 35292 35293
spec 35238 35132 35239
spec 35294 35133 35295
* 9485 3487
* 17 3487
+ 35297 35298
* 14950 7436
* 127 7436
+ 35300 35301
= 35302 1
+ 35289 35298
+ 35291 35301
= 35305 35292
= 35301 1
+ 14500 4057
* 127 51
+ 35309 6253
= 35310 35196
refl 35308
law 35312
subst 35311 14500 17 14501 35313
* 127 246
+ 35309 746
= 35315 35316
* 142 8
+ 3819 3821
= 35318 35319
all 35320
spec 74 17 4789
spec 35321 51 35322
spec 35317 127 35323
subst 35307 35308 35133 35314 35324
refl 35304
law 35326
subst 35306 35298 35133 35325 35327
+ 1 35301
= 35302 35329
= 35300 1
* 9485 51
* 9485 127
+ 35332 35333
* 14950 51
* 14950 142
+ 35335 35336
= 35337 1
+ 9485 35333
+ 14950 35336
= 35340 35174
= 35336 1
* 4057 127
* 1 35343
* 5 6279
= 35345 59
spec 15074 127 15075
refl 35344
law 35348
subst 35346 35343 35131 35347 35349
* 14950 1
* 5 15072
= 35351 35352
spec 85 4057 8302
spec 35353 127 35354
subst 35342 35344 35132 35350 35355
refl 35339
law 35357
subst 35341 35333 35132 35356 35358
+ 1 35336
= 35337 35360
spec 53 9485 4789
refl 35334
law 35363
subst 35361 35332 9485 35362 35364
subst 35338 35339 35289 35359 35365
* 14950 246
+ 35335 35351
= 35367 35368
* 35233 8
* 35233 5
* 35233 1
+ 35371 35372
= 35370 35373
all 35374
spec 74 9485 4789
spec 35375 51 35376
spec 35369 127 35377
subst 35331 35334 35289 35366 35378
refl 35299
law 35380
subst 35330 35297 35289 35379 35381
subst 35303 35304 35290 35328 35382
* 35266 1
+ 35351 746
= 35384 35385
* 35234 1
+ 35372 59
= 35387 35388
all 35389
spec 80 9485 4789
spec 35390 17 35391
spec 35386 3487 35392
subst 35288 35299 35290 35383 35393
subst 35288 35290 35146 35296 35394
refl 35285
law 35396
subst 35287 35279 35146 35395 35397
+ 1 35282
= 35283 35399
= 35281 1
* 64 51
+ 35402 12643
* 9035 51
+ 35404 29481
= 35405 1
+ 64 12643
+ 9035 29481
= 35408 29546
refl 35407
law 35410
subst 35409 12643 10143 12648 35411
+ 1 29481
= 35405 35413
spec 53 64 4789
refl 35403
law 35416
subst 35414 35402 64 35415 35417
subst 35406 35407 35270 35412 35418
* 9035 246
+ 35404 12644
= 35420 35421
spec 30391 51 30392
spec 35422 127 35423
subst 35401 35403 35270 35419 35424
refl 35280
law 35426
subst 35400 35278 35270 35425 35427
subst 35284 35285 35271 35398 35428
* 35267 1
+ 12644 35384
= 35430 35431
spec 29528 35263 29529
spec 35432 3487 35433
subst 35269 35280 35271 35429 35434
subst 35269 35271 35148 35277 35435
* 35264 271
* 35267 402
= 35438 35430
refl 35437
law 35440
subst 35439 271 3487 7530 35441
* 1 402
= 35141 35443
= 35140 1
+ 64 9485
+ 35446 17
+ 9035 14950
+ 35448 1
+ 9035 35174
= 35449 35450
spec 30428 9485 30429
spec 35451 17 35452
= 35140 8563
= 35139 1
* 1 35184
* 5 25
+ 9035 59
= 35457 35458
spec 73 5 13868
spec 35459 4057 35460
= 35139 59
= 3916 1
= 3916 42
refl 934
law 35465
subst 35464 840 4057 15032 35466
subst 35463 29524 35184 35199 35467
refl 937
law 35469
subst 35462 934 35184 35468 35470
subst 35455 35456 35446 35461 35471
refl 938
law 35473
subst 35454 937 35446 35472 35474
subst 35445 35447 35264 35453 35475
refl 939
law 35477
subst 35444 938 35264 35476 35478
subst 35262 35437 35265 35442 35479
subst 35262 35265 35148 35436 35480
refl 940
law 35482
subst 35261 939 35148 35481 35483
subst 35144 35149 35138 35260 35484
subst 35143 940 35138 35485 35483
+ 35132 35184
+ 9485 35487
+ 10143 35488
+ 64 35489
+ 17 35490
+ 17 6253
+ 35150 35492
+ 14950 35493
+ 10146 35494
+ 9035 35495
+ 127 35496
= 35497 1
+ 17 35489
+ 64 35499
+ 127 35495
+ 9035 35501
= 35502 29546
= 35501 1
+ 17 35488
+ 10143 35505
+ 127 35494
+ 10146 35507
= 35508 28888
= 35507 1
+ 17 35487
+ 9485 35511
+ 127 35493
+ 14950 35513
= 35514 35174
= 35513 1
+ 35132 35185
+ 127 35492
+ 35150 35518
= 35519 35181
refl 35517
law 35521
subst 35520 35185 35134 35190 35522
+ 127 35181
+ 35150 128
= 35524 35525
spec 11546 35132 11547
spec 35526 35184 35527
subst 35516 35517 35135 35523 35528
refl 35512
law 35530
subst 35515 35511 35135 35529 35531
+ 127 35174
+ 14950 128
= 35533 35534
spec 11546 9485 11547
spec 35535 35487 35536
subst 35510 35512 35136 35532 35537
refl 35506
law 35539
subst 35509 35505 35136 35538 35540
+ 127 28888
+ 10146 128
= 35542 35543
spec 11546 10143 11547
spec 35544 35488 35545
subst 35504 35506 35137 35541 35546
refl 35500
law 35548
subst 35503 35499 35137 35547 35549
+ 127 29546
+ 9035 128
= 35551 35552
spec 11546 64 11547
spec 35553 35489 35554
subst 35498 35500 35138 35550 35555
= 35129 128
= 35128 1
+ 1 2913
+ 51 35559
* 35560 35184
+ 5 10001
+ 51 35562
* 35563 35492
= 35564 1
+ 10143 35289
+ 64 35566
+ 35184 35567
+ 10146 35291
+ 9035 35569
+ 35492 35570
= 35571 1
+ 35132 4057
+ 9485 35573
+ 10143 35574
+ 64 35575
+ 5 35576
+ 35150 6253
+ 14950 35578
+ 10146 35579
+ 9035 35580
+ 17 35581
= 35582 1
+ 5 35575
+ 64 35584
+ 17 35580
+ 9035 35586
= 35587 29546
= 35586 1
+ 5 35574
+ 10143 35590
+ 17 35579
+ 10146 35592
= 35593 28888
= 35592 1
+ 5 35573
+ 9485 35596
+ 17 35578
+ 14950 35598
= 35599 35174
+ 17 35181
+ 35150 25
= 35601 35602
spec 13708 35132 13709
spec 35603 4057 35604
refl 35597
law 35606
subst 35600 35596 35487 35605 35607
+ 17 35174
+ 14950 25
= 35609 35610
spec 13708 9485 13709
spec 35611 35573 35612
subst 35595 35597 35488 35608 35613
refl 35591
law 35615
subst 35594 35590 35488 35614 35616
+ 17 28888
+ 10146 25
= 35618 35619
spec 13708 10143 13709
spec 35620 35574 35621
subst 35589 35591 35489 35617 35622
refl 35585
law 35624
subst 35588 35584 35489 35623 35625
+ 17 29546
+ 9035 25
= 35627 35628
spec 13708 64 13709
spec 35629 35575 35630
subst 35583 35585 35490 35626 35631
+ 4057 35567
+ 5 35633
+ 6253 35570
+ 17 35635
= 35636 25
= 35635 1
+ 4057 35566
+ 64 35639
+ 6253 35569
+ 9035 35641
= 35642 29546
= 35641 1
+ 4057 35289
+ 10143 35645
+ 6253 35291
+ 10146 35647
= 35648 28888
= 35647 1
+ 4057 35132
+ 9485 35651
+ 6253 35150
+ 14950 35653
= 35654 35174
spec 35197 35132 35198
refl 35652
law 35657
subst 35655 35651 35573 35656 35658
+ 6253 35174
+ 14950 35195
= 35660 35661
+ 6263 8
+ 6263 1
+ 5 35664
= 35663 35665
all 35666
spec 34 4057 4789
spec 35667 9485 35668
spec 35662 35132 35669
subst 35650 35652 35574 35659 35670
refl 35646
law 35672
subst 35649 35645 35574 35671 35673
+ 6253 28888
+ 10146 35195
= 35675 35676
spec 35667 10143 35668
spec 35677 35289 35678
subst 35644 35646 35575 35674 35679
refl 35640
law 35681
subst 35643 35639 35575 35680 35682
+ 6253 29546
+ 9035 35195
= 35684 35685
spec 35667 64 35668
spec 35686 35566 35687
subst 35638 35640 35576 35683 35688
refl 35634
law 35690
subst 35637 35633 35576 35689 35691
+ 35492 1
+ 17 35195
= 35693 35694
spec 13721 4057 13722
spec 35695 35567 35696
subst 35572 35634 35577 35692 35697
subst 35572 35577 35490 35632 35698
* 51 35184
* 35559 35184
+ 35700 35701
* 51 35492
* 35562 35492
+ 35703 35704
= 35705 1
+ 35184 35701
+ 35492 35704
= 35708 35693
= 35704 1
+ 10143 35132
+ 35446 35711
+ 10146 35150
+ 35448 35713
= 35714 1
+ 9485 35711
+ 64 35716
+ 14950 35713
+ 9035 35718
= 35719 29546
+ 14950 28888
+ 10146 35174
= 35721 35722
+ 35233 1
+ 5 35724
= 35236 35725
all 35726
spec 34 9485 4789
spec 35727 10143 35728
spec 35723 35132 35729
refl 35717
law 35731
subst 35720 35716 35566 35730 35732
spec 35451 35711 35452
subst 35715 35717 35567 35733 35734
* 2913 35184
+ 35456 35736
* 5 35492
* 10001 35492
+ 35738 35739
= 35740 1
+ 35446 35736
+ 35448 35739
= 35743 35449
= 35739 1
* 2913 4057
+ 10467 35746
* 10001 6253
+ 10469 35748
= 35749 1
+ 10143 35746
+ 10146 35748
= 35752 28888
= 35748 1
* 127 4057
* 1 35755
* 5 6276
= 35757 59
= 6276 1
* 840 127
= 6290 9981
refl 35760
law 35762
subst 35761 840 4057 15032 35763
= 1 6290
* 142 746
= 15012 35766
spec 6286 17 6287
spec 35767 127 35768
subst 35765 35760 35755 35769 35763
subst 35759 35760 35343 35764 35770
subst 35759 35343 35131 35347 35771
refl 35756
law 35773
subst 35758 35755 35131 35772 35774
spec 10004 4057 10005
subst 35754 35756 35132 35775 35776
refl 35751
law 35778
subst 35753 35746 35132 35777 35779
+ 1 35748
= 35749 35781
refl 35747
law 35783
subst 35782 10467 10143 10480 35784
subst 35750 35751 35711 35780 35785
* 10001 25
+ 10469 10002
= 35787 35788
* 4047 8
* 4047 5
* 4047 1
+ 35791 35792
= 35790 35793
all 35794
spec 74 2913 4789
spec 35795 5 35796
spec 35789 4057 35797
subst 35745 35747 35711 35786 35798
refl 35742
law 35800
subst 35744 35736 35711 35799 35801
+ 1 35739
= 35740 35803
refl 35737
law 35805
subst 35804 35456 35446 35461 35806
subst 35741 35742 35712 35802 35807
* 35562 1
+ 59 10002
= 35809 35810
spec 79 2913 34659
spec 35811 35184 35812
subst 35710 35737 35712 35808 35813
subst 35710 35712 35567 35735 35814
refl 35707
law 35816
subst 35709 35701 35567 35815 35817
+ 1 35704
= 35705 35819
= 35703 1
* 51 4057
+ 252 35822
* 51 6253
+ 19688 35824
= 35825 1
+ 5 35822
+ 17 35824
= 35828 25
spec 56 4057 4789
refl 35827
law 35831
subst 35829 35822 4057 35830 35832
+ 1 35824
= 35825 35834
refl 35823
law 35836
subst 35835 252 5 29608 35837
subst 35826 35827 35184 35833 35838
* 51 25
+ 19688 55
= 35840 35841
spec 29456 5 29457
spec 35842 4057 35843
subst 35821 35823 35184 35839 35844
refl 35702
law 35846
subst 35820 35700 35184 35845 35847
subst 35706 35707 35568 35818 35848
* 35563 1
+ 55 35809
= 35850 35851
spec 13842 35559 13843
spec 35852 35184 35853
subst 35565 35702 35568 35849 35854
subst 35565 35568 35490 35699 35855
* 35560 934
* 35563 3916
= 35858 35850
refl 35857
law 35860
subst 35859 934 35184 35468 35861
* 1 3916
= 35128 35863
= 1136 1
+ 35559 51
+ 35562 51
= 35867 1
+ 51 2913
+ 1 35869
+ 5 246
= 35871 7249
spec 34 1 4789
spec 33 51 35873
spec 35872 2913 35874
+ 2913 51
+ 1 35876
+ 10001 51
+ 5 35878
= 35879 8
+ 10001 1
+ 1 10001
= 35881 35882
spec 15 2913 4789
spec 35883 51 35884
refl 35877
law 35886
subst 35880 35876 35869 35885 35887
+ 35562 1
+ 5 35881
= 35889 35890
spec 22 2913 34543
spec 35891 51 35892
subst 35868 35877 35870 35888 35893
subst 35868 35870 35560 35875 35894
s 35559
= 1 35867
+ 35559 0
s 35898
+ 35562 0
s 35900
= 35901 208
add0 35559
law 35903
refl 35899
law 35905
subst 35902 35898 35559 35904 35906
addS 35559 0
law 35908
subst 35868 35899 35896 35907 35909
refl 35866
law 35911
subst 35897 35866 35896 35910 35912
= 1136 208
= 1039 1
* 3487 1
* 7436 5
= 35917 1
+ 55 746
+ 252 3819
= 35920 1
+ 1 746
+ 5 3819
= 35923 8
refl 35922
law 35925
subst 35924 746 2913 10011 35926
+ 1 3819
= 35920 35928
refl 35919
law 35930
subst 35929 55 1 13831 35931
subst 35921 35922 35559 35927 35932
* 7436 1
+ 55 3821
= 35934 35935
spec 13842 127 13843
spec 35936 1 35937
subst 35918 35919 35559 35933 35938
= 1039 64
refl 795
law 35941
subst 35940 271 3487 7530 35942
subst 35915 35916 35559 35939 35943
refl 933
law 35945
subst 35914 795 35559 35944 35946
subst 35865 35896 35866 35913 35947
subst 35865 35866 35560 35895 35948
refl 935
law 35950
subst 35864 933 35560 35949 35951
subst 35558 35857 35561 35862 35952
subst 35558 35561 35490 35856 35953
refl 936
law 35955
subst 35557 935 35490 35954 35956
subst 35130 35491 35138 35556 35957
subst 35130 35138 940 35486 35958
gen 35959
gen 35960
gen 35961
gen 35962
mp 945 35127 35963
intro 35964
imp 914 34009
all 35966
imp 35967 89
all 35968
imp 35969 89
imp 219 35970
all 35971
spec 35971 1 4789
mp 107 35973 11949
intro 35974
imp 794 34009
all 35976
imp 35977 89
all 35978
imp 35979 89
imp 870 35980
imp 35971 35981
all 35982
imp 270 923
all 35984
imp 35985 89
all 35986
imp 35987 89
imp 112 35988
ind 35971
s 16142
* 35991 1
* 326 0
s 35993
= 35992 35994
imp 35995 89
all 35996
imp 35997 89
imp 270 35998
all 35999
spec 35986 0 4789
spec 196 1 4789
imp 112 201
imp 714 36003
spec 11847 0 11848
spec 36004 1 36005
mp 270 36006 4789
mp 112 36007 14459
mp 195 36002 36008
intro 36009
dne 36010
intro 36011
gen 36012
mp 36000 36001 36013
intro 36014
intro 36015
mp 35989 35990 36016
spec 33293 5 33294
mp 117 36018 33296
mp 870 36019 4789
mp 219 4789 36020
* 22369 17
s 36022
= 34019 36023
imp 36024 89
all 36025
imp 36026 89
imp 15251 36027
all 36028
imp 36029 89
all 36030
imp 36031 89
* 875 5
= 36033 34191
imp 36034 89
all 36035
imp 36036 89
imp 36037 89
all 36038
* 989 5
= 36040 34202
imp 36041 89
all 36042
imp 36043 89
imp 36044 89
all 36045
imp 36046 89
imp 3883 36047
imp 25631 36048
imp 32826 36049
imp 3596 36050
imp 16133 5195
imp 737 36052
all 36053
* 1155 5
s 34227
= 36055 36056
imp 36057 89
all 36058
imp 36059 89
imp 36060 89
all 36061
imp 36062 89
imp 870 36063
imp 15238 36064
imp 36054 36065
imp 15334 36066
all 36067
imp 855 7590
imp 737 36069
all 36070
* 1187 5
* 32179 1
s 36073
= 36072 36074
imp 36075 89
all 36076
imp 36077 89
imp 36078 89
all 36079
imp 36080 89
imp 870 36081
imp 866 36082
imp 36071 36083
imp 5793 36084
all 36085
all 36086
spec 891 127 4789
spec 36087 17 36088
spec 36068 17 36089
spec 36051 5 36090
mp 851 36091 4789
mp 862 36092 4789
spec 107 17 4789
mp 15146 36093 36094
mp 1208 36095 4789
* 34331 17
s 36097
= 34359 36098
imp 36099 89
all 36100
imp 36101 89
imp 2769 36102
all 36103
imp 36104 89
all 36105
imp 36106 89
* 33050 1
* 33081 17
s 36109
= 36108 36110
imp 36111 89
all 36112
imp 36113 89
imp 2600 36114
all 36115
imp 36116 89
all 36117
imp 36118 89
* 142 36098
+ 36120 17
* 34331 36121
s 36122
= 34359 36123
imp 36124 89
all 36125
imp 36126 89
imp 2769 36127
all 36128
* 17 34191
+ 36130 1
spec 36117 36131 4789
* 1187 1
= 36133 5
imp 36134 89
all 36135
imp 36136 89
s 34431
* 34067 36138
* 127 36138
+ 36140 5
* 22369 36141
s 36142
= 1 36123
* 34331 1
s 36145
* 142 36146
+ 36147 1
* 34331 36148
s 36149
* 34333 36146
= 36150 36151
* 33081 1
s 36153
* 5 36154
+ 36155 1
* 33081 36156
s 36157
* 33081 5
s 36159
* 36160 36154
= 36158 36161
all 36162
spec 902 22369 4789
spec 36163 127 36164
spec 36152 5 36165
refl 36143
law 36167
subst 36144 36143 36139 36166 36168
imp 4510 89
* 34333 36098
= 34359 36171
imp 36172 89
all 36173
imp 36174 89
* 33081 278
s 36176
= 36133 36177
imp 36178 89
all 36179
imp 36180 89
* 36177 5
= 36133 36182
imp 36183 89
all 36184
imp 36185 89
imp 36181 36186
= 34283 17
imp 36188 89
all 36189
imp 36190 89
= 34283 69
imp 36192 89
all 36193
imp 36194 89
imp 36191 36195
all 36196
* 208 441
s 36198
spec 757 36199 4789
spec 36197 34067 36200
spec 36187 36138 36201
= 36108 36177
imp 36203 89
all 36204
imp 36205 89
imp 2372 36206
spec 36207 1 4789
spec 224 142 22658
spec 759 142 15252
mp 2769 36210 4789
mp 24966 36209 36211
mp 36170 36212 4789
mp 2625 36208 36213
mp 34363 36202 36214
mp 36175 4789 36215
intro 36216
* 33081 127
s 36218
* 36177 36219
= 36108 36220
imp 36221 89
all 36222
imp 36223 89
subst 3568 1 142 4789 11205
* 442 302
s 36226
* 36227 1
= 36228 5
imp 36229 89
all 36230
imp 36231 89
* 36138 34067
= 1 36171
* 34333 1
* 1 34333
= 36235 36236
spec 66 34067 4789
spec 36237 36138 36238
refl 36139
law 36240
subst 36234 36139 36233 36239 36241
* 32149 1
= 36243 36098
imp 36244 89
all 36245
imp 36246 89
= 36228 36219
imp 36248 89
all 36249
imp 36250 89
* 36219 5
= 36228 36252
imp 36253 89
all 36254
imp 36255 89
imp 36251 36256
* 524 288
s 36258
* 36259 1
= 36260 17
imp 36261 89
all 36262
imp 36263 89
= 36260 69
imp 36265 89
all 36266
imp 36267 89
imp 36264 36268
all 36269
spec 757 32120 4789
spec 36270 36138 36271
spec 36257 34067 36272
* 32120 17
= 36274 36138
spec 36245 17 4789
mp 36275 36276 4789
intro 36277
mp 36247 36273 36278
subst 36232 36233 36139 36242 36279
subst 36224 142 1 36225 36280
mp 36175 4789 36281
intro 36282
mp 36170 36217 36283
intro 36284
dne 36285
subst 36137 36139 36143 36169 36286
intro 36287
gen 36288
mp 36129 36132 36289
intro 36290
mp 36119 4789 36291
intro 36292
gen 36293
mp 36036 4789 36294
intro 36295
dne 36296
mp 36107 4789 36297
intro 36298
gen 36299
mp 36039 36096 36300
intro 36301
dne 36302
mp 36032 4789 36303
intro 36304
gen 36305
mp 35969 36021 36306
intro 36307
dne 36308
intro 36309
intro 36310
gen 36311
mp 35983 36017 36312
mp 35972 35975 36313
intro 36314
intro 36315
gen 36316
gen 36317
mp 932 35965 36318
intro 36319
s 163
* 17 36321
+ 36322 5
* 127 36323
s 36324
= 36325 1
* 17 17
* 5 36327
* 1 36328
+ 8533 9035
+ 36329 36330
+ 51 36331
s 840
* 36333 36321
= 1 36334
= 36334 1
+ 51 9035
+ 51 8533
* 36337 36338
+ 51 4057
+ 51 9069
* 36340 36341
= 36342 1
+ 36329 9035
+ 36338 36344
* 5 35131
+ 36346 4057
+ 36341 36347
= 36348 1
+ 8533 36344
+ 51 36350
+ 9069 36347
+ 51 36352
= 36353 246
+ 36346 1
+ 9069 36355
+ 36346 13803
= 36356 36357
+ 4052 8
+ 4052 1
+ 5 36360
= 36359 36361
all 36362
spec 34 8533 4789
spec 36363 36329 36364
spec 36358 9035 36365
refl 36351
law 36367
subst 36354 36350 36331 36366 36368
+ 36341 1
+ 51 13803
= 36370 36371
spec 7251 8533 7252
spec 36372 36344 36373
subst 36349 36351 36332 36369 36374
* 51 36338
* 9035 36338
+ 36376 36377
* 51 36341
* 4057 36341
+ 36379 36380
= 36381 1
+ 36338 36377
+ 36341 36380
= 36384 36370
= 36380 1
+ 9035 36329
+ 4057 1
+ 1 4057
= 36388 36389
spec 15 9035 4789
spec 36390 36329 36391
* 9035 8533
+ 35404 36393
* 4057 51
* 4057 9069
+ 36395 36396
= 36397 1
+ 9035 36393
+ 4057 36396
= 36400 36388
= 36396 1
* 1 36327
* 5 36403
* 5 4474
* 17 36405
= 36406 1
* 64 36327
spec 12646 36327 12647
* 59 36327
* 69 4474
* 1 4474
= 36411 36412
refl 36410
law 36414
subst 36413 59 64 12652 36415
= 1 36411
spec 84 36327 29560
subst 36417 36410 36404 36418 36415
subst 36407 36410 36408 36416 36419
subst 36407 36408 36329 36409 36420
* 17 8533
* 5 36422
* 127 9069
* 17 36424
= 36425 70
= 36424 1
* 8533 17
spec 9072 17 9073
* 70 17
* 163 127
= 36431 2913
refl 36430
law 36433
subst 36432 70 8533 9079 36434
= 1 36431
spec 8188 17 9084
subst 36436 36430 36422 36437 36434
subst 36427 36430 36428 36435 36438
subst 36427 36428 36403 36429 36439
refl 36423
law 36441
subst 36426 36422 36403 36440 36442
spec 9039 8533 9040
subst 36402 36423 36404 36443 36444
subst 36402 36404 36329 36421 36445
refl 36399
law 36447
subst 36401 36393 36329 36446 36448
+ 1 36396
= 36397 36450
spec 53 9035 4789
refl 36394
law 36453
subst 36451 35404 9035 36452 36454
subst 36398 36399 36387 36449 36455
* 4057 246
+ 36395 9037
= 36457 36458
* 6253 8
+ 14952 15072
= 36460 36461
all 36462
spec 74 9035 4789
spec 36463 51 36464
spec 36459 8533 36465
subst 36386 36394 36387 36456 36466
subst 36386 36387 36344 36392 36467
refl 36383
law 36469
subst 36385 36377 36344 36468 36470
+ 1 36380
= 36381 36472
= 36379 1
* 51 8533
+ 19453 36475
* 51 9069
+ 19453 36477
= 36478 1
+ 51 36475
+ 51 36477
= 36481 246
spec 56 8533 4789
refl 36480
law 36484
subst 36482 36475 8533 36483 36485
+ 1 36477
= 36478 36487
refl 36476
law 36489
subst 36488 19453 51 19454 36490
subst 36479 36480 36338 36486 36491
* 51 246
+ 19453 55
= 36493 36494
spec 29456 51 29457
spec 36495 8533 36496
subst 36474 36476 36338 36492 36497
refl 36378
law 36499
subst 36473 36376 36338 36498 36500
subst 36382 36383 36345 36471 36501
* 36340 1
+ 55 9037
= 36503 36504
spec 13842 9035 13843
spec 36505 36338 36506
subst 36343 36378 36345 36502 36507
subst 36343 36345 36332 36375 36508
* 36337 893
* 36340 36321
= 36511 36503
= 36321 1
+ 8533 51
+ 1 9069
= 13803 36515
spec 15 8533 4789
spec 36516 51 36517
s 8533
+ 9069 51
= 1 36520
= 36520 1
+ 8533 0
s 36523
+ 9069 0
s 36525
= 36526 208
add0 8533
law 36528
refl 36524
law 36530
subst 36527 36523 8533 36529 36531
addS 8533 0
law 36533
subst 36522 36524 36519 36532 36534
refl 36514
law 36536
subst 36521 36514 36519 36535 36537
= 36321 208
refl 893
law 36540
subst 36539 70 8533 9079 36541
subst 36513 36519 36514 36538 36542
subst 36513 36514 36338 36518 36543
refl 36510
law 36545
subst 36512 893 36338 36544 36546
* 1 36321
= 36334 36548
= 36333 1
+ 9035 51
spec 36390 51 36391
s 9035
+ 4057 51
= 1 36554
= 36554 1
+ 9035 0
s 36557
+ 4057 0
s 36559
= 36560 208
add0 9035
law 36562
refl 36558
law 36564
subst 36561 36557 9035 36563 36565
addS 9035 0
law 36567
subst 36556 36558 36553 36566 36568
refl 36551
law 36570
subst 36555 36551 36553 36569 36571
= 36333 208
refl 898
law 36574
subst 36573 69 9035 9048 36575
subst 36550 36553 36551 36572 36576
subst 36550 36551 36337 36552 36577
refl 899
law 36579
subst 36549 898 36337 36578 36580
subst 36336 36510 36339 36547 36581
subst 36336 36339 36332 36509 36582
subst 36335 899 36332 36583 36580
+ 36331 51
+ 9069 4057
+ 36346 36586
+ 36587 51
= 36588 1
+ 51 36330
+ 36329 36590
+ 36346 246
+ 51 36355
= 36592 36593
* 17 6269
+ 36595 8
+ 36595 1
+ 5 36597
= 36596 36598
all 36599
spec 34 36329 4789
spec 36600 51 36601
spec 36594 36330 36602
+ 36330 51
+ 36329 36604
+ 36586 51
+ 36346 36606
= 36607 36355
= 36606 1
+ 8533 36337
+ 9069 246
= 36611 36371
spec 36363 51 36364
spec 36612 9035 36613
+ 8533 36551
+ 9069 36554
= 36616 13803
refl 36615
law 36618
subst 36617 36551 36337 36552 36619
+ 36586 1
+ 9069 36388
= 36621 36622
+ 4052 5
+ 36624 1
= 36625 36359
all 36626
spec 23 8533 4789
spec 36627 9035 36628
spec 36623 51 36629
subst 36609 36615 36610 36620 36630
subst 36609 36610 36590 36614 36631
refl 36605
law 36633
subst 36608 36604 36590 36632 36634
+ 36587 1
+ 36346 36621
= 36636 36637
+ 36595 5
+ 36639 1
= 36640 36596
all 36641
spec 23 36329 4789
spec 36642 36330 36643
spec 36638 51 36644
subst 36589 36605 36591 36635 36645
subst 36589 36591 36332 36603 36646
s 36331
= 1 36588
+ 36331 0
s 36650
+ 36587 0
s 36652
= 36653 208
add0 36331
law 36655
refl 36651
law 36657
subst 36654 36650 36331 36656 36658
addS 36331 0
law 36660
subst 36589 36651 36648 36659 36661
refl 36585
law 36663
subst 36649 36585 36648 36662 36664
= 36325 208
= 36324 1
+ 9287 5
+ 1 36668
* 17 36669
+ 9289 17
+ 5 36671
* 127 36672
= 36673 1
* 17 36668
+ 70 36675
* 127 36671
+ 163 36677
= 36678 1
+ 8533 36675
+ 9069 36677
= 36681 13803
= 36677 1
* 17 9287
+ 36684 69
* 127 9289
+ 36686 840
= 36687 1
+ 36329 69
+ 36346 840
= 36690 36355
refl 36689
law 36692
subst 36691 69 9035 9048 36693
+ 1 840
= 36687 36695
= 36686 1
* 17 9035
* 1 36698
* 5 35755
= 36700 59
= 35755 1
* 9035 17
spec 9039 17 9040
* 69 17
= 35760 2913
refl 36705
law 36707
subst 36706 69 9035 9048 36708
= 1 35760
spec 9054 17 9060
subst 36710 36705 36698 36711 36708
subst 36702 36705 36703 36709 36712
subst 36702 36703 36328 36704 36713
refl 36699
law 36715
subst 36701 36698 36328 36714 36716
* 8533 9035
spec 9072 9035 9073
* 70 9035
* 163 4057
= 36721 9485
refl 36720
law 36723
subst 36722 70 8533 9079 36724
= 1 36721
spec 8188 9035 9084
subst 36726 36720 36684 36727 36724
subst 36697 36720 36718 36725 36728
subst 36697 36718 36699 36719 36729
subst 36697 36699 36329 36717 36730
refl 36685
law 36732
subst 36696 36684 36329 36731 36733
subst 36688 36689 36344 36694 36734
+ 9289 1
* 127 36736
+ 36686 746
= 36737 36738
spec 35321 9287 35322
spec 36739 5 36740
subst 36683 36685 36344 36735 36741
refl 36680
law 36743
subst 36682 36675 36344 36742 36744
+ 1 36677
= 36678 36746
refl 36676
law 36748
subst 36747 70 8533 9079 36749
subst 36679 36680 36350 36745 36750
spec 35321 1 35322
spec 29955 36668 36752
subst 36674 36676 36350 36751 36753
subst 36674 36350 36331 36366 36754
= 36324 746
= 36323 1
+ 36668 1
+ 36671 5
= 36759 1
+ 9287 13
+ 9289 8
+ 5 36736
= 36762 36763
* 17 6253
+ 36765 8
+ 36765 1
+ 5 36767
= 36766 36768
all 36769
spec 34 9287 4789
spec 36770 1 36771
spec 36764 5 36772
+ 9287 8
+ 9289 18
= 36775 36736
refl 36774
law 36777
subst 36776 8 13 8385 36778
+ 36671 1
+ 9289 25
= 36780 36781
+ 36765 5
+ 36783 1
= 36784 36766
all 36785
spec 23 9287 4789
spec 36786 5 36787
spec 36782 1 36788
subst 36760 36774 36761 36779 36789
subst 36760 36761 36669 36773 36790
= 36323 13
= 36322 1
* 5 36338
* 17 36341
= 36795 1
+ 5 9287
spec 7239 9287 7240
* 5 8533
+ 13858 36799
* 17 9069
+ 14500 36801
= 36802 1
+ 5 36799
+ 17 36801
= 36805 25
= 36801 1
* 64 17
spec 12646 17 12647
* 59 17
* 69 127
= 36811 2913
refl 36810
law 36813
subst 36812 59 64 12652 36814
= 1 36811
spec 84 17 29560
subst 36816 36810 36799 36817 36814
subst 36807 36810 36808 36815 36818
subst 36807 36808 9287 36809 36819
refl 36804
law 36821
subst 36806 36799 9287 36820 36822
+ 1 36801
= 36802 36824
refl 36800
law 36826
subst 36825 13858 5 11207 36827
subst 36803 36804 36797 36823 36828
spec 34618 8533 34619
subst 36796 36800 36797 36829 36830
subst 36796 36797 36668 36798 36831
= 36322 70
refl 894
law 36834
subst 36833 893 36338 36544 36835
subst 36793 36794 36668 36832 36836
refl 895
law 36838
subst 36792 894 36668 36837 36839
subst 36757 36758 36669 36791 36840
refl 896
law 36842
subst 36756 895 36669 36841 36843
subst 36667 36670 36331 36755 36844
refl 897
law 36846
subst 36666 896 36331 36845 36847
subst 36326 36648 36585 36665 36848
subst 36326 36585 36332 36647 36849
subst 36326 36332 899 36584 36850
gen 36851
gen 36852
gen 36853
mp 903 36320 36854
intro 36855
* 20485 5
* 32120 1
s 36858
= 36857 36859
imp 36860 89
all 36861
imp 36862 89
imp 36863 89
all 36864
imp 36865 89
= 58 278
imp 36867 89
all 36868
spec 32825 208 4789
spec 250 1 4789
mp 250 36870 36871
spec 15259 127 15260
+ 208 5
= 36874 17
spec 912 5 4789
+ 6 17
= 36877 1
+ 51 13
+ 183 5
= 1 36880
= 36880 1
+ 7224 5
= 36883 1
+ 51 18
= 36885 246
refl 7249
law 36887
subst 36886 8 13 8385 36888
spec 7247 1 7253
subst 36884 7249 36879 36889 36890
= 36880 13
refl 7
law 36893
subst 36892 6 6250 7323 36894
subst 36882 7248 36879 36891 36895
subst 36881 7 36879 36896 36894
+ 246 5
spec 7251 1 7252
spec 7250 5 36899
= 36877 42
refl 36874
law 36902
subst 36901 208 246 11874 36903
subst 36878 36898 36879 36900 36904
subst 36878 36879 7 36897 36905
subst 36878 7 17 4789 36906
mp 36875 36876 36907
intro 36908
mp 914 36873 36909
mp 1996 36910 4789
mp 3883 36872 36911
* 22511 5
s 36243
= 36913 36914
imp 36915 89
all 36916
imp 36917 89
imp 36918 89
all 36919
imp 36920 89
* 20485 1
* 20484 20484
* 20484 36923
s 36924
= 36922 36925
imp 36926 89
all 36927
= 246 20484
imp 36929 89
all 36930
imp 36931 89
spec 838 871 4789
spec 26983 278 26984
mp 16081 36934 26986
mp 15334 36935 4789
mp 36932 36933 36936
* 363 302
s 36938
* 36939 5
s 36228
= 36940 36941
imp 36942 89
all 36943
imp 36944 89
imp 36945 89
all 36946
imp 36947 89
* 402 22510
* 14136 36949
+ 36950 5
* 22511 36951
= 36952 36914
imp 36953 89
all 36954
imp 36955 89
* 271 20484
* 5353 36957
+ 36958 1
spec 36946 36959 4789
* 20485 36959
* 32120 36958
s 36962
= 36961 36963
spec 36954 36958 4789
= 36952 1
* 20485 36958
+ 36967 36922
* 22511 36950
+ 36969 36913
= 36970 1
+ 36967 36925
* 22510 22510
* 22510 36973
s 36974
+ 36969 36975
= 36976 1
* 988 36958
s 36978
+ 36967 36979
* 20541 36950
s 36981
+ 36969 36982
= 36983 1
+ 20485 988
* 36985 36958
s 36986
+ 22511 20541
* 36988 36950
s 36989
* 1 36950
s 36991
= 36990 36992
= 1 32149
= 32149 1
+ 271 183
* 36996 441
s 36997
+ 402 271
* 36999 523
s 37000
= 37001 1
+ 20484 988
s 37003
= 1 36988
+ 22511 1
+ 22510 1
s 37007
= 37006 37008
spec 11 20484 4789
spec 37009 988 37010
refl 36985
law 37012
subst 37005 36985 37004 37011 37013
= 37001 208
* 36999 1
+ 1042 795
= 37016 37017
+ 363 5
* 37019 1
+ 27100 59
= 37020 37021
all 37022
spec 80 271 4789
spec 37023 183 37024
spec 37018 441 37025
refl 36998
law 37027
subst 37015 36997 37003 37026 37028
subst 37002 37004 36985 37014 37029
s 8198
= 32149 37031
s 1699
= 1 36999
addS 271 17
law 37035
refl 36996
law 37037
subst 37034 36996 37033 37036 37038
= 363 208
+ 402 127
= 1 37041
refl 1699
law 37043
subst 37042 1699 142 4789 37044
refl 402
law 37046
subst 37040 142 1699 37045 37047
subst 8036 37033 36996 37039 37048
refl 32120
law 37050
subst 37032 402 36996 37049 37051
subst 36995 36998 36985 37030 37052
subst 36994 32120 36985 37053 37051
refl 36987
law 37055
subst 36993 36985 32120 37054 37056
+ 36967 36978
s 37058
+ 36969 36981
s 37060
= 37061 208
= 1 36989
* 36988 1
* 22511 1
* 20541 1
+ 37065 37066
= 37064 37067
+ 36939 5
* 37069 1
* 36939 1
+ 37071 59
= 37070 37072
all 37073
spec 80 20485 4789
spec 37074 988 37075
spec 37068 36958 37076
refl 36986
law 37078
subst 37063 36986 37058 37077 37079
refl 37059
law 37081
subst 37062 37058 36986 37080 37082
addS 36967 36978
law 37084
subst 36984 37059 36987 37083 37085
subst 36984 36987 36963 37057 37086
+ 36969 208
= 36976 37088
= 1 36981
= 36981 1
* 183 5353
* 441 36957
* 37092 37093
* 523 36949
* 1 37095
= 37096 36974
* 271 14136
= 1 37098
= 37098 1
* 271 340
* 402 31816
= 37102 1042
refl 37101
law 37104
subst 37103 340 441 4789 37105
+ 9289 9069
+ 9035 37107
+ 5 37108
= 1 37102
= 37102 1
+ 5 9035
* 3487 37112
* 7436 35133
= 37114 1
+ 37112 37107
+ 35133 1
+ 17 36388
= 37117 37118
spec 13721 9035 13722
spec 37119 37107 37120
* 51 37112
* 127 37112
+ 37122 37123
* 51 35133
* 142 35133
+ 37125 37126
= 37127 1
+ 37112 37123
+ 35133 37126
= 37130 37117
= 37126 1
+ 9069 9289
+ 1 4052
= 36360 37134
spec 15 9069 4789
spec 37135 9289 37136
* 127 9035
+ 163 37138
* 142 4057
+ 161 37140
= 37141 1
+ 9069 37138
+ 4052 37140
= 37144 36360
= 37140 1
* 17 3915
= 37147 70
refl 9523
law 37149
subst 37148 840 4057 15032 37150
spec 9974 17 9975
* 161 127
= 37153 2913
refl 8976
law 37155
subst 37154 163 9069 9984 37156
= 1 37153
spec 9991 17 9992
subst 37158 8976 37138 37159 37156
subst 37146 8976 9520 37157 37160
subst 37146 9520 9523 37152 37161
subst 37146 9523 9289 37151 37162
refl 37143
law 37164
subst 37145 37138 9289 37163 37165
+ 1 37140
= 37141 37167
refl 37139
law 37169
subst 37168 163 9069 9984 37170
subst 37142 37143 37133 37166 37171
* 142 25
+ 161 3821
= 37173 37174
* 278 8
+ 3786 3788
= 37176 37177
all 37178
spec 74 127 4789
spec 37179 5 37180
spec 37175 9035 37181
subst 37132 37139 37133 37172 37182
subst 37132 37133 37107 37137 37183
refl 37129
law 37185
subst 37131 37123 37107 37184 37186
+ 1 37126
= 37127 37188
= 37125 1
* 51 9035
+ 252 37191
+ 19688 35822
= 37193 1
+ 5 37191
+ 17 35822
= 37196 25
spec 56 9035 4789
refl 37195
law 37199
subst 37197 37191 9035 37198 37200
+ 1 35822
= 37193 37202
refl 37192
law 37204
subst 37203 252 5 29608 37205
subst 37194 37195 37112 37201 37206
spec 35842 9035 35843
subst 37190 37192 37112 37207 37208
refl 37124
law 37210
subst 37189 37122 37112 37209 37211
subst 37128 37129 37116 37187 37212
spec 35936 37112 35937
subst 37115 37124 37116 37213 37214
subst 37115 37116 37109 37121 37215
* 3487 340
* 7436 31816
= 37218 35934
= 31816 1
* 7224 5
* 3487 17
= 37222 1
+ 252 69
+ 19688 840
= 37225 1
+ 5 69
+ 17 840
= 37228 25
refl 37227
law 37230
subst 37229 69 9035 9048 37231
= 37225 36695
refl 37224
law 37234
subst 37233 252 5 29608 37235
subst 37226 37227 37112 37232 37236
= 35916 35919
spec 13842 17 13843
spec 37238 5 37239
subst 37223 37224 37112 37237 37240
= 31816 8533
refl 340
law 37243
subst 37242 183 7224 11529 37244
subst 37220 37221 37112 37241 37245
refl 37217
law 37247
subst 37219 340 37112 37246 37248
* 1 31816
= 37102 37250
subst 37251 271 3487 7530 37105
subst 37111 37217 37113 37249 37252
subst 37111 37113 37109 37216 37253
subst 37110 37101 37109 37254 37105
+ 5 9069
* 7224 37256
+ 17 4052
* 3487 37258
= 37259 1
+ 9035 9289
+ 37256 37261
+ 4057 36765
+ 37258 37263
= 37264 1
+ 9069 37261
+ 5 37266
+ 4052 37263
+ 17 37268
= 37269 25
= 37268 1
+ 9035 37133
+ 4052 36765
+ 4057 37273
= 37274 36388
refl 37272
law 37276
subst 37275 37133 37107 37137 37277
+ 4052 36388
+ 4057 36360
= 37279 37280
+ 2333 8
+ 2333 1
+ 5 37283
= 37282 37284
all 37285
spec 34 9069 4789
spec 37286 9035 37287
spec 37281 9289 37288
subst 37271 37272 37108 37278 37289
refl 37267
law 37291
subst 37270 37266 37108 37290 37292
+ 37258 1
+ 17 36360
= 37294 37295
spec 13721 9069 13722
spec 37296 37261 37297
subst 37265 37267 37109 37293 37298
* 51 37256
* 17 37256
+ 37300 37301
* 51 37258
* 127 37258
+ 37303 37304
= 37305 1
+ 37256 37301
+ 37258 37304
= 37308 37294
= 37304 1
+ 69 36801
* 127 4052
+ 840 37312
= 37313 1
+ 9035 36801
+ 4057 37312
= 37316 36388
= 37312 1
* 9035 127
spec 9039 127 9040
* 840 142
= 37321 9981
refl 36811
law 37323
subst 37322 69 9035 9048 37324
= 1 37321
spec 9054 127 9060
subst 37326 36811 36801 37327 37324
subst 37318 36811 37319 37325 37328
subst 37318 37319 9289 37320 37329
refl 37315
law 37331
subst 37317 36801 9289 37330 37332
+ 1 37312
= 37313 37334
refl 37311
law 37336
subst 37335 69 9035 9048 37337
subst 37314 37315 37261 37333 37338
* 127 25
+ 840 746
= 37340 37341
spec 35321 5 35322
spec 37342 9069 37343
subst 37310 37311 37261 37339 37344
refl 37307
law 37346
subst 37309 37301 37261 37345 37347
+ 1 37304
= 37305 37349
= 37303 1
+ 252 36477
* 51 4052
+ 19688 37353
= 37354 1
+ 5 36477
+ 17 37353
= 37357 25
spec 56 9069 4789
refl 37356
law 37360
subst 37358 36477 9069 37359 37361
+ 1 37353
= 37354 37363
refl 37352
law 37365
subst 37364 252 5 29608 37366
subst 37355 37356 37256 37362 37367
spec 35842 9069 35843
subst 37351 37352 37256 37368 37369
refl 37302
law 37371
subst 37350 37300 37256 37370 37372
subst 37306 37307 37262 37348 37373
spec 37238 37256 37239
subst 37260 37302 37262 37374 37375
subst 37260 37262 37109 37299 37376
* 7224 5353
* 3487 14136
= 37379 35916
= 14136 1
* 3487 5
* 7436 17
= 37383 1
+ 252 163
+ 19688 161
= 37386 1
+ 5 163
+ 17 161
= 37389 25
refl 37388
law 37391
subst 37390 163 9069 9984 37392
+ 1 161
= 37386 37394
refl 37385
law 37396
subst 37395 252 5 29608 37397
subst 37387 37388 37256 37393 37398
spec 35936 5 35937
subst 37384 37385 37256 37399 37400
= 14136 8533
refl 5353
law 37403
subst 37402 271 3487 7530 37404
subst 37381 37382 37256 37401 37405
refl 37378
law 37407
subst 37380 5353 37256 37406 37408
* 1 14136
= 37098 37410
refl 37092
law 37412
subst 37411 183 7224 11529 37413
subst 37100 37378 37257 37409 37414
subst 37100 37257 37109 37377 37415
subst 37100 37109 37101 37255 37416
subst 37100 37101 20484 37106 37417
subst 37099 37092 20484 37418 37413
* 22510 1
= 37420 36974
= 1 37095
= 37095 1
* 441 271
* 37424 20484
* 523 402
* 37426 22510
* 1 22510
= 37427 37428
spec 8199 271 8200
refl 37425
law 37431
subst 37429 37424 20484 37430 37432
= 1 37427
* 37426 1
* 523 1042
= 37435 37436
spec 8213 271 8214
spec 37437 20484 37438
subst 37434 37425 37093 37439 37432
subst 37423 37425 36923 37433 37440
refl 37093
law 37442
subst 37422 37093 36923 37441 37443
refl 36924
law 37445
subst 37421 36923 37093 37444 37446
subst 37097 20484 37092 37419 37447
* 14136 1
* 20541 37449
* 37098 7574
= 37450 37451
* 32104 59
* 1039 7617
= 37453 37454
all 37455
* 14154 59
* 1620 70
= 37457 37458
all 37459
all 37460
spec 846 183 4789
spec 37461 441 37462
spec 37456 5353 37463
spec 37452 36957 37464
subst 37091 37094 36924 37448 37465
refl 36978
law 37467
subst 37090 36978 36924 37466 37468
refl 36972
law 37470
subst 37089 36924 36978 37469 37471
subst 36977 36980 36963 37087 37472
+ 36969 1
= 36970 37474
refl 36968
law 37476
subst 37475 36922 36925 4789 37477
subst 36971 36972 36963 37473 37478
+ 36950 1
* 22511 37480
+ 36969 37065
= 37481 37482
* 36939 8
+ 36940 37071
= 37484 37485
all 37486
spec 74 20485 4789
spec 37487 36958 37488
spec 37483 1 37489
subst 36966 36968 36963 37479 37490
mp 36964 36965 37491
intro 37492
mp 36956 36960 37493
intro 37494
mp 36948 4789 37495
intro 37496
gen 37497
mp 36928 36937 37498
intro 37499
dne 37500
mp 36921 4789 37501
intro 37502
gen 37503
mp 36869 36912 37504
intro 37505
dne 37506
mp 36866 4789 37507
intro 37508
gen 37509
mp 869 4789 37510
intro 37511
dne 37512
intro 37513
intro 37514
intro 37515
intro 37516
gen 37517
gen 37518
gen 37519
gen 37520
mp 892 36856 37521
intro 37522
* 3915 69
= 37524 1
* 127 83
* 127 69
* 142 37527
= 37528 1
* 127 12645
* 161 163
= 1 37531
spec 9991 70 9992
refl 842
law 37534
subst 37532 842 37530 37533 37535
= 37528 3821
= 37527 1
* 17 163
= 1 37539
= 37539 1
= 37539 70
refl 12645
law 37543
subst 37542 70 8533 9079 37544
subst 37541 36799 9287 36820 37545
subst 37540 12645 9287 37546 37544
* 17 64
= 37138 1
= 1 8976
spec 8188 5 9084
subst 37550 8972 37548 37551 9532
subst 37549 8972 9519 9533 37552
subst 37549 9519 9522 9528 37553
subst 37549 9522 9287 9527 37554
= 37527 746
refl 83
law 37557
subst 37556 59 64 12652 37558
subst 37538 37548 9287 37555 37559
subst 37538 9287 12645 37547 37560
refl 37526
law 37562
subst 37537 83 12645 37561 37563
subst 37529 37530 842 37536 37564
spec 35767 59 35768
subst 37525 37526 842 37565 37566
gen 37567
gen 37568
gen 37569
gen 37570
mp 847 37523 37571
intro 37572
* 17 36327
s 37574
= 1647 37575
imp 37576 89
all 37577
imp 37578 89
s 59
* 6 37580
= 37581 833
spec 37577 37580 4789
s 64
* 208 37584
* 1 1
* 1 37586
s 37587
= 37585 37588
* 6 5
s 37590
* 18756 37591
= 37592 1
+ 37586 37587
+ 37586 37594
+ 37586 37595
+ 1 37596
+ 1 37597
+ 1 37598
+ 51 37599
+ 51 37600
* 208 208
* 208 37602
s 37603
* 6 6
* 6 37605
s 37606
= 1 37607
= 37607 1
+ 37600 51
+ 831 832
+ 831 37611
+ 831 37612
+ 5 37613
+ 5 37614
+ 5 37615
+ 51 37616
+ 37617 51
= 37618 1
+ 37599 51
+ 51 37620
+ 37616 51
+ 51 37622
= 37623 246
= 37622 1
+ 51 37598
+ 1 37626
spec 35872 37598 35874
+ 37598 51
+ 1 37629
+ 37615 51
+ 5 37631
= 37632 8
= 37631 1
+ 51 37597
+ 1 37635
spec 35872 37597 35874
+ 37597 51
+ 1 37638
+ 37614 51
+ 5 37640
= 37641 8
= 37640 1
+ 51 37596
+ 1 37644
spec 35872 37596 35874
+ 37596 51
+ 1 37647
+ 37613 51
+ 5 37649
= 37650 8
= 37649 1
+ 51 37595
+ 37586 37653
+ 831 246
+ 831 1
+ 51 37656
= 37655 37657
+ 36327 8
+ 36327 1
+ 5 37660
= 37659 37661
all 37662
spec 34 37586 4789
spec 37663 51 37664
spec 37658 37595 37665
+ 37595 51
+ 37586 37667
+ 37612 51
+ 831 37669
= 37670 37656
= 37669 1
+ 51 37594
+ 37586 37673
spec 37658 37594 37665
+ 37594 51
+ 37586 37676
+ 37611 51
+ 831 37678
= 37679 37656
= 37678 1
+ 51 37587
+ 37586 37682
spec 37658 37587 37665
+ 37587 51
+ 37586 37685
+ 832 51
+ 831 37687
= 37688 37656
+ 832 1
+ 1 832
= 37690 37691
spec 15 37587 4789
spec 37692 51 37693
refl 37686
law 37695
subst 37689 37685 37682 37694 37696
+ 37611 1
+ 831 37690
= 37698 37699
+ 36327 5
+ 37701 1
= 37702 37659
all 37703
spec 23 37586 4789
spec 37704 37587 37705
spec 37700 51 37706
subst 37681 37686 37683 37697 37707
subst 37681 37683 37673 37684 37708
refl 37677
law 37710
subst 37680 37676 37673 37709 37711
+ 37612 1
+ 831 37698
= 37713 37714
spec 37704 37594 37705
spec 37715 51 37716
subst 37672 37677 37674 37712 37717
subst 37672 37674 37653 37675 37718
refl 37668
law 37720
subst 37671 37667 37653 37719 37721
+ 37613 1
+ 831 37713
= 37723 37724
spec 37704 37595 37705
spec 37725 51 37726
subst 37652 37668 37654 37722 37727
subst 37652 37654 37644 37666 37728
refl 37648
law 37730
subst 37651 37647 37644 37729 37731
+ 37614 1
+ 5 37723
= 37733 37734
spec 22 37596 34543
spec 37735 51 37736
subst 37643 37648 37645 37732 37737
subst 37643 37645 37635 37646 37738
refl 37639
law 37740
subst 37642 37638 37635 37739 37741
+ 37615 1
+ 5 37733
= 37743 37744
spec 22 37597 34543
spec 37745 51 37746
subst 37634 37639 37636 37742 37747
subst 37634 37636 37626 37637 37748
refl 37630
law 37750
subst 37633 37629 37626 37749 37751
+ 37616 1
+ 5 37743
= 37753 37754
spec 22 37598 34543
spec 37755 51 37756
subst 37625 37630 37627 37752 37757
subst 37625 37627 37600 37628 37758
refl 37621
law 37760
subst 37624 37620 37600 37759 37761
+ 37617 1
+ 51 37753
= 37763 37764
spec 7251 37599 7252
spec 37765 51 37766
subst 37619 37621 37601 37762 37767
s 37600
= 1 37618
+ 37600 0
s 37771
+ 37617 0
s 37773
= 37774 208
add0 37600
law 37776
refl 37772
law 37778
subst 37775 37771 37600 37777 37779
addS 37600 0
law 37781
subst 37619 37772 37769 37780 37782
refl 37610
law 37784
subst 37770 37610 37769 37783 37785
= 37607 208
= 37606 1
+ 1 37586
+ 1 37789
+ 51 37790
* 246 37791
+ 5 831
+ 5 37793
+ 51 37794
* 6250 37795
= 37796 1
+ 1 37595
+ 37791 37798
+ 5 37612
+ 37795 37800
= 37801 1
+ 37790 37798
+ 51 37803
+ 37794 37800
+ 51 37805
= 37806 246
= 37805 1
+ 37789 37798
+ 1 37809
+ 37793 37800
+ 5 37811
= 37812 8
= 37811 1
+ 37586 37798
+ 1 37815
+ 831 37800
+ 5 37817
= 37818 8
+ 831 8
+ 5 37656
= 37820 37821
spec 37663 1 37664
spec 37822 37595 37823
refl 37816
law 37825
subst 37819 37815 37597 37824 37826
+ 37793 1
= 37828 37821
spec 22 37586 34543
spec 37829 37798 37830
subst 37814 37816 37598 37827 37831
refl 37810
law 37833
subst 37813 37809 37598 37832 37834
+ 37794 1
+ 5 37828
= 37836 37837
spec 22 37789 34543
spec 37838 37798 37839
subst 37808 37810 37599 37835 37840
refl 37804
law 37842
subst 37807 37803 37599 37841 37843
+ 37795 1
+ 51 37836
= 37845 37846
spec 7251 37790 7252
spec 37847 37798 37848
subst 37802 37804 37600 37844 37849
* 51 37791
* 1 37791
+ 37851 37852
* 51 37795
* 5 37795
+ 37854 37855
= 37856 1
+ 37791 37852
+ 37795 37855
= 37859 37845
= 37855 1
* 1 37790
+ 52 37862
* 5 37794
+ 13858 37864
= 37865 1
+ 1 37862
+ 5 37864
= 37868 8
= 37864 1
* 1 37789
+ 37586 37871
* 5 37793
+ 831 37873
= 37874 37656
* 5 8
+ 831 59
= 37876 37877
spec 73 1 13868
spec 37878 37586 37879
refl 37872
law 37881
subst 37875 37871 37594 37880 37882
spec 37878 37789 37879
subst 37870 37872 37595 37883 37884
refl 37867
law 37886
subst 37869 37862 37595 37885 37887
+ 1 37864
= 37865 37889
refl 37863
law 37891
subst 37890 52 1 13876 37892
subst 37866 37867 37798 37888 37893
spec 13883 37790 13884
subst 37861 37863 37798 37894 37895
refl 37858
law 37897
subst 37860 37852 37798 37896 37898
+ 1 37855
= 37856 37900
= 37854 1
* 51 37790
+ 19453 37903
* 51 37794
+ 19453 37905
= 37906 1
+ 51 37903
+ 51 37905
= 37909 246
= 37905 1
* 51 37789
+ 55 37912
* 51 37793
+ 252 37914
= 37915 1
+ 1 37912
+ 5 37914
= 37918 8
= 37914 1
* 51 37586
+ 55 37921
* 51 831
+ 252 37923
= 37924 1
+ 1 37921
+ 5 37923
= 37927 8
spec 56 37586 4789
refl 37926
law 37930
subst 37928 37921 37586 37929 37931
+ 1 37923
= 37924 37933
refl 37922
law 37935
subst 37934 55 1 13831 37936
subst 37925 37926 37789 37932 37937
spec 29456 1 29457
spec 29455 37586 37939
subst 37920 37922 37789 37938 37940
refl 37917
law 37942
subst 37919 37912 37789 37941 37943
+ 1 37914
= 37915 37945
refl 37913
law 37947
subst 37946 55 1 13831 37948
subst 37916 37917 37790 37944 37949
spec 29455 37789 37939
subst 37911 37913 37790 37950 37951
refl 37908
law 37953
subst 37910 37903 37790 37952 37954
+ 1 37905
= 37906 37956
refl 37904
law 37958
subst 37957 19453 51 19454 37959
subst 37907 37908 37791 37955 37960
spec 36495 37790 36496
subst 37902 37904 37791 37961 37962
refl 37853
law 37964
subst 37901 37851 37791 37963 37965
subst 37857 37858 37799 37899 37966
spec 13842 1 13843
spec 13841 37791 37968
subst 37797 37853 37799 37967 37969
subst 37797 37799 37600 37850 37970
* 246 37602
* 6250 37605
= 37973 13839
= 37605 1
* 246 246
* 6250 6250
= 37977 1
+ 246 37789
spec 7250 37789 36899
* 1 246
+ 36493 37981
* 51 6250
* 5 6250
+ 37983 37984
= 37985 1
+ 246 37981
+ 6250 37984
= 37988 7248
= 37984 1
+ 52 37586
+ 13858 831
+ 1 831
= 37992 37993
refl 37991
law 37995
subst 37994 52 1 13876 37996
spec 13883 1 13884
subst 37990 37991 37789 37997 37998
refl 37987
law 38000
subst 37989 37981 37789 37999 38001
+ 1 37984
= 37985 38003
= 37983 1
+ 19453 252
= 38006 1
+ 51 55
+ 51 252
= 38009 246
refl 38008
law 38011
subst 38010 55 1 13831 38012
+ 1 252
= 38006 38014
refl 36494
law 38016
subst 38015 19453 51 19454 38017
subst 38007 38008 246 38013 38018
spec 36495 1 36496
subst 38005 36494 246 38019 38020
refl 37982
law 38022
subst 38004 36493 246 38021 38023
subst 37986 37987 37979 38002 38024
spec 13841 246 37968
subst 37978 37982 37979 38025 38026
subst 37978 37979 37791 37980 38027
* 246 208
* 6250 6
= 38030 13839
refl 38029
law 38032
subst 38031 208 246 11874 38033
* 1 6
= 37605 38035
refl 37602
law 38037
subst 38036 208 246 11874 38038
subst 37975 38029 37976 38034 38039
subst 37975 37976 37791 38028 38040
refl 37972
law 38042
subst 37974 37602 37791 38041 38043
* 1 37605
= 37606 38045
refl 37603
law 38047
subst 38046 208 246 11874 38048
subst 37788 37972 37792 38044 38049
subst 37788 37792 37600 37971 38050
refl 37604
law 38052
subst 37787 37603 37600 38051 38053
subst 37609 37769 37610 37786 38054
subst 37609 37610 37601 37768 38055
subst 37608 37604 37601 38056 38053
+ 51 37789
* 7286 38058
+ 51 37793
* 7218 38060
= 38061 1
+ 1 37798
+ 51 38063
+ 38058 38064
+ 5 37800
+ 51 38066
+ 38060 38067
= 38068 1
+ 37789 38064
+ 51 38070
+ 37793 38067
+ 51 38072
= 38073 246
= 38072 1
+ 37586 38064
+ 1 38076
+ 831 38067
+ 5 38078
= 38079 8
= 38078 1
+ 37586 38063
+ 51 38082
+ 831 38066
+ 51 38084
= 38085 246
= 38084 1
spec 37822 37798 37823
subst 38087 37816 37598 37827 38088
refl 38083
law 38090
subst 38086 38082 37598 38089 38091
spec 37658 38063 37665
subst 38081 38083 37626 38092 38093
refl 38077
law 38095
subst 38080 38076 37626 38094 38096
spec 37829 38064 37830
subst 38075 38077 37627 38097 38098
subst 38075 37627 37600 37628 38099
refl 38071
law 38101
subst 38074 38070 37600 38100 38102
+ 38060 1
+ 51 37828
= 38104 38105
spec 7251 37789 7252
spec 38106 38064 38107
subst 38069 38071 37601 38103 38108
* 51 38058
* 246 38058
+ 38110 38111
* 51 38060
* 6250 38060
+ 38113 38114
= 38115 1
+ 38058 38111
+ 38060 38114
= 38118 38104
= 38114 1
+ 1 37594
+ 38058 38121
+ 5 37611
+ 38060 38123
= 38124 1
+ 37789 38121
+ 51 38126
+ 37793 38123
+ 51 38128
= 38129 246
= 38128 1
+ 37586 38121
+ 1 38132
+ 831 38123
+ 5 38134
= 38135 8
spec 37822 37594 37823
refl 38133
law 38138
subst 38136 38132 37798 38137 38139
spec 37829 38121 37830
subst 38131 38133 38063 38140 38141
refl 38127
law 38143
subst 38130 38126 38063 38142 38144
spec 38106 38121 38107
subst 38125 38127 38064 38145 38146
* 1 38058
+ 38110 38148
* 5 38060
+ 38113 38150
= 38151 1
+ 38058 38148
+ 38060 38150
= 38154 38104
= 38150 1
+ 52 37871
+ 13858 37873
= 38158 1
+ 1 37871
+ 5 37873
= 38161 8
refl 38160
law 38163
subst 38162 37871 37594 37880 38164
+ 1 37873
= 38158 38166
refl 38157
law 38168
subst 38167 52 1 13876 38169
subst 38159 38160 38121 38165 38170
spec 13883 37789 13884
subst 38156 38157 38121 38171 38172
refl 38153
law 38174
subst 38155 38148 38121 38173 38175
+ 1 38150
= 38151 38177
= 38113 1
+ 19453 37912
+ 19453 37914
= 38181 1
+ 51 37912
+ 51 37914
= 38184 246
refl 38183
law 38186
subst 38185 37912 37789 37941 38187
= 38181 37945
refl 38180
law 38190
subst 38189 19453 51 19454 38191
subst 38182 38183 38058 38188 38192
spec 36495 37789 36496
subst 38179 38180 38058 38193 38194
refl 38149
law 38196
subst 38178 38110 38058 38195 38197
subst 38152 38153 38122 38176 38198
spec 13841 38058 37968
subst 38120 38149 38122 38199 38200
subst 38120 38122 38064 38147 38201
refl 38117
law 38203
subst 38119 38111 38064 38202 38204
+ 1 38114
= 38115 38206
refl 38112
law 38208
subst 38207 38110 38058 38195 38209
subst 38116 38117 38065 38205 38210
* 7218 1
+ 55 13839
= 38212 38213
spec 13842 246 13843
spec 38214 38058 38215
subst 38062 38112 38065 38211 38216
subst 38062 38065 37601 38109 38217
* 208 1
s 38219
* 7286 38220
* 7218 37591
= 38222 38212
= 37591 1
+ 37789 51
+ 37793 51
= 38226 1
+ 51 37586
+ 1 38228
spec 35872 37586 35874
+ 37586 51
+ 1 38231
+ 831 51
+ 5 38233
= 38234 8
= 37656 37993
spec 15 37586 4789
spec 38236 51 38237
refl 38232
law 38239
subst 38235 38231 38228 38238 38240
spec 37829 51 37830
subst 38227 38232 38229 38241 38242
subst 38227 38229 38058 38230 38243
s 37789
= 1 38226
+ 37789 0
s 38247
+ 37793 0
s 38249
= 38250 208
add0 37789
law 38252
refl 38248
law 38254
subst 38251 38247 37789 38253 38255
addS 37789 0
law 38257
subst 38227 38248 38245 38256 38258
refl 38225
law 38260
subst 38246 38225 38245 38259 38261
= 37591 208
= 37590 1
* 246 1
* 6250 5
= 38266 1
+ 55 37586
+ 252 831
= 38269 37993
refl 38268
law 38271
subst 38270 55 1 13831 38272
spec 13841 1 37968
subst 38267 38268 37789 38273 38274
= 37590 64
refl 38219
law 38277
subst 38276 208 246 11874 38278
subst 38264 38265 37789 38275 38279
refl 38220
law 38281
subst 38263 38219 37789 38280 38282
subst 38224 38245 38225 38262 38283
subst 38224 38225 38058 38244 38284
refl 38221
law 38286
subst 38223 38220 38058 38285 38287
* 1 37591
= 37592 38289
s 208
= 18756 1
+ 246 51
= 7228 1
+ 51 11856
= 7235 246
refl 38295
law 38297
subst 38296 11856 246 11858 38298
spec 7250 51 36899
subst 38294 38295 7286 38299 38300
s 246
= 1 7228
+ 246 0
s 38304
+ 6250 0
s 38306
= 38307 208
add0 246
law 38309
refl 38305
law 38311
subst 38308 38304 246 38310 38312
addS 246 0
law 38314
subst 38294 38305 38302 38313 38315
refl 38293
law 38317
subst 38303 38293 38302 38316 38318
= 18756 208
refl 38291
law 38321
subst 38320 208 246 11874 38322
subst 38292 38302 38293 38319 38323
subst 38292 38293 7286 38301 38324
* 38291 38220
refl 38326
law 38327
subst 38290 38291 7286 38325 38328
subst 37593 38221 38059 38288 38329
subst 37593 38059 37601 38218 38330
subst 37593 37601 37604 38057 38331
subst 37589 208 5 18177 38332
mp 37582 37583 38333
intro 38334
mp 37579 4789 38335
intro 38336
gen 38337
mp 211 18170 38338
intro 38339
dne 38340
intro 38341
gen 38342
mp 839 37573 38343
intro 38344
mp 207 24242 16398
intro 38346
gen 38347
mp 830 38345 38348
intro 38349
imp 817 89
all 38351
= 33314 17
imp 38353 89
all 38354
imp 38355 89
imp 38356 89
imp 1087 38357
imp 38358 89
imp 38359 89
all 38360
imp 38361 89
* 208 5
spec 807 38363 4789
spec 38362 17 38364
imp 1095 89
all 38366
imp 38367 89
spec 38366 1 4789
imp 33321 1095
* 872 1
+ 38371 5
= 38372 441
imp 38373 89
all 38374
imp 38375 89
imp 38376 89
imp 22046 38377
imp 38378 89
imp 38379 22055
all 38380
= 810 523
imp 38382 89
all 38383
imp 38384 89
imp 38385 89
imp 330 38386
imp 38387 89
= 523 332
imp 38389 89
all 38390
imp 38391 89
imp 38392 89
imp 330 38393
imp 38394 89
imp 38388 38395
all 38396
all 38397
spec 821 127 4789
spec 38398 17 38399
spec 38381 5 38400
spec 38370 1 38401
mp 817 38402 4789
mp 339 38369 38403
intro 38404
mp 38368 4789 38405
intro 38406
gen 38407
mp 38352 38365 38408
intro 38409
dne 38410
gen 38411
gen 38412
gen 38413
mp 828 38350 38414
intro 38415
mp 816 4789 33444
intro 38417
dne 38418
mp 330 4789 38419
mp 814 4789 4789
intro 38421
intro 38422
mp 816 4789 38423
intro 38424
dne 38425
spec 282 1 4789
= 1 33457
subst 38428 810 142 4789 33465
subst 8080 810 332 33466 38429
mp 333 38427 38430
intro 38431
mp 284 4789 38432
intro 38433
gen 38434
mp 813 38426 38435
intro 38436
dne 38437
mp 336 38420 38438
intro 38439
intro 38440
gen 38441
gen 38442
gen 38443
gen 38444
mp 822 38416 38445
intro 38446
= 796 183
imp 38448 89
all 38449
imp 38450 89
imp 38451 89
imp 794 38452
imp 38453 89
imp 38454 89
all 38455
imp 38456 89
imp 806 38457
all 38458
= 18182 0
imp 38460 89
all 38461
imp 38462 89
imp 38463 89
imp 18181 38464
imp 38465 89
imp 38466 89
all 38467
imp 38468 89
ind 806
+ 58 0
= 38471 0
imp 38472 89
all 38473
imp 38474 89
imp 38475 89
imp 250 38476
imp 38477 89
spec 38467 0 4789
mp 250 4789 36871
* 208 0
+ 38481 0
= 38482 0
spec 38473 0 4789
* 6 0
+ 38485 0
= 38486 1
mul0 208
law 38488
add0 38481
law 38490
subst 38487 38481 0 38489 38491
mp 38483 38484 38492
intro 38493
mp 38475 38480 38494
intro 38495
mp 38478 38479 38496
intro 38497
mp 38469 38470 38498
+ 1042 5
= 38500 271
imp 38501 89
all 38502
imp 38503 89
imp 38504 89
imp 15251 38505
imp 38506 89
imp 38507 89
all 38508
imp 38509 89
mp 800 4789 4789
intro 38511
intro 38512
mp 802 4789 38513
intro 38514
dne 38515
+ 27100 5
= 38517 402
imp 38518 89
all 38519
imp 38520 89
imp 38521 89
imp 2769 38522
imp 38523 89
imp 38524 89
all 38525
imp 38526 89
= 6 271
imp 38528 89
= 18916 402
imp 38530 89
all 38531
imp 38532 89
+ 1042 183
= 38534 271
imp 38535 89
all 38536
imp 38537 89
imp 38538 89
imp 38533 38539
imp 38540 89
spec 38525 6 4789
imp 7304 89
imp 38543 24912
imp 11844 38544
spec 225 6 4789
spec 38545 271 38546
mp 32740 38547 4789
mp 38529 38548 4789
mp 38533 4789 38549
+ 795 6
= 38551 183
spec 38536 1 4789
+ 1039 183
= 38554 1
s 796
s 33487
= 38557 208
refl 38556
law 38559
subst 38558 796 17 4789 38560
addS 795 5
law 38562
subst 38555 38556 183 38561 38563
mp 38552 38553 38564
intro 38565
mp 38538 38550 38566
intro 38567
mp 38541 38542 38568
intro 38569
mp 38527 4789 38570
intro 38571
+ 1042 0
= 38573 271
imp 38574 89
all 38575
imp 38576 89
imp 38577 89
imp 16085 38578
imp 38579 89
spec 38525 0 4789
spec 250 127 4789
mp 16085 4789 38582
* 271 208
+ 38584 0
= 38585 183
spec 38575 208 4789
+ 33877 0
= 38588 1
+ 795 271
= 33722 1
+ 64 1
+ 64 183
= 38592 38593
= 1 402
= 1 183
refl 6
law 38597
subst 38596 6 271 4789 38598
refl 271
law 38600
subst 38595 271 6 38599 38601
+ 58 6
refl 38603
law 38604
subst 38594 6 271 38602 38605
subst 38591 38551 183 38564 38606
mulS 271 1
law 38608
add0 38584
law 38610
subst 38589 38584 38590 38609 38611
subst 38589 38590 183 38607 38612
mp 38586 38587 38613
intro 38614
mp 38577 38583 38615
intro 38616
mp 38580 38581 38617
intro 38618
mp 38527 4789 38619
intro 38620
mp 38529 38572 38621
intro 38622
dne 38623
mp 38527 4789 38624
intro 38625
gen 38626
mp 799 38516 38627
intro 38628
dne 38629
intro 38630
mp 802 4789 33614
intro 38632
dne 38633
mp 794 38631 38634
mp 38510 4789 38635
intro 38636
gen 38637
mp 805 4789 38638
intro 38639
dne 38640
intro 38641
gen 38642
mp 38459 38499 38643
gen 38644
mp 808 38447 38645
intro 38646
imp 24917 776
imp 737 38648
all 38649
imp 38650 780
imp 38651 89
imp 38652 89
imp 737 38653
imp 38654 89
imp 38655 89
all 38656
imp 38657 89
imp 788 38658
all 38659
imp 3664 776
imp 737 38661
all 38662
imp 38663 215
imp 38664 89
imp 38665 89
imp 737 38666
imp 38667 89
imp 38668 89
all 38669
imp 38670 89
ind 788
= 59 183
imp 38673 89
all 38674
imp 38675 89
imp 3664 38676
imp 737 38677
all 38678
imp 117 89
imp 38679 38680
imp 38681 89
imp 38682 89
imp 250 38683
imp 38684 89
spec 38669 208 4789
spec 196 0 4789
spec 8745 1 8746
spec 8744 0 38688
mp 737 38689 4789
mp 3664 38690 4789
mp 18836 38687 38691
intro 38692
dne 38693
intro 38694
intro 38695
gen 38696
mp 38679 4789 38697
mp 117 38698 33296
intro 38699
mp 38682 38480 38700
intro 38701
mp 38685 38686 38702
intro 38703
mp 38671 38672 38704
= 8 402
imp 38706 89
all 38707
imp 38708 89
imp 38709 776
imp 737 38710
all 38711
imp 1106 89
imp 38712 38713
imp 38714 89
imp 38715 89
imp 737 38716
imp 38717 89
imp 38718 89
all 38719
imp 38720 89
* 5 183
= 246 38722
imp 38723 89
all 38724
imp 38725 89
* 17 271
= 59 38727
imp 38728 89
all 38729
imp 38730 89
imp 24917 38731
imp 737 38732
all 38733
= 128 38722
imp 38735 89
all 38736
imp 38737 89
imp 38738 89
imp 38734 38739
imp 38740 89
imp 38741 89
imp 38726 38742
imp 38743 89
spec 38719 38035 4789
spec 744 1 4789
spec 743 6 38746
mp 737 38747 4789
spec 250 5 4789
mp 16418 38748 38749
mp 38726 4789 38750
imp 38596 89
spec 14306 183 14308
imp 855 907
imp 737 38754
spec 38755 1 4789
mp 737 38756 4789
spec 759 17 15252
spec 224 183 22658
mp 24917 38759 4789
mp 38752 38760 4789
mp 794 38758 38761
mp 772 38757 38762
mp 776 38753 38763
mp 38731 4789 38764
intro 38765
= 64 38722
spec 38729 5 4789
= 8533 38727
subst 3568 1 183 4789 11205
* 1 271
= 795 38771
spec 66 183 4789
spec 38772 5 38773
subst 38769 183 1 38770 38774
mp 38767 38768 38775
intro 38776
mp 38731 4789 38777
intro 38778
mp 38752 38766 38779
intro 38780
dne 38781
intro 38782
intro 38783
gen 38784
mp 38734 4789 38785
= 8 38722
imp 38787 89
all 38788
imp 38789 89
spec 14447 1 14448
spec 11968 38035 38791
mp 136 38792 4789
spec 767 1 4789
spec 766 6 38794
mp 16418 38795 38749
mp 38790 38793 38796
mp 38738 38786 38797
intro 38798
mp 38741 38751 38799
intro 38800
mp 38744 38745 38801
intro 38802
intro 38803
mp 136 4789 4789
intro 38805
intro 38806
mp 781 4789 38807
intro 38808
dne 38809
mp 136 38804 38810
intro 38811
mp 779 4789 4789
intro 38813
intro 38814
mp 781 4789 38815
intro 38816
dne 38817
mp 779 38812 38818
intro 38819
mp 782 4789 4789
intro 38821
intro 38822
mp 784 4789 38823
intro 38824
dne 38825
mp 782 38820 38826
intro 38827
mp 784 4789 32706
intro 38829
dne 38830
mp 737 38828 38831
intro 38832
mp 785 38833 4789
mp 38721 4789 38834
intro 38835
gen 38836
mp 787 4789 38837
intro 38838
dne 38839
intro 38840
gen 38841
mp 38660 38705 38842
gen 38843
mp 790 38647 38844
intro 38845
+ 14500 1
= 38847 69
imp 38848 89
all 38849
imp 38850 89
= 25 14500
imp 38852 89
all 38853
imp 38854 89
= 128 35309
imp 38856 89
all 38857
imp 38858 89
+ 35309 1
= 38860 5
imp 38861 89
all 38862
imp 38863 89
imp 38864 136
imp 38859 38865
spec 11969 13858 11970
spec 38866 59 38867
= 5 13858
spec 33966 13858 33967
= 1 14500
refl 13858
law 38872
subst 38871 13858 5 11207 38873
mp 38869 38870 38874
mp 38855 38868 38875
= 38860 163
imp 38877 89
all 38878
imp 38879 89
imp 737 38880
imp 15146 38881
= 162 3819
imp 38883 89
all 38884
imp 38885 89
imp 123 38886
imp 25631 38887
all 38888
= 15690 163
imp 38890 89
all 38891
imp 38892 89
imp 123 38893
imp 12035 38894
all 38895
all 38896
spec 172 5 4789
spec 38897 5 38898
spec 38889 51 38899
spec 38882 1 38900
mp 11806 38901 11983
mp 737 38902 4789
mp 38851 38876 38903
intro 38904
gen 38905
gen 38906
mp 768 38846 38907
intro 38908
+ 7236 1
= 38910 7234
imp 38911 89
all 38912
imp 38913 89
= 11560 18
imp 38915 89
all 38916
imp 38917 89
imp 38918 4253
all 38919
spec 181 5 4789
spec 38920 1 38921
spec 179 51 38922
= 184 7234
imp 38924 89
all 38925
imp 38926 89
= 38910 183
imp 38928 89
all 38929
imp 38930 89
+ 7446 1
= 38932 271
imp 38933 89
all 38934
imp 38935 89
= 38932 5
imp 38937 89
all 38938
imp 38939 89
imp 11844 38940
imp 38936 38941
+ 7448 1
= 38943 17
imp 38944 89
all 38945
imp 38946 89
= 38943 5
imp 38948 89
all 38949
imp 38950 89
imp 123 38951
imp 38947 38952
all 38953
spec 140 7234 4789
spec 38954 6 38955
spec 38942 11856 38956
= 7234 6
imp 7306 38940
spec 125 7234 4789
spec 38959 6 38960
subst 38596 6 6250 7323 38598
subst 7306 6250 6 38962 7241
mp 38958 38961 38963
mp 38931 38957 38964
= 7 7234
imp 38966 89
all 38967
imp 38968 89
imp 201 11844
imp 16141 38970
spec 21315 208 21316
spec 38971 11856 38972
mp 188 38973 4789
= 208 11856
spec 11853 11856 11854
subst 11859 11856 246 11858 11872
subst 11852 246 11856 38977 11874
mp 38975 38976 38978
mp 38969 38974 38979
mp 38927 38965 38980
mp 38914 38923 38981
intro 38982
gen 38983
gen 38984
mp 761 38909 38985
intro 38986
= 3821 840
imp 38988 89
all 38989
imp 38990 89
* 127 64
= 38992 69
spec 38989 64 4789
* 142 9035
= 38995 1
subst 12637 746 17 4789 12639
spec 9057 5 10016
subst 12635 12632 38992 38998 12639
subst 38996 12632 69 38997 38999
mp 38993 38994 39000
intro 39001
mp 38991 4789 39002
intro 39003
gen 39004
mp 749 4789 39005
intro 39006
dne 39007
intro 39008
gen 39009
gen 39010
gen 39011
mp 758 38987 39012
intro 39013
+ 19453 1
= 39015 69
imp 39016 89
all 39017
imp 39018 89
= 246 19453
imp 39020 89
all 39021
imp 39022 89
= 39015 5
imp 39024 89
all 39025
imp 39026 89
imp 39027 737
imp 39023 39028
spec 8745 19453 8746
spec 39029 59 39030
= 51 19453
imp 14321 737
spec 125 51 4789
spec 39033 19453 39034
= 1 19453
refl 19453
law 39037
subst 39036 19453 51 19454 39038
mp 39032 39035 39039
mp 39023 39031 39040
= 39015 163
imp 39042 89
all 39043
imp 39044 89
imp 737 39045
imp 969 39046
= 34150 3819
imp 39048 89
all 39049
imp 39050 89
imp 123 39051
imp 851 39052
all 39053
spec 34165 5 34166
spec 39054 51 39055
spec 39047 1 39056
mp 733 39057 4789
mp 737 39058 4789
mp 39019 39041 39059
intro 39060
intro 39061
gen 39062
gen 39063
mp 745 39014 39064
intro 39065
= 51 351
imp 39067 89
all 39068
imp 39069 89
imp 39070 89
imp 349 39071
imp 39072 89
imp 23985 39073
imp 714 39074
all 39075
all 39076
imp 39077 24004
imp 39078 89
imp 39079 89
imp 23978 39080
imp 39081 89
imp 39082 89
all 39083
imp 39084 89
spec 727 51 4789
= 342 24046
imp 39087 89
all 39088
imp 39089 89
+ 24051 340
= 51 39091
imp 39092 89
all 39093
imp 39094 89
imp 39095 89
imp 39090 39096
imp 39097 89
imp 24042 39098
imp 714 39099
all 39100
all 39101
imp 39102 24064
imp 39103 89
imp 39104 89
imp 24027 39105
imp 39106 89
spec 39083 51 4789
mp 39102 4789 24127
mp 24027 39109 24108
intro 39110
mp 39104 24109 39111
intro 39112
mp 39107 39108 39113
intro 39114
mp 39085 39086 39115
intro 39116
mp 729 39066 39117
intro 39118
mp 612 4789 16393
spec 21315 1 21316
spec 11846 5 39121
mp 201 39122 4789
mp 219 39123 4789
mp 24113 24114 39124
intro 39125
dne 39126
intro 39127
mp 704 39120 39128
intro 39129
intro 39130
gen 39131
gen 39132
mp 710 39119 39133
intro 39134
= 0 259
imp 39136 89
all 39137
imp 39138 89
imp 39139 89
imp 257 39140
imp 39141 89
= 0 280
imp 39143 89
all 39144
imp 39145 89
imp 39146 89
imp 277 39147
imp 39148 89
= 3107 278
imp 39150 89
all 39151
imp 39152 89
imp 39153 295
= 297 302
imp 39155 89
all 39156
imp 39157 89
= 303 404
imp 3152 478
imp 39160 89
imp 39161 89
imp 39159 39162
imp 39163 89
imp 39164 89
all 39165
imp 39166 89
imp 39167 89
all 39168
imp 39169 89
imp 39170 89
all 39171
imp 39172 89
imp 39173 89
all 39174
imp 39175 89
imp 39158 39176
imp 39177 89
imp 39154 39178
imp 39179 89
imp 10677 540
imp 39181 89
imp 39182 89
imp 319 39183
imp 39184 89
imp 39185 89
all 39186
imp 39187 89
imp 39188 89
all 39189
imp 39190 89
imp 39191 553
imp 39192 89
imp 39193 89
imp 39180 39194
imp 39195 89
imp 39196 89
all 39197
imp 39198 89
imp 39199 89
all 39200
imp 39201 89
= 0 575
imp 39203 89
all 39204
imp 39205 89
imp 39206 89
imp 573 39207
imp 39208 89
imp 39209 89
imp 39202 39210
imp 39211 89
imp 39212 89
imp 39149 39213
imp 39214 89
imp 39215 89
all 39216
imp 39217 89
imp 39218 89
all 39219
imp 39220 89
imp 270 39221
all 39222
imp 39223 89
imp 39142 39224
imp 39225 89
imp 39226 89
imp 39142 39227
imp 39228 89
imp 39229 89
all 39230
imp 39231 89
spec 606 0 4789
* 51 0
s 39234
= 246 39235
imp 39236 89
all 39237
imp 39238 89
* 1 39235
+ 39240 0
= 0 39241
imp 39242 89
all 39243
imp 39244 89
imp 39245 89
imp 39239 39246
imp 39247 89
* 271 0
s 39249
= 184 39250
imp 39251 89
all 39252
imp 39253 89
* 1 39250
+ 39255 17
= 0 39256
imp 39257 89
all 39258
imp 39259 89
imp 39260 89
imp 39254 39261
imp 39262 89
* 567 0
s 39264
= 566 39265
imp 39266 89
all 39267
imp 39268 89
* 1 39265
+ 39270 18
= 0 39271
imp 39272 89
all 39273
imp 39274 89
imp 39275 89
imp 39269 39276
imp 39277 89
imp 39278 89
imp 2579 39279
imp 39280 89
imp 39281 89
imp 39263 39282
imp 39283 89
imp 39284 89
all 39285
imp 39286 89
imp 39287 89
all 39288
imp 39289 89
imp 270 39290
all 39291
imp 39292 89
imp 39248 39293
imp 39294 89
imp 39295 89
imp 39248 39296
imp 39297 89
spec 39230 0 4789
spec 250 39234 4789
mp 39239 4789 39300
* 0 39235
+ 39302 0
= 0 39303
spec 39243 0 4789
= 1 39303
= 39303 1
+ 0 0
= 39303 6236
= 39302 1
* 0 51
spec 49 51 4789
= 39302 48
= 39235 208
mul0 51
law 39315
refl 39235
law 39317
subst 39314 39234 0 39316 39318
refl 39302
law 39320
subst 39313 39235 51 39319 39321
subst 39310 39311 0 39312 39322
refl 39303
law 39324
subst 39309 39302 0 39323 39325
subst 39307 39308 0 25917 39326
subst 39306 39303 0 39327 39325
mp 39304 39305 39328
intro 39329
mp 39245 39301 39330
intro 39331
mp 39248 4789 39332
mp 39292 39333 36013
intro 39334
mp 39295 39333 39335
intro 39336
mp 39298 39299 39337
intro 39338
mp 39232 39233 39339
intro 39340
gen 39341
gen 39342
mp 610 39135 39343
intro 39344
gen 16424
mp 251 39345 39346
intro 39347
imp 132 89
= 236 235
= 235 14930
imp 39351 15304
imp 1996 39352
= 14930 236
imp 39354 3926
imp 4253 39355
all 39356
spec 241 5 4789
spec 39357 17 39358
spec 39353 1 39359
imp 38713 855
spec 221 17 4789
spec 39361 5 39362
mp 39349 39363 4789
mp 866 39360 39364
* 127 6
= 1 39366
refl 235
law 39368
subst 39367 235 236 4789 39369
mp 39350 39365 39370
subst 3711 5 17 39371 11430
mp 37 4789 39372
intro 39373
= 14930 235
imp 39375 21033
imp 147 39376
* 142 208
= 39378 236
imp 39379 15906
imp 4246 39380
all 39381
spec 241 17 4789
spec 39382 5 39383
spec 39377 1 39384
mp 132 39385 4789
mp 237 39386 4789
mp 37 4789 39387
intro 39388
mp 39349 39374 39389
intro 39390
dne 39391
intro 39392
gen 39393
gen 39394
gen 39395
mp 245 39348 39396
intro 39397
= 38035 0
= 142 143
= 1 7516
refl 7514
law 39402
subst 39401 7514 127 7520 39403
subst 39400 0 1 14391 39404
subst 9582 128 17 4789 39405
intro 39406
= 38592 0
= 29546 0
imp 39409 206
spec 233 64 4789
spec 39410 1 39411
+ 9035 5
= 39413 1
= 1 38722
mulS 1 5
law 39416
refl 38035
law 39418
subst 39415 38035 38592 39417 39419
subst 39414 38035 0 4789 39420
mp 39408 39412 39421
mp 206 39407 39422
intro 39423
+ 39366 38035
+ 39366 0
= 39425 39426
+ 1 38722
= 39428 6236
= 38722 0
imp 39429 39430
+ 1 38727
= 39432 13
= 38727 5
imp 39433 39434
all 39435
spec 46 38035 4789
spec 39436 0 39437
spec 39431 39366 39438
* 142 183
+ 39440 38722
= 39441 1
* 128 6
* 11559 183
= 39444 1
* 17 6
* 127 183
= 39447 1
+ 39440 0
= 1 39449
add0 39366
law 39451
refl 39426
law 39453
subst 39450 39426 39366 39452 39454
= 1 39440
refl 39366
law 39457
subst 39456 39366 39446 4789 39458
subst 39448 39366 39426 39455 39459
* 1 183
= 39444 39461
refl 39443
law 39463
subst 39462 128 17 4789 39464
subst 39445 39446 39426 39460 39465
+ 9069 127
+ 64 39467
+ 1 39468
= 1 39444
* 8563 6250
+ 5 142
* 39472 7224
= 39473 1
+ 1 64
+ 39475 39467
+ 37112 1
+ 5 29546
= 39477 39478
spec 22 64 34543
spec 39479 39467 39480
* 1 6250
* 127 6250
+ 39482 39483
* 5 7224
* 142 7224
+ 39485 39486
= 39487 1
+ 39475 39483
+ 37112 39486
= 39490 39477
= 39486 1
+ 127 9069
spec 7452 9069 7453
+ 35309 163
+ 14532 161
= 39496 1
+ 127 163
+ 142 161
= 39499 143
refl 39498
law 39501
subst 39500 163 9069 9984 39502
= 39496 37394
spec 53 127 4789
refl 39495
law 39506
subst 39504 35309 127 39505 39507
subst 39497 39498 39493 39503 39508
* 142 246
+ 14532 3821
= 39510 39511
spec 37179 51 37180
spec 39512 5 39513
subst 39492 39495 39493 39509 39514
subst 39492 39493 39467 39494 39515
refl 39489
law 39517
subst 39491 39483 39467 39516 39518
+ 1 39486
= 39487 39520
= 39485 1
+ 52 64
+ 13858 9035
+ 1 9035
= 39524 39525
refl 39523
law 39527
subst 39526 52 1 13876 39528
spec 13883 5 13884
subst 39522 39523 39475 39529 39530
refl 39484
law 39532
subst 39521 39482 39475 39531 39533
subst 39488 39489 39476 39519 39534
* 39472 1
+ 59 3821
= 39536 39537
spec 79 127 34659
spec 39538 6250 39539
subst 39474 39484 39476 39535 39540
subst 39474 39476 39469 39481 39541
* 8563 6
* 39472 183
= 39544 39536
refl 39543
law 39546
subst 39545 6 6250 7323 39547
spec 7452 1 7453
subst 39462 128 8563 39549 39464
subst 39445 39543 39471 39548 39550
subst 39445 39471 39469 39542 39551
subst 39470 39443 39469 39552 39464
+ 39467 39475
+ 4052 142
+ 39555 37112
= 39556 1
+ 64 127
+ 1 39558
+ 9069 39559
+ 9035 142
+ 5 39561
+ 4052 39562
= 39563 1
+ 9069 39558
+ 1 39565
+ 4052 39561
+ 5 39567
= 39568 8
+ 4052 29546
+ 9035 36360
= 39570 39571
spec 37286 64 37287
spec 39572 127 39573
refl 39566
law 39575
subst 39569 39565 39468 39574 39576
spec 37286 1 37287
spec 36362 39558 39578
subst 39564 39566 39469 39577 39579
+ 127 39475
+ 9069 39581
+ 142 37112
+ 4052 39583
= 39584 36360
= 39583 1
+ 127 64
+ 1 39587
+ 142 9035
+ 5 39589
= 39590 8
spec 7452 64 7453
refl 39588
law 39593
subst 39591 39587 39558 39592 39594
spec 11545 64 34949
subst 39586 39588 39559 39595 39596
refl 39582
law 39598
subst 39585 39581 39559 39597 39599
+ 39555 1
+ 4052 143
= 39601 39602
+ 2333 5
+ 39604 1
= 39605 37282
all 39606
spec 23 9069 4789
spec 39607 127 39608
spec 39603 39475 39609
subst 39557 39582 39560 39600 39610
subst 39557 39560 39469 39580 39611
+ 39467 38035
+ 39555 38722
= 39614 39601
= 38722 1
= 38722 59
subst 39617 6 6250 7323 39419
subst 39616 39482 39475 39531 39618
refl 39613
law 39620
subst 39615 38035 39475 39619 39621
= 39441 39428
= 39440 1
= 39440 3821
subst 39625 6 6250 7323 39458
subst 39624 39483 39467 39516 39626
refl 39425
law 39628
subst 39623 39366 39467 39627 39629
subst 39442 39613 39554 39622 39630
subst 39442 39554 39469 39612 39631
subst 39442 39469 39443 39553 39632
subst 39442 39443 39426 39466 39633
mp 39427 39439 39634
mp 39399 39424 39635
mp 21033 4789 39636
intro 39637
gen 39638
mp 131 4789 39639
intro 39640
dne 39641
intro 39642
intro 39643
gen 39644
gen 39645
gen 39646
mp 242 39398 39647
intro 39648
+ 5 208
= 39650 0
imp 39651 18762
imp 232 39652
all 39653
= 6236 0
imp 39655 611
ind 232
mp 39656 39657 16393
= 9 0
nz 8
law 39660
= 565 1
+ 17 6
= 1 39663
addS 5 1
law 39665
refl 39650
law 39667
subst 39664 39650 9 39666 39668
subst 39662 39650 0 4789 39669
mp 39659 39661 39670
intro 39671
dne 39672
intro 39673
intro 39674
gen 39675
mp 39654 39658 39676
gen 39677
mp 234 39649 39678
intro 39679
spec 23682 1 23683
mp 123 39681 4789
mp 202 39682 4789
mp 201 39122 39683
mp 219 39684 4789
mp 24113 24114 39685
intro 39686
dne 39687
intro 39688
intro 39689
gen 39690
gen 39691
mp 230 39680 39692
intro 39693
spec 1989 1 4789
= 25048 1
= 1 148
refl 150
law 39698
subst 39697 150 17 4789 39699
subst 3692 17 150 39700 5038
= 25048 143
+ 51 8563
+ 127 208
+ 142 6
= 1 39705
= 39705 1
+ 142 6250
= 39708 1
+ 51 11559
= 39710 246
refl 11541
law 39712
subst 39711 128 8563 39549 39713
spec 13759 1 13765
subst 39709 11541 39703 39714 39715
= 39705 143
refl 39704
law 39718
subst 39717 208 246 11874 39719
subst 39707 11540 39703 39716 39720
subst 39706 39704 39703 39721 39719
+ 7436 5
= 39723 1
spec 7460 1 7461
subst 39724 11541 39703 39714 39725
= 25048 13
refl 440
law 39728
subst 39727 271 3487 7530 39729
subst 39696 11896 39703 39726 39730
subst 39696 39703 39704 39722 39731
subst 39702 208 5 18177 39732
subst 39696 150 17 39701 39733
mp 1954 39695 39734
intro 39735
mp 1991 4789 39736
intro 39737
gen 39738
mp 211 24243 39739
intro 39740
dne 39741
mp 1957 4789 39742
intro 39743
= 127 128
subst 39745 0 1 14391 11244
subst 5455 25 5 4789 39746
mp 37 4789 39747
intro 39748
dne 39749
mp 1957 4789 39750
intro 39751
mp 207 39744 39752
intro 39753
dne 39754
mp 1957 4789 39755
intro 39756
gen 39757
mp 122 4789 39758
intro 39759
dne 39760
intro 39761
intro 39762
gen 39763
gen 39764
mp 226 39694 39765
intro 39766
imp 1558 24885
all 39768
imp 221 39769
all 39770
imp 112 89
imp 39772 3664
all 39773
ind 221
mp 112 4789 14459
intro 39776
dne 39777
intro 39778
gen 39779
mp 39774 39775 39780
spec 190 1 4789
spec 189 17 39782
spec 39361 1 4789
imp 1106 16113
spec 190 17 4789
spec 39785 1 39786
mp 136 39787 4789
subst 16089 208 5 18177 39788
mp 1957 4789 39789
intro 39790
mp 780 39784 39791
mp 772 39783 39792
subst 38709 208 5 18177 39793
mp 15172 4789 39794
intro 39795
gen 39796
mp 211 24243 39797
intro 39798
dne 39799
mp 24885 4789 39800
intro 39801
spec 112 6 4789
subst 24917 0 1 14391 39803
mp 24885 4789 39804
intro 39805
mp 207 39802 39806
intro 39807
dne 39808
intro 39809
gen 39810
intro 39811
gen 39812
mp 39771 39781 39813
mp 222 39767 39814
intro 39815
imp 18762 89
= 6 208
imp 39818 89
all 39819
imp 39820 89
imp 39817 39821
imp 213 39822
all 39823
imp 611 89
= 0 208
imp 39826 89
all 39827
imp 39828 89
imp 39825 39829
ind 213
mp 611 4789 11943
intro 39832
dne 39833
intro 39834
mp 39830 39831 39835
= 208 208
spec 39819 1 4789
mp 39837 39838 18977
intro 39839
intro 39840
intro 39841
gen 39842
mp 39824 39836 39843
mp 214 39816 39844
intro 39845
spec 125 1 4789
spec 124 5 39847
subst 3711 5 1 4789 11430
mp 3568 39848 39849
mp 219 39123 39850
mp 24113 24114 39851
intro 39852
intro 39853
gen 39854
gen 39855
mp 205 39846 39856
intro 39857
nz 1
law 39859
= 39650 7307
+ 1 6
= 39862 6236
= 6 0
imp 39863 39864
= 7327 13
= 183 5
imp 39866 39867
all 39868
spec 46 208 4789
spec 39869 0 39870
spec 39865 5 39871
= 39663 1
= 1 7309
refl 7307
law 39875
subst 39874 7307 5 7313 39876
subst 36882 5 7307 39877 4789
+ 17 6250
= 39879 1
spec 13704 1 13710
subst 39880 7249 36879 36889 39881
= 39663 25
subst 39883 208 246 11874 39668
subst 39873 35871 36879 39882 39884
subst 39873 36879 7 36897 39885
subst 39873 7 7307 39878 39886
mp 39861 39872 39887
mp 18762 39860 39888
mp 89 4789 39889
intro 39890
gen 39891
mp 194 4789 39892
intro 39893
dne 39894
intro 39895
gen 39896
mp 197 39858 39897
intro 39898
spec 16139 1 4789
+ 271 5
= 39901 208
= 1 150
refl 25
law 39904
subst 39903 25 5 4789 39905
subst 3711 5 25 39906 11430
= 39901 1
+ 51 42
s 25
= 1 13694
= 13694 1
+ 42 51
= 13700 1
+ 1 7224
spec 35872 17 35874
+ 1 7236
= 13712 8
refl 39917
law 39919
subst 39918 7236 7224 11516 39920
+ 13696 1
= 39922 13706
spec 22 17 34543
spec 39923 51 39924
subst 39914 39917 39915 39921 39925
subst 39914 39915 39909 39916 39926
s 42
= 1 13700
+ 42 0
s 39930
= 13730 208
add0 42
law 39933
refl 39931
law 39935
subst 39932 39930 42 39934 39936
addS 42 0
law 39938
subst 39914 39931 39928 39937 39939
refl 39913
law 39941
subst 39929 39913 39928 39940 39942
= 13694 208
refl 39910
law 39945
subst 39944 25 42 17256 39946
subst 39912 39928 39913 39943 39947
subst 39912 39913 39909 39927 39948
subst 39911 39910 39909 39949 39946
+ 3487 5
= 39951 1
= 13753 246
refl 7246
law 39954
subst 39953 25 42 17256 39955
= 11896 11541
spec 7251 17 7252
spec 39957 1 39958
subst 39952 7246 39909 39956 39959
= 39901 13
refl 184
law 39962
subst 39961 183 7224 11529 39963
subst 39908 7245 39909 39960 39964
subst 39908 39909 39910 39950 39965
subst 39902 25 5 39907 39966
mp 185 39900 39967
intro 39968
mp 16141 4789 39969
intro 39970
gen 39971
mp 122 4789 39972
intro 39973
dne 39974
intro 39975
gen 39976
gen 39977
mp 191 39899 39978
intro 39979
spec 145 1 4789
+ 128 5
= 39982 18
= 11560 128
imp 39984 12044
= 32265 8
imp 39986 12092
all 39987
spec 40 128 4789
spec 39988 17 39989
spec 39985 5 39990
+ 11559 17
= 39992 1
+ 1 13696
+ 148 5
= 1 39995
= 39995 1
+ 11487 5
= 39998 1
+ 5 8563
spec 32 127 34807
+ 17 11559
= 40002 25
refl 13706
law 40004
subst 40003 128 8563 39549 40005
spec 13719 1 13723
subst 39999 13706 40000 40006 40007
subst 39999 40000 39994 40001 40008
= 39995 13
refl 174
law 40011
subst 40010 150 13696 13744 40012
subst 39997 39922 39994 40009 40013
subst 39996 174 39994 40014 40012
+ 8563 5
+ 39472 17
= 40017 1
+ 1 150
+ 5 148
= 40020 8
refl 40019
law 40022
subst 40021 150 13696 13744 40023
+ 39472 1
= 40025 11544
spec 22 127 34543
spec 40026 5 40027
subst 40018 40019 39994 40024 40028
= 39992 42
refl 39982
law 40031
subst 40030 128 8563 39549 40032
subst 39993 40016 39994 40029 40033
subst 39993 39994 174 40015 40034
subst 39993 174 18 4789 40035
mp 39983 39991 40036
mp 129 39981 40037
intro 40038
mp 147 4789 40039
intro 40040
gen 40041
mp 177 4789 40042
intro 40043
dne 40044
intro 40045
gen 40046
gen 40047
gen 40048
mp 182 39980 40049
intro 40050
+ 4397 1
= 40052 161
imp 40053 89
all 40054
imp 40055 89
+ 11355 1
= 40057 4397
imp 40058 89
all 40059
imp 40060 89
+ 9069 3821
+ 4397 40062
= 40063 161
spec 40059 40062 4789
+ 4052 64
+ 11355 40066
= 40067 2913
= 1 12143
refl 951
law 40070
subst 40069 951 142 4789 40071
subst 4236 142 951 40072 9910
* 12143 5
+ 4052 40074
+ 11355 40075
* 12143 1
= 40076 40077
= 1 11559
refl 128
law 40080
subst 40079 128 17 4789 40081
subst 3692 17 128 40082 5038
= 40076 1
+ 9069 2333
+ 6292 40085
+ 64 40086
* 951 128
* 12143 11559
= 1 40089
= 40089 1
+ 5 278
* 40092 8563
+ 17 441
* 40094 39472
= 40095 1
+ 64 9069
+ 6292 2333
+ 40097 40098
+ 9035 4052
+ 2839 14656
+ 40100 40101
= 40102 1
+ 9069 40098
+ 64 40104
+ 4052 40101
+ 9035 40106
= 40107 29546
+ 4052 34478
+ 2839 36360
= 40109 40110
spec 37286 6292 37287
spec 40111 2333 40112
refl 40105
law 40114
subst 40108 40104 40086 40113 40115
+ 40100 1
= 40117 39571
spec 30428 9069 30429
spec 40118 40098 40119
subst 40103 40105 40087 40116 40120
* 5 8563
* 278 8563
+ 40122 40123
* 17 39472
* 441 39472
+ 40125 40126
= 40127 1
+ 40097 40123
+ 40100 40126
= 40130 40117
= 40126 1
+ 3788 4397
+ 6304 11355
= 40134 1
+ 6292 4397
+ 2839 11355
= 40137 34478
refl 40136
law 40139
subst 40138 4397 2333 29309 40140
+ 1 11355
= 40134 40142
refl 40133
law 40144
subst 40143 3788 6292 29353 40145
subst 40135 40136 40098 40141 40146
* 441 8
+ 6304 5207
= 40148 40149
spec 17984 1 17985
spec 40150 127 40151
subst 40132 40133 40098 40147 40152
refl 40129
law 40154
subst 40131 40123 40098 40153 40155
+ 1 40126
= 40127 40157
= 40125 1
+ 59 9069
+ 69 4052
= 40161 37134
refl 40160
law 40163
subst 40162 59 64 12652 40164
spec 72 127 29958
subst 40159 40160 40097 40165 40166
refl 40124
law 40168
subst 40158 40122 40097 40167 40169
subst 40128 40129 40099 40156 40170
* 40094 1
+ 70 5207
= 40172 40173
spec 29588 278 29589
spec 40174 8563 40175
subst 40096 40124 40099 40171 40176
subst 40096 40099 40087 40121 40177
* 40092 128
* 40094 11559
= 40180 40172
refl 40179
law 40182
subst 40181 128 8563 39549 40183
* 1 11559
= 40089 40185
spec 17323 5 17324
refl 40088
law 40188
subst 40186 951 40092 40187 40189
subst 40091 40179 40093 40184 40190
subst 40091 40093 40087 40178 40191
subst 40090 40088 40087 40192 40189
+ 6292 9069
+ 64 40194
+ 2333 40195
+ 2839 4052
+ 9035 40197
+ 14656 40198
= 40199 1
+ 2333 40194
+ 64 40201
+ 14656 40197
+ 9035 40203
= 40204 29546
= 40203 1
+ 2333 9069
+ 6292 40207
+ 14656 4052
+ 2839 40209
= 40210 34478
+ 14656 1
+ 1 14656
= 40212 40213
spec 15 2333 4789
spec 40214 9069 40215
refl 40208
law 40217
subst 40211 40207 40085 40216 40218
+ 14656 34478
+ 2839 40212
= 40220 40221
+ 14751 8
+ 14751 1
+ 5 40224
= 40223 40225
all 40226
spec 34 2333 4789
spec 40227 6292 40228
spec 40222 9069 40229
subst 40206 40208 40086 40219 40230
refl 40202
law 40232
subst 40205 40201 40086 40231 40233
+ 14656 29546
+ 9035 40212
= 40235 40236
spec 40227 64 40228
spec 40237 40194 40238
subst 40200 40202 40087 40234 40239
* 951 1
+ 9069 40241
+ 2333 40242
+ 14656 40075
= 40244 40212
= 40075 1
+ 64 6292
+ 9069 40247
+ 9035 2839
+ 4052 40249
= 40250 1
+ 9069 6292
+ 64 40252
+ 4052 2839
+ 9035 40254
= 40255 29546
spec 37135 6292 37136
refl 40253
law 40258
subst 40256 40252 40194 40257 40259
spec 39572 6292 39573
subst 40251 40253 40195 40260 40261
= 40075 36360
= 40074 1
* 40092 1
* 40094 5
= 40266 1
+ 59 3788
+ 69 6304
= 40269 1
+ 64 3788
+ 9035 6304
= 40272 29546
refl 40271
law 40274
subst 40273 3788 6292 29353 40275
= 40269 17953
refl 40268
law 40278
subst 40277 59 64 12652 40279
subst 40270 40271 40247 40276 40280
spec 40174 1 40175
subst 40267 40268 40247 40281 40282
= 40074 64
refl 40241
law 40285
subst 40284 951 40092 40187 40286
subst 40264 40265 40247 40283 40287
refl 40242
law 40289
subst 40263 40241 40247 40288 40290
subst 40246 40248 40195 40262 40291
refl 40243
law 40293
subst 40245 40242 40195 40292 40294
+ 1 40075
= 40076 40296
+ 4397 40242
refl 40298
law 40299
subst 40297 4397 2333 29309 40300
subst 40084 40243 40196 40295 40301
subst 40084 40196 40087 40240 40302
subst 40084 40087 40088 40193 40303
subst 40078 128 17 40083 40304
subst 40068 951 142 40073 40305
mp 40064 40065 40306
intro 40307
mp 40061 4789 40308
intro 40309
gen 40310
mp 131 4789 40311
intro 40312
dne 40313
mp 40056 4789 40314
intro 40315
gen 40316
mp 146 4789 40317
intro 40318
dne 40319
intro 40320
intro 40321
gen 40322
gen 40323
gen 40324
gen 40325
mp 173 40051 40326
intro 40327
+ 1286 1
= 40329 148
imp 40330 89
all 40331
imp 40332 89
+ 4172 1
= 40334 1286
imp 40335 89
all 40336
imp 40337 89
+ 1286 8
= 40339 148
spec 40336 8 4789
+ 4172 18
= 40342 8563
+ 12143 1
= 40342 40344
= 40342 1
+ 5 11536
+ 1 40347
+ 951 128
+ 12143 11559
= 1 40350
= 40350 1
+ 40092 8563
+ 40094 39472
= 40354 1
+ 1 11536
+ 5 40356
spec 32 11536 34807
+ 278 8563
+ 5 40359
+ 441 39472
+ 17 40361
= 40362 25
= 40361 1
+ 1 1286
+ 5 4172
= 40366 8
spec 17323 127 17324
refl 40365
law 40369
subst 40367 1286 11536 40368 40370
spec 27940 1 27941
spec 11506 127 40372
subst 40364 40365 40356 40371 40373
refl 40360
law 40375
subst 40363 40359 40356 40374 40376
+ 40094 1
+ 17 1355
= 40378 40379
spec 13721 278 13722
spec 40380 8563 40381
subst 40355 40360 40357 40377 40382
subst 40355 40357 40348 40358 40383
+ 40092 128
+ 40094 11559
= 40386 40378
refl 40385
law 40388
subst 40387 128 8563 39549 40389
+ 1 11559
= 40350 40391
refl 40349
law 40393
subst 40392 951 40092 40187 40394
subst 40352 40385 40353 40390 40395
subst 40352 40353 40348 40384 40396
subst 40351 40349 40348 40397 40394
+ 11536 13
+ 142 441
+ 40400 8162
= 40401 1
+ 1 40092
+ 127 40403
+ 5 40094
+ 142 40405
= 40406 1
+ 127 40092
+ 1 40408
+ 142 40094
+ 5 40410
= 40411 8
+ 142 25
= 40413 13718
spec 13763 5 13764
spec 40414 278 40415
refl 40409
law 40417
subst 40412 40408 40347 40416 40418
spec 11545 40092 34949
subst 40407 40409 40348 40419 40420
+ 278 13
+ 127 40422
+ 441 8162
+ 142 40424
= 40425 143
= 40424 1
+ 1 951
+ 5 12143
= 40429 8
refl 40428
law 40431
subst 40430 951 40092 40187 40432
spec 11506 5 40372
subst 40427 40428 40403 40433 40434
refl 40423
law 40436
subst 40426 40422 40403 40435 40437
+ 40400 1
+ 142 1355
= 40439 40440
= 17716 13760
all 40442
spec 23 127 4789
spec 40443 278 40444
spec 40441 13 40445
subst 40402 40423 40404 40438 40446
subst 40402 40404 40348 40421 40447
+ 11536 8
+ 40400 18
= 40450 40439
refl 40449
law 40452
subst 40451 8 13 8385 40453
+ 1 18
= 40342 40455
refl 40339
law 40457
subst 40456 1286 11536 40368 40458
subst 40346 40449 40399 40454 40459
subst 40346 40399 40348 40448 40460
subst 40346 40348 40349 40398 40461
subst 40345 128 17 40083 40462
subst 40343 951 142 40073 40463
mp 40340 40341 40464
intro 40465
mp 40338 4789 40466
intro 40467
gen 40468
mp 131 4789 40469
intro 40470
dne 40471
mp 40333 4789 40472
intro 40473
gen 40474
mp 146 4789 40475
intro 40476
dne 40477
intro 40478
intro 40479
gen 40480
gen 40481
gen 40482
gen 40483
mp 160 40328 40484
intro 40485
= 11543 17
spec 12033 8 4789
+ 278 18
= 40489 1
= 40489 13
= 1 12091
subst 40492 11559 127 4789 32381
subst 4510 127 11559 40493 8754
+ 1 39472
+ 12091 5
= 1 40496
= 40496 1
+ 32542 5
= 40499 1
+ 5 7451
spec 32 142 34807
+ 17 951
= 40503 25
spec 7982 1 7983
refl 11544
law 40506
subst 40504 143 7451 40505 40507
+ 32542 1
+ 17 297
= 40509 40510
spec 13721 142 13722
spec 40511 1 40512
subst 40500 11544 40501 40508 40513
subst 40500 40501 40495 40502 40514
= 40496 13
spec 7982 5 7983
refl 11560
law 40518
subst 40516 11559 39472 40517 40519
subst 40498 40025 40495 40515 40520
subst 40497 11560 40495 40521 40519
+ 142 13
+ 278 8162
= 40524 1
+ 5 12091
= 40526 8
refl 40391
law 40528
subst 40527 11559 39472 40517 40529
spec 11507 1 11508
spec 13762 5 40531
subst 40525 40391 40495 40530 40532
= 40489 297
refl 11543
law 40535
subst 40534 8 13 8385 40536
subst 40490 40523 40495 40533 40537
subst 40490 40495 11560 40522 40538
subst 40491 11559 127 40494 40539
subst 40490 128 17 40083 40540
mp 40487 40488 40541
intro 40542
mp 12035 4789 40543
intro 40544
gen 40545
mp 131 4789 40546
intro 40547
dne 40548
mp 4253 4789 40549
intro 40550
gen 40551
mp 131 4789 40552
intro 40553
dne 40554
intro 40555
intro 40556
gen 40557
gen 40558
gen 40559
mp 141 40486 40560
intro 40561
spec 121 0 4789
= 7309 1
subst 40564 5 1 4789 7313
mp 18323 40563 40565
intro 40566
intro 40567
gen 40568
gen 40569
mp 126 40562 40570
intro 40571
= 11856 208
spec 115 51 4789
subst 11860 246 208 18978 11858
mp 40573 40574 40575
intro 40576
gen 40577
mp 118 40572 40578
intro 40579
spec 110 1 4789
mp 3 40581 15835
intro 40582
gen 40583
mp 113 40580 40584
intro 40585
= 6236 1
spec 105 0 4789
mp 40587 40588 11864
intro 40589
gen 40590
mp 108 40586 40591
intro 40592
= 6273 0
spec 100 0 4789
mul0 1
law 40596
mp 40594 40595 40597
intro 40598
gen 40599
mp 103 40593 40600
intro 40601
spec 95 1 4789
mp 56 40603 13831
intro 40604
gen 40605
mp 98 40602 40606
intro 40607
spec 90 51 4789
mp 53 40609 13876
intro 40610
gen 40611
mp 93 40608 40612
intro 40613
* 69 208
* 17 236
= 40615 40616
imp 84 40617
all 40618
* 5 6273
= 678 40620
ind 84
* 69 0
= 40623 1
= 14474 70
= 1 16379
refl 6273
law 40627
subst 40626 6273 0 40597 40628
refl 16379
law 40630
subst 40625 0 6273 40629 40631
= 1 14474
mul0 5
law 40634
subst 40633 16379 0 40635 40631
subst 8732 16379 40620 40632 40636
mul0 59
law 40638
subst 40624 0 40620 40637 40639
mp 40621 40622 40640
* 840 6
= 40642 1
+ 82 69
* 840 5
+ 40645 840
= 40646 1
+ 83 69
+ 37527 840
= 40649 1
+ 59 5
* 17 40651
+ 69 17
* 127 40653
= 40654 746
= 1 39446
mulS 5 1
law 40657
refl 236
law 40659
subst 40656 236 40651 40658 40660
refl 40652
law 40662
subst 40655 40651 236 40661 40663
= 1 40654
* 127 3677
+ 37527 746
= 40666 40667
spec 35321 59 35322
spec 40668 5 40669
subst 40665 40652 40648 40670 40663
subst 40650 40652 40616 40664 40671
= 40646 36695
refl 40644
law 40674
subst 40673 82 83 4789 40675
subst 40647 40648 40616 40672 40676
mulS 69 1
law 40678
subst 40643 40644 40616 40677 40679
intro 40680
gen 40681
mp 40619 40641 40682
gen 40683
gen 40684
mp 87 40614 40685
intro 40686
* 4247 5
= 40688 1
* 5 4247
= 40690 1
+ 8533 64
+ 9069 9035
= 40693 1
+ 70 64
+ 163 9035
= 40696 14426
spec 66 1 4789
spec 65 5 40698
refl 40695
law 40700
subst 40697 64 59 40699 40701
= 40693 39525
spec 65 17 40698
refl 40692
law 40705
subst 40703 8533 70 40704 40706
subst 40694 40695 77 40702 40707
spec 13867 5 13869
subst 40691 40692 77 40708 40709
* 4247 1
* 1 4247
= 40711 40712
spec 66 18 4789
spec 40713 1 40714
subst 40689 8389 77 40710 40715
gen 40716
gen 40717
gen 40718
mp 81 40687 40719
intro 40720
* 17 39650
+ 69 235
= 40722 40723
imp 72 40724
all 40725
* 5 6236
+ 59 16379
= 40727 40728
ind 72
* 17 7307
= 40731 1
+ 59 0
+ 69 0
= 40734 3677
refl 40733
law 40736
subst 40735 0 16379 40636 40737
= 1 40734
add0 59
law 40740
subst 40739 40733 59 40741 40737
subst 18345 40733 40728 40738 40742
= 40731 70
refl 40727
law 40745
subst 40744 6236 1 11864 40746
subst 40732 59 40728 40743 40747
mp 40729 40730 40748
* 127 39663
= 40750 1
* 17 9
* 127 565
= 40753 1
+ 68 17
* 127 18
+ 40756 127
= 40757 1
+ 71 17
+ 840 163
+ 40760 127
= 40761 1
+ 70 17
+ 69 40763
+ 163 127
+ 840 40765
= 40766 3884
mulS 17 1
law 40768
subst 39367 235 40763 40769 39369
refl 40764
law 40771
subst 40767 40763 235 40770 40772
+ 40760 1
+ 840 14426
= 40774 40775
+ 15887 1
+ 3915 8
= 40777 40778
all 40779
spec 23 69 4789
spec 40780 70 40781
spec 40776 17 40782
subst 40762 40764 40723 40773 40783
= 40757 8563
refl 40755
law 40786
subst 40785 68 71 4789 40787
subst 40758 40759 40723 40784 40788
mulS 17 8
law 40790
subst 40754 40755 40723 40789 40791
= 40750 746
refl 40722
law 40794
subst 40793 39650 9 39666 40795
subst 40751 40752 40723 40792 40796
intro 40797
gen 40798
mp 40726 40749 40799
gen 40800
gen 40801
mp 75 40721 40802
intro 40803
= 236 38363
imp 65 40805
all 40806
= 6273 48
ind 65
= 16379 1
subst 14411 48 0 14409 14413
subst 40810 0 48 40811 40597
mp 40808 40809 40812
= 39446 1
= 40653 1
+ 64 5
= 1 31953
spec 62 1 4789
spec 61 5 40818
refl 38363
law 40820
subst 40817 38363 40816 40819 40821
= 40653 42
refl 40651
law 40824
subst 40823 59 64 4789 40825
subst 40815 40816 38363 40822 40826
subst 40814 40651 38363 40827 40658
intro 40828
gen 40829
mp 40807 40813 40830
gen 40831
mp 67 40804 40832
intro 40833
* 6 208
+ 236 208
= 40835 40836
imp 61 40837
all 40838
+ 6273 0
= 38481 40840
ind 61
= 38485 1
+ 16379 0
= 1 40844
add0 6273
law 40846
refl 40840
law 40848
subst 40845 40840 6273 40847 40849
subst 8732 6273 40840 40850 40629
subst 40843 0 40840 40851 38489
mp 40841 40842 40852
* 183 6
= 40854 1
+ 340 183
= 40856 1
+ 60 6
+ 69 5
+ 40859 183
= 40860 1
+ 60 5
s 40862
+ 40859 17
s 40864
= 40865 1
+ 40651 1
s 40867
+ 40653 5
s 40869
= 40870 1
+ 40651 208
+ 40653 6
= 40873 39862
refl 40872
law 40875
subst 40874 40651 236 40661 40876
= 1 40873
addS 40651 1
law 40879
subst 40878 40872 40868 40880 40876
subst 40871 40872 40836 40877 40881
= 40865 208
+ 40859 1
+ 3677 5
= 40884 40885
+ 934 1
+ 3884 5
= 40887 40888
all 40889
spec 29 59 4789
spec 40890 1 40891
spec 40886 5 40892
refl 40863
law 40894
subst 40883 40862 40867 40893 40895
subst 40866 40868 40836 40882 40896
addS 60 5
law 40898
subst 40861 40863 40836 40897 40899
= 40856 7327
subst 40901 58 60 4789 38605
subst 40857 40858 40836 40900 40902
mulS 6 1
law 40904
subst 40855 38603 40836 40903 40905
intro 40906
gen 40907
mp 40839 40853 40908
gen 40909
mp 63 40834 40910
intro 40911
* 51 208
= 40913 208
imp 56 40914
all 40915
= 39234 0
ind 56
mp 40917 40918 39316
* 51 6
= 40920 1
+ 55 51
+ 252 51
= 40923 1
+ 55 0
s 40925
+ 252 0
s 40927
= 40928 1
s 55
= 253 208
refl 40930
law 40932
subst 40931 55 1 4789 40933
= 40928 208
add0 55
law 40936
refl 40926
law 40938
subst 40935 40925 55 40937 40939
subst 40929 40930 208 40934 40940
addS 55 0
law 40942
subst 40924 40926 208 40941 40943
mulS 51 1
law 40945
subst 40921 40922 208 40944 40946
intro 40947
gen 40948
mp 40916 40919 40949
mp 57 40912 40950
intro 40951
= 13858 1
+ 6273 1
+ 16379 5
= 40955 1
= 40955 13
refl 40954
law 40958
subst 40957 6273 0 40597 40959
subst 40956 2 1 15835 40960
mulS 1 0
law 40962
subst 40953 40954 1 40961 40963
gen 40964
mp 54 40952 40965
intro 40966
* 0 208
= 40968 0
imp 49 40969
all 40970
* 0 0
= 40972 0
ind 49
mul0 0
law 40975
mp 40973 40974 40976
* 0 6
= 40978 1
+ 48 0
+ 14410 0
= 40981 1
add0 48
law 40983
subst 40982 48 0 4789 40984
mulS 0 1
law 40986
subst 40979 40980 0 40985 40987
intro 40988
gen 40989
mp 40971 40977 40990
mp 50 40967 40991
intro 40992
= 128 25
imp 40994 21033
= 143 8
imp 40996 15906
all 40997
spec 40 17 4789
spec 40998 5 40999
spec 40995 1 41000
= 150 1
= 13696 1
spec 14 5 11857
subst 41003 13 8 41004 4789
subst 41002 42 8 41005 17256
mp 36 41001 41006
intro 41007
gen 41008
gen 41009
gen 41010
mp 47 40993 41011
intro 41012
+ 17 208
= 41014 39650
imp 41015 37
imp 38 41016
all 41017
= 7307 6236
imp 41019 119
ind 38
subst 40564 6236 1 11864 4789
subst 3927 7307 1 41022 39877
intro 41023
mp 41020 41021 41024
= 39910 9
inj 25 8
law 41027
= 13693 1
subst 41029 39650 9 39666 4789
= 1 13693
addS 17 1
law 41032
refl 41014
law 41034
subst 41031 41014 39910 41033 41035
subst 39912 41014 9 41030 41036
mp 41026 41028 41037
mp 36 4789 41038
intro 41039
intro 41040
gen 41041
mp 41018 41025 41042
gen 41043
gen 41044
mp 41 41013 41045
intro 41046
+ 127 18
= 41048 1
+ 4247 5
= 41050 1
+ 8162 1
+ 17764 1
= 41053 35187
spec 13721 17 13722
spec 41054 1 41055
= 41050 13
spec 11514 5 11515
refl 19
law 41059
subst 41057 18 8162 41058 41060
subst 41051 41052 31 41056 41061
= 1 41050
= 11889 35186
spec 11562 5 11563
spec 41064 1 41065
subst 41063 19 20 41066 41060
subst 41049 19 31 41062 41067
gen 41068
gen 41069
gen 41070
mp 35 41047 41071
intro 41072
+ 17 13
+ 150 17
= 1 41075
spec 11562 1 11563
spec 13720 5 41077
refl 26
law 41079
subst 41076 26 41074 41078 41080
= 41048 128
refl 20
law 41083
subst 41082 8 13 8385 41084
subst 41049 41074 26 41081 41085
subst 41051 20 26 41086 41066
gen 41087
gen 41088
gen 41089
mp 30 41073 41090
intro 41091
+ 18 208
+ 17 39650
= 41093 41094
imp 21 41095
all 41096
+ 8 0
+ 5 6236
= 41098 41099
ind 21
+ 18 0
= 41102 1
= 18 25
= 1 7307
refl 6236
law 41106
subst 41105 6236 1 11864 41107
subst 41104 1 6236 41108 6454
add0 8
law 41110
subst 41103 8 41099 41109 41111
mp 41100 41101 41112
+ 4247 6
= 41114 1
s 19
s 41050
= 41117 1
s 20
s 41048
= 41120 1
+ 17 9
+ 127 565
= 41123 128
refl 41122
law 41125
subst 41124 9 39650 39669 41126
= 1 41123
addS 17 8
law 41129
subst 41128 41122 41119 41130 41126
subst 41121 41122 41094 41127 41131
= 41117 208
refl 41116
law 41134
subst 41133 19 20 4789 41135
subst 41118 41119 41094 41132 41136
addS 18 1
law 41138
subst 41115 41116 41094 41137 41139
intro 41140
gen 41141
mp 41097 41113 41142
gen 41143
gen 41144
mp 24 41092 41145
intro 41146
= 39650 36874
imp 14 41148
all 41149
= 6236 2
ind 14
= 1 17706
subst 41153 2 1 15835 19365
subst 18323 1 2 41154 11864
mp 41151 41152 41155
s 13
= 1 36877
spec 11 1 4789
spec 10 5 41159
subst 41158 36874 41157 41160 36903
= 565 208
refl 9
law 41163
subst 41162 8 13 4789 41164
subst 39662 41157 36874 41161 41165
subst 39873 9 36874 41166 39666
intro 41167
gen 41168
mp 41150 41156 41169
gen 41170
mp 16 41147 41171
intro 41172
+ 6 208
s 39650
= 41174 41175
imp 10 41176
all 41177
+ 208 0
= 41179 11861
ind 10
+ 6 0
= 41182 1
subst 39818 1 6236 41108 18977
add0 208
law 41185
subst 41183 208 11861 41184 41186
mp 41180 41181 41187
+ 183 6
= 41189 1
s 7
s 36880
= 41192 1
s 9
s 565
= 41195 208
refl 41194
law 41197
subst 41196 9 39650 39669 41198
= 41192 208
refl 41191
law 41201
subst 41200 7 9 4789 41202
subst 41193 41194 41175 41199 41203
addS 6 1
law 41205
subst 41190 41191 41175 41204 41206
intro 41207
gen 41208
mp 41178 41188 41209
gen 41210
mp 12 41173 41211
intro 41212
+ 0 208
= 41214 208
imp 3 41215
all 41216
= 39308 0
ind 3
mp 41218 41219 25917
+ 0 6
= 41221 1
s 2
s 17706
= 41224 208
refl 41223
law 41226
subst 41225 2 1 4789 41227
addS 0 1
law 41229
subst 41222 41223 208 41228 41230
intro 41231
gen 41232
mp 41217 41220 41233
mp 4 41213 41234"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 10
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 13
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 6
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 3
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part23.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 11 result15
    (link Peanis.Theory.pa target part15.rest 6 result16
    (link Peanis.Theory.pa target part16.rest 10 result17
    (link Peanis.Theory.pa target part17.rest 13 result18
    (link Peanis.Theory.pa target part18.rest 6 result19
    (link Peanis.Theory.pa target part19.rest 3 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 1 result23 bodyOk))))))))))))))))))))))))
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n1) + n10) = n5) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n5 + n10) = n1) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n5 + n10) = n1) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n5) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ 0) + (n0 * n1)) + (((n0 * n0) * n1) * n3))) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n1) + n10) = n5)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n5 + n10) = n1)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n5 + n10) = n1) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n5)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n5) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n5) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n9)))))))) ∧ (n7 = (n8 * n9)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n0))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n0)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n3) = n0)) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ n1))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ n1)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (n2 = (((Nat.succ 0) + (n0 * n1)) + (((n0 * n0) * n1) * n3)))))))))))) :=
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
